module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.StrongSubadditivity

/-!
# Lieb's Concavity Theorem and Tropp's Master MGF Bound

This module establishes the operator-theoretic engine behind Matrix Chernoff (Imported Theorem 2.6,
`main.tex:987`) unconditionally under standard Lean axioms:

1. **Joint convexity of Umegaki relative entropy** (`relEntReal_add_smul_le`): derived from
   monotonicity of relative entropy under the partial trace
   (`Matrix.PosDef.relativeEntropy_partialTraceRight_le` in
   `TauCeti.Analysis.Matrix.StrongSubadditivity`) applied to two-block diagonal matrices.
2. **Lieb's concavity theorem** (`concaveOn_liebFun`): for fixed Hermitian `H : Matrix n n ℂ`,
   `A ↦ Re Tr exp(H + log A)` is concave on positive definite matrices, derived from Klein's
   variational characterization (`TauCeti.Analysis.Matrix.Entropy`).
3. **Lieb's expectation inequality & Tropp's master MGF bound** (`integral_re_trace_exp_add_le`,
   `integral_re_trace_exp_sum_le`): via Jensen's inequality (`ConcaveOn.le_map_integral`) on
   compact Loewner intervals (`TauCeti.Analysis.Matrix.Order`) and induction with Fubini.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped BigOperators ENNReal ComplexOrder MatrixOrder

namespace Papers.arxiv_2608_28094

section LiebConcavity

/-- Two-block diagonal matrix on `n × Fin 2` with blocks `A` and `B`. -/
private def blockDiagTwo {n : Type*} (A B : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then (if p.2 = 0 then A p.1 q.1 else B p.1 q.1) else 0

private lemma blockDiagTwo_isHermitian {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (blockDiagTwo A B).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.conjTranspose_apply, blockDiagTwo, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases a
    · simpa using congrFun (congrFun hA i) j
    · simpa using congrFun (congrFun hB i) j
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

private lemma blockDiagTwo_posDef {n : Type*} [Finite n] {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (blockDiagTwo A B).PosDef := by
  have : Fintype n := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨blockDiagTwo_isHermitian hA.1 hB.1, fun v hv ↦ ?_⟩
  let v₀ : n → ℂ := fun i ↦ v (i, 0)
  let v₁ : n → ℂ := fun i ↦ v (i, 1)
  have hquad : star v ⬝ᵥ blockDiagTwo A B *ᵥ v =
      (star v₀ ⬝ᵥ A *ᵥ v₀) + (star v₁ ⬝ᵥ B *ᵥ v₁) := by
    simp only [dotProduct, Matrix.mulVec, blockDiagTwo, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, v₀, v₁]
    simp [Finset.sum_add_distrib]
  rw [hquad]
  have h0_nn : 0 ≤ star v₀ ⬝ᵥ A *ᵥ v₀ := hA.posSemidef.dotProduct_mulVec_nonneg v₀
  have h1_nn : 0 ≤ star v₁ ⬝ᵥ B *ᵥ v₁ := hB.posSemidef.dotProduct_mulVec_nonneg v₁
  by_cases hv₀ : v₀ = 0
  · have hv₁ : v₁ ≠ 0 := by
      intro h1
      apply hv
      funext ⟨i, a⟩
      fin_cases a
      · exact congrFun hv₀ i
      · exact congrFun h1 i
    exact add_pos_of_nonneg_of_pos h0_nn (hB.dotProduct_mulVec_pos hv₁)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv₀) h1_nn

private lemma partialTraceRight_blockDiagTwo {n : Type*} (A B : Matrix n n ℂ) :
    (blockDiagTwo A B).partialTraceRight = A + B := by
  ext i j
  simp [Matrix.partialTraceRight_apply, blockDiagTwo, Fin.sum_univ_two]

private lemma blockDiagTwo_mul {n : Type*} [Fintype n] (A₁ B₁ A₂ B₂ : Matrix n n ℂ) :
    blockDiagTwo A₁ B₁ * blockDiagTwo A₂ B₂ = blockDiagTwo (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, blockDiagTwo, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

private lemma blockDiagTwo_sub {n : Type*} (A₁ B₁ A₂ B₂ : Matrix n n ℂ) :
    blockDiagTwo A₁ B₁ - blockDiagTwo A₂ B₂ = blockDiagTwo (A₁ - A₂) (B₁ - B₂) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, blockDiagTwo, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; fin_cases a <;> simp
  · simp [hab]

private lemma trace_blockDiagTwo {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (blockDiagTwo A B).trace = A.trace + B.trace := by
  simp only [Matrix.trace, Matrix.diag, blockDiagTwo, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp [Finset.sum_add_distrib]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma cfc_blockDiagTwo {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (blockDiagTwo A B) = blockDiagTwo (cfc f A) (cfc f B) := by
  let V₀ : Matrix (n × Fin 2) n ℂ := Matrix.of fun p j ↦ if p.2 = 0 ∧ p.1 = j then 1 else 0
  let V₁ : Matrix (n × Fin 2) n ℂ := Matrix.of fun p j ↦ if p.2 = 1 ∧ p.1 = j then 1 else 0
  have hV₀ : blockDiagTwo A B * V₀ = V₀ * A := by
    ext ⟨i, a⟩ j
    simp only [Matrix.mul_apply, blockDiagTwo, V₀, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases a <;> simp
  have hV₁ : blockDiagTwo A B * V₁ = V₁ * B := by
    ext ⟨i, a⟩ j
    simp only [Matrix.mul_apply, blockDiagTwo, V₁, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases a <;> simp
  have hc₀ := (blockDiagTwo_isHermitian hA hB).cfc_mul_eq_mul_cfc hA hV₀ f
  have hc₁ := (blockDiagTwo_isHermitian hA hB).cfc_mul_eq_mul_cfc hB hV₁ f
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases b
  · have h := congrFun (congrFun hc₀ (i, a)) j
    simp only [Matrix.mul_apply, V₀, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h
    fin_cases a <;> simpa [blockDiagTwo] using h
  · have h := congrFun (congrFun hc₁ (i, a)) j
    simp only [Matrix.mul_apply, V₁, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] at h
    fin_cases a <;> simpa [blockDiagTwo] using h

private lemma cfc_log_smul_posDef {A : Matrix n n ℂ} (hA : A.PosDef) {w : ℝ} (hw : 0 < w) :
    cfc Real.log (w • A) = (Real.log w : ℝ) • (1 : Matrix n n ℂ) + cfc Real.log A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hsp : IsStrictlyPositive A := isStrictlyPositive_iff_posDef.mpr hA
  have h := CFC.log_smul' A hw hsp
  simpa only [CFC.log, Algebra.algebraMap_eq_smul_one] using h

/-- Real-valued Umegaki relative entropy `Re Tr(ρ (log ρ - log σ))` on complex matrices. -/
private noncomputable def relEntReal (ρ σ : Matrix n n ℂ) : ℝ :=
  Complex.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace

/-- **Subadditivity / joint convexity of Umegaki relative entropy** on positive definite complex
matrices, derived directly from `Matrix.PosDef.relativeEntropy_partialTraceRight_le`. -/
private theorem relEntReal_add_smul_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    relEntReal (w₁ • ρ₁ + w₂ • ρ₂) (w₁ • σ₁ + w₂ • σ₂) ≤
      w₁ * relEntReal ρ₁ σ₁ + w₂ * relEntReal ρ₂ σ₂ := by
  let ρ := blockDiagTwo (w₁ • ρ₁) (w₂ • ρ₂)
  let σ := blockDiagTwo (w₁ • σ₁) (w₂ • σ₂)
  have hρ₁' : (w₁ • ρ₁).PosDef := hρ₁.smul hw₁
  have hρ₂' : (w₂ • ρ₂).PosDef := hρ₂.smul hw₂
  have hσ₁' : (w₁ • σ₁).PosDef := hσ₁.smul hw₁
  have hσ₂' : (w₂ • σ₂).PosDef := hσ₂.smul hw₂
  have hρ : ρ.PosDef := blockDiagTwo_posDef hρ₁' hρ₂'
  have hσ : σ.PosDef := blockDiagTwo_posDef hσ₁' hσ₂'
  have hmono := hρ.relativeEntropy_partialTraceRight_le hσ
  rw [partialTraceRight_blockDiagTwo, partialTraceRight_blockDiagTwo] at hmono
  have hσsum : (w₁ • σ₁ + w₂ • σ₂).PosDef := hσ₁'.add hσ₂'
  rw [relativeEntropy_of_posDef hσsum, relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff] at hmono
  have hdiff₁ : cfc Real.log (w₁ • ρ₁) - cfc Real.log (w₁ • σ₁) =
      cfc Real.log ρ₁ - cfc Real.log σ₁ := by
    rw [cfc_log_smul_posDef hρ₁ hw₁, cfc_log_smul_posDef hσ₁ hw₁]
    abel
  have hdiff₂ : cfc Real.log (w₂ • ρ₂) - cfc Real.log (w₂ • σ₂) =
      cfc Real.log ρ₂ - cfc Real.log σ₂ := by
    rw [cfc_log_smul_posDef hρ₂ hw₂, cfc_log_smul_posDef hσ₂ hw₂]
    abel
  have hblock_ent :
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
        w₁ * relEntReal ρ₁ σ₁ + w₂ * relEntReal ρ₂ σ₂ := by
    dsimp only [ρ, σ]
    rw [cfc_blockDiagTwo hρ₁'.1 hρ₂'.1, cfc_blockDiagTwo hσ₁'.1 hσ₂'.1,
      blockDiagTwo_sub, hdiff₁, hdiff₂, blockDiagTwo_mul, trace_blockDiagTwo,
      Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul]
    simp [relEntReal]
  simpa only [relEntReal, RCLike.re_to_complex, hblock_ent] using hmono

/-- Lieb's trace-exponential functional `A ↦ Re Tr exp(H + log A)` for fixed Hermitian `H`. -/
noncomputable def liebFun (H : Matrix n n ℂ) (A : Matrix n n ℂ) : ℝ :=
  Complex.re (NormedSpace.exp (H + cfc Real.log A)).trace

/-- Klein's variational lower bound for `liebFun H A`. -/
private theorem klein_variational_le_liebFun {H ρ A : Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ : ρ.PosDef) :
    Complex.re (ρ * H).trace + Complex.re ρ.trace - relEntReal ρ A ≤ liebFun H A := by
  have hlogA : (cfc Real.log A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A)
  have hsumH : (H + cfc Real.log A).IsHermitian := hH.add hlogA
  let σ : Matrix n n ℂ := NormedSpace.exp (H + cfc Real.log A)
  have hσ : σ.PosDef := hsumH.posDef_exp
  have hlogσ : cfc Real.log σ = H + cfc Real.log A := hsumH.cfc_log_exp
  have hklein := hρ.posSemidef.re_trace_sub_trace_le_relativeEntropy hσ.posSemidef
  rw [relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff, hlogσ] at hklein
  have hident : ρ * (cfc Real.log ρ - (H + cfc Real.log A)) =
      ρ * (cfc Real.log ρ - cfc Real.log A) - ρ * H := by
    rw [← mul_sub]
    congr 1
    abel
  rw [hident, trace_sub] at hklein
  simp only [RCLike.re_to_complex, map_sub] at hklein
  dsimp only [liebFun, relEntReal, σ] at *
  linarith

/-- Variational equality at the maximizer `ρ = exp(H + log A)`. -/
private theorem klein_variational_eq_liebFun {H A : Matrix n n ℂ} (hH : H.IsHermitian) :
    let ρ := NormedSpace.exp (H + cfc Real.log A)
    Complex.re (ρ * H).trace + Complex.re ρ.trace - relEntReal ρ A = liebFun H A := by
  intro ρ
  have hlogA : (cfc Real.log A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A)
  have hsumH : (H + cfc Real.log A).IsHermitian := hH.add hlogA
  have hlogρ : cfc Real.log ρ = H + cfc Real.log A := hsumH.cfc_log_exp
  have hsub : cfc Real.log ρ - cfc Real.log A = H := by rw [hlogρ]; abel
  dsimp only [relEntReal, liebFun, ρ]
  rw [hsub]
  ring

/-- **Lieb's Concavity Theorem** (Lieb 1973; Tropp 2012, Theorem 1.6): for any fixed Hermitian
complex matrix `H`, the function `A ↦ Re Tr exp(H + log A)` is concave on the positive definite
cone `{A | A.PosDef}`. -/
theorem concaveOn_liebFun {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef} (liebFun H) := by
  have hconv : Convex ℝ {A : Matrix n n ℂ | A.PosDef} := by
    intro A hA B hB a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hB
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simpa [ha1] using hA
      · exact (hA.smul ha_pos).add (hB.smul hb_pos)
  refine ⟨hconv, fun A₁ hA₁ A₂ hA₂ w₁ w₂ hw₁ hw₂ hsum ↦ ?_⟩
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
  · have hw₂1 : w₂ = 1 := by linarith
    simp [hw₂1]
  rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
  · have hw₁1 : w₁ = 1 := by linarith
    simp [hw₁1]
  have hlog₁ : (cfc Real.log A₁).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A₁)
  have hlog₂ : (cfc Real.log A₂).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A₂)
  let ρ₁ := NormedSpace.exp (H + cfc Real.log A₁)
  let ρ₂ := NormedSpace.exp (H + cfc Real.log A₂)
  have hρ₁ : ρ₁.PosDef := (hH.add hlog₁).posDef_exp
  have hρ₂ : ρ₂.PosDef := (hH.add hlog₂).posDef_exp
  let ρ := w₁ • ρ₁ + w₂ • ρ₂
  let A := w₁ • A₁ + w₂ • A₂
  have hρ : ρ.PosDef := (hρ₁.smul hw₁_pos).add (hρ₂.smul hw₂_pos)
  have hklein := klein_variational_le_liebFun hH hρ (A := A)
  have hjc := relEntReal_add_smul_le hρ₁ hρ₂ hA₁ hA₂ hw₁_pos hw₂_pos
  have heq₁ := klein_variational_eq_liebFun hH (A := A₁)
  have heq₂ := klein_variational_eq_liebFun hH (A := A₂)
  have htrH : Complex.re (ρ * H).trace =
      w₁ * Complex.re (ρ₁ * H).trace + w₂ * Complex.re (ρ₂ * H).trace := by
    simp only [ρ, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr : Complex.re ρ.trace =
      w₁ * Complex.re ρ₁.trace + w₂ * Complex.re ρ₂.trace := by
    simp only [ρ, trace_add, trace_smul, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [smul_eq_mul]
  dsimp only [ρ, ρ₁, ρ₂, A] at heq₁ heq₂ hklein hjc htrH htr ⊢
  have h1 : w₁ * ((NormedSpace.exp (H + cfc Real.log A₁) * H).trace.re +
      (NormedSpace.exp (H + cfc Real.log A₁)).trace.re -
      relEntReal (NormedSpace.exp (H + cfc Real.log A₁)) A₁) = w₁ * liebFun H A₁ :=
    congrArg (w₁ * ·) heq₁
  have h2 : w₂ * ((NormedSpace.exp (H + cfc Real.log A₂) * H).trace.re +
      (NormedSpace.exp (H + cfc Real.log A₂)).trace.re -
      relEntReal (NormedSpace.exp (H + cfc Real.log A₂)) A₂) = w₂ * liebFun H A₂ :=
    congrArg (w₂ * ·) heq₂
  linarith

end LiebConcavity

/-! ### Lieb's Expectation Inequality and Tropp's Master MGF Bound -/

section MasterBound

open scoped Matrix.Norms.L2Operator

/-- Finite sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_finset_sum {n ι R : Type*} [CommRing R] [StarRing R]
    (s : Finset ι) {f : ι → Matrix n n R} (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl fun i hi ↦ congrFun (congrFun (hf i hi) a) b

/-- Loewner box `[a • 1, b • 1]` is convex. -/
theorem convex_Icc_loewner {n : Type*} [DecidableEq n] (a b : ℝ) :
    Convex ℝ (Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ))) := by
  have hsmul {X Y : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (h : X ≤ Y) : t • X ≤ t • Y := by
    rw [Matrix.le_iff] at h ⊢
    rw [← smul_sub]
    exact h.smul ht
  intro A hA B hB t₁ t₂ ht₁ ht₂ hsum
  constructor
  · have h1 := hsmul ht₁ hA.1
    have h2 := hsmul ht₂ hB.1
    have heq : a • (1 : Matrix n n ℂ) = t₁ • (a • 1) + t₂ • (a • 1) := by
      rw [← add_smul, hsum, one_smul]
    rw [heq]
    exact add_le_add h1 h2
  · have h1 := hsmul ht₁ hA.2
    have h2 := hsmul ht₂ hB.2
    have heq : b • (1 : Matrix n n ℂ) = t₁ • (b • 1) + t₂ • (b • 1) := by
      rw [← add_smul, hsum, one_smul]
    rw [heq]
    exact add_le_add h1 h2

/-- Any matrix bounded below by `a • 1` with `a > 0` is positive definite. -/
theorem posDef_of_smul_one_le {n : Type*} [DecidableEq n] {A : Matrix n n ℂ} {a : ℝ} (ha : 0 < a)
    (hle : a • (1 : Matrix n n ℂ) ≤ A) : A.PosDef := by
  have hpsd : (A - a • (1 : Matrix n n ℂ)).PosSemidef := Matrix.le_iff.mp hle
  have h1 : (a • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul ha
  have heq : A = a • 1 + (A - a • 1) := by abel
  rw [heq]
  exact h1.add_posSemidef hpsd

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuity of the matrix exponential `NormedSpace.exp` on `Matrix n n ℂ`. -/
theorem continuous_exp_matrix : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) :=
    { __ := (inferInstance : Algebra ℚ (Matrix n n ℂ))
      norm_smul_le q A := by
        have h : q • A = (q : ℝ) • A := (Rat.cast_smul_eq_qsmul ℝ q A).symm
        rw [h]
        exact (norm_smul_le (q : ℝ) A).trans_eq (by simp) }
  exact NormedSpace.exp_continuous

/-- If a Hermitian complex matrix `X` satisfies `c₁ • 1 ≤ X ≤ c₂ • 1`, then
`exp c₁ • 1 ≤ exp X ≤ exp c₂ • 1`. -/
theorem exp_mem_Icc_of_mem_Icc {X : Matrix n n ℂ} (hX : X.IsHermitian) {c₁ c₂ : ℝ}
    (hlo : c₁ • (1 : Matrix n n ℂ) ≤ X) (hhi : X ≤ c₂ • (1 : Matrix n n ℂ)) :
    NormedSpace.exp X ∈
      Set.Icc (Real.exp c₁ • (1 : Matrix n n ℂ)) (Real.exp c₂ • (1 : Matrix n n ℂ)) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← CFC.real_exp_eq_normedSpace_exp hX.isSelfAdjoint]
  have hspec : ∀ t ∈ spectrum ℝ X, c₁ ≤ t ∧ t ≤ c₂ := fun t ht ↦ by
    have h1 := (algebraMap_le_iff_le_spectrum (ha := hX.isSelfAdjoint)).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hlo) t ht
    have h2 := (le_algebraMap_iff_spectrum_le (ha := hX.isSelfAdjoint)).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hhi) t ht
    exact ⟨h1, h2⟩
  constructor
  · have hconst : Real.exp c₁ • (1 : Matrix n n ℂ) = cfc (fun _ : ℝ ↦ Real.exp c₁) X := by
      rw [cfc_const (Real.exp c₁) X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    rw [hconst]
    exact cfc_mono fun t ht ↦ Real.exp_le_exp.mpr (hspec t ht).1
  · have hconst : Real.exp c₂ • (1 : Matrix n n ℂ) = cfc (fun _ : ℝ ↦ Real.exp c₂) X := by
      rw [cfc_const (Real.exp c₂) X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    rw [hconst]
    exact cfc_mono fun t ht ↦ Real.exp_le_exp.mpr (hspec t ht).2

/-- `liebFun H` is continuous on `{A | A.PosDef}`. -/
private lemma continuousOn_liebFun (H : Matrix n n ℂ) :
    ContinuousOn (liebFun H) {A : Matrix n n ℂ | A.PosDef} := by
  have hlog : ContinuousOn (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ)
      {A : Matrix n n ℂ | A.PosDef} :=
    (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := 0)).continuousOn
  have hadd : ContinuousOn (fun A : Matrix n n ℂ ↦ H + cfc Real.log A)
      {A : Matrix n n ℂ | A.PosDef} := continuousOn_const.add hlog
  have hexp : ContinuousOn (fun A : Matrix n n ℂ ↦ NormedSpace.exp (H + cfc Real.log A))
      {A : Matrix n n ℂ | A.PosDef} := continuous_exp_matrix.comp_continuousOn hadd
  exact (Complex.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn hexp

/-- Integrability of `ω ↦ Re Tr exp(H + X ω)` for a bounded measurable Hermitian random matrix. -/
theorem integrable_re_trace_exp_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H : Matrix n n ℂ) {X : Ω → Matrix n n ℂ}
    (hX_meas : Measurable X) {c₁ c₂ : ℝ}
    (hX_bd : ∀ ω, c₁ • (1 : Matrix n n ℂ) ≤ X ω ∧ X ω ≤ c₂ • (1 : Matrix n n ℂ)) :
    Integrable (fun ω ↦ Complex.re (NormedSpace.exp (H + X ω)).trace) μ := by
  let S : Set (Matrix n n ℂ) := Set.Icc (c₁ • (1 : Matrix n n ℂ)) (c₂ • (1 : Matrix n n ℂ))
  have hS_compact : IsCompact S := isCompact_Icc
  let g : Matrix n n ℂ → ℝ := fun A ↦ Complex.re (NormedSpace.exp (H + A)).trace
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (continuous_id.matrix_trace.comp
      (continuous_exp_matrix.comp (continuous_const.add continuous_id)))
  obtain ⟨M, hM⟩ := (hS_compact.image hg_cont).isBounded.subset_closedBall (0 : ℝ)
  exact Integrable.of_bound (hg_cont.measurable.comp hX_meas).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by
      have hmem : g (X ω) ∈ g '' S := ⟨X ω, ⟨(hX_bd ω).1, (hX_bd ω).2⟩, rfl⟩
      simpa [g, Metric.mem_closedBall, dist_zero_right] using hM hmem)

/-- **Lieb's inequality for expectations** (Tropp 2012, Corollary 3.3):
for fixed Hermitian `H` and bounded measurable Hermitian random matrix `X`,
`𝔼[Re Tr exp(H + X)] ≤ Re Tr exp(H + log 𝔼[exp X])`. -/
theorem integral_re_trace_exp_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {X : Ω → Matrix n n ℂ} (hX_meas : Measurable X)
    (hX_herm : ∀ ω, (X ω).IsHermitian) {c₁ c₂ : ℝ}
    (hX_bd : ∀ ω, c₁ • (1 : Matrix n n ℂ) ≤ X ω ∧ X ω ≤ c₂ • (1 : Matrix n n ℂ)) :
    ∫ ω, Complex.re (NormedSpace.exp (H + X ω)).trace ∂μ ≤
      Complex.re (NormedSpace.exp (H + cfc Real.log (∫ ω, NormedSpace.exp (X ω) ∂μ))).trace := by
  let S : Set (Matrix n n ℂ) :=
    Set.Icc (Real.exp c₁ • (1 : Matrix n n ℂ)) (Real.exp c₂ • (1 : Matrix n n ℂ))
  have hS_sub : S ⊆ {A : Matrix n n ℂ | A.PosDef} := fun A hA ↦
    posDef_of_smul_one_le (Real.exp_pos c₁) hA.1
  have hS_conv : Convex ℝ S := convex_Icc_loewner _ _
  have hS_compact : IsCompact S := isCompact_Icc
  have hS_closed : IsClosed S := hS_compact.isClosed
  let Z : Ω → Matrix n n ℂ := fun ω ↦ NormedSpace.exp (X ω)
  have hZ_mem : ∀ ω, Z ω ∈ S := fun ω ↦ exp_mem_Icc_of_mem_Icc (hX_herm ω) (hX_bd ω).1 (hX_bd ω).2
  have hZ_meas : Measurable Z := continuous_exp_matrix.measurable.comp hX_meas
  obtain ⟨M, hM⟩ := hS_compact.isBounded.subset_closedBall (0 : Matrix n n ℂ)
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM (hZ_mem ω))
  have hf_cont : ContinuousOn (liebFun H) S := (continuousOn_liebFun H).mono hS_sub
  have hf_conc : ConcaveOn ℝ S (liebFun H) := (concaveOn_liebFun hH).subset hS_sub hS_conv
  obtain ⟨Mf, hMf⟩ :=
    (hS_compact.image_of_continuousOn hf_cont).isBounded.subset_closedBall (0 : ℝ)
  have hcomp_eq : (fun ω ↦ liebFun H (Z ω)) =
      fun ω ↦ Complex.re (NormedSpace.exp (H + X ω)).trace := by
    funext ω
    simp only [liebFun, Z, (hX_herm ω).cfc_log_exp]
  have hfZ_meas : Measurable (fun ω ↦ liebFun H (Z ω)) := by
    rw [hcomp_eq]
    exact Complex.continuous_re.measurable.comp
      (continuous_id.matrix_trace.measurable.comp
        (continuous_exp_matrix.measurable.comp (measurable_const.add hX_meas)))
  have hfZ_int : Integrable (liebFun H ∘ Z) μ :=
    Integrable.of_bound hfZ_meas.aestronglyMeasurable Mf (ae_of_all _ fun ω ↦ by
      have hmem : liebFun H (Z ω) ∈ liebFun H '' S := ⟨Z ω, hZ_mem ω, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hMf hmem)
  have hjensen := hf_conc.le_map_integral hf_cont hS_closed (ae_of_all _ hZ_mem) hZ_int hfZ_int
  change ∫ ω, liebFun H (Z ω) ∂μ ≤ liebFun H (∫ ω, Z ω ∂μ) at hjensen
  rw [hcomp_eq] at hjensen
  exact hjensen

/-- **Tropp's Master MGF Bound** (Tropp 2012, Theorem 3.6): for mutually independent, bounded,
Hermitian random matrices `X₁, ..., X_m`,
`𝔼[Re Tr exp(H + ∑ Xᵢ)] ≤ Re Tr exp(H + ∑ log 𝔼[exp Xᵢ])`. -/
theorem integral_re_trace_exp_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ∀ {m : ℕ} {H : Matrix n n ℂ} (_ : H.IsHermitian)
      (X : Fin m → Ω → Matrix n n ℂ)
      (_ : ∀ i, Measurable (X i))
      (_ : iIndepFun X μ)
      (_ : ∀ i ω, (X i ω).IsHermitian)
      {c₁ c₂ : ℝ} (_ : ∀ i ω, c₁ • (1 : Matrix n n ℂ) ≤ X i ω ∧ X i ω ≤ c₂ • (1 : Matrix n n ℂ)),
      ∫ ω, Complex.re (NormedSpace.exp (H + ∑ i : Fin m, X i ω)).trace ∂μ ≤
        Complex.re (NormedSpace.exp
          (H + ∑ i : Fin m, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ))).trace
  | 0, H, _, _, _, _, _, _, _, _ => by
    simp
  | m + 1, H, hH, X, hmeas, hindep, hherm, c₁, c₂, hbd => by
    let S : Ω → Matrix n n ℂ := fun ω ↦ ∑ i : Fin m, X i.castSucc ω
    let Xlast : Ω → Matrix n n ℂ := X (Fin.last m)
    have hS_meas : Measurable S :=
      Finset.measurable_sum _ fun i _ ↦ hmeas i.castSucc
    have hS_herm : ∀ ω, (S ω).IsHermitian := fun ω ↦
      isHermitian_finset_sum _ fun i _ ↦ hherm i.castSucc ω
    have hS_bd : ∀ ω, ((m : ℝ) * c₁) • (1 : Matrix n n ℂ) ≤ S ω ∧
        S ω ≤ ((m : ℝ) * c₂) • (1 : Matrix n n ℂ) := fun ω ↦ by
      constructor
      · calc ((m : ℝ) * c₁) • (1 : Matrix n n ℂ)
            = ∑ _i : Fin m, c₁ • (1 : Matrix n n ℂ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          _ ≤ ∑ i : Fin m, X i.castSucc ω := Finset.sum_le_sum fun i _ ↦ (hbd i.castSucc ω).1
      · calc ∑ i : Fin m, X i.castSucc ω
            ≤ ∑ _i : Fin m, c₂ • (1 : Matrix n n ℂ) :=
              Finset.sum_le_sum fun i _ ↦ (hbd i.castSucc ω).2
          _ = ((m : ℝ) * c₂) • (1 : Matrix n n ℂ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    -- Independence of `S` and `Xlast`.
    let sInit : Finset (Fin (m + 1)) := Finset.univ.image Fin.castSucc
    let sLast : Finset (Fin (m + 1)) := {Fin.last m}
    have hdisj : Disjoint sInit sLast := by
      rw [Finset.disjoint_singleton_right]
      simp [sInit]
    have hind_fs := hindep.indepFun_finset sInit sLast hdisj hmeas
    let pS : ((r : sInit) → Matrix n n ℂ) → Matrix n n ℂ :=
      fun f ↦ ∑ i : Fin m, f ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let pL : ((r : sLast) → Matrix n n ℂ) → Matrix n n ℂ :=
      fun f ↦ f ⟨Fin.last m, Finset.mem_singleton_self _⟩
    have hpS_meas : Measurable pS :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply _
    have hpL_meas : Measurable pL := measurable_pi_apply _
    have hind_SL : IndepFun S Xlast μ := by
      simpa only [pS, pL, Function.comp_def, S, Xlast] using hind_fs.comp hpS_meas hpL_meas
    -- Fubini on the joint law `(μ.map S).prod (μ.map Xlast)`.
    have hmap_prod : μ.map (fun ω ↦ (S ω, Xlast ω)) = (μ.map S).prod (μ.map Xlast) :=
      (indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable
        (hmeas (Fin.last m)).aemeasurable).mp hind_SL
    have hprobS : IsProbabilityMeasure (μ.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
    have hprobL : IsProbabilityMeasure (μ.map Xlast) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas (Fin.last m)).aemeasurable).mpr inferInstance
    let G : Matrix n n ℂ × Matrix n n ℂ → ℝ :=
      fun p ↦ Complex.re (NormedSpace.exp (H + p.1 + p.2)).trace
    have hG_cont : Continuous G :=
      Complex.continuous_re.comp (continuous_id.matrix_trace.comp
        (continuous_exp_matrix.comp
          ((continuous_const.add continuous_fst).add continuous_snd)))
    have hG_int_prod : Integrable G ((μ.map S).prod (μ.map Xlast)) := by
      let Box₁ := Set.Icc (((m : ℝ) * c₁) • (1 : Matrix n n ℂ))
        (((m : ℝ) * c₂) • (1 : Matrix n n ℂ))
      let Box₂ := Set.Icc (c₁ • (1 : Matrix n n ℂ)) (c₂ • (1 : Matrix n n ℂ))
      have hK : IsCompact (Box₁ ×ˢ Box₂) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := (hK.image hG_cont).isBounded.subset_closedBall (0 : ℝ)
      have hae : ∀ᵐ p ∂((μ.map S).prod (μ.map Xlast)), p ∈ Box₁ ×ˢ Box₂ := by
        rw [← hmap_prod]
        have hpair_meas : Measurable fun ω ↦ (S ω, Xlast ω) := hS_meas.prodMk (hmeas (Fin.last m))
        exact (ae_map_iff hpair_meas.aemeasurable hK.isClosed.measurableSet).mpr
          (ae_of_all _ fun ω ↦ ⟨hS_bd ω, hbd (Fin.last m) ω⟩)
      exact Integrable.of_bound hG_cont.measurable.aestronglyMeasurable M
        (hae.mono fun p hp ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨p, hp, rfl⟩)
    -- Rewrite LHS via Fubini and apply Lieb's expectation inequality to the inner integral.
    let Llast : Matrix n n ℂ := cfc Real.log (∫ ω, NormedSpace.exp (Xlast ω) ∂μ)
    have hLlast_herm : Llast.IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
    have hstep_inner :
        ∫ ω, Complex.re (NormedSpace.exp (H + ∑ i : Fin (m + 1), X i ω)).trace ∂μ ≤
          ∫ ω, Complex.re (NormedSpace.exp ((H + Llast) + S ω)).trace ∂μ := by
      have hsum_split (ω : Ω) :
          H + ∑ i : Fin (m + 1), X i ω = H + S ω + Xlast ω := by
        rw [Fin.sum_univ_castSucc, add_assoc]
      simp_rw [hsum_split]
      have hchg : ∫ ω, G (S ω, Xlast ω) ∂μ = ∫ p, G p ∂((μ.map S).prod (μ.map Xlast)) := by
        rw [← hmap_prod, integral_map (hS_meas.prodMk (hmeas (Fin.last m))).aemeasurable
          hG_cont.aestronglyMeasurable]
      have houter_int : Integrable (fun s ↦ ∫ x, G (s, x) ∂(μ.map Xlast)) (μ.map S) :=
        hG_int_prod.integral_prod_left
      have houter_rhs_int : Integrable (fun s ↦ Complex.re (NormedSpace.exp (H + s + Llast)).trace)
          (μ.map S) := by
        have h1 := integrable_re_trace_exp_add (μ := μ) (H + Llast) hS_meas hS_bd
        have hcont_rhs : Continuous (fun s : Matrix n n ℂ ↦
            Complex.re (NormedSpace.exp ((H + Llast) + s)).trace) :=
          Complex.continuous_re.comp (continuous_id.matrix_trace.comp
            (continuous_exp_matrix.comp (continuous_const.add continuous_id)))
        have hmap := (integrable_map_measure hcont_rhs.aestronglyMeasurable
          hS_meas.aemeasurable).mpr h1
        refine hmap.congr (ae_of_all _ fun s ↦ ?_)
        dsimp only
        have hs : H + Llast + s = H + s + Llast := by abel
        rw [hs]
      calc ∫ ω, G (S ω, Xlast ω) ∂μ
          = ∫ s, ∫ x, G (s, x) ∂(μ.map Xlast) ∂(μ.map S) := by
            rw [hchg, integral_prod G hG_int_prod]
        _ ≤ ∫ s, Complex.re (NormedSpace.exp (H + s + Llast)).trace ∂(μ.map S) := by
            refine integral_mono_ae houter_int houter_rhs_int ?_
            have hherm_meas : MeasurableSet {s : Matrix n n ℂ | s.IsHermitian} := by
              have hcont_ct : Continuous (Matrix.conjTranspose : Matrix n n ℂ → Matrix n n ℂ) :=
                continuous_pi fun i ↦ continuous_pi fun j ↦
                  continuous_star.comp (continuous_apply_apply j i)
              exact (isClosed_eq hcont_ct continuous_id).measurableSet
            have hae_herm : ∀ᵐ s ∂(μ.map S), s.IsHermitian :=
              (ae_map_iff hS_meas.aemeasurable hherm_meas).mpr (ae_of_all _ hS_herm)
            filter_upwards [hae_herm] with s hs
            have hGs : Continuous (fun x : Matrix n n ℂ ↦ G (s, x)) :=
              hG_cont.comp (continuous_const.prodMk continuous_id)
            have hinner_eq : ∫ x, G (s, x) ∂(μ.map Xlast) =
                ∫ ω, Complex.re (NormedSpace.exp ((H + s) + Xlast ω)).trace ∂μ :=
              integral_map (hmeas (Fin.last m)).aemeasurable hGs.aestronglyMeasurable
            rw [hinner_eq]
            exact integral_re_trace_exp_add_le (hH.add hs) (hmeas (Fin.last m))
              (hherm (Fin.last m)) (hbd (Fin.last m))
        _ = ∫ ω, Complex.re (NormedSpace.exp ((H + Llast) + S ω)).trace ∂μ := by
            have hcont_l : Continuous (fun s : Matrix n n ℂ ↦
                Complex.re (NormedSpace.exp (H + s + Llast)).trace) :=
              Complex.continuous_re.comp (continuous_id.matrix_trace.comp
                (continuous_exp_matrix.comp
                  ((continuous_const.add continuous_id).add continuous_const)))
            rw [integral_map hS_meas.aemeasurable hcont_l.aestronglyMeasurable]
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            have hs : H + S ω + Llast = H + Llast + S ω := by abel
            rw [hs]
    -- Apply induction hypothesis to `S = ∑ i : Fin m, X i.castSucc` with `H' = H + Llast`.
    have hIH := integral_re_trace_exp_sum_le (hH.add hLlast_herm)
      (fun i : Fin m ↦ X i.castSucc) (fun i ↦ hmeas i.castSucc)
      (hindep.precomp (Fin.castSucc_injective m)) (fun i ↦ hherm i.castSucc)
      (fun i ↦ hbd i.castSucc)
    have hsum_eq :
        H + Llast + ∑ i : Fin m, cfc Real.log (∫ ω, NormedSpace.exp (X i.castSucc ω) ∂μ) =
          H + ∑ i : Fin (m + 1), cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂μ) := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [Llast, Xlast]
      abel
    rw [hsum_eq] at hIH
    exact hstep_inner.trans hIH

end MasterBound

end Papers.arxiv_2608_28094
