module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.Analysis.Matrix.RealSpectralSplitting
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.InformationCriteria
public import Papers.arxiv_2610_02187.MeasuredEnclosure
public import Papers.arxiv_2610_02187.MinimumDuration
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.RecordDuality
public import Papers.arxiv_2610_02187.RecordMargin
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Controllability-Normalized Coordinates and Compactness Uniform Bounds

This module proves the congruence estimates, controllability-normalized coordinate change, and
compactness-based uniform conditioning bounds from Appendix E of
Peregudin and Dinh (`arXiv:2610.02187v1`), supporting the short-experiment floor in
`SpectralFloor`.

## Main declarations

- `recordMargin_le_l2OpNorm_mul_inv_mul`: congruence lower bound
  `r_rec(X, Y) ≤ ‖S‖ * r_rec(S⁻¹ X, S⁻¹ Y)` for invertible `S`.
- `l2OpNorm_inv_le_of_mul_transpose_eq`: norm identities `‖S‖ = ‖X‖` and
  `‖S⁻¹‖ ≤ (σ_min(X))⁻¹` whenever `S * Sᵀ = X * Xᵀ` with `S` invertible.
- `exists_analysisCoords_of_isControllable`: existence of the controllability-normalized
  coordinate change `L` with `‖L⁻¹‖ ≤ (σ_min(𝒞))⁻¹`, `𝒞̄ 𝒞̄ᵀ = I`, `‖B̄‖ ≤ 1`, and
  `‖Ā‖ ≤ 1 + (1 + M)^n`.
- `analysisCompactSet`: compact parameter set of normalized controllable pairs `(Ā, B̄)` with
  `‖Ā‖ ≤ 1 + (1 + M)^n`, `‖B̄‖ ≤ 1`, and `𝒞̄ 𝒞̄ᵀ = I`.
- `exists_exact_uniform_bounds`, `exists_measured_uniform_bounds`: uniform conditioning bounds
  for `exactPulseInput` and `measPulseInput` over `analysisCompactSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`), Appendix E.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Congruence Bounds for Record Margin and Matrix Factors -/

section RecordMarginCongruence

private lemma quad_mul_transpose {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (v : r → ℝ) :
    (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by
  calc (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v)
      = (v ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ v) := by
          conv_lhs => arg 1; rw [← Matrix.vecMul_transpose, transpose_transpose]
    _ = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
    _ = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]

private lemma inv_transpose_mul_self_sub_posSemidef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) (hS_pos : 0 < ‖S‖) :
    (S⁻¹ * (S⁻¹)ᵀ - (‖S‖ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hST : Sᵀ * (S⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS),
      transpose_one]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm, Matrix.sub_apply, Matrix.mul_apply, mul_comm]
  · let v : Fin n → ℝ := (S⁻¹)ᵀ *ᵥ u
    have hu_eq : Sᵀ *ᵥ v = u := by rw [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]
    have hnorm_le : l2VecNorm u ^ 2 ≤ ‖S‖ ^ 2 * (v ⬝ᵥ v) := by
      have h1 : l2VecNorm u ≤ ‖S‖ * l2VecNorm v := by
        rw [← hu_eq, ← Matrix.l2_opNorm_transpose S]
        exact l2VecNorm_mulVec_le Sᵀ v
      calc l2VecNorm u ^ 2 ≤ (‖S‖ * l2VecNorm v) ^ 2 :=
            pow_le_pow_left₀ (l2VecNorm_nonneg u) h1 2
        _ = ‖S‖ ^ 2 * (v ⬝ᵥ v) := by rw [mul_pow, l2VecNorm_sq_eq_dotProduct]
    have hquad : u ⬝ᵥ (S⁻¹ * (S⁻¹)ᵀ) *ᵥ u = v ⬝ᵥ v := (quad_mul_transpose S⁻¹ u).symm
    have hmul := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (sq_nonneg ‖S‖))
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hS_pos.ne'), l2VecNorm_sq_eq_dotProduct] at hmul
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad]
    linarith

private lemma isRecordMarginFeasible_inv_mul {n T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) (hS_pos : 0 < ‖S‖)
    {X Y : Matrix (Fin n) (Fin T) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hfeas : IsRecordMarginFeasible X Y H t) :
    IsRecordMarginFeasible (S⁻¹ * X) (S⁻¹ * Y) (S⁻¹ * H * (S⁻¹)ᵀ) (t / ‖S‖ ^ 2) := by
  rw [isRecordMarginFeasible_iff] at hfeas ⊢
  refine ⟨?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hfeas.1.conjTranspose_mul_mul_same (S⁻¹)ᵀ
  · let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (S⁻¹)ᵀ 0 0 (S⁻¹)ᵀ
    let E : Matrix (Fin n) (Fin n) ℝ :=
      t • (S⁻¹ * (S⁻¹)ᵀ - (‖S‖ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    have hE_psd : E.PosSemidef := (inv_transpose_mul_self_sub_posSemidef hS hS_pos).smul ht
    have hFE_psd : (fromBlocks E 0 0 (0 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
      · ext (i | i) (j | j) <;>
          by_cases hij : i =
            j <;> simp [E, hij, eq_comm, Matrix.sub_apply, Matrix.mul_apply, mul_comm]
      · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | i) <;> rfl
        rw [hz, fromBlocks_mulVec]
        simpa [dotProduct, Fintype.sum_sum_type] using hE_psd.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have hsplit : recordMarginBlock (S⁻¹ * X) (S⁻¹ * Y) (S⁻¹ * H * (S⁻¹)ᵀ) (t / ‖S‖ ^ 2) =
        Dᴴ * recordMarginBlock X Y H t * D + fromBlocks E 0 0 0 := by
      dsimp [D, E]
      rw [recordMarginBlock_def, recordMarginBlock_def, conjTranspose_eq_transpose_of_trivial,
        fromBlocks_transpose, transpose_zero, transpose_transpose, fromBlocks_multiply,
        fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, transpose_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, div_eq_mul_inv,
          Matrix.mul_assoc, smul_sub, smul_smul]
        abel
      · simp [transpose_mul, Matrix.mul_assoc]
      · simp [transpose_mul, Matrix.mul_assoc]
      · simp [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hsplit]
    exact (hfeas.2.conjTranspose_mul_mul_same D).add hFE_psd

/-- Congruence bound for the record margin under an invertible left state factor `S`:
`r_rec(X, Y) ≤ ‖S‖ * r_rec(S⁻¹ X, S⁻¹ Y)`. -/
theorem recordMargin_le_l2OpNorm_mul_inv_mul {n T : ℕ} [NeZero n]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMargin X Y ≤ ‖S‖ * recordMargin (S⁻¹ * X) (S⁻¹ * Y) := by
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS; rw [h0] at hdet; simp at hdet
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
  obtain ⟨H, hH⟩ := exists_isRecordMarginFeasible_eq X Y
  have hfeas := isRecordMarginFeasible_inv_mul hS hS_pos (recordMarginSq_nonneg X Y) hH
  have hsq_le : recordMarginSq X Y / ‖S‖ ^ 2 ≤ recordMarginSq (S⁻¹ * X) (S⁻¹ * Y) := by
    rw [recordMarginSq_def] at hfeas
    rw [recordMarginSq_def, recordMarginSq_def]
    exact le_csSup (recordMarginSq_bddAbove (S⁻¹ * X) (S⁻¹ * Y)) ⟨S⁻¹ * H * (S⁻¹)ᵀ, hfeas⟩
  have hsqrt : recordMargin X Y / ‖S‖ ≤ recordMargin (S⁻¹ * X) (S⁻¹ * Y) := by
    rw [recordMargin_def, recordMargin_def, ← Real.sqrt_sq hS_pos.le,
      ← Real.sqrt_div (recordMarginSq_nonneg X Y)]
    exact Real.sqrt_le_sqrt hsq_le
  rw [mul_comm]; exact (div_le_iff₀ hS_pos).mp hsqrt

private lemma l2OpNorm_inv_le_of_mul_transpose_eq_gen {n : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {S : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) α ℝ}
    (hS : IsUnit S) (hgram : S * Sᵀ = X * Xᵀ) :
    ‖S‖ = ‖X‖ ∧ (0 < Matrix.leastSingularValue X → ‖S⁻¹‖ ≤ (Matrix.leastSingularValue X)⁻¹) := by
  have hnorm : ‖S‖ = ‖X‖ := by
    rw [← Matrix.l2_opNorm_transpose S, ← Matrix.l2_opNorm_transpose X]
    exact Matrix.l2_opNorm_eq_of_transpose_mul_self_eq
      (by simpa only [transpose_transpose] using hgram)
  refine ⟨hnorm, fun hX ↦ ?_⟩
  rw [← Matrix.l2_opNorm_transpose S⁻¹]
  refine l2OpNorm_le_of_mulVec (inv_nonneg.mpr hX.le) fun u ↦ ?_
  let q : Fin n → ℝ := (S⁻¹)ᵀ *ᵥ u.ofLp
  have hST : Sᵀ * (S⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS),
      transpose_one]
  have hu_eq : Sᵀ *ᵥ q = u.ofLp := by rw [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]
  have hnorm_eq : l2VecNorm u.ofLp = l2VecNorm (Xᵀ *ᵥ q) := by
    have hsq : l2VecNorm u.ofLp ^ 2 = l2VecNorm (Xᵀ *ᵥ q) ^ 2 := by
      rw [l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct, ← hu_eq,
        quad_mul_transpose S q, hgram, ← quad_mul_transpose X q]
    exact (sq_eq_sq₀ (l2VecNorm_nonneg _) (l2VecNorm_nonneg _)).mp hsq
  have hsing := Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec X q
  rw [← l2VecNorm_def, ← l2VecNorm_def, ← hnorm_eq] at hsing
  have hle : l2VecNorm q ≤ (Matrix.leastSingularValue X)⁻¹ * l2VecNorm u.ofLp := by
    rw [inv_mul_eq_div, le_div_iff₀' hX]; exact hsing
  rw [l2VecNorm_def, l2VecNorm_def] at hle
  simpa using hle

/-- Norm identities for an invertible square matrix `S` satisfying `S * Sᵀ = X * Xᵀ`:
`‖S‖ = ‖X‖` and, when `0 < σ_min(X)`, `‖S⁻¹‖ ≤ (σ_min(X))⁻¹`. -/
theorem l2OpNorm_inv_le_of_mul_transpose_eq {n T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin T) ℝ}
    (hS : IsUnit S) (hgram : S * Sᵀ = X * Xᵀ) :
    ‖S‖ = ‖X‖ ∧ (0 < Matrix.leastSingularValue X → ‖S⁻¹‖ ≤ (Matrix.leastSingularValue X)⁻¹) :=
  l2OpNorm_inv_le_of_mul_transpose_eq_gen hS hgram

end RecordMarginCongruence

/-! ### 2. Controllability-Normalized Analysis Coordinates and Cayley-Hamilton Bound -/

section AnalysisCoordinates

private lemma norm_multiset_prod_X_sub_C_coeff_le {M : ℝ} (hM : 0 ≤ M) :
    ∀ (s : Multiset ℂ), (∀ μ ∈ s, ‖μ‖ ≤ M) → ∀ k : ℕ,
      ‖((s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod).coeff k‖ ≤
        (s.card.choose k : ℝ) * M ^ (s.card - k) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _ k; cases k <;> simp [Polynomial.coeff_one]
  | @cons a s ih =>
    intro hbound k
    have ha : ‖a‖ ≤ M := hbound a (Multiset.mem_cons_self a s)
    have hs : ∀ μ ∈ s, ‖μ‖ ≤ M := fun μ hμ ↦ hbound μ (Multiset.mem_cons_of_mem hμ)
    let P : Polynomial ℂ := (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      calc ‖a‖ * ‖P.coeff 0‖ ≤ M * ((s.card.choose 0 : ℝ) * M ^ (s.card - 0)) :=
            mul_le_mul ha (ih hs 0) (norm_nonneg _) hM
        _ = ((s.card + 1).choose 0 : ℝ) * M ^ (s.card + 1 - 0) := by simp [pow_succ']
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      by_cases hm : m + 1 ≤ s.card
      · have hexp : s.card - m = (s.card - (m + 1)) + 1 := by omega
        calc ‖P.coeff m - a * P.coeff (m + 1)‖
            ≤ ‖P.coeff m‖ + ‖a‖ * ‖P.coeff (m + 1)‖ :=
              (norm_sub_le _ _).trans_eq (by rw [norm_mul])
          _ ≤ (s.card.choose m : ℝ) * M ^ (s.card - m) +
                M * ((s.card.choose (m + 1) : ℝ) * M ^ (s.card - (m + 1))) :=
              add_le_add (ih hs m) (mul_le_mul ha (ih hs (m + 1)) (norm_nonneg _) hM)
          _ = (((s.card + 1).choose (m + 1) : ℕ) : ℝ) * M ^ (s.card + 1 - (m + 1)) := by
              rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ, hexp, pow_succ']; ring
      · have hch0 : s.card.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hP0 : P.coeff (m + 1) = 0 := by
          have hle := ih hs (m + 1); rw [hch0, Nat.cast_zero, zero_mul] at hle
          exact norm_le_zero_iff.mp hle
        rw [hP0, mul_zero, sub_zero, Nat.choose_succ_succ, hch0, add_zero,
          show s.card + 1 - (m + 1) = s.card - m by omega]
        exact ih hs m

private lemma abs_charpoly_coeff_le_of_realSpectralRadius_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ} (hM : 0 ≤ M) (hρ : A.realSpectralRadius ≤ M)
    (k : ℕ) :
    |A.charpoly.coeff k| ≤ (n.choose k : ℝ) * M ^ (n - k) := by
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofRealHom
  let χc : Polynomial ℂ := Ac.charpoly
  have hχ_map : A.charpoly.map Complex.ofRealHom = χc := by simp [χc, Ac, Matrix.charpoly_map]
  have hsplits : χc.Splits := IsAlgClosed.splits χc
  have hcard : χc.roots.card = n := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hprod : χc = (χc.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    conv_lhs => rw [hsplits.eq_prod_roots, (Matrix.charpoly_monic Ac).leadingCoeff, map_one,
      one_mul]
  have hroot_le : ∀ μ ∈ χc.roots, ‖μ‖ ≤ M := fun μ hμ ↦
    (Matrix.norm_le_realSpectralRadius_of_mem_spectrum
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ))).trans hρ
  calc |A.charpoly.coeff k|
      = ‖(A.charpoly.coeff k : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖χc.coeff k‖ := by rw [← hχ_map, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
    _ = ‖((χc.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod).coeff k‖ := by rw [← hprod]
    _ ≤ (χc.roots.card.choose k : ℝ) * M ^ (χc.roots.card - k) :=
          norm_multiset_prod_X_sub_C_coeff_le hM χc.roots hroot_le k
    _ = (n.choose k : ℝ) * M ^ (n - k) := by rw [hcard]

private lemma l2OpNorm_le_one_of_mul_transpose_eq_one {n m : ℕ}
    {C : Matrix (Fin n) (Fin n × Fin m) ℝ} (hC : C * Cᵀ = 1) : ‖C‖ ≤ 1 := by
  have h1 : ‖Cᵀ‖ ^ 2 = ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
    simpa only [transpose_transpose] using
      Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self (L := Cᵀ) (M := 1) hC.symm
  have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  rw [← Matrix.l2_opNorm_transpose C]; nlinarith [norm_nonneg Cᵀ]

private lemma l2OpNorm_pow_mul_le_one_of_controllabilityBlock {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hC : controllabilityBlock A B n * (controllabilityBlock A B n)ᵀ = 1)
    {k : ℕ} (hk : k < n) :
    ‖A ^ k * B‖ ≤ 1 := by
  let C := controllabilityBlock A B n
  have hC_le : ‖C‖ ≤ 1 := l2OpNorm_le_one_of_mul_transpose_eq_one hC
  refine l2OpNorm_le_of_mulVec zero_le_one fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 fun p ↦
    if p.1 = ⟨k, hk⟩ then v p.2 else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single (a := (⟨k, hk⟩ : Fin n))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [w]
    · intro j _ hne; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [w, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : (A ^ k * B) *ᵥ v.ofLp = C *ᵥ w.ofLp := by
    ext i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, w, C, controllabilityBlock_apply]
    rw [Finset.sum_eq_single (a := (⟨k, hk⟩ : Fin n))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_; simp
    · intro j _ hne; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((A ^ k * B) *ᵥ v.ofLp)‖
      = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (C *ᵥ w.ofLp)‖ := by rw [hmul]
    _ ≤ ‖C‖ * ‖w‖ := C.l2_opNorm_mulVec w
    _ ≤ 1 * ‖v‖ := by rw [hw_norm]; exact mul_le_mul_of_nonneg_right hC_le (norm_nonneg v)

private lemma l2OpNorm_shift_block_le_one {n m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n × Fin m) ℝ} (hC_le : ‖C‖ ≤ 1) :
    ‖Matrix.of (fun (i : Fin n) (p : Fin n × Fin m) ↦
      if h : p.1.1 + 1 < n then C i (⟨p.1.1 + 1, h⟩, p.2) else 0)‖ ≤ 1 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (n := n))
  let S₁ : Matrix (Fin (n' + 1)) (Fin (n' + 1) × Fin m) ℝ := Matrix.of fun i p ↦
    if h : p.1.1 + 1 < n' + 1 then C i (⟨p.1.1 + 1, h⟩, p.2) else 0
  refine l2OpNorm_le_of_mulVec zero_le_one fun w ↦ ?_
  let w' : EuclideanSpace ℝ (Fin (n' + 1) × Fin m) := WithLp.toLp 2 fun p ↦
    Fin.cases 0 (fun j ↦ w (j.castSucc, p.2)) p.1
  have hw'_le : ‖w'‖ ≤ ‖w‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]; simp [w', sq_nonneg]
  have hmul : S₁ *ᵥ w.ofLp = C *ᵥ w'.ofLp := by
    ext i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : S₁ i (Fin.last n', r) = 0 := by
      dsimp only [S₁]
      rw [Matrix.of_apply]
      split_ifs with h
      · simp at h
      · rfl
    have hw0 : w'.ofLp (0, r) = 0 := by simp [w']
    rw [hlast, hw0, zero_mul, mul_zero, add_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hshift : S₁ i (j.castSucc, r) = C i (j.succ, r) := by
      dsimp only [S₁]
      rw [Matrix.of_apply]
      split_ifs with h
      · rfl
      · exact absurd (Nat.add_lt_add_right j.isLt 1) h
    have hwsucc : w'.ofLp (j.succ, r) = w.ofLp (j.castSucc, r) := by simp [w']
    rw [hshift, hwsucc]
  calc ‖(EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm (S₁ *ᵥ w.ofLp)‖
      = ‖(EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm (C *ᵥ w'.ofLp)‖ := by rw [hmul]
    _ ≤ ‖C‖ * ‖w'‖ := C.l2_opNorm_mulVec w'
    _ ≤ 1 * ‖w‖ := mul_le_mul hC_le hw'_le (norm_nonneg w') zero_le_one

private lemma l2OpNorm_pow_card_mul_le {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hρ : A.realSpectralRadius ≤ M)
    (hC : controllabilityBlock A B n * (controllabilityBlock A B n)ᵀ = 1) :
    ‖A ^ n * B‖ ≤ (1 + M) ^ n := by
  let χ : Polynomial ℝ := A.charpoly
  have hχ_deg : χ.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hχ_sum : χ = Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.monomial k (χ.coeff k) := by
    have h1 : χ = ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (χ.coeff i) := by
      simpa [hχ_deg] using χ.as_sum_range' (n + 1) (by omega)
    rw [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial, ← hχ_deg,
      Polynomial.coeff_natDegree, (Matrix.charpoly_monic A).leadingCoeff, map_one, one_mul,
      add_comm, hχ_deg] at h1
    exact h1
  have hAn : A ^ n = - ∑ k ∈ Finset.range n, χ.coeff k • A ^ k := by
    have hev := congrArg (Polynomial.aeval A) hχ_sum
    rw [Matrix.aeval_self_charpoly A, map_add, map_pow, Polynomial.aeval_X, map_sum] at hev
    have hsum_eq :
        (∑ k ∈ Finset.range n, Polynomial.aeval A (Polynomial.monomial k (χ.coeff k))) =
          ∑ k ∈ Finset.range n, χ.coeff k • A ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.aeval_monomial, Algebra.smul_def]
    rw [hsum_eq] at hev
    exact eq_neg_of_add_eq_zero_left hev.symm
  have hAnB : A ^ n * B = - ∑ k ∈ Finset.range n, χ.coeff k • (A ^ k * B) := by
    rw [hAn, Matrix.neg_mul, Matrix.sum_mul]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ Matrix.smul_mul _ _ _)
  rw [hAnB, norm_neg]
  calc ‖∑ k ∈ Finset.range n, χ.coeff k • (A ^ k * B)‖
      ≤ ∑ k ∈ Finset.range n, |χ.coeff k| * ‖A ^ k * B‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ k ∈ Finset.range n, (n.choose k : ℝ) * M ^ (n - k) * 1 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul
          (abs_charpoly_coeff_le_of_realSpectralRadius_le hM hρ k)
          (l2OpNorm_pow_mul_le_one_of_controllabilityBlock hC (Finset.mem_range.mp hk))
          (norm_nonneg _) (by positivity)
    _ ≤ ∑ k ∈ Finset.range (n + 1), (1 ^ k * M ^ (n - k)) * (n.choose k : ℝ) := by
        rw [Finset.sum_range_succ]
        have hle1 :
            ∑ k ∈ Finset.range n, (n.choose k : ℝ) * M ^ (n - k) * 1 ≤
              ∑ k ∈ Finset.range n, (1 ^ k * M ^ (n - k)) * (n.choose k : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ le_of_eq (by simp only [one_pow, one_mul, mul_one]; ring)
        have hnonneg : 0 ≤ (1 ^ n * M ^ (n - n)) * (n.choose n : ℝ) := by positivity
        linarith
    _ = (1 + M) ^ n := (add_pow 1 M n).symm

private lemma l2OpNorm_le_one_add_one_add_pow_of_controllabilityBlock {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hρ : A.realSpectralRadius ≤ M)
    (hC : controllabilityBlock A B n * (controllabilityBlock A B n)ᵀ = 1) :
    ‖A‖ ≤ 1 + (1 + M) ^ n := by
  let C := controllabilityBlock A B n
  have hC_le : ‖C‖ ≤ 1 := l2OpNorm_le_one_of_mul_transpose_eq_one hC
  have hCT_le : ‖Cᵀ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_transpose]
  have hA_eq : A = (A * C) * Cᵀ := by rw [Matrix.mul_assoc, hC, Matrix.mul_one]
  let S₁ : Matrix (Fin n) (Fin n × Fin m) ℝ := Matrix.of fun i p ↦
    if h : p.1.1 + 1 < n then C i (⟨p.1.1 + 1, h⟩, p.2) else 0
  let S₂ : Matrix (Fin n) (Fin n × Fin m) ℝ := Matrix.of fun i p ↦
    if p.1.1 + 1 = n then (A ^ n * B) i p.2 else 0
  have hAC_split : A * C = S₁ + S₂ := by
    ext i ⟨j, r⟩
    have hmul : (A * C) i (j, r) = (A ^ (j.1 + 1) * B) i r := by
      have h1 : A * (A ^ j.1 * B) = A ^ (j.1 + 1) * B := by rw [← Matrix.mul_assoc, ← pow_succ']
      calc (A * C) i (j, r)
          = ∑ k : Fin n, A i k * (A ^ j.1 * B) k r := by
            simp [Matrix.mul_apply, C, controllabilityBlock_apply]
        _ = (A * (A ^ j.1 * B)) i r := by simp [Matrix.mul_apply]
        _ = (A ^ (j.1 + 1) * B) i r := by rw [h1]
    rw [hmul, Matrix.add_apply]; simp only [S₁, S₂, Matrix.of_apply]
    by_cases hlt : j.1 + 1 < n
    · simp [hlt, show j.1 + 1 ≠ n by omega, C, controllabilityBlock_apply]
    · simp [show j.1 + 1 = n by omega]
  have hS₂_le : ‖S₂‖ ≤ (1 + M) ^ n := by
    refine l2OpNorm_le_of_mulVec (by positivity) fun w ↦ ?_
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r ↦ w (jLast, r)
    have hv_le : ‖v‖ ≤ ‖w‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ ∑ r : Fin m, ‖w (j, r)‖ ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ jLast)
    have hmul : S₂ *ᵥ w.ofLp = (A ^ n * B) *ᵥ v.ofLp := by
      ext i
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, S₂, Matrix.of_apply, v]
      rw [Finset.sum_eq_single jLast]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hlast : jLast.1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
      · intro j _ hne
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h ↦ hne (Fin.ext (by dsimp [jLast]; omega))),
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ jLast) h
    calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (S₂ *ᵥ w.ofLp)‖
        = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((A ^ n * B) *ᵥ v.ofLp)‖ := by rw [hmul]
      _ ≤ ‖A ^ n * B‖ * ‖v‖ := (A ^ n * B).l2_opNorm_mulVec v
      _ ≤ (1 + M) ^ n * ‖w‖ := mul_le_mul (l2OpNorm_pow_card_mul_le hM hρ hC) hv_le
          (norm_nonneg v) (by positivity)
  conv_lhs => rw [hA_eq]
  calc ‖(A * C) * Cᵀ‖
      ≤ ‖S₁ + S₂‖ * 1 := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (by rw [hAC_split]) hCT_le (norm_nonneg _) (norm_nonneg _))
    _ = ‖S₁ + S₂‖ := mul_one _
    _ ≤ ‖S₁‖ + ‖S₂‖ := norm_add_le S₁ S₂
    _ ≤ 1 + (1 + M) ^ n := add_le_add (l2OpNorm_shift_block_le_one hC_le) hS₂_le

private lemma conj_pow_eq {n : ℕ} (A L : Matrix (Fin n) (Fin n) ℝ)
    (hLLinv : L * L⁻¹ = 1) (hLinvL : L⁻¹ * L = 1) (k : ℕ) :
    (L⁻¹ * A * L) ^ k = L⁻¹ * A ^ k * L := by
  induction k with
  | zero => simp [hLinvL]
  | succ k ih =>
    calc (L⁻¹ * A * L) ^ (k + 1)
        = (L⁻¹ * A ^ k * L) * (L⁻¹ * A * L) := by rw [pow_succ, ih]
      _ = L⁻¹ * A ^ k * ((L * L⁻¹) * A) * L := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * A ^ (k + 1) * L := by
        rw [hLLinv, Matrix.one_mul, pow_succ]; simp only [Matrix.mul_assoc]

private lemma controllabilityBlock_conj {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (hLLinv : L * L⁻¹ = 1) (hLinvL : L⁻¹ * L = 1) :
    controllabilityBlock (L⁻¹ * A * L) (L⁻¹ * B) n = L⁻¹ * controllabilityBlock A B n := by
  ext i ⟨k, r⟩
  have hblock : (L⁻¹ * A * L) ^ k.1 * (L⁻¹ * B) = L⁻¹ * (A ^ k.1 * B) := by
    calc (L⁻¹ * A * L) ^ k.1 * (L⁻¹ * B)
        = L⁻¹ * (A ^ k.1 * ((L * L⁻¹) * B)) := by
          rw [conj_pow_eq A L hLLinv hLinvL]; simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (A ^ k.1 * B) := by rw [hLLinv, Matrix.one_mul]
  rw [controllabilityBlock_apply, Matrix.mul_apply (M := L⁻¹) (N := controllabilityBlock A B n)]
  dsimp only
  have hsum : (∑ j : Fin n, L⁻¹ i j * controllabilityBlock A B n j (k, r)) =
      ∑ j : Fin n, L⁻¹ i j * (A ^ k.1 * B) j r :=
    Finset.sum_congr rfl fun j _ ↦ by rw [controllabilityBlock_apply]
  rw [hsum, ← Matrix.mul_apply]
  exact congrFun (congrFun hblock i) r

private lemma realSpectralRadius_conj_le {n : ℕ}
    (A L : Matrix (Fin n) (Fin n) ℝ) (hLLinv : L * L⁻¹ = 1)
    {M : ℝ} (hM : 0 ≤ M) (hρ : A.realSpectralRadius ≤ M) :
    (L⁻¹ * A * L).realSpectralRadius ≤ M := by
  have hchar : (L⁻¹ * A * L).charpoly = A.charpoly :=
    (Matrix.charpoly_mul_comm (L⁻¹ * A) L).trans
      (by rw [← Matrix.mul_assoc, hLLinv, Matrix.one_mul])
  refine Matrix.realSpectralRadius_le_of_forall_mem_spectrum hM fun μ hμ ↦ ?_
  have hroot : ((L⁻¹ * A * L).map Complex.ofRealHom).charpoly.IsRoot μ :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [Matrix.charpoly_map, hchar, ← Matrix.charpoly_map] at hroot
  exact (Matrix.norm_le_realSpectralRadius_of_mem_spectrum
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot)).trans hρ

private lemma exists_gram_factor_of_pos {n : ℕ} {k : Type*} [NeZero n] [Fintype k]
    {C : Matrix (Fin n) k ℝ} (hC_pos : 0 < Matrix.leastSingularValue C) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      IsUnit L ∧ L * Lᵀ = C * Cᵀ ∧ ‖L⁻¹‖ ≤ (Matrix.leastSingularValue C)⁻¹ := by
  classical
  have hCC_pd : (C * Cᵀ).PosDef :=
    (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose C).mp hC_pos
  obtain ⟨L, _, _, hgram_symm⟩ := hCC_pd.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hgram : L * Lᵀ = C * Cᵀ := hgram_symm.symm
  have hL_unit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    exact hCC_pd.det_pos.ne' (by rw [← hgram, Matrix.det_mul, hdet, zero_mul])
  exact ⟨L, hL_unit, hgram, (l2OpNorm_inv_le_of_mul_transpose_eq_gen hL_unit hgram).2 hC_pos⟩

private lemma inv_mul_gram_eq_one {n : ℕ} {k : Type*} [Fintype k]
    {L : Matrix (Fin n) (Fin n) ℝ} (hLinvL : L⁻¹ * L = 1)
    {C : Matrix (Fin n) k ℝ} (hgram : L * Lᵀ = C * Cᵀ) :
    (L⁻¹ * C) * (L⁻¹ * C)ᵀ = 1 := by
  rw [transpose_mul]
  calc L⁻¹ * C * (Cᵀ * (L⁻¹)ᵀ)
      = L⁻¹ * (C * Cᵀ) * (L⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
    _ = L⁻¹ * (L * Lᵀ) * (L⁻¹)ᵀ := by rw [hgram]
    _ = (L⁻¹ * L) * (Lᵀ * (L⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = (L⁻¹ * L) * (L⁻¹ * L)ᵀ := by rw [transpose_mul]
    _ = 1 := by rw [hLinvL, transpose_one, Matrix.mul_one]

/-- Existence of controllability-normalized analysis coordinates:
for any controllable pair `(A, B)` with `ρ(A) ≤ M`, there exists an invertible `L` with
`‖L⁻¹‖ ≤ (σ_min(𝒞))⁻¹` such that `(Ā, B̄) = (L⁻¹ A L, L⁻¹ B)` satisfies `𝒞̄ 𝒞̄ᵀ = I`,
`‖B̄‖ ≤ 1`, and `‖Ā‖ ≤ 1 + (1 + M)^n`. -/
theorem exists_analysisCoords_of_isControllable {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hctrl : A.IsControllable B) (hρ : A.realSpectralRadius ≤ M) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      IsUnit L ∧
      ‖L⁻¹‖ ≤ (Matrix.leastSingularValue (Matrix.controllabilityMatrix A B))⁻¹ ∧
      controllabilityBlock (L⁻¹ * A * L) (L⁻¹ * B) n *
        (controllabilityBlock (L⁻¹ * A * L) (L⁻¹ * B) n)ᵀ = 1 ∧
      ‖L⁻¹ * B‖ ≤ 1 ∧
      ‖L⁻¹ * A * L‖ ≤ 1 + (1 + M) ^ n := by
  have hC_pos : 0 < Matrix.leastSingularValue (controllabilityBlock A B n) := by
    rw [← leastSingularValue_controllabilityMatrix_eq A B]
    exact leastSingularValue_controllabilityMatrix_pos hctrl
  obtain ⟨L, hL_unit, hgram, hLinv_C⟩ := exists_gram_factor_of_pos hC_pos
  have hL_det := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_det
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_det
  have hLinv_norm : ‖L⁻¹‖ ≤ (Matrix.leastSingularValue (Matrix.controllabilityMatrix A B))⁻¹ := by
    rw [leastSingularValue_controllabilityMatrix_eq A B]; exact hLinv_C
  let Abar := L⁻¹ * A * L
  let Bbar := L⁻¹ * B
  have hCbar_eq : controllabilityBlock Abar Bbar n = L⁻¹ * controllabilityBlock A B n :=
    controllabilityBlock_conj A B L hLLinv hLinvL
  have hCbar_gram : controllabilityBlock Abar Bbar n * (controllabilityBlock Abar Bbar n)ᵀ = 1 :=
    (congrArg (fun X ↦ X * Xᵀ) hCbar_eq).trans (inv_mul_gram_eq_one hLinvL hgram)
  have hρ_bar : Abar.realSpectralRadius ≤ M := realSpectralRadius_conj_le A L hLLinv hM hρ
  have hBbar_norm : ‖Bbar‖ ≤ 1 := by
    have h0 := l2OpNorm_pow_mul_le_one_of_controllabilityBlock hCbar_gram
      (Nat.pos_of_ne_zero (NeZero.ne n))
    calc ‖Bbar‖ = ‖Abar ^ 0 * Bbar‖ := by rw [pow_zero, Matrix.one_mul]
      _ ≤ 1 := h0
  have hAbar_norm : ‖Abar‖ ≤ 1 + (1 + M) ^ n :=
    l2OpNorm_le_one_add_one_add_pow_of_controllabilityBlock hM hρ_bar hCbar_gram
  exact ⟨L, hL_unit, hLinv_norm, hCbar_gram, hBbar_norm, hAbar_norm⟩

end AnalysisCoordinates

/-! ### 3. Compactness and Uniform Bounds on Normalized Controllable Systems -/

section CompactnessAndBounds

/-- Real state-input system pair `(A, B)` of state dimension `n` and input dimension `m`. -/
abbrev SysPair (n m : ℕ) := Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ

/-- Compact set of controllability-normalized pairs `(A, B)` with `‖A‖ ≤ 1 + (1 + M)^n`,
`‖B‖ ≤ 1`, and `𝒞_n(A, B) 𝒞_n(A, B)ᵀ = I`. -/
@[expose] def analysisCompactSet (n m : ℕ) (M : ℝ) : Set (SysPair n m) :=
  {p | ‖p.1‖ ≤ 1 + (1 + M) ^ n ∧ ‖p.2‖ ≤ 1 ∧
    controllabilityBlock p.1 p.2 n * (controllabilityBlock p.1 p.2 n)ᵀ = 1}

lemma isControllable_of_mem_analysisCompactSet {n m : ℕ} {M : ℝ}
    {p : SysPair n m} (hp : p ∈ analysisCompactSet n m M) :
    p.1.IsControllable p.2 := by
  have hpd : (Matrix.controllabilityGramian p.1 p.2 n).PosDef := by
    rw [← controllabilityBlock_mul_transpose, hp.2.2]
    exact Matrix.PosDef.one
  rw [Matrix.posDef_controllabilityGramian_iff] at hpd
  exact Matrix.isControllable_iff.mpr
    (top_le_iff.mp
      (hpd.symm.trans_le (Matrix.reachableSubmoduleUpTo_le_reachableSubmodule p.1 p.2 n)))

private lemma continuous_matrix_pow {n : ℕ} (k : ℕ) :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ k := by
  induction k with
  | zero => simpa using continuous_const
  | succ k ih => exact ih.mul continuous_id

private lemma continuousOn_sum_finset_sf {ι X : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset_sf {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x :=
  continuousOn_univ.mp (continuousOn_sum_finset_sf s f fun i hi ↦ (hf i hi).continuousOn)

private lemma continuousOn_matrix_mul_sf {X α β γ : Type*} [TopologicalSpace X]
    [Fintype β] {S : Set X} {f : X → Matrix α β ℝ} {g : X → Matrix β γ ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x ↦ f x * g x) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact continuousOn_sum_finset_sf Finset.univ _ fun q _ ↦
      ((continuous_apply q).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)).mul
        ((continuous_apply j).comp_continuousOn ((continuous_apply q).comp_continuousOn hg))

private lemma isCompact_analysisCompactSet (n m : ℕ) (M : ℝ) :
    IsCompact (analysisCompactSet n m M) := by
  let C_A : ℝ := 1 + (1 + M) ^ n
  let fcb : SysPair n m → Matrix (Fin n) (Fin n × Fin m) ℝ := fun p ↦ controllabilityBlock p.1 p.2 n
  have hcont_cb : Continuous fcb := by
    refine continuous_matrix fun i ⟨k, r⟩ ↦ ?_
    simp only [fcb, controllabilityBlock_apply, Matrix.mul_apply]
    exact continuous_sum_finset_sf Finset.univ _ fun q _ ↦
      ((continuous_apply q).comp ((continuous_apply i).comp
        ((continuous_matrix_pow k.1).comp continuous_fst))).mul
        ((continuous_apply r).comp ((continuous_apply q).comp continuous_snd))
  have hcont_cbT : Continuous fun p : SysPair n m ↦ (fcb p)ᵀ :=
    continuous_matrix fun p i ↦ (continuous_apply p).comp ((continuous_apply i).comp hcont_cb)
  have hcont_gram : Continuous fun p : SysPair n m ↦ fcb p * (fcb p)ᵀ := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    exact continuous_sum_finset_sf Finset.univ _ fun k _ ↦
      continuous_sum_finset_sf Finset.univ _ fun r _ ↦
        ((continuous_apply (k, r)).comp ((continuous_apply i).comp hcont_cb)).mul
          ((continuous_apply j).comp ((continuous_apply (k, r)).comp hcont_cbT))
  have hclosed : IsClosed (analysisCompactSet n m M) := by
    rw [show analysisCompactSet n m M =
        ((fun p : SysPair n m ↦ ‖p.1‖) ⁻¹' Set.Iic C_A) ∩
        ((fun p : SysPair n m ↦ ‖p.2‖) ⁻¹' Set.Iic 1) ∩
        ((fun p : SysPair n m ↦ fcb p * (fcb p)ᵀ) ⁻¹' {1}) by
      ext p; simp [analysisCompactSet, fcb, C_A, and_assoc]]
    exact ((isClosed_Iic.preimage (continuous_norm.comp continuous_fst)).inter
      (isClosed_Iic.preimage (continuous_norm.comp continuous_snd))).inter
      (isClosed_singleton.preimage hcont_gram)
  have hsub : analysisCompactSet n m M ⊆ Metric.closedBall (0 : SysPair n m) (max C_A 1) :=
    fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hp.1.trans (le_max_left _ _)) (hp.2.1.trans (le_max_right _ _))
  exact (isCompact_closedBall (0 : SysPair n m) (max C_A 1)).of_isClosed_subset hclosed hsub

private lemma nonempty_analysisCompactSet (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    (analysisCompactSet n m M).Nonempty := by
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0
  let B0 : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i r ↦ if i.1 = 0 ∧ r.1 = 0 then 1 else 0
  have hN_pow_entry : ∀ k : ℕ, ∀ (i j : Fin n), (N ^ k) i j = if i.1 = j.1 + k then 1 else 0 := by
    intro k; induction k with
    | zero =>
      intro i j; by_cases h : i = j
      · subst h; simp
      · simp [h, show i.1 ≠ j.1 from fun h0 ↦ h (Fin.ext h0)]
    | succ k ih =>
      intro i j; rw [pow_succ', Matrix.mul_apply]
      by_cases hi : i.1 = j.1 + (k + 1)
      · let m₀ : Fin n := ⟨j.1 + k, by omega⟩
        rw [Finset.sum_eq_single m₀]
        · simp [N, m₀, hi, ih m₀ j]; omega
        · intro l _ hne
          simp [N, show i.1 ≠ l.1 + 1 from fun h ↦ hne (Fin.ext (by dsimp [m₀]; omega))]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      · rw [Finset.sum_eq_zero fun l _ ↦ by
          by_cases hil : i.1 = l.1 + 1
          · simp [ih l j, show l.1 ≠ j.1 + k by omega]
          · simp [N, hil],
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  have hN_pow : ∀ k : ℕ, ∀ (i : Fin n) (r : Fin m),
      (N ^ k * B0) i r = if i.1 = k ∧ r.1 = 0 then 1 else 0 := by
    intro k i r
    rw [Matrix.mul_apply, Finset.sum_eq_single (a :=
      (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n))]
    · by_cases hr : r = 0 <;> simp [hN_pow_entry, B0, hr]
    · intro j _ hne; have hj : j ≠ 0 := hne; simp [B0, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgram : controllabilityBlock N B0 n * (controllabilityBlock N B0 n)ᵀ = 1 := by
    ext i₁ i₂; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi; rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single (a := (⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ : Fin m))]
        · simp [controllabilityBlock_apply, hN_pow]
        · intro r _ hne; simp [controllabilityBlock_apply, hN_pow, show r.1 ≠
          0 from fun h ↦ hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hne; refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [controllabilityBlock_apply, hN_pow, show i₁.1 ≠ k.1 from fun h ↦ hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · rw [Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ by
          by_cases hk : i₁.1 = k.1
          · simp [controllabilityBlock_apply, hN_pow,
              show i₂.1 ≠ k.1 from fun h ↦ hi (Fin.ext (hk.trans h.symm))]
          · simp [controllabilityBlock_apply, hN_pow, hk],
        Matrix.one_apply_ne hi]
  have hN_nilp : N ^ n = 0 := by ext i j; simp [hN_pow_entry, show i.1 ≠ j.1 + n by omega]
  have hN_ρ : N.realSpectralRadius ≤ M := by
    refine Matrix.realSpectralRadius_le_of_forall_mem_spectrum hM fun μ hμ ↦ ?_
    have hμ0 : μ = 0 := by
      by_contra hne
      let Nc : Matrix (Fin n) (Fin n) ℂ := N.map Complex.ofRealHom
      have hpow0 : Nc ^ n = 0 := by rw [← Matrix.map_pow, hN_nilp]; ext i j; simp
      have hsub := Commute.mul_geom_sum₂ (Algebra.commutes μ Nc) n
      rw [hpow0, sub_zero, ← map_pow] at hsub
      have hunit_pow : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (μ ^ n)) :=
        (IsUnit.mk0 (μ ^ n) (pow_ne_zero n hne)).map _
      rw [← hsub] at hunit_pow; exact hμ (isUnit_of_mul_isUnit_left hunit_pow)
    simp [hμ0, hM]
  have hB0_norm : ‖B0‖ ≤ 1 := by
    have h0 := l2OpNorm_pow_mul_le_one_of_controllabilityBlock hgram
      (Nat.pos_of_ne_zero (NeZero.ne n))
    rwa [pow_zero, Matrix.one_mul] at h0
  exact ⟨(N, B0), l2OpNorm_le_one_add_one_add_pow_of_controllabilityBlock hM hN_ρ hgram, hB0_norm,
    hgram⟩

private lemma continuous_stateTrajMat_zero {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    Continuous fun p : SysPair n m ↦ stateTrajMat p.1 p.2 U 0 := by
  have hcol : ∀ k : ℕ, ∀ hk : k < T + 1,
      Continuous fun p : SysPair n m ↦ colVec (stateTrajMat p.1 p.2 U 0) ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      have heq : (fun p : SysPair n m ↦ colVec (stateTrajMat p.1 p.2 U 0) ⟨0, hk⟩) = fun _ ↦ 0 := by
        funext p; ext i; rw [colVec_apply]; exact stateTrajMat_zero p.1 p.2 U 0 i
      rw [heq]; exact continuous_const
    | succ k ih =>
      intro hk
      let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hprev := ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
      have heq :
          (fun p : SysPair n m ↦ colVec (stateTrajMat p.1 p.2 U 0) ⟨k + 1, hk⟩) =
            fun p : SysPair n m ↦
              p.1 *ᵥ colVec (stateTrajMat p.1 p.2 U 0) t.castSucc + p.2 *ᵥ colVec U t := by
        funext p
        have hs := stateTrajMat_col_succ p.1 p.2 U 0 t
        have hw0 : colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 := by ext i; simp [colVec_apply]
        rwa [hw0, add_zero] at hs
      rw [heq]; refine continuous_pi fun i ↦ ?_
      simp only [Pi.add_apply, mulVec, dotProduct]
      refine (continuous_sum_finset_sf Finset.univ _ fun j _ ↦ ?_).add
        (continuous_sum_finset_sf Finset.univ _ fun r _ ↦ ?_)
      · exact Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
          ((continuous_apply j).comp hprev)
      · exact Continuous.mul ((continuous_apply r).comp ((continuous_apply i).comp continuous_snd))
          continuous_const
  refine continuous_matrix fun i s ↦ ?_
  have heq : (fun p : SysPair n m ↦ stateTrajMat p.1 p.2 U 0 i s) =
      fun p ↦ colVec (stateTrajMat p.1 p.2 U 0) ⟨s.1, s.isLt⟩ i := by
    funext p; rw [colVec_apply]
  rw [heq]; exact (continuous_apply i).comp (hcol s.1 s.isLt)

private lemma continuous_prevBlock_stateTrajMat {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    Continuous fun p : SysPair n m ↦ prevBlock (stateTrajMat p.1 p.2 U 0) :=
  continuous_matrix fun i t ↦ by
    simp only [prevBlock_apply]
    exact (continuous_apply t.castSucc).comp
      ((continuous_apply i).comp (continuous_stateTrajMat_zero U))

private lemma continuous_nextBlock_stateTrajMat {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    Continuous fun p : SysPair n m ↦ nextBlock (stateTrajMat p.1 p.2 U 0) :=
  continuous_matrix fun i t ↦ by
    simp only [nextBlock_apply]
    exact (continuous_apply t.succ).comp
      ((continuous_apply i).comp (continuous_stateTrajMat_zero U))

private lemma continuous_leastSingularValue {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] :
    Continuous fun M : Matrix α β ℝ ↦ Matrix.leastSingularValue M := by
  classical
  refine Metric.continuous_iff.mpr fun M eps heps ↦ ⟨eps, heps, fun N hdist ↦ ?_⟩
  rw [Real.dist_eq, show N = M + (N - M) by abel]
  exact (Matrix.abs_leastSingularValue_sub_le_l2OpNorm M (N - M)).trans_lt
    (by simpa [dist_eq_norm] using hdist)

private lemma continuous_recordMargin_pair {n T : ℕ} [NeZero n] :
    Continuous fun q : Matrix (Fin n) (Fin T) ℝ × Matrix (Fin n) (Fin T) ℝ ↦
      recordMargin q.1 q.2 := by
  refine Metric.continuous_iff.mpr fun q eps heps ↦ ⟨eps / 2, half_pos heps, fun q' hdist ↦ ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hdist
  rw [Real.dist_eq, show q'.1 = q.1 + (q'.1 - q.1) by abel,
    show q'.2 = q.2 + (q'.2 - q.2) by abel]
  have hlip := abs_recordMargin_sub_le q.1 q.2 (q'.1 - q.1) (q'.2 - q.2)
  linarith

private lemma recordMargin_pos_of_exact_fit {n m T : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (htol : 0 < tolerance (0 : ℝ) T (predeterminedPolicy U) A B) :
    let x0 := stateTrajMat A B U 0
    0 < recordMargin (prevBlock x0) (nextBlock x0) := by
  intro x0
  have hfit : nextBlock x0 = A * prevBlock x0 + B * U := by
    simpa only [x0, add_zero] using nextBlock_stateTrajMat A B U 0
  have hlev := isCertifiedLevel_iff.mp (isCertifiedLevel_of_lt_tolerance le_rfl htol)
  have hrun : IsPhysicalRun (predeterminedPolicy U) A B 0 0 x0 x0 U :=
    isPhysicalRun_iff.mpr ⟨stateTrajMat_zero A B U 0, (add_zero _).symm,
      (predeterminedPolicy_apply U x0).symm, by rw [hfit, add_zero]⟩
  have hcert := hlev.2 0 0 x0 x0 U hrun (by simp) (by simp)
  simp only [zero_mul] at hcert
  rwa [compatibilitySet_zero_eq_algCompatibilitySet 0 (stateTrajMat_zero A B U 0) U,
    isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit le_rfl hfit] at hcert

lemma exists_exact_uniform_bounds (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    let U := exactPulseInput n m
    ∃ (mX MX mr : ℝ),
      0 < mX ∧ 1 ≤ MX ∧ 0 < mr ∧
      ∀ p ∈ analysisCompactSet n m M,
        let X0 := prevBlock (stateTrajMat p.1 p.2 U 0)
        let Y0 := nextBlock (stateTrajMat p.1 p.2 U 0)
        mX ≤ Matrix.leastSingularValue X0 ∧ ‖X0‖ ≤ MX ∧ mr ≤ recordMargin X0 Y0 := by
  intro U
  let Xf : SysPair n m → Matrix (Fin n) (Fin (m * n + 1)) ℝ :=
    fun p ↦ prevBlock (stateTrajMat p.1 p.2 U 0)
  let Yf : SysPair n m → Matrix (Fin n) (Fin (m * n + 1)) ℝ :=
    fun p ↦ nextBlock (stateTrajMat p.1 p.2 U 0)
  have hcomp := isCompact_analysisCompactSet n m M
  have hne := nonempty_analysisCompactSet n m hM
  have hcont_X := continuous_prevBlock_stateTrajMat (n := n) U
  have hcont_Y := continuous_nextBlock_stateTrajMat (n := n) U
  obtain ⟨pX, hpX_mem, hpX_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_leastSingularValue.comp hcont_X).continuousOn
  obtain ⟨pM, _, hpM_max⟩ := hcomp.exists_isMaxOn hne (continuous_norm.comp hcont_X).continuousOn
  obtain ⟨pR, hpR_mem, hpR_min⟩ := hcomp.exists_isMinOn hne
    (continuous_recordMargin_pair.comp (hcont_X.prodMk hcont_Y)).continuousOn
  have hmX_pos : 0 < Matrix.leastSingularValue (Xf pX) := by
    rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin]
    exact exactPulseInput_prevBlock_rank_eq (isControllable_of_mem_analysisCompactSet hpX_mem)
  have hmr_pos : 0 < recordMargin (Xf pR) (Yf pR) :=
    recordMargin_pos_of_exact_fit (tolerance_zero_pos_of_prevBlock_rank_eq
      (exactPulseInput_prevBlock_rank_eq (isControllable_of_mem_analysisCompactSet hpR_mem))
      (exactPulseInput_colVec_norm_le_one n m))
  exact ⟨Matrix.leastSingularValue (Xf pX), max 1 ‖Xf pM‖, recordMargin (Xf pR) (Yf pR),
    hmX_pos, le_max_left _ _, hmr_pos,
    fun p hp ↦ ⟨hpX_min hp, (hpM_max hp).trans (le_max_right _ _), hpR_min hp⟩⟩

private lemma measPulseInput_rank_eq (n m : ℕ) : (measPulseInput n m).rank = m := by
  let U := measPulseInput n m
  have hUU : U * Uᵀ = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply]
    by_cases hr : r₁ = r₂
    · subst hr
      have ht : r₁.1 * (n + 1) < m * (n + 1) := by nlinarith [r₁.isLt]
      rw [Finset.sum_eq_single ⟨r₁.1 * (n + 1), ht⟩]
      · simp [U]
      · intro t _ hne
        simp [U, show t.1 ≠ r₁.1 * (n + 1) from fun h ↦ hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.one_apply_ne hr]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t.1 = r₁.1 * (n + 1)
      · have hne : t.1 ≠ r₂.1 * (n + 1) := fun h ↦
          hr (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (ht.symm.trans h)))
        simp [U, hne]
      · simp [U, ht]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).rank ≤ U.rank := by
    rw [← hUU]; exact Matrix.rank_mul_le_left U Uᵀ
  have h2 : U.rank ≤ m := by simpa using U.rank_le_card_height
  rw [Matrix.rank_one, Fintype.card_fin] at h1
  exact le_antisymm h2 h1

private lemma continuous_regressorMat_meas (n m : ℕ) :
    Continuous fun p : SysPair n m ↦
      regressorMat (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
        (measPulseInput n m) := by
  have hcont_X := continuous_prevBlock_stateTrajMat (n := n) (measPulseInput n m)
  refine continuous_matrix fun s t ↦ ?_
  cases s with
  | inl i =>
    simp only [regressorMat_def, Matrix.fromRows_apply_inl]
    exact (continuous_apply t).comp ((continuous_apply i).comp hcont_X)
  | inr i =>
    simp only [regressorMat_def, Matrix.fromRows_apply_inr]
    exact continuous_const

private lemma leastSingularValue_regressorMat_meas_pos {n m : ℕ} [NeZero n] [NeZero m] {M : ℝ}
    {p : SysPair n m} (hp : p ∈ analysisCompactSet n m M) :
    0 < Matrix.leastSingularValue
      (regressorMat (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
        (measPulseInput n m)) := by
  rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  have hrank := measPulseInput_fromRows_rank_eq (isControllable_of_mem_analysisCompactSet hp)
  rw [measPulseInput_rank_eq n m] at hrank
  simpa only [regressorMat_def] using hrank

private lemma continuousOn_pinv_regressorMat_meas (n m : ℕ) [NeZero n] [NeZero m] (M : ℝ) :
    ContinuousOn
      (fun p : SysPair n m ↦
        (regressorMat (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
          (measPulseInput n m)).pinv)
      (analysisCompactSet n m M) := by
  let U := measPulseInput n m
  let fZ : SysPair n m → Matrix (Fin n ⊕ Fin m) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ regressorMat (prevBlock (stateTrajMat p.1 p.2 U 0)) U
  have hcont_Z : Continuous fZ := continuous_regressorMat_meas n m
  rw [Metric.continuousOn_iff]
  intro p hp eps heps
  have hp_pos := leastSingularValue_regressorMat_meas_pos hp
  let m0 := Matrix.leastSingularValue (fZ p)
  obtain ⟨δ, hδ, hZ_close⟩ := Metric.continuousOn_iff.mp hcont_Z.continuousOn p hp
    (min (m0 / 2) (eps / (4 / m0 ^ 2 + 1))) (by positivity)
  refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
  have hdiff := hZ_close q hq hdist
  rw [dist_eq_norm] at hdiff
  have hq_ge : m0 / 2 ≤ Matrix.leastSingularValue (fZ q) := by
    have habs := Matrix.abs_leastSingularValue_sub_le_l2OpNorm (fZ p) (fZ q - fZ p)
    rw [add_sub_cancel] at habs
    have hle1 := hdiff.le.trans (min_le_left _ _)
    linarith [(abs_le.mp habs).1]
  have hq_pos : 0 < Matrix.leastSingularValue (fZ q) := lt_of_lt_of_le (half_pos hp_pos) hq_ge
  have h1 : 2 * m0⁻¹ * (Matrix.leastSingularValue (fZ q))⁻¹ ≤ 4 / m0 ^ 2 := by
    calc 2 * m0⁻¹ * (Matrix.leastSingularValue (fZ q))⁻¹
        ≤ 2 * m0⁻¹ * (m0 / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hp_pos) hq_ge) (by positivity)
      _ = 4 / m0 ^ 2 := by field_simp [hp_pos.ne']; ring
  rw [dist_eq_norm]
  calc ‖(fZ q).pinv - (fZ p).pinv‖
      ≤ (4 / m0 ^ 2) * ‖fZ q - fZ p‖ :=
        (Matrix.l2OpNorm_pinv_sub_pinv_le_of_pos hp_pos hq_pos).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    _ ≤ (4 / m0 ^ 2) * (eps / (4 / m0 ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left (hdiff.trans_le (min_le_right _ _)).le (by positivity)
    _ < eps := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [show 0 ≤ 4 / m0 ^ 2 by positivity]

private lemma continuousOn_lsFitAB_meas (n m : ℕ) [NeZero n] [NeZero m] (M : ℝ) :
    ContinuousOn
      (fun p : SysPair n m ↦
        lsFitAB (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
          (nextBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0)) (measPulseInput n m))
      (analysisCompactSet n m M) := by
  let U := measPulseInput n m
  let Yf : SysPair n m → Matrix (Fin n) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ nextBlock (stateTrajMat p.1 p.2 U 0)
  let fZpinv : SysPair n m → Matrix (Fin (m * (n + 1))) (Fin n ⊕ Fin m) ℝ :=
    fun p ↦ (regressorMat (prevBlock (stateTrajMat p.1 p.2 U 0)) U).pinv
  have heq :
      (fun p : SysPair n m ↦ lsFitAB (prevBlock (stateTrajMat p.1 p.2 U 0)) (Yf p) U) =
        fun p ↦ Yf p * fZpinv p := funext fun p ↦ lsFitAB_def _ _ _
  rw [heq]
  exact continuousOn_matrix_mul_sf (f := Yf) (g := fZpinv)
    (continuous_nextBlock_stateTrajMat (n := n) U).continuousOn
    (continuousOn_pinv_regressorMat_meas n m M)

private lemma continuousOn_lsFitA_meas (n m : ℕ) [NeZero n] [NeZero m] (M : ℝ) :
    ContinuousOn
      (fun p : SysPair n m ↦
        lsFitA (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
          (nextBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0)) (measPulseInput n m))
      (analysisCompactSet n m M) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    simp only [lsFitA_def, Matrix.submatrix_apply, id_eq]
    exact (continuous_apply (Sum.inl j)).comp_continuousOn
      ((continuous_apply i).comp_continuousOn (continuousOn_lsFitAB_meas n m M))

private lemma continuousOn_lsFitY_meas (n m : ℕ) [NeZero n] [NeZero m] (M : ℝ) :
    ContinuousOn
      (fun p : SysPair n m ↦
        lsFitY (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
          (nextBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0)) (measPulseInput n m))
      (analysisCompactSet n m M) := by
  let U := measPulseInput n m
  have heq :
      (fun p : SysPair n m ↦
        lsFitY (prevBlock (stateTrajMat p.1 p.2 U 0))
          (nextBlock (stateTrajMat p.1 p.2 U 0)) U) =
        fun p ↦
          lsFitAB (prevBlock (stateTrajMat p.1 p.2 U 0))
            (nextBlock (stateTrajMat p.1 p.2 U 0)) U *
            regressorMat (prevBlock (stateTrajMat p.1 p.2 U 0)) U :=
    funext fun p ↦ lsFitY_def _ _ _
  rw [heq]
  exact continuousOn_matrix_mul_sf (continuousOn_lsFitAB_meas n m M)
    (continuous_regressorMat_meas n m).continuousOn

private lemma continuous_sigmaPerp_meas (n m : ℕ) :
    Continuous fun p : SysPair n m ↦
      sigmaPerp (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
        (measPulseInput n m) := by
  let U := measPulseInput n m
  have heq :
      (fun p : SysPair n m ↦ sigmaPerp (prevBlock (stateTrajMat p.1 p.2 U 0)) U) =
        fun p ↦ Matrix.leastSingularValue
          (prevBlock (stateTrajMat p.1 p.2 U 0) * inputNullProj U) :=
    funext fun p ↦ sigmaPerp_def _ _
  rw [heq]
  exact continuous_leastSingularValue.comp (continuousOn_univ.mp (continuousOn_matrix_mul_sf
    (continuous_prevBlock_stateTrajMat (n := n) U).continuousOn continuousOn_const))

private lemma exists_min_X_meas (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    ∃ pX ∈ analysisCompactSet n m M,
      0 < Matrix.leastSingularValue
        (prevBlock (stateTrajMat pX.1 pX.2 (measPulseInput n m) 0)) ∧
      ∀ p ∈ analysisCompactSet n m M,
        Matrix.leastSingularValue
          (prevBlock (stateTrajMat pX.1 pX.2 (measPulseInput n m) 0)) ≤
          Matrix.leastSingularValue
            (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0)) := by
  let U := measPulseInput n m
  let Xf : SysPair n m → Matrix (Fin n) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ prevBlock (stateTrajMat p.1 p.2 U 0)
  obtain ⟨pX, hpX_mem, hpX_min⟩ := (isCompact_analysisCompactSet n m M).exists_isMinOn
    (nonempty_analysisCompactSet n m hM)
    (continuous_leastSingularValue.comp
      (continuous_prevBlock_stateTrajMat (n := n) U)).continuousOn
  have hmX_pos : 0 < Matrix.leastSingularValue (Xf pX) := by
    have hsp : 0 < sigmaPerp (Xf pX) U := by
      rw [sigmaPerp_pos_iff_rank_eq, regressorMat_def]
      exact measPulseInput_fromRows_rank_eq (isControllable_of_mem_analysisCompactSet hpX_mem)
    rw [sigmaPerp_def, Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin] at hsp
    rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin]
    have hle1 := Matrix.rank_mul_le_left (Xf pX) (inputNullProj U)
    have hle2 : (Xf pX).rank ≤ n := by simpa using Matrix.rank_le_card_height (Xf pX)
    omega
  exact ⟨pX, hpX_mem, hmX_pos, fun p hp ↦ hpX_min hp⟩

private lemma exists_min_recordMargin_meas (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    ∃ pR ∈ analysisCompactSet n m M,
      0 < recordMargin
        (prevBlock (stateTrajMat pR.1 pR.2 (measPulseInput n m) 0))
        (lsFitY (prevBlock (stateTrajMat pR.1 pR.2 (measPulseInput n m) 0))
          (nextBlock (stateTrajMat pR.1 pR.2 (measPulseInput n m) 0)) (measPulseInput n m)) ∧
      ∀ p ∈ analysisCompactSet n m M,
        recordMargin
          (prevBlock (stateTrajMat pR.1 pR.2 (measPulseInput n m) 0))
          (lsFitY (prevBlock (stateTrajMat pR.1 pR.2 (measPulseInput n m) 0))
            (nextBlock (stateTrajMat pR.1 pR.2 (measPulseInput n m) 0)) (measPulseInput n m)) ≤
          recordMargin
            (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
            (lsFitY (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
              (nextBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
              (measPulseInput n m)) := by
  let U := measPulseInput n m
  let Xf : SysPair n m → Matrix (Fin n) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ prevBlock (stateTrajMat p.1 p.2 U 0)
  let Yf : SysPair n m → Matrix (Fin n) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ nextBlock (stateTrajMat p.1 p.2 U 0)
  obtain ⟨pR, hpR_mem, hpR_min⟩ := (isCompact_analysisCompactSet n m M).exists_isMinOn
    (nonempty_analysisCompactSet n m hM)
    (continuous_recordMargin_pair.comp_continuousOn
      ((continuous_prevBlock_stateTrajMat (n := n) U).continuousOn.prodMk
        (continuousOn_lsFitY_meas n m M)))
  have hmr_pos : 0 < recordMargin (Xf pR) (lsFitY (Xf pR) (Yf pR) U) := by
    have hfit : Yf pR = pR.1 * Xf pR + pR.2 * U := by
      simpa only [Xf, Yf, add_zero] using nextBlock_stateTrajMat pR.1 pR.2 U 0
    have hZ_eq : Yf pR = Matrix.fromCols pR.1 pR.2 * regressorMat (Xf pR) U := by
      rw [regressorMat_def, Matrix.fromCols_mul_fromRows]; exact hfit
    have hfit_ls : lsFitY (Xf pR) (Yf pR) U = Yf pR := by
      let Z := regressorMat (Xf pR) U
      calc lsFitY (Xf pR) (Yf pR) U
          = Yf pR * Z.pinv * Z := by rw [lsFitY_def, lsFitAB_def]
        _ = (Matrix.fromCols pR.1 pR.2 * Z) * Z.pinv * Z := by rw [hZ_eq]
        _ = Matrix.fromCols pR.1 pR.2 * (Z * Z.pinv * Z) := by
              rw [Matrix.mul_assoc (Matrix.fromCols pR.1 pR.2),
                Matrix.mul_assoc (Matrix.fromCols pR.1 pR.2)]
        _ = Matrix.fromCols pR.1 pR.2 * Z := by rw [Matrix.mul_pinv_mul_self]
        _ = Yf pR := hZ_eq.symm
    rw [hfit_ls]
    exact recordMargin_pos_of_exact_fit (tolerance_pos_of_fromRows_rank_eq le_rfl
      (measPulseInput_fromRows_rank_eq (isControllable_of_mem_analysisCompactSet hpR_mem))
      (measPulseInput_colVec_norm_le_one n m))
  exact ⟨pR, hpR_mem, hmr_pos, fun p hp ↦ hpR_min hp⟩

private lemma exists_min_sigmaPerp_and_Z_meas (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ (pP pZ : SysPair n m),
      pP ∈ analysisCompactSet n m M ∧ pZ ∈ analysisCompactSet n m M ∧
      0 < sigmaPerp (prevBlock (stateTrajMat pP.1 pP.2 (measPulseInput n m) 0))
        (measPulseInput n m) ∧
      0 < Matrix.leastSingularValue
        (regressorMat (prevBlock (stateTrajMat pZ.1 pZ.2 (measPulseInput n m) 0))
          (measPulseInput n m)) ∧
      (∀ p ∈ analysisCompactSet n m M,
        sigmaPerp (prevBlock (stateTrajMat pP.1 pP.2 (measPulseInput n m) 0))
          (measPulseInput n m) ≤
          sigmaPerp (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
            (measPulseInput n m)) ∧
      (∀ p ∈ analysisCompactSet n m M,
        Matrix.leastSingularValue
          (regressorMat (prevBlock (stateTrajMat pZ.1 pZ.2 (measPulseInput n m) 0))
            (measPulseInput n m)) ≤
          Matrix.leastSingularValue
            (regressorMat (prevBlock (stateTrajMat p.1 p.2 (measPulseInput n m) 0))
              (measPulseInput n m))) := by
  let U := measPulseInput n m
  have hcomp := isCompact_analysisCompactSet n m M
  have hne := nonempty_analysisCompactSet n m hM
  obtain ⟨pP, hpP_mem, hpP_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_sigmaPerp_meas n m).continuousOn
  obtain ⟨pZ, hpZ_mem, hpZ_min⟩ :=
    hcomp.exists_isMinOn hne
      (continuous_leastSingularValue.comp (continuous_regressorMat_meas n m)).continuousOn
  have hmPerp_pos : 0 < sigmaPerp (prevBlock (stateTrajMat pP.1 pP.2 U 0)) U := by
    rw [sigmaPerp_pos_iff_rank_eq, regressorMat_def]
    exact measPulseInput_fromRows_rank_eq (isControllable_of_mem_analysisCompactSet hpP_mem)
  exact ⟨pP, pZ, hpP_mem, hpZ_mem, hmPerp_pos, leastSingularValue_regressorMat_meas_pos hpZ_mem,
    fun p hp ↦ hpP_min hp, fun p hp ↦ hpZ_min hp⟩

lemma exists_measured_uniform_bounds (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    let U := measPulseInput n m
    ∃ (mX MX MY mPerp mZ MAhat mr : ℝ),
      0 < mX ∧ 1 ≤ MX ∧ 1 ≤ MY ∧ 0 < mPerp ∧ 0 < mZ ∧ 1 ≤ MAhat ∧ 0 < mr ∧
      ∀ p ∈ analysisCompactSet n m M,
        let X0 := prevBlock (stateTrajMat p.1 p.2 U 0)
        let Y0 := nextBlock (stateTrajMat p.1 p.2 U 0)
        mX ≤ Matrix.leastSingularValue X0 ∧ ‖X0‖ ≤ MX ∧ ‖Y0‖ ≤ MY ∧
        mPerp ≤ sigmaPerp X0 U ∧ mZ ≤ Matrix.leastSingularValue (regressorMat X0 U) ∧
        ‖lsFitA X0 Y0 U‖ ≤ MAhat ∧ mr ≤ recordMargin X0 (lsFitY X0 Y0 U) := by
  intro U
  let Xf : SysPair n m → Matrix (Fin n) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ prevBlock (stateTrajMat p.1 p.2 U 0)
  let Yf : SysPair n m → Matrix (Fin n) (Fin (m * (n + 1))) ℝ :=
    fun p ↦ nextBlock (stateTrajMat p.1 p.2 U 0)
  have hcomp := isCompact_analysisCompactSet n m M
  have hne := nonempty_analysisCompactSet n m hM
  obtain ⟨pX, _, hmX_pos, hpX_min⟩ := exists_min_X_meas n m hM
  obtain ⟨pMX, _, hpMX_max⟩ := hcomp.exists_isMaxOn hne
    (continuous_norm.comp (continuous_prevBlock_stateTrajMat (n := n) U)).continuousOn
  obtain ⟨pMY, _, hpMY_max⟩ := hcomp.exists_isMaxOn hne
    (continuous_norm.comp (continuous_nextBlock_stateTrajMat (n := n) U)).continuousOn
  obtain ⟨pP, pZ, _, _, hmPerp_pos, hmZ_pos, hpP_min, hpZ_min⟩ :=
    exists_min_sigmaPerp_and_Z_meas n m hM
  obtain ⟨pA, _, hpA_max⟩ :=
    hcomp.exists_isMaxOn hne (continuous_norm.comp_continuousOn (continuousOn_lsFitA_meas n m M))
  obtain ⟨pR, _, hmr_pos, hpR_min⟩ := exists_min_recordMargin_meas n m hM
  exact ⟨Matrix.leastSingularValue (Xf pX), max 1 ‖Xf pMX‖, max 1 ‖Yf pMY‖,
    sigmaPerp (Xf pP) U, Matrix.leastSingularValue (regressorMat (Xf pZ) U),
    max 1 ‖lsFitA (Xf pA) (Yf pA) U‖, recordMargin (Xf pR) (lsFitY (Xf pR) (Yf pR) U),
    hmX_pos, le_max_left _ _, le_max_left _ _, hmPerp_pos, hmZ_pos, le_max_left _ _, hmr_pos,
    fun p hp ↦
      ⟨hpX_min p hp, (hpMX_max hp).trans (le_max_right _ _),
        (hpMY_max hp).trans (le_max_right _ _), hpP_min p hp, hpZ_min p hp,
        (hpA_max hp).trans (le_max_right _ _), hpR_min p hp⟩⟩

end CompactnessAndBounds

end Papers.arxiv_2610_02187
