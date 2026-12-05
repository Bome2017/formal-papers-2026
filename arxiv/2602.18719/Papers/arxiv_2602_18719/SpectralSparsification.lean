module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18719.MatrixPreliminaries
public import Papers.arxiv_2602_18719.OperatorPreliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Infinite-Dimensional Dual-Set Spectral Sparsification

This module formalizes the barrier-potential method for dual-set spectral sparsification of
finite-dimensional $L_2(\mu)$ families against countably-indexed trace-class feature families on
general measure spaces, together with equal-weight lower discretization on probability spaces,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.18719».lowerPotential`, `Papers.«arxiv-2602.18719».upperPotential`,
  `Papers.«arxiv-2602.18719».lowerVerifier`, `Papers.«arxiv-2602.18719».upperVerifier`:
  barrier potentials $\Phi(A) = \mathrm{Re}\,\mathrm{Tr}(A^{-1})$ and
  $\Psi(B) = \mathrm{Re}\,\mathrm{Tr}(J B^{-1})$, strict increment monotonicity, and rank-one
  acceptance verifiers $L_A^\delta$ and $U_B^\zeta$.
- `Papers.«arxiv-2602.18719».lowerPotential_rankOne_update`,
  `Papers.«arxiv-2602.18719».upperPotential_rankOne_update`: Sherman–Morrison rank-one barrier
  updates preserving positive definiteness, coercivity, and potential bounds.
- `Papers.«arxiv-2602.18719».sub_lowerPotential_lt_integral_lowerVerifier`,
  `Papers.«arxiv-2602.18719».integral_upperVerifier_lt_add_upperPotential`,
  `Papers.«arxiv-2602.18719».measure_upperVerifier_le_lowerVerifier_pos`,
  `Papers.«arxiv-2602.18719».verifier_step_preserves_potentials`: verifier expectation bounds and
  positive-measure existence of valid barrier updates.
- `Papers.«arxiv-2602.18719».spectralSparsification`,
  `Papers.«arxiv-2602.18719».spectralSparsification_equal_weights`,
  `Papers.«arxiv-2602.18719».one_sub_sqrt_pred_div_gt_max`: main effective-dimension dual-set
  spectral sparsification theorem, equal-weight lower discretization on probability spaces, and
  oversampling comparison bound.

## Source correspondence

- Section 1 (`CDKU.tex`, lines 143–182): `spectralSparsification`,
  `one_div_two_mul_lt_one_sub_sqrt`.
- Section 4.2 (`CDKU.tex`, lines 788–1103): `lowerPotential`, `upperPotential`, `lowerVerifier`,
  `upperVerifier`, `lowerPotential_rankOne_update`, `upperPotential_rankOne_update`,
  `sub_lowerPotential_lt_integral_lowerVerifier`,
  `integral_upperVerifier_lt_add_upperPotential`,
  `measure_upperVerifier_le_lowerVerifier_pos`, `verifier_step_preserves_potentials`,
  `spectralSparsification`.
- Section 4.3 (`CDKU.tex`, lines 1127–1137): `spectralSparsification_equal_weights`,
  `one_sub_sqrt_pred_div_gt_max`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function Matrix MeasureTheory Metric InnerProductSpace
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal NNReal Matrix MatrixOrder
  InnerProductSpace lp

/-! ### Lower and Upper Potentials and Verifiers -/

section PotentialsAndVerifiers

/-- Lower barrier potential $\Phi(A) := \mathrm{Re}\,\mathrm{Tr}(A^{-1})$ of a matrix
$A \in \mathbb{C}^{\iota \times \iota}$. -/
noncomputable def lowerPotential {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  A⁻¹.trace.re

theorem lowerPotential_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    lowerPotential A = A⁻¹.trace.re := by rfl

theorem lowerPotential_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < lowerPotential A :=
  (re_trace_inv_pos_of_posDef hA).2

theorem inv_lowerPotential_le_minEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : (lowerPotential A)⁻¹ ≤ minEigenvalue A :=
  inv_re_trace_inv_le_minEigenvalue hA

theorem posSemidef_sub_inv_lowerPotential {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (A - (((lowerPotential A)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  posSemidef_sub_inv_trace_inv hA

private lemma isHermitian_smul_one_local {ι : Type*} [DecidableEq ι] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
  ext j k; by_cases h : j = k <;> simp [h, eq_comm]

theorem posDef_sub_smul_one_of_lt_minEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {δ : ℝ} (hδ : δ < minEigenvalue A) :
    (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have hH : (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := hA.sub (isHermitian_smul_one_local δ)
  rw [posDef_iff_minEigenvalue_pos hH]
  have heq : A - (δ : ℂ) • (1 : Matrix ι ι ℂ) - ((minEigenvalue A - δ : ℝ) : ℂ) • 1 =
      A - (minEigenvalue A : ℂ) • (1 : Matrix ι ι ℂ) := by ext j k; simp [sub_smul]
  have hge : minEigenvalue A - δ ≤ minEigenvalue (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [le_minEigenvalue_iff hH, heq]; exact (le_minEigenvalue_iff hA (minEigenvalue A)).mp le_rfl
  exact lt_of_lt_of_le (sub_pos.mpr hδ) hge

theorem posDef_sub_smul_one_of_lt_inv_lowerPotential {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) {δ : ℝ} (hδ : δ < (lowerPotential A)⁻¹) :
    (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
  posDef_sub_smul_one_of_lt_minEigenvalue hA.isHermitian
    (hδ.trans_le (inv_lowerPotential_le_minEigenvalue hA))

/-- Resolvent difference identity $(A - \delta I)^{-1} - A^{-1} = \delta A^{-1} (A - \delta I)^{-1}$
for invertible $A$ and $A - \delta I$. -/
theorem inv_sub_smul_one_sub_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) {δ : ℝ} (hAδ : (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef) :
    (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ - A⁻¹ =
      (δ : ℂ) • (A⁻¹ * (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) := by
  set B : Matrix ι ι ℂ := A - (δ : ℂ) • (1 : Matrix ι ι ℂ)
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hAδ.isUnit
  have hA_eq : A = B + (δ : ℂ) • (1 : Matrix ι ι ℂ) := by simp [B]
  have h1 : A⁻¹ * A * B⁻¹ = A⁻¹ * B * B⁻¹ + (δ : ℂ) • (A⁻¹ * B⁻¹) := by
    nth_rw 2 [hA_eq]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have h2 : A⁻¹ * A * B⁻¹ = B⁻¹ := by rw [Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]
  have h3 : A⁻¹ * B * B⁻¹ = A⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdetB, Matrix.mul_one]
  rw [h2, h3] at h1; exact sub_eq_of_eq_add' h1

/-- Squared resolvent identity $Z^2 = Y Z + \delta Y Z^2$ for $Y = A^{-1}$ and
$Z = (A - \delta I)^{-1}$. -/
theorem inv_sub_smul_one_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) {δ : ℝ} (hAδ : (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef) :
    ((A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) ^ 2 =
      A⁻¹ * (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ +
        (δ : ℂ) • (A⁻¹ * ((A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) ^ 2) := by
  set Y : Matrix ι ι ℂ := A⁻¹
  set Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  have hZ : Z = Y + (δ : ℂ) • (Y * Z) :=
    sub_eq_iff_eq_add'.mp (inv_sub_smul_one_sub_inv hA hAδ)
  calc Z ^ 2 = (Y + (δ : ℂ) • (Y * Z)) * Z := by rw [sq]; nth_rw 1 [hZ]
    _ = Y * Z + (δ : ℂ) • (Y * Z ^ 2) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, ← sq]

/-- Trace positivity $\mathrm{Re}\,\mathrm{Tr}(Y Z) > 0$ for positive-definite matrices $Y, Z$
on a nonempty finite index type. -/
theorem re_trace_mul_pos_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y Z : Matrix ι ι ℂ} (hY : Y.PosDef) (hZ : Z.PosDef) : 0 < (Y * Z).trace.re := by
  classical
  obtain ⟨S, hS, hSS, -⟩ := exists_posDef_sq_eq hY
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSZS : (S * Z * S).PosDef := by
    have hH : (S * Z * S).IsHermitian := by
      nth_rw 2 [← hS.isHermitian.eq]
      exact (hZ.posSemidef.mul_mul_conjTranspose_same S).isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
    have hSv : S *ᵥ v ≠ 0 := fun h0 ↦ hv (by
      rw [← one_mulVec v, ← Matrix.nonsing_inv_mul S hdetS, ← mulVec_mulVec, h0, mulVec_zero])
    have hquad : star v ⬝ᵥ ((S * Z * S) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (Z *ᵥ (S *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        star_mulVec, hS.isHermitian.eq]
    rw [hquad]
    exact RCLike.pos_iff.mpr ⟨hZ.re_dotProduct_pos hSv,
      hZ.isHermitian.im_star_dotProduct_mulVec_self _⟩
  have htr : (Y * Z).trace = (S * Z * S).trace := by
    rw [← hSS, Matrix.mul_assoc S S Z, Matrix.trace_mul_comm S (S * Z), Matrix.mul_assoc]
  rw [htr]; exact (RCLike.pos_iff.mp hSZS.trace_pos).1

/-- Weighted Frobenius Cauchy–Schwarz inequality
$(\mathrm{Re}\,\mathrm{Tr}(Y Z))^2 \le \mathrm{Re}\,\mathrm{Tr}(Y)\,\mathrm{Re}\,\mathrm{Tr}(Y Z^2)$
for positive-definite $Y$ and Hermitian $Z$. -/
theorem sq_re_trace_mul_le_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y Z : Matrix ι ι ℂ} (hY : Y.PosDef) (hZ : Z.IsHermitian) :
    ((Y * Z).trace.re) ^ 2 ≤ Y.trace.re * (Y * Z ^ 2).trace.re := by
  obtain ⟨S, hS, hSS, -⟩ := exists_posDef_sq_eq hY
  let uP : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p ↦ S p.1 p.2)
  let uQ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p ↦ (S * Z) p.1 p.2)
  have hPQ : ⟪uP, uQ⟫_ℂ = (Y * Z).trace := by
    rw [← hSS, Matrix.mul_assoc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Pi.star_apply, uP, uQ]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hS.isHermitian.apply j i, mul_comm]
  have hnormP : ‖uP‖ ^ 2 = Y.trace.re := by
    rw [← hSS, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [uP]; rw [← hS.isHermitian.apply j i, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hnormQ : ‖uQ‖ ^ 2 = (Y * Z ^ 2).trace.re := by
    have htr : ((S * Z)ᴴ * (S * Z)).trace = (Y * Z ^ 2).trace := by
      rw [conjTranspose_mul, hZ.eq, hS.isHermitian.eq, Matrix.mul_assoc Z S (S * Z),
        ← Matrix.mul_assoc S S Z, hSS, Matrix.trace_mul_comm Z (Y * Z), Matrix.mul_assoc, ← sq]
    rw [← htr, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace, Complex.re_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [uQ]; rw [conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcs : |(Y * Z).trace.re| ≤ ‖uP‖ * ‖uQ‖ :=
    hPQ ▸ (Complex.abs_re_le_norm ⟪uP, uQ⟫_ℂ).trans (norm_inner_le_norm uP uQ)
  calc ((Y * Z).trace.re) ^ 2 = |(Y * Z).trace.re| ^ 2 := (sq_abs _).symm
    _ ≤ (‖uP‖ * ‖uQ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = Y.trace.re * (Y * Z ^ 2).trace.re := by rw [mul_pow, hnormP, hnormQ]

/-- Strict monotonicity $\Phi(A) < \Phi(A - \delta I)$ for $\delta > 0$ when $A \succ \delta I$. -/
theorem lowerPotential_lt_lowerPotential_sub {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ)
    (hAδ : (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef) :
    lowerPotential A < lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) := by
  have hdiff : lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A =
      δ * (A⁻¹ * (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹).trace.re := by
    simp only [lowerPotential, ← Complex.sub_re, ← Matrix.trace_sub,
      inv_sub_smul_one_sub_inv hA hAδ, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [mul_pos hδ (re_trace_mul_pos_of_posDef hA.inv hAδ.inv)]

/-- Upper barrier potential $\Psi(B) := \mathrm{Re}\,\mathrm{Tr}(J B^{-1})$ of an operator
$B : \mathrm{Ell2}\,\mathbb{I} \to_L \mathrm{Ell2}\,\mathbb{I}$ relative to $J$. -/
noncomputable def upperPotential {𝕀 : Type*} (J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀) : ℝ :=
  realTrace (J ∘L opInv B)

theorem upperPotential_def {𝕀 : Type*} (J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀) :
    upperPotential J B = realTrace (J ∘L opInv B) := by rfl

private lemma nontrivial_ell2 (𝕀 : Type*) [Nonempty 𝕀] : Nontrivial (Ell2 𝕀) := by
  classical
  let k₀ : 𝕀 := Classical.arbitrary 𝕀
  refine ⟨ell2Basis 𝕀 k₀, 0, fun h ↦ ?_⟩
  have h1 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, (ell2Basis 𝕀).orthonormal.1 k₀]; simp
  have h2 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = 0 := by nth_rw 1 [h]; rw [inner_zero_left]
  exact one_ne_zero (h1.symm.trans h2)

theorem upperPotential_nonneg {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hJ_fin : J.nuclearENorm < ⊤) (hB : IsCoercivePos B) :
    0 ≤ upperPotential J B :=
  (realTrace_comp_nonneg hJ_pos hB.opInv.isPositive hJ_fin).2.2

theorem upperPotential_pos {𝕀 : Type*} [Nonempty 𝕀] {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ : IsTraceClassPosDef J) (hB : IsCoercivePos B) : 0 < upperPotential J B := by
  have := nontrivial_ell2 𝕀; exact realTrace_comp_pos hJ hB.opInv

theorem isPositive_sub_inv_upperPotential {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hJ_fin : J.nuclearENorm < ⊤) (hB : IsCoercivePos B) :
    (B - (((upperPotential J B)⁻¹ : ℝ) : ℂ) • J).IsPositive :=
  isPositive_sub_inv_realTrace_comp_opInv hJ_pos hJ_fin hB

theorem isCoercivePos_add_smul {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hB : IsCoercivePos B) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsCoercivePos (B + (ζ : ℂ) • J) :=
  hB.add_isPositive (hJ_pos.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hζ))

private lemma nuclearENorm_comp_right_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {S : E →L[ℂ] E} (hS : S.nuclearENorm < ⊤)
    (T : E →L[ℂ] E) : (S ∘L T).nuclearENorm < ⊤ := by
  have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ E) S T
  rw [ContinuousLinearMap.id_comp] at h1
  exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hS) eNorm_lt_top)

/-- Resolvent difference identity $B^{-1} - (B + \zeta J)^{-1} = \zeta B^{-1} J (B + \zeta J)^{-1}$
for coercive positive $B$ and positive $J$ with $\zeta \ge 0$. -/
theorem opInv_sub_opInv_add_smul {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hB : IsCoercivePos B) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    opInv B - opInv (B + (ζ : ℂ) • J) =
      (ζ : ℂ) • (opInv B ∘L J ∘L opInv (B + (ζ : ℂ) • J)) := by
  rw [opInv_sub_opInv hB (isCoercivePos_add_smul hJ_pos hB hζ)]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change opInv B (((ζ : ℂ) • J) (opInv (B + (ζ : ℂ) • J) v)) =
    (ζ : ℂ) • opInv B (J (opInv (B + (ζ : ℂ) • J) v))
  rw [smul_apply, map_smul]

/-- Upper potential increment identity and trace comparison for $W = B^{-1}$ and
$X = (B + \zeta J)^{-1}$. -/
theorem upperPotential_sub_upperPotential_add_smul {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hJ_fin : J.nuclearENorm < ⊤) (hB : IsCoercivePos B)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let W := opInv B
    let X := opInv (B + (ζ : ℂ) • J)
    upperPotential J B - upperPotential J (B + (ζ : ℂ) • J) =
        ζ * realTrace (J ∘L W ∘L J ∘L X) ∧
      realTrace (J ∘L (X ∘L J ∘L X)) ≤ realTrace (J ∘L W ∘L J ∘L X) := by
  intro W X
  have hBζ : IsCoercivePos (B + (ζ : ℂ) • J) := isCoercivePos_add_smul hJ_pos hB hζ
  have hW_sub : W - X = (ζ : ℂ) • (W ∘L J ∘L X) := opInv_sub_opInv_add_smul hJ_pos hB hζ
  have hJW_fin : (J ∘L W).nuclearENorm < ⊤ := nuclearENorm_comp_right_lt_top hJ_fin W
  have hJX_fin : (J ∘L X).nuclearENorm < ⊤ := nuclearENorm_comp_right_lt_top hJ_fin X
  have hdiff_op : J ∘L W - J ∘L X = (ζ : ℂ) • (J ∘L W ∘L J ∘L X) := by
    rw [← ContinuousLinearMap.comp_sub, hW_sub, ContinuousLinearMap.comp_smul]
  have hdiff_tr : upperPotential J B - upperPotential J (B + (ζ : ℂ) • J) =
      ζ * realTrace (J ∘L W ∘L J ∘L X) := by
    rw [upperPotential, upperPotential, ← realTrace_sub hJW_fin hJX_fin, hdiff_op,
      realTrace_real_smul]
  refine ⟨hdiff_tr, ?_⟩
  have hW_eq : W = X + (ζ : ℂ) • (W ∘L J ∘L X) := sub_eq_iff_eq_add'.mp hW_sub
  have hexp : J ∘L W ∘L J ∘L X =
      J ∘L (X ∘L J ∘L X) + (ζ : ℂ) • ((J ∘L W ∘L J) ∘L (X ∘L J ∘L X)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change J (W (J (X v))) = J (X (J (X v))) + (ζ : ℂ) • J (W (J (X (J (X v)))))
    conv_lhs => rw [hW_eq]
    rw [add_apply, smul_apply, map_add, map_smul]; rfl
  have hJXJX_fin : (J ∘L (X ∘L J ∘L X)).nuclearENorm < ⊤ :=
    nuclearENorm_comp_right_lt_top hJ_fin (X ∘L J ∘L X)
  have hJWJ_pos : (J ∘L W ∘L J).IsPositive :=
    isPositive_conj_selfAdjoint hJ_pos.isSelfAdjoint hB.opInv.isPositive
  have hJWJ_fin : (J ∘L W ∘L J).nuclearENorm < ⊤ := nuclearENorm_comp_right_lt_top hJW_fin J
  have hXJX_pos : (X ∘L J ∘L X).IsPositive :=
    isPositive_conj_selfAdjoint hBζ.opInv.isSelfAdjoint hJ_pos
  have hrem := realTrace_comp_nonneg hJWJ_pos hXJX_pos hJWJ_fin
  have hsmul_fin : (((ζ : ℂ) • ((J ∘L W ∘L J) ∘L (X ∘L J ∘L X)))).nuclearENorm < ⊤ := by
    have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le
      ((ζ : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀))
      ((J ∘L W ∘L J) ∘L (X ∘L J ∘L X)) (ContinuousLinearMap.id ℂ (Ell2 𝕀))
    have hcomp_eq : ((ζ : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)) ∘L
        (((J ∘L W ∘L J) ∘L (X ∘L J ∘L X)) ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) =
        (ζ : ℂ) • ((J ∘L W ∘L J) ∘L (X ∘L J ∘L X)) := ContinuousLinearMap.ext fun _ ↦ rfl
    rw [hcomp_eq] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hrem.1) (by simp))
  rw [hexp, realTrace_add hJXJX_fin hsmul_fin, realTrace_real_smul]
  exact le_add_of_nonneg_right (mul_nonneg hζ hrem.2.2)

/-- Strict monotonicity $\Psi(B + \zeta J) < \Psi(B)$ for $\zeta > 0$, coercive positive $B$,
and positive-definite trace-class $J$ on a nonempty index type. -/
theorem upperPotential_add_smul_lt {𝕀 : Type*} [Nonempty 𝕀] {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ : IsTraceClassPosDef J) (hB : IsCoercivePos B) {ζ : ℝ} (hζ : 0 < ζ) :
    upperPotential J (B + (ζ : ℂ) • J) < upperPotential J B := by
  have := nontrivial_ell2 𝕀
  let X := opInv (B + (ζ : ℂ) • J)
  have hBζ : IsCoercivePos (B + (ζ : ℂ) • J) := isCoercivePos_add_smul hJ.isPositive hB hζ.le
  have hXJX_pos : (X ∘L J ∘L X).IsPositive :=
    isPositive_conj_selfAdjoint hBζ.opInv.isSelfAdjoint hJ.isPositive
  have hXJX_ne : X ∘L J ∘L X ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Ell2 𝕀)
    have hXv : X v ≠ 0 := fun h0 ↦ hv (by
      rw [← apply_opInv_apply hBζ v, h0, map_zero])
    intro hzero
    have hpos : 0 < (⟪X v, J (X v)⟫_ℂ).re := hJ.re_inner_pos hXv
    have heq : (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re = (⟪X v, J (X v)⟫_ℂ).re := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hBζ.opInv.isSelfAdjoint]
    rw [hzero, zero_apply, inner_zero_right, Complex.zero_re] at heq; linarith
  have htr_pos : 0 < realTrace (J ∘L (X ∘L J ∘L X)) :=
    realTrace_comp_pos_of_ne_zero hJ hXJX_pos hXJX_ne
  obtain ⟨hdiff, hle⟩ :=
    upperPotential_sub_upperPotential_add_smul hJ.isPositive hJ.nuclearENorm_lt_top hB hζ.le
  linarith [mul_pos hζ (htr_pos.trans_le hle)]

/-- Lower verifier
$L_A^\delta(u) := \frac{\mathrm{Re}(u^* Z^2 u)}{\Phi(A - \delta I) - \Phi(A)}
  - \mathrm{Re}(u^* Z u)$,
where $Z = (A - \delta I)^{-1}$. -/
noncomputable def lowerVerifier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (δ : ℝ) (u : ι → ℂ) : ℝ :=
  let Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re /
      (lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A) -
    (star u ⬝ᵥ (Z *ᵥ u)).re

theorem lowerVerifier_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (δ : ℝ) (u : ι → ℂ) :
    lowerVerifier A δ u =
      (star u ⬝ᵥ ((((A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) ^ 2) *ᵥ u)).re /
          (lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A) -
        (star u ⬝ᵥ ((A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ u)).re := by rfl

/-- Upper verifier
$U_B^\zeta(v) := \frac{\mathrm{Re}\langle v, X J X v \rangle}{\Psi(B) - \Psi(B + \zeta J)}
  + \mathrm{Re}\langle v, X v \rangle$,
where $X = (B + \zeta J)^{-1}$. -/
noncomputable def upperVerifier {𝕀 : Type*} (J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀)
    (ζ : ℝ) (v : Ell2 𝕀) : ℝ :=
  let X : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := opInv (B + (ζ : ℂ) • J)
  (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re / (upperPotential J B - upperPotential J (B + (ζ : ℂ) • J)) +
    (⟪v, X v⟫_ℂ).re

theorem upperVerifier_def {𝕀 : Type*} (J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀) (ζ : ℝ) (v : Ell2 𝕀) :
    upperVerifier J B ζ v =
      (⟪v, (opInv (B + (ζ : ℂ) • J) ∘L J ∘L opInv (B + (ζ : ℂ) • J)) v⟫_ℂ).re /
          (upperPotential J B - upperPotential J (B + (ζ : ℂ) • J)) +
        (⟪v, opInv (B + (ζ : ℂ) • J) v⟫_ℂ).re := by rfl

theorem upperVerifier_nonneg_of_isPositive {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hJ_fin : J.nuclearENorm < ⊤) (hB : IsCoercivePos B)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (v : Ell2 𝕀) : 0 ≤ upperVerifier J B ζ v := by
  let X := opInv (B + (ζ : ℂ) • J)
  have hBζ : IsCoercivePos (B + (ζ : ℂ) • J) := isCoercivePos_add_smul hJ_pos hB hζ
  have hX_pos : X.IsPositive := hBζ.opInv.isPositive
  have hXJX_pos : (X ∘L J ∘L X).IsPositive :=
    isPositive_conj_selfAdjoint hBζ.opInv.isSelfAdjoint hJ_pos
  have hnum : 0 ≤ (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using hXJX_pos.re_inner_nonneg_right v
  have hxv : 0 ≤ (⟪v, X v⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using hX_pos.re_inner_nonneg_right v
  obtain ⟨hdiff, -⟩ := upperPotential_sub_upperPotential_add_smul hJ_pos hJ_fin hB hζ
  have hJWJX_nn : 0 ≤ realTrace (J ∘L opInv B ∘L J ∘L X) := by
    have hJWJ_pos : (J ∘L opInv B ∘L J).IsPositive :=
      isPositive_conj_selfAdjoint hJ_pos.isSelfAdjoint hB.opInv.isPositive
    have hJWJ_fin : (J ∘L opInv B ∘L J).nuclearENorm < ⊤ :=
      nuclearENorm_comp_right_lt_top (nuclearENorm_comp_right_lt_top hJ_fin (opInv B)) J
    exact (realTrace_comp_nonneg hJWJ_pos hX_pos hJWJ_fin).2.2
  have hden : 0 ≤ upperPotential J B - upperPotential J (B + (ζ : ℂ) • J) := by
    rw [hdiff]; exact mul_nonneg hζ hJWJX_nn
  exact add_nonneg (div_nonneg hnum hden) hxv

theorem upperVerifier_nonneg {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ : IsTraceClassPosDef J) (hB : IsCoercivePos B) {ζ : ℝ} (hζ : 0 < ζ) (v : Ell2 𝕀) :
    0 ≤ upperVerifier J B ζ v :=
  upperVerifier_nonneg_of_isPositive hJ.isPositive hJ.nuclearENorm_lt_top hB hζ.le v

end PotentialsAndVerifiers

/-! ### Rank-One Barrier Updates -/

section RankOneBarrierUpdates

/-- Sherman–Morrison positive-definiteness and exact lower-potential formula for
$A' = A - \delta I + w u u^*$. -/
theorem lowerPotential_sub_smul_one_add_outerMatrix {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) (u : ι → ℂ) {w δ : ℝ}
    (hw : 0 < w) (hδ_ub : δ < (lowerPotential A)⁻¹) :
    let Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
    (A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u).PosDef ∧
      lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u) =
        lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) -
          (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re / (w⁻¹ + (star u ⬝ᵥ (Z *ᵥ u)).re) := by
  intro Z
  have hAδ : (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
    posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  set α : ℝ := (star u ⬝ᵥ (Z *ᵥ u)).re
  have hα_nn : 0 ≤ α :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hAδ.inv.posSemidef).2 u)).1
  have hden1 : 0 < 1 + w * α := by positivity
  obtain ⟨hpos', hinv'⟩ := matrix_sherman_morrison hAδ u hden1
  refine ⟨hpos', ?_⟩
  have htr_outer : (outerMatrix (Z *ᵥ u)).trace.re = (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re :=
    congrArg Complex.re <| by
      rw [← mul_outerMatrix_self_of_isHermitian hAδ.inv.isHermitian u,
        Matrix.trace_mul_comm (Z * outerMatrix u) Z, ← Matrix.mul_assoc, ← sq,
        trace_mul_outerMatrix]
  have hden2 : w⁻¹ + α ≠ 0 := (add_pos_of_pos_of_nonneg (inv_pos.mpr hw) hα_nn).ne'
  have hscalar : (w / (1 + w * α)) * (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re =
      (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re / (w⁻¹ + α) := by field_simp [hw.ne', hden1.ne', hden2]
  simp only [lowerPotential, hinv', Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹.trace.re -
      (w / (1 + w * α)) * (outerMatrix (Z *ᵥ u)).trace.re =
    (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹.trace.re -
      (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re / (w⁻¹ + α)
  rw [htr_outer, hscalar]

/-- Exact equivalence $\Phi(A - \delta I + w u u^*) \le \Phi(A) \iff w^{-1} \le L_A^\delta(u)$. -/
theorem lowerPotential_sub_smul_one_add_outerMatrix_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) (u : ι → ℂ) {w δ : ℝ}
    (hw : 0 < w) (hδ : 0 < δ) (hδ_ub : δ < (lowerPotential A)⁻¹) :
    lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u) ≤
        lowerPotential A ↔
      w⁻¹ ≤ lowerVerifier A δ u := by
  have hAδ := posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  obtain ⟨-, hform⟩ := lowerPotential_sub_smul_one_add_outerMatrix hA u hw hδ_ub
  set Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  set α : ℝ := (star u ⬝ᵥ (Z *ᵥ u)).re
  set β : ℝ := (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re
  set ΔΦ : ℝ := lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A
  have hΔΦ_pos : 0 < ΔΦ := sub_pos.mpr (lowerPotential_lt_lowerPotential_sub hA hδ hAδ)
  have hα_nn : 0 ≤ α :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hAδ.inv.posSemidef).2 u)).1
  have hden_pos : 0 < w⁻¹ + α := add_pos_of_pos_of_nonneg (inv_pos.mpr hw) hα_nn
  rw [hform, lowerVerifier_def]
  change lowerPotential (A - (δ : ℂ) • 1) - β / (w⁻¹ + α) ≤ lowerPotential A ↔ w⁻¹ ≤ β / ΔΦ - α
  have h1 : lowerPotential (A - (δ : ℂ) • 1) - β / (w⁻¹ + α) ≤ lowerPotential A ↔
      ΔΦ ≤ β / (w⁻¹ + α) := by dsimp [ΔΦ]; constructor <;> intro _ <;> linarith
  have h2 : w⁻¹ ≤ β / ΔΦ - α ↔ w⁻¹ + α ≤ β / ΔΦ := by constructor <;> intro _ <;> linarith
  rw [h1, h2, le_div_iff₀ hden_pos, le_div_iff₀ hΔΦ_pos, mul_comm]

/-- Exact equality characterization
$\Phi(A - \delta I + w u u^*) = \Phi(A) \iff w^{-1} = L_A^\delta(u)$. -/
theorem lowerPotential_sub_smul_one_add_outerMatrix_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) (u : ι → ℂ) {w δ : ℝ}
    (hw : 0 < w) (hδ : 0 < δ) (hδ_ub : δ < (lowerPotential A)⁻¹) :
    lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u) =
        lowerPotential A ↔
      w⁻¹ = lowerVerifier A δ u := by
  have hAδ := posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  obtain ⟨-, hform⟩ := lowerPotential_sub_smul_one_add_outerMatrix hA u hw hδ_ub
  set Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  set α : ℝ := (star u ⬝ᵥ (Z *ᵥ u)).re
  set β : ℝ := (star u ⬝ᵥ ((Z ^ 2) *ᵥ u)).re
  set ΔΦ : ℝ := lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A
  have hΔΦ_pos : 0 < ΔΦ := sub_pos.mpr (lowerPotential_lt_lowerPotential_sub hA hδ hAδ)
  have hα_nn : 0 ≤ α :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hAδ.inv.posSemidef).2 u)).1
  have hden_pos : 0 < w⁻¹ + α := add_pos_of_pos_of_nonneg (inv_pos.mpr hw) hα_nn
  rw [hform, lowerVerifier_def]
  change lowerPotential (A - (δ : ℂ) • 1) - β / (w⁻¹ + α) = lowerPotential A ↔ w⁻¹ = β / ΔΦ - α
  have h1 : lowerPotential (A - (δ : ℂ) • 1) - β / (w⁻¹ + α) = lowerPotential A ↔
      ΔΦ = β / (w⁻¹ + α) := by dsimp [ΔΦ]; constructor <;> intro _ <;> linarith
  have h2 : w⁻¹ = β / ΔΦ - α ↔ w⁻¹ + α = β / ΔΦ := by constructor <;> intro _ <;> linarith
  rw [h1, h2, eq_div_iff hden_pos.ne', eq_div_iff hΔΦ_pos.ne', mul_comm]

/-- Lower barrier rank-one update: if $w^{-1} \le L_A^\delta(u)$ with $0 < w$ and
$0 < \delta < \Phi(A)^{-1}$, then $A' = A - \delta I + w u u^*$ is positive definite with
$\Phi(A') \le \Phi(A)$. -/
theorem lowerPotential_rankOne_update {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {u : ι → ℂ} {w δ : ℝ}
    (hw : 0 < w) (hδ : 0 < δ) (hδ_ub : δ < (lowerPotential A)⁻¹)
    (hL : w⁻¹ ≤ lowerVerifier A δ u) :
    (A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u).PosDef ∧
      lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u) ≤
        lowerPotential A :=
  ⟨(lowerPotential_sub_smul_one_add_outerMatrix hA u hw hδ_ub).1,
    (lowerPotential_sub_smul_one_add_outerMatrix_le_iff hA u hw hδ hδ_ub).mpr hL⟩

/-- Sherman–Morrison coercivity and exact upper-potential trace formula for
$B' = B + \zeta J - w \, \mathrm{rankOne}(v, v)$ when
$\mathrm{Re}\langle v, X v \rangle < w^{-1}$. -/
theorem upperPotential_add_smul_sub_rankOne {𝕀 : Type*} {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ_pos : J.IsPositive) (hJ_fin : J.nuclearENorm < ⊤) (hB : IsCoercivePos B)
    (v : Ell2 𝕀) {w ζ : ℝ} (hw : 0 < w) (hζ : 0 ≤ ζ)
    (hden : (⟪v, opInv (B + (ζ : ℂ) • J) v⟫_ℂ).re < w⁻¹) :
    let X := opInv (B + (ζ : ℂ) • J)
    IsCoercivePos (B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v) ∧
      upperPotential J (B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v) =
        upperPotential J (B + (ζ : ℂ) • J) +
          (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re / (w⁻¹ - (⟪v, X v⟫_ℂ).re) := by
  intro X
  have hBζ : IsCoercivePos (B + (ζ : ℂ) • J) := isCoercivePos_add_smul hJ_pos hB hζ
  set α : ℝ := (⟪v, X v⟫_ℂ).re
  have hsub_pos : 0 < w⁻¹ - α := sub_pos.mpr hden
  have h1w_pos : 0 < 1 + (-w) * α := by
    have hmul := mul_pos hw hsub_pos; rw [mul_sub, mul_inv_cancel₀ hw.ne'] at hmul; linarith
  have hop_eq : B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v =
      B + (ζ : ℂ) • J + ((-w : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ v v :=
    ContinuousLinearMap.ext fun y ↦ by simp [sub_eq_add_neg]
  obtain ⟨hcoerc, hinv⟩ := hilbert_sherman_morrison hBζ v h1w_pos
  rw [← hop_eq] at hcoerc hinv
  refine ⟨hcoerc, ?_⟩
  set c : ℝ := w / (1 - w * α)
  have hinv' : opInv (B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v) =
      X + (c : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v) := by
    rw [hinv]
    have hc_eq : -(-w / (1 + -w * α)) = c := by dsimp [c]; ring
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change X y - ((-w / (1 + -w * α) : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v) y =
      X y + (c : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v) y
    rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg, hc_eq]
  have hJX_fin : (J ∘L X).nuclearENorm < ⊤ := nuclearENorm_comp_right_lt_top hJ_fin X
  have hcomp_add : J ∘L (X + (c : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v)) =
      J ∘L X + (c : ℂ) • (J ∘L InnerProductSpace.rankOne ℂ (X v) (X v)) :=
    ContinuousLinearMap.ext fun y ↦ by
      change J (X y + (c : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v) y) =
        J (X y) + (c : ℂ) • J (InnerProductSpace.rankOne ℂ (X v) (X v) y)
      rw [map_add, map_smul]
  have hinner_eq : (⟪X v, J (X v)⟫_ℂ).re = (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re := by
    change (⟪X v, J (X v)⟫_ℂ).re = (⟪v, X (J (X v))⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hBζ.opInv.isSelfAdjoint]
  have hscalar : c * (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re =
      (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re / (w⁻¹ - α) := by
    have h1 : 1 - w * α ≠ 0 := by linarith
    dsimp [c]; field_simp [hw.ne', h1, hsub_pos.ne']
  have hJR_fin' :
      ((c : ℂ) • (J ∘L InnerProductSpace.rankOne ℂ (X v) (X v))).nuclearENorm < ⊤ := by
    have heq : (c : ℂ) • (J ∘L InnerProductSpace.rankOne ℂ (X v) (X v)) =
        J ∘L ((c : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v)) :=
      ContinuousLinearMap.ext fun y ↦ by
        change (c : ℂ) • J (InnerProductSpace.rankOne ℂ (X v) (X v) y) =
          J ((c : ℂ) • InnerProductSpace.rankOne ℂ (X v) (X v) y)
        rw [map_smul]
    rw [heq]; exact nuclearENorm_comp_right_lt_top hJ_fin _
  rw [upperPotential, hinv', hcomp_add, realTrace_add hJX_fin hJR_fin',
    realTrace_real_smul, realTrace_comp_rankOne, hinner_eq, hscalar]; rfl

/-- Upper barrier rank-one update: if $U_B^\zeta(v) \le w^{-1}$ with $0 < w$ and $0 < \zeta$, then
$B' = B + \zeta J - w \, \mathrm{rankOne}(v, v)$ is coercive positive with $\Psi(B') \le \Psi(B)$
and satisfies the exact Sherman–Morrison trace formula. -/
theorem upperPotential_rankOne_update {𝕀 : Type*} [Nonempty 𝕀] {J B : Ell2 𝕀 →L[ℂ] Ell2 𝕀}
    (hJ : IsTraceClassPosDef J) (hB : IsCoercivePos B) {v : Ell2 𝕀} {w ζ : ℝ}
    (hw : 0 < w) (hζ : 0 < ζ) (hU : upperVerifier J B ζ v ≤ w⁻¹) :
    let X := opInv (B + (ζ : ℂ) • J)
    IsCoercivePos (B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v) ∧
      upperPotential J (B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v) =
        upperPotential J (B + (ζ : ℂ) • J) +
          (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re / (w⁻¹ - (⟪v, X v⟫_ℂ).re) ∧
      upperPotential J (B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v) ≤
        upperPotential J B := by
  intro X
  have hBζ : IsCoercivePos (B + (ζ : ℂ) • J) := isCoercivePos_add_smul hJ.isPositive hB hζ.le
  set α : ℝ := (⟪v, X v⟫_ℂ).re
  set β : ℝ := (⟪v, (X ∘L J ∘L X) v⟫_ℂ).re
  set ΔΨ : ℝ := upperPotential J B - upperPotential J (B + (ζ : ℂ) • J)
  have hΔΨ_pos : 0 < ΔΨ := sub_pos.mpr (upperPotential_add_smul_lt hJ hB hζ)
  have hinner_eq : β = (⟪X v, J (X v)⟫_ℂ).re := by
    change (⟪v, X (J (X v))⟫_ℂ).re = (⟪X v, J (X v)⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hBζ.opInv.isSelfAdjoint]
  have hden : α < w⁻¹ := by
    by_cases hXv : X v = 0
    · have hα0 : α = 0 := by dsimp [α]; rw [hXv, inner_zero_right, Complex.zero_re]
      linarith [inv_pos.mpr hw]
    · have hdiv_pos : 0 < β / ΔΨ := div_pos (hinner_eq ▸ hJ.re_inner_pos hXv) hΔΨ_pos
      have hU' : β / ΔΨ + α ≤ w⁻¹ := hU
      linarith
  obtain ⟨hcoerc, hform⟩ :=
    upperPotential_add_smul_sub_rankOne hJ.isPositive hJ.nuclearENorm_lt_top hB v hw hζ.le hden
  refine ⟨hcoerc, hform, ?_⟩
  have hU' : β / ΔΨ ≤ w⁻¹ - α := by have : β / ΔΨ + α ≤ w⁻¹ := hU; linarith
  have hmul : β ≤ ΔΨ * (w⁻¹ - α) := by have := (div_le_iff₀ hΔΨ_pos).mp hU'; linarith
  have hdiv_le : β / (w⁻¹ - α) ≤ upperPotential J B - upperPotential J (B + (ζ : ℂ) • J) :=
    (div_le_iff₀ (sub_pos.mpr hden)).mpr hmul
  rw [hform]
  change upperPotential J (B + (ζ : ℂ) • J) + β / (w⁻¹ - α) ≤ upperPotential J B
  linarith

end RankOneBarrierUpdates

/-! ### Lemma 18: Verifier Expectation Bounds and Positive-Measure Selection -/

section VerifierExpectations

/-- Lower verifier expectation bound (Lemma 18, lower half):
$\delta^{-1} - \Phi(A) < \int_D L_A^\delta(a(x)) \, d\mu(x)$. -/
theorem sub_lowerPotential_lt_integral_lowerVerifier {D ι : Type*} [MeasurableSpace D]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] {μ : Measure D} {a : ι → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1) {A : Matrix ι ι ℂ}
    (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) (hδ_ub : δ < (lowerPotential A)⁻¹) :
    Integrable (fun x ↦ lowerVerifier A δ (fun j ↦ a j x)) μ ∧
      δ⁻¹ - lowerPotential A < ∫ x, lowerVerifier A δ (fun j ↦ a j x) ∂μ := by
  have hAδ := posDef_sub_smul_one_of_lt_inv_lowerPotential hA hδ_ub
  set Y : Matrix ι ι ℂ := A⁻¹
  set Z : Matrix ι ι ℂ := (A - (δ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹
  set ΔΦ : ℝ := lowerPotential (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)) - lowerPotential A
  have hΔΦ_pos : 0 < ΔΦ := sub_pos.mpr (lowerPotential_lt_lowerPotential_sub hA hδ hAδ)
  have hZY_diff : Z - Y = (δ : ℂ) • (Y * Z) := inv_sub_smul_one_sub_inv hA hAδ
  have hΔΦ_eq : ΔΦ = δ * (Y * Z).trace.re := by
    change Z.trace.re - Y.trace.re = δ * (Y * Z).trace.re
    rw [← Complex.sub_re, ← Matrix.trace_sub, hZY_diff, Matrix.trace_smul, smul_eq_mul]; simp
  have hZ2_eq : Z ^ 2 = Y * Z + (δ : ℂ) • (Y * Z ^ 2) := inv_sub_smul_one_sq hA hAδ
  have hcs := sq_re_trace_mul_le_mul_sq hA.inv hAδ.inv.isHermitian
  have htr_cs : Z.trace.re * (Y * Z).trace.re ≤ Y.trace.re * (Z ^ 2).trace.re := by
    have hZ_re : Z.trace.re = Y.trace.re + δ * (Y * Z).trace.re := by
      simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re]
        using congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) (sub_eq_iff_eq_add'.mp hZY_diff)
    have hZ2_re : (Z ^ 2).trace.re = (Y * Z).trace.re + δ * (Y * Z ^ 2).trace.re := by
      simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re]
        using congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) hZ2_eq
    have hcsδ := mul_le_mul_of_nonneg_left hcs hδ.le
    have hid : Y.trace.re * (Z ^ 2).trace.re - Z.trace.re * (Y * Z).trace.re =
        δ * (Y.trace.re * (Y * Z ^ 2).trace.re) - δ * ((Y * Z).trace.re) ^ 2 := by
      rw [hZ_re, hZ2_re]; ring
    linarith
  have hint_Z2 := integrable_re_dotProduct_mulVec ha (Z ^ 2)
  have hint_Z := integrable_re_dotProduct_mulVec ha Z
  have hint_L : Integrable (fun x ↦ lowerVerifier A δ (fun j ↦ a j x)) μ :=
    ((hint_Z2.const_mul ΔΦ⁻¹).sub hint_Z).congr
      (.of_forall fun x ↦ by simp only [Pi.sub_apply, lowerVerifier_def, div_eq_inv_mul]; rfl)
  refine ⟨hint_L, ?_⟩
  have h_int_Z2 :
      (∫ x, (star (fun j ↦ a j x) ⬝ᵥ ((Z ^ 2) *ᵥ fun j ↦ a j x)).re ∂μ) = (Z ^ 2).trace.re := by
    rw [integral_re_dotProduct_mulVec_eq_trace ha (Z ^ 2), hI, Matrix.one_mul]
  have h_int_Z :
      (∫ x, (star (fun j ↦ a j x) ⬝ᵥ (Z *ᵥ fun j ↦ a j x)).re ∂μ) = Z.trace.re := by
    rw [integral_re_dotProduct_mulVec_eq_trace ha Z, hI, Matrix.one_mul]
  have h_int_L :
      ∫ x, lowerVerifier A δ (fun j ↦ a j x) ∂μ = (Z ^ 2).trace.re / ΔΦ - Z.trace.re := by
    simp_rw [lowerVerifier_def, div_eq_inv_mul]
    rw [integral_sub (hint_Z2.const_mul ΔΦ⁻¹) hint_Z, integral_const_mul, h_int_Z2, h_int_Z,
      mul_comm]
  have hY_pos_tr : 0 < Y.trace.re := lowerPotential_pos hA
  have hZ_gt_Y : Y.trace.re < Z.trace.re := lowerPotential_lt_lowerPotential_sub hA hδ hAδ
  have h_bound1 :
      (Z.trace.re / Y.trace.re) * (δ⁻¹ - Y.trace.re) ≤ (Z ^ 2).trace.re / ΔΦ - Z.trace.re := by
    have hmul : (Z.trace.re * δ⁻¹ - Z.trace.re * Y.trace.re) * ΔΦ ≤
        ((Z ^ 2).trace.re - Z.trace.re * ΔΦ) * Y.trace.re := by
      rw [hΔΦ_eq]
      have h1 : (Z.trace.re * δ⁻¹ - Z.trace.re * Y.trace.re) * (δ * (Y * Z).trace.re) =
          Z.trace.re * (Y * Z).trace.re - δ * Z.trace.re * Y.trace.re * (Y * Z).trace.re := by
        field_simp [hδ.ne']
      have h2 : ((Z ^ 2).trace.re - Z.trace.re * (δ * (Y * Z).trace.re)) * Y.trace.re =
          Y.trace.re * (Z ^ 2).trace.re - δ * Z.trace.re * Y.trace.re * (Y * Z).trace.re := by ring
      linarith
    calc (Z.trace.re / Y.trace.re) * (δ⁻¹ - Y.trace.re)
        = (Z.trace.re * δ⁻¹ - Z.trace.re * Y.trace.re) / Y.trace.re := by
            field_simp [hY_pos_tr.ne']
      _ ≤ ((Z ^ 2).trace.re - Z.trace.re * ΔΦ) / ΔΦ :=
          (div_le_div_iff₀ hY_pos_tr hΔΦ_pos).mpr (by simpa [mul_comm] using hmul)
      _ = (Z ^ 2).trace.re / ΔΦ - Z.trace.re := by field_simp [hΔΦ_pos.ne']
  have h_bound2 : δ⁻¹ - Y.trace.re < (Z.trace.re / Y.trace.re) * (δ⁻¹ - Y.trace.re) := by
    have h1lt : 1 < Z.trace.re / Y.trace.re := (one_lt_div hY_pos_tr).mpr hZ_gt_Y
    have hpos_rhs : 0 < δ⁻¹ - Y.trace.re :=
      sub_pos.mpr ((lt_inv_comm₀ hδ hY_pos_tr).mp hδ_ub)
    nlinarith
  rw [h_int_L]; exact h_bound2.trans_le h_bound1

/-- Upper verifier expectation bound (Lemma 18, upper half):
$\int_D U_B^\zeta(b(x)) \, d\mu(x) < \zeta^{-1} + \Psi(B)$. -/
theorem integral_upperVerifier_lt_add_upperPotential {D 𝕀 : Type*} [MeasurableSpace D]
    [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {B : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hB : IsCoercivePos B)
    {ζ : ℝ} (hζ : 0 < ζ) :
    Integrable (fun x ↦ upperVerifier (gramOperator μ b) B ζ (evalEll2 b x)) μ ∧
      (∫ x, upperVerifier (gramOperator μ b) B ζ (evalEll2 b x) ∂μ) <
        ζ⁻¹ + upperPotential (gramOperator μ b) B := by
  set J := gramOperator μ b
  set W := opInv B
  set X := opInv (B + (ζ : ℂ) • J)
  set ΔΨ := upperPotential J B - upperPotential J (B + (ζ : ℂ) • J)
  have hΔΨ_pos : 0 < ΔΨ := sub_pos.mpr (upperPotential_add_smul_lt hJ hB hζ)
  obtain ⟨hΔΨ_eq, htr_le⟩ :=
    upperPotential_sub_upperPotential_add_smul hJ.isPositive hJ.nuclearENorm_lt_top hB hζ.le
  obtain ⟨hint_XJX, heq_XJX⟩ := integral_re_inner_gramOperator_eq_realTrace hb hsum (X ∘L J ∘L X)
  obtain ⟨hint_X, heq_X⟩ := integral_re_inner_gramOperator_eq_realTrace hb hsum X
  have hint_U : Integrable (fun x ↦ upperVerifier J B ζ (evalEll2 b x)) μ :=
    ((hint_XJX.const_mul ΔΨ⁻¹).add hint_X).congr
      (.of_forall fun x ↦ by simp only [Pi.add_apply, upperVerifier_def, div_eq_inv_mul]; rfl)
  refine ⟨hint_U, ?_⟩
  have h_int_U : ∫ x, upperVerifier J B ζ (evalEll2 b x) ∂μ =
      realTrace (J ∘L (X ∘L J ∘L X)) / ΔΨ + realTrace (J ∘L X) := by
    simp_rw [upperVerifier_def, div_eq_inv_mul]
    rw [integral_add (hint_XJX.const_mul ΔΨ⁻¹) hint_X, integral_const_mul, heq_XJX, heq_X,
      mul_comm]
  have h_ratio_le : realTrace (J ∘L (X ∘L J ∘L X)) / ΔΨ ≤ ζ⁻¹ := by
    have hmul : realTrace (J ∘L (X ∘L J ∘L X)) * ζ ≤ ΔΨ := by
      have h1 : ΔΨ = ζ * realTrace (J ∘L W ∘L J ∘L X) := hΔΨ_eq; nlinarith
    rw [div_le_iff₀ hΔΨ_pos]
    calc realTrace (J ∘L (X ∘L J ∘L X))
        = (realTrace (J ∘L (X ∘L J ∘L X)) * ζ) * ζ⁻¹ := by field_simp [hζ.ne']
      _ ≤ ΔΨ * ζ⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr hζ).le
      _ = ζ⁻¹ * ΔΨ := mul_comm _ _
  have h_lt : realTrace (J ∘L X) < upperPotential J B := upperPotential_add_smul_lt hJ hB hζ
  rw [h_int_U]; linarith

/-- Positive-measure selection for Lemma 18: if $\zeta^{-1} + \Psi(B) \le \delta^{-1} - \Phi(A)$,
then the set where $U_B^\zeta(b(x)) \le L_A^\delta(a(x))$ and $b(x) \in \ell_2(\mathbb{I})$
has positive measure. -/
theorem measure_upperVerifier_le_lowerVerifier_pos {D ι 𝕀 : Type*} [MeasurableSpace D]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {A : Matrix ι ι ℂ} (hA : A.PosDef)
    {B : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hB : IsCoercivePos B) {δ ζ : ℝ} (hδ : 0 < δ)
    (hδ_ub : δ < (lowerPotential A)⁻¹) (hζ : 0 < ζ)
    (hgap : ζ⁻¹ + upperPotential (gramOperator μ b) B ≤ δ⁻¹ - lowerPotential A) :
    0 < μ {x : D | Memℓp (fun k ↦ b k x) 2 ∧
        upperVerifier (gramOperator μ b) B ζ (evalEll2 b x) ≤
          lowerVerifier A δ (fun j ↦ a j x)} := by
  set J := gramOperator μ b
  set L : D → ℝ := fun x ↦ lowerVerifier A δ (fun j ↦ a j x)
  set U : D → ℝ := fun x ↦ upperVerifier J B ζ (evalEll2 b x)
  obtain ⟨hint_L, hlt_L⟩ := sub_lowerPotential_lt_integral_lowerVerifier ha hI hA hδ hδ_ub
  obtain ⟨hint_U, hlt_U⟩ := integral_upperVerifier_lt_add_upperPotential hb hsum hJ hB hζ
  obtain ⟨hae_mem, -, -⟩ := ae_memℓp_and_integral_norm_sq_evalEll2 hb hsum
  by_contra! hle0
  have hae_not : ∀ᵐ x ∂μ, ¬ (Memℓp (fun k ↦ b k x) 2 ∧ U x ≤ L x) := by
    rw [ae_iff]; simpa [not_not] using nonpos_iff_eq_zero.mp hle0
  have hae_le : ∀ᵐ x ∂μ, L x ≤ U x := by
    filter_upwards [hae_mem, hae_not] with x hx_mem hx_not
    by_contra! hgt; exact hx_not ⟨hx_mem, hgt.le⟩
  linarith [integral_mono_ae hint_L hint_U hae_le]

/-- Any step `(x, w)` satisfying $0 < w$ and $U_B^\zeta(b(x)) \le w^{-1} \le L_A^\delta(a(x))$
preserves positive definiteness of $A'$, coercivity of $B'$, and the gap invariant
$\zeta^{-1} + \Psi(B') \le \delta^{-1} - \Phi(A')$. -/
theorem verifier_step_preserves_potentials {ι 𝕀 : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Nonempty 𝕀] {J : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hJ : IsTraceClassPosDef J)
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {B : Ell2 𝕀 →L[ℂ] Ell2 𝕀} (hB : IsCoercivePos B)
    {u : ι → ℂ} {v : Ell2 𝕀} {w δ ζ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hδ_ub : δ < (lowerPotential A)⁻¹) (hζ : 0 < ζ)
    (hgap : ζ⁻¹ + upperPotential J B ≤ δ⁻¹ - lowerPotential A)
    (hU : upperVerifier J B ζ v ≤ w⁻¹) (hL : w⁻¹ ≤ lowerVerifier A δ u) :
    let A' := A - (δ : ℂ) • (1 : Matrix ι ι ℂ) + (w : ℂ) • outerMatrix u
    let B' := B + (ζ : ℂ) • J - (w : ℂ) • InnerProductSpace.rankOne ℂ v v
    A'.PosDef ∧ IsCoercivePos B' ∧
      lowerPotential A' ≤ lowerPotential A ∧ upperPotential J B' ≤ upperPotential J B ∧
      ζ⁻¹ + upperPotential J B' ≤ δ⁻¹ - lowerPotential A' := by
  obtain ⟨hA', hΦ⟩ := lowerPotential_rankOne_update hA hw hδ hδ_ub hL
  obtain ⟨hB', -, hΨ⟩ := upperPotential_rankOne_update hJ hB hw hζ hU
  exact ⟨hA', hB', hΦ, hΨ, by linarith⟩

end VerifierExpectations

/-! ### Theorem 3, Equal-Weight Lower Discretization, and BSS / BDM Specializations -/

section MainTheorems

private lemma sqrt_pred_div_lt_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    √(((m : ℝ) - 1) / n) < 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hm hmn)
  have hlt1 : ((m : ℝ) - 1) / n < 1 ^ 2 := by
    rw [one_pow, div_lt_one hn_pos]
    have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  exact (Real.sqrt_lt' one_pos).mpr hlt1

private lemma exists_memℓp_pos_and_le_of_integral {D 𝕀 : Type*} [MeasurableSpace D]
    [Countable 𝕀] {μ : Measure D} {b : 𝕀 → D → ℂ} (hb : ∀ k, MemLp (b k) 2 μ)
    (hsum : Summable fun k ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) {U L : D → ℝ}
    (hU_nn : ∀ x, 0 ≤ U x) (hU_int : Integrable U μ) (hL_int : Integrable L μ)
    (h_cond : ∫ x, U x ∂μ < ∫ x, L x ∂μ ∨
      ((∀ x, 0 ≤ L x) ∧ 0 < ∫ x, L x ∂μ ∧ ∫ x, U x ∂μ ≤ ∫ x, L x ∂μ)) :
    ∃ x : D, Memℓp (fun k ↦ b k x) 2 ∧ 0 < L x ∧ U x ≤ L x := by
  obtain ⟨hae_mem, -, -⟩ := ae_memℓp_and_integral_norm_sq_evalEll2 hb hsum
  by_contra! hall
  have hae : ∀ᵐ x ∂μ, 0 < L x → L x < U x := by
    filter_upwards [hae_mem] with x hx_mem hx_pos; exact hall x hx_mem hx_pos
  have hae_le : ∀ᵐ x ∂μ, L x ≤ U x := by
    filter_upwards [hae] with x hx
    by_cases hpos : 0 < L x
    · exact (hx hpos).le
    · linarith [hU_nn x]
  rcases h_cond with hlt | ⟨hL_nn, hL_pos, hUL⟩
  · linarith [integral_mono_ae hL_int hU_int hae_le]
  · have hdiff_nn : 0 ≤ᵐ[μ] fun x ↦ U x - L x := hae_le.mono fun x hx ↦ sub_nonneg.mpr hx
    have hint_diff : ∫ x, (U x - L x) ∂μ = 0 :=
      le_antisymm (by rw [integral_sub hU_int hL_int]; linarith) (integral_nonneg_of_ae hdiff_nn)
    have hae_eq : ∀ᵐ x ∂μ, U x - L x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hU_int.sub hL_int)).mp hint_diff
    have hae_L0 : ∀ᵐ x ∂μ, L x = 0 := by
      filter_upwards [hae, hae_eq] with x hx h0
      by_cases hpos : 0 < L x
      · linarith [hx hpos]
      · exact le_antisymm (not_lt.mp hpos) (hL_nn x)
    linarith [integral_eq_zero_of_ae hae_L0]

private lemma memLp_finset_sum_local {D ι : Type*} [MeasurableSpace D] {μ : Measure D}
    (s : Finset ι) {f : ι → D → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma spectralSparsification_step_orthonormal {D ι 𝕀 : Type*} [MeasurableSpace D]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D}
    {a : ι → D → ℂ} {b : 𝕀 → D → ℂ} (ha : ∀ j, MemLp (a j) 2 μ) (hI : gramMatrix μ a = 1)
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {n : ℕ} (hn : Fintype.card ι ≤ n) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun k ↦ b k (x i)) 2) ∧
      (1 - √(((Fintype.card ι : ℝ) - 1) / n)) ^ 2 ≤ minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) / n)) ^ 2 *
          opMaxEigenvalue (gramOperator μ b) ∧
      (realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) < 1 + 1 / (n : ℝ) →
        ∀ i, 0 < ‖evalEll2 b (x i)‖ →
          w i = realTrace (gramOperator μ b) / ((n : ℝ) * ‖evalEll2 b (x i)‖ ^ 2)) := by
  classical
  set m : ℕ := Fintype.card ι
  set J : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := gramOperator μ b
  set T : ℝ := realTrace J
  set lmax : ℝ := opMaxEigenvalue J
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hn_pos_nat : 1 ≤ n := hm_pos.trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hlmax_pos : 0 < lmax := by
    have := nontrivial_ell2 𝕀
    have htr_pos : 0 < T := by
      have h1 := realTrace_comp_pos_of_ne_zero hJ ContinuousLinearMap.isPositive_one one_ne_zero
      change 0 < realTrace (J ∘L ContinuousLinearMap.id ℂ (Ell2 𝕀)) at h1
      simpa [T] using h1
    by_contra! hle
    have hle' : ‖J‖ ≤ 0 := by simpa [lmax, opMaxEigenvalue_def] using hle
    have hJ0 : J = 0 := norm_eq_zero.mp (le_antisymm hle' (norm_nonneg J))
    have hT0 : T = 0 := by simp [T, hJ0]
    linarith
  have hT_ge_lmax : lmax ≤ T :=
    opMaxEigenvalue_le_realTrace_of_isPositive hJ.isPositive hJ.nuclearENorm_lt_top
  have hT_pos : 0 < T := hlmax_pos.trans_le hT_ge_lmax
  set M : ℝ := T / lmax
  set r : ℝ := √(((m : ℝ) - 1) / n)
  set s : ℝ := √((M - 1) / n)
  have hr_lt_1 : r < 1 := sqrt_pred_div_lt_one hm_pos hn
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  set δ : ℝ := (1 - r) / n
  set ζ : ℝ := (1 + s) / n
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr_lt_1) hn_pos
  have hζ_pos : 0 < ζ := div_pos (by linarith) hn_pos
  set A₀ : Matrix ι ι ℂ := ((δ * (m : ℝ) / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  set B₀ : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ((ζ * T / s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)
  let j₀ : ι := Classical.arbitrary ι
  have hA₀_spec (hm_gt : 1 < m) :
      0 < r ∧ A₀.PosDef ∧ lowerPotential A₀ = r / δ ∧ δ⁻¹ - lowerPotential A₀ = (n : ℝ) := by
    have hm_gt_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hm_gt_real) hn_pos)
    have hc_pos : 0 < δ * (m : ℝ) / r := div_pos (mul_pos hδ_pos (by positivity)) hr_pos
    have hA₀_pos : A₀.PosDef := Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hc_pos)
    have hA₀_inv : A₀⁻¹ = (((δ * (m : ℝ) / r : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
    have hΦ : lowerPotential A₀ = r / δ := by
      rw [lowerPotential, hA₀_inv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have hcard : ((Fintype.card ι : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
      change ((((δ * (m : ℝ) / r : ℝ)⁻¹ : ℝ) : ℂ) * ((Fintype.card ι : ℕ) : ℂ)).re = r / δ
      rw [hcard, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp [hδ_pos.ne', hr_pos.ne', hm0]
    have hgap : δ⁻¹ - lowerPotential A₀ = n := by
      rw [hΦ]; have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt_1).ne'
      dsimp [δ]; field_simp [h1r, hn_pos.ne']
    exact ⟨hr_pos, hA₀_pos, hΦ, hgap⟩
  have hB₀_spec (hs_pos : 0 < s) :
      IsCoercivePos B₀ ∧ upperPotential J B₀ = s / ζ ∧ ζ⁻¹ + upperPotential J B₀ = (n : ℝ) := by
    have hc_pos : 0 < ζ * T / s := div_pos (mul_pos hζ_pos hT_pos) hs_pos
    have hSA : IsSelfAdjoint B₀ :=
      IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))
    have hcoerc : IsCoercivePos B₀ := by
      rw [isCoercivePos_def]
      refine ⟨hSA, ζ * T / s, hc_pos, fun v ↦ ?_⟩
      change (ζ * T / s) * ‖v‖ ^ 2 ≤ (⟪v, ((ζ * T / s : ℝ) : ℂ) • v⟫_ℂ).re
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simp [← Complex.ofReal_pow]
    have hopInv : opInv B₀ = (((ζ * T / s : ℝ)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) := by
      let idE : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := ContinuousLinearMap.id ℂ (Ell2 𝕀)
      have h1 : B₀ ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE) = idE := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [B₀, idE, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_smul]
      calc opInv B₀
          = opInv B₀ ∘L (B₀ ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE)) := by
              rw [h1, ContinuousLinearMap.comp_id]
        _ = (opInv B₀ ∘L B₀) ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE) :=
              (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = (((ζ * T / s)⁻¹ : ℝ) : ℂ) • idE := by
              rw [opInv_comp hcoerc, ContinuousLinearMap.id_comp]
    have hΨ : upperPotential J B₀ = s / ζ := by
      rw [upperPotential, hopInv]
      have hcomp : J ∘L ((((ζ * T / s)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)) =
          (((ζ * T / s)⁻¹ : ℝ) : ℂ) • J := ContinuousLinearMap.ext fun v ↦ by simp
      rw [hcomp, realTrace_real_smul]
      change (ζ * T / s)⁻¹ * T = s / ζ; field_simp [hζ_pos.ne', hs_pos.ne', hT_pos.ne']
    have hgap : ζ⁻¹ + upperPotential J B₀ = n := by
      rw [hΨ]; have h1s : 1 + s ≠ 0 := by linarith
      dsimp [ζ]; field_simp [h1s, hn_pos.ne']
    exact ⟨hcoerc, hΨ, hgap⟩
  let LowInv (k : ℕ) (x : Fin k → D) (w : Fin k → ℝ) : Prop :=
    if 1 < m then
      let Ak := A₀ - ((k : ℝ) * δ : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w
      Ak.PosDef ∧ lowerPotential Ak ≤ r / δ
    else ∀ i : Fin k, (n : ℝ)⁻¹ ≤ w i * ‖a j₀ (x i)‖ ^ 2
  let UpInv (k : ℕ) (x : Fin k → D) (w : Fin k → ℝ) : Prop :=
    if 1 + 1 / (n : ℝ) ≤ M then
      let Bk := B₀ + ((k : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w
      IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ
    else ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / n ∧
      (0 < ‖evalEll2 b (x i)‖ → w i = T / ((n : ℝ) * ‖evalEll2 b (x i)‖ ^ 2))
  have hs_of_M_ge (hM_ge : 1 + 1 / (n : ℝ) ≤ M) : (n : ℝ)⁻¹ ≤ s ∧ 0 < s := by
    have hge : (n : ℝ)⁻¹ ≤ s := by
      rw [show (n : ℝ)⁻¹ = √((n : ℝ)⁻¹ ^ 2) from (Real.sqrt_sq (inv_pos.mpr hn_pos).le).symm]
      refine Real.sqrt_le_sqrt ?_; rw [sq, div_eq_mul_inv]
      have h1 : (n : ℝ)⁻¹ ≤ M - 1 := by linarith [show 1 / (n : ℝ) = (n : ℝ)⁻¹ from one_div _]
      exact mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hn_pos).le
    exact ⟨hge, (inv_pos.mpr hn_pos).trans_le hge⟩
  have h_ind : ∀ k : ℕ, ∃ (x : Fin k → D) (w : Fin k → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun j ↦ b j (x i)) 2) ∧ LowInv k x w ∧ UpInv k x w := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
      · dsimp [LowInv]; split_ifs with hm_gt
        · obtain ⟨-, hA₀_pos, hΦ₀, -⟩ := hA₀_spec hm_gt
          simp only [Nat.cast_zero, zero_mul, zero_smul, sub_zero, discreteGramMatrix_def,
            Fin.sum_univ_zero, add_zero]
          exact ⟨hA₀_pos, hΦ₀.le⟩
        · exact fun i ↦ i.elim0
      · dsimp [UpInv]; split_ifs with hM_ge
        · obtain ⟨hB₀_c, hΨ₀, -⟩ := hB₀_spec (hs_of_M_ge hM_ge).2
          simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, discreteGramOperator_def,
            Fin.sum_univ_zero, sub_zero]
          exact ⟨hB₀_c, hΨ₀.le⟩
        · exact fun i ↦ i.elim0
    | succ k ih =>
      obtain ⟨x, w, hw, hmem, hLow, hUp⟩ := ih
      set Ak := A₀ - ((k : ℝ) * δ : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w
      set Bk := B₀ + ((k : ℝ) * ζ : ℂ) • J - discreteGramOperator b x w
      let L : D → ℝ := if 1 < m then fun y ↦ lowerVerifier Ak δ (fun j ↦ a j y)
        else fun y ↦ (n : ℝ) * ‖a j₀ y‖ ^ 2
      let U : D → ℝ := if 1 + 1 / (n : ℝ) ≤ M then fun y ↦ upperVerifier J Bk ζ (evalEll2 b y)
        else fun y ↦ ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2
      have hL_props : Integrable L μ ∧ ((1 < m → (n : ℝ) < ∫ y, L y ∂μ) ∧
            (¬ 1 < m → (∀ y, 0 ≤ L y) ∧ ∫ y, L y ∂μ = (n : ℝ))) := by
        by_cases hm_gt : 1 < m
        · obtain ⟨hr_pos, -, -, hgap_A₀⟩ := hA₀_spec hm_gt
          have hLow' : Ak.PosDef ∧ lowerPotential Ak ≤ r / δ := by
            simpa only [LowInv, ite_eq_left hm_gt] using hLow
          have hδ_ub : δ < (lowerPotential Ak)⁻¹ := by
            have hle1 : δ / r ≤ (lowerPotential Ak)⁻¹ := by
              rw [← inv_div r δ]
              exact (inv_le_inv₀ (div_pos hr_pos hδ_pos) (lowerPotential_pos hLow'.1)).mpr hLow'.2
            exact ((lt_div_iff₀ hr_pos).mpr (by nlinarith)).trans_le hle1
          obtain ⟨hint_L, hlt_L⟩ :=
            sub_lowerPotential_lt_integral_lowerVerifier ha hI hLow'.1 hδ_pos hδ_ub
          have hL_eq : L = fun y ↦ lowerVerifier Ak δ (fun j ↦ a j y) := by
            ext y; dsimp [L]; rw [ite_eq_left hm_gt]
          rw [hL_eq]; refine ⟨hint_L, fun _ ↦ ?_, fun hc ↦ (hc hm_gt).elim⟩
          obtain ⟨-, -, hΦ₀, hgap₀⟩ := hA₀_spec hm_gt; linarith [hLow'.2]
        · have hL_eq : L = fun y ↦ (n : ℝ) * ‖a j₀ y‖ ^ 2 := by
            ext y; dsimp [L]; rw [ite_eq_right hm_gt]
          rw [hL_eq]
          have hint_a : Integrable (fun y ↦ ‖a j₀ y‖ ^ 2) μ :=
            (ha j₀).integrable_norm_pow two_ne_zero
          have hint_a_eq : ∫ y, ‖a j₀ y‖ ^ 2 ∂μ = 1 := by
            have h1 := congrArg (fun M : Matrix ι ι ℂ ↦ (M j₀ j₀).re) hI
            simp only [gramMatrix_apply, Matrix.one_apply_eq, Complex.one_re] at h1
            have hfun : (fun y ↦ (a j₀ y * star (a j₀ y)).re) = fun y ↦ ‖a j₀ y‖ ^ 2 := by
              ext y; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_re]
            change ∫ y, ‖a j₀ y‖ ^ 2 ∂μ = 1; rw [← hfun]
            simpa [RCLike.re_eq_complex_re] using
              (integral_re ((ha j₀).integrable_mul (ha j₀).star)).trans h1
          refine ⟨hint_a.const_mul _, fun hc ↦ (hm_gt hc).elim, fun _ ↦ ⟨fun _ ↦ by positivity, ?_⟩⟩
          rw [integral_const_mul, hint_a_eq, mul_one]
      have hU_props : (∀ y, 0 ≤ U y) ∧ Integrable U μ ∧
          ((1 + 1 / (n : ℝ) ≤ M → ∫ y, U y ∂μ < (n : ℝ)) ∧
            (¬ (1 + 1 / (n : ℝ) ≤ M) → ∫ y, U y ∂μ = (n : ℝ))) := by
        by_cases hM_ge : 1 + 1 / (n : ℝ) ≤ M
        · obtain ⟨-, hs_pos⟩ := hs_of_M_ge hM_ge
          obtain ⟨-, hΨ₀, hgap_B₀⟩ := hB₀_spec hs_pos
          have hUp' : IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ := by
            simpa only [UpInv, ite_eq_left hM_ge] using hUp
          obtain ⟨hint_U, hlt_U⟩ :=
            integral_upperVerifier_lt_add_upperPotential hb hsum hJ hUp'.1 hζ_pos
          have hU_eq : U = fun y ↦ upperVerifier J Bk ζ (evalEll2 b y) := by
            ext y; dsimp [U]; rw [ite_eq_left hM_ge]
          rw [hU_eq]; refine ⟨fun y ↦ upperVerifier_nonneg hJ hUp'.1 hζ_pos (evalEll2 b y), hint_U,
            fun _ ↦ by linarith, fun hc ↦ (hc hM_ge).elim⟩
        · have hU_eq : U = fun y ↦ ((n : ℝ) / T) * ‖evalEll2 b y‖ ^ 2 := by
            ext y; dsimp [U]; rw [ite_eq_right hM_ge]
          rw [hU_eq]; obtain ⟨-, hint_b, heq_b⟩ := ae_memℓp_and_integral_norm_sq_evalEll2 hb hsum
          have htr_b : ∫ y, ‖evalEll2 b y‖ ^ 2 ∂μ = T := by
            rw [heq_b]; exact (realTrace_gramOperator hb hsum).symm
          refine ⟨fun _ ↦ by positivity, hint_b.const_mul _, fun hc ↦ (hM_ge hc).elim, fun _ ↦ ?_⟩
          rw [integral_const_mul, htr_b, div_mul_cancel₀ _ hT_pos.ne']
      have h_cond : ∫ y, U y ∂μ < ∫ y, L y ∂μ ∨
          ((∀ y, 0 ≤ L y) ∧ 0 < ∫ y, L y ∂μ ∧ ∫ y, U y ∂μ ≤ ∫ y, L y ∂μ) := by
        by_cases hm_gt : 1 < m
        · left; have h1 := hL_props.2.1 hm_gt
          by_cases hM_ge : 1 + 1 / (n : ℝ) ≤ M
          · linarith [hU_props.2.2.1 hM_ge]
          · linarith [hU_props.2.2.2 hM_ge]
        · obtain ⟨hL_nn, hL_int_eq⟩ := hL_props.2.2 hm_gt
          by_cases hM_ge : 1 + 1 / (n : ℝ) ≤ M
          · left; linarith [hU_props.2.2.1 hM_ge]
          · right; exact ⟨hL_nn, by linarith, by linarith [hU_props.2.2.2 hM_ge]⟩
      obtain ⟨x_new, hx_mem, hx_L_pos, hx_UL⟩ :=
        exists_memℓp_pos_and_le_of_integral hb hsum hU_props.1 hU_props.2.1 hL_props.1 h_cond
      let w_new : ℝ := if 0 < U x_new then (U x_new)⁻¹ else (L x_new)⁻¹
      have hw_new_pos : 0 < w_new := by
        dsimp [w_new]; split_ifs with hU_pos
        · exact inv_pos.mpr hU_pos
        · exact inv_pos.mpr hx_L_pos
      have hw_inv_bounds : U x_new ≤ w_new⁻¹ ∧ w_new⁻¹ ≤ L x_new := by
        dsimp [w_new]; split_ifs with hU_pos
        · rw [inv_inv]; exact ⟨le_rfl, hx_UL⟩
        · rw [inv_inv]; exact ⟨(not_lt.mp hU_pos).trans hx_L_pos.le, le_rfl⟩
      let x' : Fin (k + 1) → D := Fin.snoc x x_new
      let w' : Fin (k + 1) → ℝ := Fin.snoc w w_new
      have hw' : ∀ i, 0 < w' i := fun i ↦
        Fin.lastCases (by simpa [w'] using hw_new_pos) (fun j ↦ by simpa [w'] using hw j) i
      have hmem' : ∀ i, Memℓp (fun j ↦ b j (x' i)) 2 := fun i ↦
        Fin.lastCases (by simpa [x'] using hx_mem) (fun j ↦ by simpa [x'] using hmem j) i
      have hdisc_a : discreteGramMatrix a x' w' =
          discreteGramMatrix a x w + (w_new : ℂ) • outerMatrix (fun j ↦ a j x_new) := by
        rw [discreteGramMatrix_def, Fin.sum_univ_castSucc]; simp [x', w', discreteGramMatrix_def]
      have hdisc_b : discreteGramOperator b x' w' =
          discreteGramOperator b x w +
            (w_new : ℂ) • InnerProductSpace.rankOne ℂ (evalEll2 b x_new) (evalEll2 b x_new) := by
        rw [discreteGramOperator_def, Fin.sum_univ_castSucc]
        simp [x', w', discreteGramOperator_def]
      refine ⟨x', w', hw', hmem', ?_, ?_⟩
      · dsimp [LowInv]; split_ifs with hm_gt
        · obtain ⟨hr_pos, -, -, -⟩ := hA₀_spec hm_gt
          have hLow' : Ak.PosDef ∧ lowerPotential Ak ≤ r / δ := by
            simpa only [LowInv, ite_eq_left hm_gt] using hLow
          have hδ_ub : δ < (lowerPotential Ak)⁻¹ := by
            have hle1 : δ / r ≤ (lowerPotential Ak)⁻¹ := by
              rw [← inv_div r δ]
              exact (inv_le_inv₀ (div_pos hr_pos hδ_pos) (lowerPotential_pos hLow'.1)).mpr hLow'.2
            exact ((lt_div_iff₀ hr_pos).mpr (by nlinarith)).trans_le hle1
          have hL_bound : w_new⁻¹ ≤ lowerVerifier Ak δ (fun j ↦ a j x_new) := by
            simpa only [L, ite_eq_left hm_gt] using hw_inv_bounds.2
          obtain ⟨hA_upd, hΦ_upd⟩ :=
            lowerPotential_rankOne_update hLow'.1 hw_new_pos hδ_pos hδ_ub hL_bound
          have hAk_eq : A₀ - (((k + 1 : ℕ) : ℝ) * δ : ℂ) • (1 : Matrix ι ι ℂ) +
              discreteGramMatrix a x' w' = Ak - (δ : ℂ) • (1 : Matrix ι ι ℂ) +
                (w_new : ℂ) • outerMatrix (fun j ↦ a j x_new) := by
            rw [hdisc_a]; ext j₁ j₂; simp [Ak, add_mul, add_smul, sub_eq_add_neg]; ring
          exact hAk_eq ▸ ⟨hA_upd, hΦ_upd.trans hLow'.2⟩
        · have hLow' : ∀ i : Fin k, (n : ℝ)⁻¹ ≤ w i * ‖a j₀ (x i)‖ ^ 2 := by
            simpa only [LowInv, ite_eq_right hm_gt] using hLow
          intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa [x', w'] using hLow' j) i
          simp only [x', w', Fin.snoc_last]
          have hL_bound : w_new⁻¹ ≤ (n : ℝ) * ‖a j₀ x_new‖ ^ 2 := by
            simpa only [L, ite_eq_right hm_gt] using hw_inv_bounds.2
          have hmul := mul_le_mul_of_nonneg_left hL_bound hw_new_pos.le
          rw [mul_inv_cancel₀ hw_new_pos.ne'] at hmul
          exact (inv_le_iff_one_le_mul₀ hn_pos).mpr (by linarith)
      · dsimp [UpInv]; split_ifs with hM_ge
        · have hUp' : IsCoercivePos Bk ∧ upperPotential J Bk ≤ s / ζ := by
            simpa only [UpInv, ite_eq_left hM_ge] using hUp
          have hU_bound : upperVerifier J Bk ζ (evalEll2 b x_new) ≤ w_new⁻¹ := by
            simpa only [U, ite_eq_left hM_ge] using hw_inv_bounds.1
          obtain ⟨hB_upd, -, hΨ_upd⟩ :=
            upperPotential_rankOne_update hJ hUp'.1 hw_new_pos hζ_pos hU_bound
          have hBk_eq : B₀ + (((k + 1 : ℕ) : ℝ) * ζ : ℂ) • J - discreteGramOperator b x' w' =
              Bk + (ζ : ℂ) • J - (w_new : ℂ) •
                InnerProductSpace.rankOne ℂ (evalEll2 b x_new) (evalEll2 b x_new) := by
            rw [hdisc_b]; refine ContinuousLinearMap.ext fun v ↦ ?_
            simp only [Bk, add_apply, sub_apply, smul_apply, Nat.cast_add, Nat.cast_one,
              Complex.ofReal_add]
            module
          exact hBk_eq ▸ ⟨hB_upd, hΨ_upd.trans hUp'.2⟩
        · have hUp' : ∀ i : Fin k, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / n ∧
              (0 < ‖evalEll2 b (x i)‖ → w i = T / ((n : ℝ) * ‖evalEll2 b (x i)‖ ^ 2)) := by
            simpa only [UpInv, ite_eq_right hM_ge] using hUp
          intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa [x', w'] using hUp' j) i
          simp only [x', w', Fin.snoc_last]
          have hU_bound : ((n : ℝ) / T) * ‖evalEll2 b x_new‖ ^ 2 ≤ w_new⁻¹ := by
            simpa only [U, ite_eq_right hM_ge] using hw_inv_bounds.1
          refine ⟨?_, fun hnorm_pos ↦ ?_⟩
          · have hmul := mul_le_mul_of_nonneg_left hU_bound hw_new_pos.le
            rw [mul_inv_cancel₀ hw_new_pos.ne'] at hmul; rw [le_div_iff₀ hn_pos]
            have hmul2 := mul_le_mul_of_nonneg_right hmul hT_pos.le
            have hsimp : w_new * (((n : ℝ) / T) * ‖evalEll2 b x_new‖ ^ 2) * T =
                w_new * ‖evalEll2 b x_new‖ ^ 2 * n := by field_simp [hT_pos.ne']
            linarith
          · have hU_pos : 0 < U x_new := by simp only [U, ite_eq_right hM_ge]; positivity
            have hw_eq : w_new = (U x_new)⁻¹ := by dsimp [w_new]; rw [ite_eq_left hU_pos]
            rw [hw_eq]; simp only [U, ite_eq_right hM_ge]
            field_simp [hn_pos.ne', hT_pos.ne', hnorm_pos.ne']
  obtain ⟨x, w, hw, hmem, hLow, hUp⟩ := h_ind n
  refine ⟨x, w, hw, hmem, ?_, ?_, ?_⟩
  · by_cases hm_gt : 1 < m
    · have hm_gt_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hm_gt_real) hn_pos)
      have hLow' : (A₀ - ((n : ℝ) * δ : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w).PosDef ∧
          lowerPotential (A₀ - ((n : ℝ) * δ : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w) ≤
            r / δ := by simpa only [LowInv, ite_eq_left hm_gt] using hLow
      set An := A₀ - ((n : ℝ) * δ : ℂ) • (1 : Matrix ι ι ℂ) + discreteGramMatrix a x w
      have h_invΦ : δ / r ≤ (lowerPotential An)⁻¹ := by
        rw [← inv_div r δ]
        exact (inv_le_inv₀ (div_pos hr_pos hδ_pos) (lowerPotential_pos hLow'.1)).mpr hLow'.2
      have hpsd : (An - ((δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
        have heq : An - ((δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
            (An - (((lowerPotential An)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) +
              (((lowerPotential An)⁻¹ - δ / r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          ext j₁ j₂; simp [sub_smul]
        rw [heq]; exact (posSemidef_sub_inv_lowerPotential hLow'.1).add
          (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr h_invΦ)))
      rw [le_minEigenvalue_iff_rayleigh (isHermitian_discreteGramMatrix a x w)]; intro v
      have hAn_ray := (posSemidef_sub_smul_one_iff_rayleigh hLow'.1.isHermitian (δ / r)).mp hpsd v
      have h_eq : An = discreteGramMatrix a x w +
          ((δ * (m : ℝ) / r - (n : ℝ) * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext j₁ j₂; simp [An, A₀, sub_smul]; ring
      have h_quad : (star v ⬝ᵥ (An *ᵥ v)).re = (star v ⬝ᵥ (discreteGramMatrix a x w *ᵥ v)).re +
          (δ * (m : ℝ) / r - (n : ℝ) * δ) * ∑ k : ι, ‖v k‖ ^ 2 := by
        rw [h_eq, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hsv : (star v ⬝ᵥ v).re = ∑ k : ι, ‖v k‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hsv]
      have hcoeff : (1 - r) ^ 2 = (δ / r) - (δ * (m : ℝ) / r - (n : ℝ) * δ) := by
        have hm_eq : (m : ℝ) - 1 = (n : ℝ) * r ^ 2 := by
          dsimp [r]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hm_gt_real.le) hn_pos.le)]
          field_simp [hn_pos.ne']
        have h1 : (δ / r) - (δ * (m : ℝ) / r - (n : ℝ) * δ) =
            (n : ℝ) * ((1 - r) / n) - ((m : ℝ) - 1) * (((1 - r) / n) / r) := by dsimp [δ]; ring
        rw [h1, hm_eq]; field_simp [hr_pos.ne', hn_pos.ne']
      have hnorm_nn : 0 ≤ ∑ k : ι, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    · have hm1 : m = 1 := le_antisymm (not_lt.mp hm_gt) hm_pos
      have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hm1.le
      have hr0 : (1 - r) ^ 2 = 1 := by
        have hm1_real : (m : ℝ) = 1 := by exact_mod_cast hm1
        simp [r, hm1_real]
      rw [hr0, le_minEigenvalue_iff_rayleigh (isHermitian_discreteGramMatrix a x w)]
      have hLow' : ∀ i : Fin n, (n : ℝ)⁻¹ ≤ w i * ‖a j₀ (x i)‖ ^ 2 := by
        simpa only [LowInv, ite_eq_right hm_gt] using hLow
      intro v; rw [re_dotProduct_discreteGramMatrix_mulVec,
        Fintype.sum_subsingleton (fun k ↦ ‖v k‖ ^ 2) j₀, one_mul]
      have hterm : ∀ i : Fin n,
          (n : ℝ)⁻¹ * ‖v j₀‖ ^ 2 ≤ w i * ‖∑ k : ι, star (v k) * a k (x i)‖ ^ 2 := by
        intro i; rw [Fintype.sum_subsingleton (fun k ↦ star (v k) * a k (x i)) j₀, norm_mul,
          RCLike.star_def, Complex.norm_conj, mul_pow]
        calc (n : ℝ)⁻¹ * ‖v j₀‖ ^ 2 ≤ (w i * ‖a j₀ (x i)‖ ^ 2) * ‖v j₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hLow' i) (sq_nonneg _)
          _ = w i * (‖v j₀‖ ^ 2 * ‖a j₀ (x i)‖ ^ 2) := by ring
      calc ‖v j₀‖ ^ 2
          = ∑ _i : Fin n, (n : ℝ)⁻¹ * ‖v j₀‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        _ ≤ ∑ i : Fin n, w i * ‖∑ k : ι, star (v k) * a k (x i)‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm i
  · have := nontrivial_ell2 𝕀
    set Γ := discreteGramOperator b x w
    have hΓ_pos : Γ.IsPositive := isPositive_discreteGramOperator b x fun i ↦ (hw i).le
    by_cases hM_ge : 1 + 1 / (n : ℝ) ≤ M
    · obtain ⟨hs_ge_inv, hs_pos⟩ := hs_of_M_ge hM_ge
      have hUp' : IsCoercivePos (B₀ + ((n : ℝ) * ζ : ℂ) • J - Γ) ∧
          upperPotential J (B₀ + ((n : ℝ) * ζ : ℂ) • J - Γ) ≤ s / ζ := by
        simpa only [UpInv, ite_eq_left hM_ge, Γ] using hUp
      set Bn := B₀ + ((n : ℝ) * ζ : ℂ) • J - Γ
      have h_invΨ : ζ / s ≤ (upperPotential J Bn)⁻¹ := by
        rw [← inv_div s ζ]
        exact (inv_le_inv₀ (div_pos hs_pos hζ_pos) (upperPotential_pos hJ hUp'.1)).mpr hUp'.2
      have hBn_sub_J : (Bn - ((ζ / s : ℝ) : ℂ) • J).IsPositive := by
        have heq : Bn - ((ζ / s : ℝ) : ℂ) • J =
            (Bn - (((upperPotential J Bn)⁻¹ : ℝ) : ℂ) • J) +
              (((upperPotential J Bn)⁻¹ - ζ / s : ℝ) : ℂ) • J := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change Bn v - ((ζ / s : ℝ) : ℂ) • J v =
            (Bn v - (((upperPotential J Bn)⁻¹ : ℝ) : ℂ) • J v) +
              (((upperPotential J Bn)⁻¹ - ζ / s : ℝ) : ℂ) • J v
          rw [Complex.ofReal_sub, sub_smul]; abel
        rw [heq]
        exact (isPositive_sub_inv_upperPotential hJ.isPositive hJ.nuclearENorm_lt_top hUp'.1).add
          (hJ.isPositive.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr h_invΨ)))
      have hJ_le_id : (((lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - J).IsPositive :=
        (opMaxEigenvalue_le_iff_isPositive hJ.isPositive lmax).mp le_rfl
      have hcoeff_nn : 0 ≤ (n : ℝ) * ζ - ζ / s := by
        have h1 : ζ / s ≤ ζ * n := calc ζ / s = ζ * s⁻¹ := div_eq_mul_inv _ _
          _ ≤ ζ * n :=
            mul_le_mul_of_nonneg_left ((inv_le_comm₀ hs_pos hn_pos).mpr hs_ge_inv) hζ_pos.le
        linarith
      have hΓ_le : (((((1 + s) ^ 2 * lmax : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (Ell2 𝕀)) - Γ).IsPositive := by
        have hsum_pos :=
          hBn_sub_J.add (hJ_le_id.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hcoeff_nn))
        have hM_ge1 : 1 ≤ M := (one_le_div hlmax_pos).mpr hT_ge_lmax
        have hcoef_id : (ζ * T / s + ((n : ℝ) * ζ - ζ / s) * lmax) = (1 + s) ^ 2 * lmax := by
          have hT_eq : T = M * lmax := by dsimp [M]; field_simp [hlmax_pos.ne']
          have hM_eq : M = 1 + (n : ℝ) * s ^ 2 := by
            have h1 : M - 1 = (n : ℝ) * s ^ 2 := by
              dsimp [s]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le)]
              field_simp [hn_pos.ne']
            linarith
          rw [hT_eq, hM_eq]; dsimp [ζ]; field_simp [hs_pos.ne', hn_pos.ne']; ring
        have h_id_eq : (Bn - ((ζ / s : ℝ) : ℂ) • J) + ((n : ℝ) * ζ - ζ / s : ℝ) •
                (((lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - J) =
              (((1 + s) ^ 2 * lmax : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀) - Γ := by
          rw [← hcoef_id]; refine ContinuousLinearMap.ext fun v ↦ ?_
          simp only [Bn, B₀, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply]; module
        exact h_id_eq ▸ hsum_pos
      exact (opMaxEigenvalue_le_iff_isPositive hΓ_pos ((1 + s) ^ 2 * lmax)).mpr hΓ_le
    · have hUp' : ∀ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / n ∧
          (0 < ‖evalEll2 b (x i)‖ → w i = T / ((n : ℝ) * ‖evalEll2 b (x i)‖ ^ 2)) := by
        simpa only [UpInv, ite_eq_right hM_ge] using hUp
      have hΓ_le_T : opMaxEigenvalue Γ ≤ T := by
        rw [opMaxEigenvalue_le_iff_isPositive hΓ_pos T, ContinuousLinearMap.isPositive_def']
        refine ⟨(IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
          (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))).sub hΓ_pos.isSelfAdjoint, fun v ↦ ?_⟩
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        change 0 ≤ (⟪((T : ℝ) : ℂ) • v - Γ v, v⟫_ℂ).re
        rw [← inner_conj_symm, Complex.conj_re, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hre : (⟪v, Γ v⟫_ℂ).re ≤ T * ‖v‖ ^ 2 := by
          rw [re_inner_discreteGramOperator]
          calc ∑ i : Fin n, w i * ‖⟪evalEll2 b (x i), v⟫_ℂ‖ ^ 2
              ≤ ∑ i : Fin n, w i * (‖evalEll2 b (x i)‖ * ‖v‖) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2) (hw i).le
            _ = (∑ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2) * ‖v‖ ^ 2 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ ≤ (∑ _i : Fin n, T / (n : ℝ)) * ‖v‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ (hUp' i).1) (sq_nonneg _)
            _ = T * ‖v‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_div_cancel₀ _ hn_pos.ne']
        have hre_pow : (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        change 0 ≤ T * (((‖v‖ : ℝ) : ℂ) ^ 2).re - (⟪v, Γ v⟫_ℂ).re
        rw [hre_pow]; linarith
      have hM_lt : M < 1 + 1 / (n : ℝ) := not_le.mp hM_ge
      have hM_ge1 : 1 ≤ M := (one_le_div hlmax_pos).mpr hT_ge_lmax
      have hs_lt_inv : s < (n : ℝ)⁻¹ := by
        rw [show (n : ℝ)⁻¹ = √((n : ℝ)⁻¹ ^ 2) from (Real.sqrt_sq (inv_pos.mpr hn_pos).le).symm]
        refine Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le) ?_
        rw [sq, div_eq_mul_inv]
        have h1 : M - 1 < (n : ℝ)⁻¹ := by linarith [show 1 / (n : ℝ) = (n : ℝ)⁻¹ from one_div _]
        exact mul_lt_mul_of_pos_right h1 (inv_pos.mpr hn_pos)
      have hM_le_sq : M ≤ (1 + s) ^ 2 := by
        have hM_eq : M = 1 + (n : ℝ) * s ^ 2 := by
          have h1 : M - 1 = (n : ℝ) * s ^ 2 := by
            dsimp [s]; rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM_ge1) hn_pos.le)]
            field_simp [hn_pos.ne']
          linarith
        have hns_le_1 : (n : ℝ) * s ≤ 1 := by
          have := mul_lt_mul_of_pos_left hs_lt_inv hn_pos
          rw [mul_inv_cancel₀ hn_pos.ne'] at this; exact this.le
        have hns2 : (n : ℝ) * s ^ 2 ≤ s := calc (n : ℝ) * s ^ 2 = ((n : ℝ) * s) * s := by ring
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right hns_le_1 hs_nn
          _ = s := one_mul s
        nlinarith
      have hT_eq : T = M * lmax := by dsimp [M]; field_simp [hlmax_pos.ne']
      exact hΓ_le_T.trans (hT_eq ▸ mul_le_mul_of_nonneg_right hM_le_sq hlmax_pos.le)
  · intro hM_lt i hnorm_pos
    have hM_not_ge : ¬ (1 + 1 / (n : ℝ) ≤ M) := not_le.mpr hM_lt
    have hUp' : ∀ i : Fin n, w i * ‖evalEll2 b (x i)‖ ^ 2 ≤ T / n ∧
        (0 < ‖evalEll2 b (x i)‖ → w i = T / ((n : ℝ) * ‖evalEll2 b (x i)‖ ^ 2)) := by
      simpa only [UpInv, ite_eq_right hM_not_ge] using hUp
    exact (hUp' i).2 hnorm_pos

/-- Main constructive effective-dimension dual-set spectral sparsification theorem: for any
positive-definite finite-dimensional Gram matrix $I = \int_D a(x) a(x)^* \, d\mu(x)$ of size $m$,
any positive-definite trace-class Gram operator $J = \int_D b(x) b(x)^* \, d\mu(x)$ of effective
dimension $M = \mathrm{Re}\,\mathrm{Tr}(J) / \lambda_{\max}(J)$, and any sample budget $n \ge m$,
there exist sample points $x_1, \dots, x_n \in D$ and positive weights $w_1, \dots, w_n > 0$
simultaneously satisfying the lower and upper spectral bounds. -/
theorem spectralSparsification {D ι 𝕀 : Type*} [MeasurableSpace D] [Fintype ι] [Nonempty ι]
    [Countable 𝕀] [Nonempty 𝕀] {μ : Measure D} {a : ι → D → ℂ} {b : 𝕀 → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (hb : ∀ k, MemLp (b k) 2 μ) (hI : (gramMatrix μ a).PosDef)
    (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (hJ : IsTraceClassPosDef (gramOperator μ b)) {n : ℕ} (hn : Fintype.card ι ≤ n) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i, Memℓp (fun k ↦ b k (x i)) 2) ∧
      (1 - √(((Fintype.card ι : ℝ) - 1) / n)) ^ 2 * minEigenvalue (gramMatrix μ a) ≤
        minEigenvalue (discreteGramMatrix a x w) ∧
      opMaxEigenvalue (discreteGramOperator b x w) ≤
        (1 + √((realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) - 1) / n)) ^ 2 *
          opMaxEigenvalue (gramOperator μ b) := by
  classical
  obtain ⟨S, hS, hSS, hSinv⟩ := exists_posDef_sq_eq hI
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  let a_tilde : ι → D → ℂ := fun r y ↦ (S⁻¹ *ᵥ fun k ↦ a k y) r
  have ha_tilde : ∀ r, MemLp (a_tilde r) 2 μ := fun r ↦ by
    have hfun : a_tilde r = ∑ k : ι, S⁻¹ r k • a k := by ext y; simp [a_tilde, mulVec, dotProduct]
    rw [hfun]; exact memLp_finset_sum_local Finset.univ fun k _ ↦ (ha k).const_smul (S⁻¹ r k)
  have hI_tilde : gramMatrix μ a_tilde = 1 := by
    rw [← mul_gramMatrix_conjTranspose ha S⁻¹, hS.inv.isHermitian.eq, hSinv]
  obtain ⟨x, w, hw, hmem, hlow, hup, -⟩ :=
    spectralSparsification_step_orthonormal ha_tilde hI_tilde hb hsum hJ hn
  refine ⟨x, w, hw, hmem, ?_, hup⟩
  have hG_eq : S * discreteGramMatrix a_tilde x w * S = discreteGramMatrix a x w := by
    nth_rw 2 [← hS.isHermitian.eq]; rw [mul_discreteGramMatrix_conjTranspose S a_tilde x w]
    have ha_back : (fun r y ↦ (S *ᵥ fun k ↦ a_tilde k y) r) = a := by
      ext r y; have h1 : (S *ᵥ fun k ↦ (S⁻¹ *ᵥ fun l ↦ a l y) k) = (S * S⁻¹) *ᵥ fun l ↦ a l y := by
        rw [mulVec_mulVec]
      simp [a_tilde, h1, Matrix.mul_nonsing_inv S hdetS]
    rw [ha_back]
  have hmin_I_pos : 0 < minEigenvalue (gramMatrix μ a) := minEigenvalue_pos_of_posDef hI
  have hconj := minEigenvalue_conj_posDef_sq_ge hI hS hSS
    (posSemidef_discreteGramMatrix a_tilde x fun i ↦ (hw i).le)
  rw [hG_eq] at hconj; exact (mul_le_mul_of_nonneg_right hlow hmin_I_pos.le).trans hconj

/-- Equal-weight one-sided lower $L_2$-norm discretization on probability spaces: for any
positive-definite Gram matrix $I = \int_D a(x) a(x)^* \, d\mu(x)$ of size $m$ on a probability
space $(D, \mu)$ and any $n \ge m$, there exist $x_1, \dots, x_n \in D$ such that the unweighted
empirical Gram matrix $\frac{1}{n} \sum_{i=1}^n a(x_i) a(x_i)^*$ satisfies the sharp $(m - 1)/n$
lower eigenvalue bound. -/
theorem spectralSparsification_equal_weights {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    [Nonempty ι] {μ : Measure D} [IsProbabilityMeasure μ] {a : ι → D → ℂ}
    (ha : ∀ j, MemLp (a j) 2 μ) (hI : (gramMatrix μ a).PosDef) {n : ℕ}
    (hn : Fintype.card ι ≤ n) :
    ∃ x : Fin n → D,
      (1 - √(((Fintype.card ι : ℝ) - 1) / n)) ^ 2 * minEigenvalue (gramMatrix μ a) ≤
        minEigenvalue (discreteGramMatrix a x (fun _ ↦ (1 : ℝ) / n)) := by
  classical
  obtain ⟨S, hS, hSS, hSinv⟩ := exists_posDef_sq_eq hI
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  let a_tilde : ι → D → ℂ := fun r y ↦ (S⁻¹ *ᵥ fun k ↦ a k y) r
  have ha_tilde : ∀ r, MemLp (a_tilde r) 2 μ := fun r ↦ by
    have hfun : a_tilde r = ∑ k : ι, S⁻¹ r k • a k := by ext y; simp [a_tilde, mulVec, dotProduct]
    rw [hfun]; exact memLp_finset_sum_local Finset.univ fun k _ ↦ (ha k).const_smul (S⁻¹ r k)
  have hI_tilde : gramMatrix μ a_tilde = 1 := by
    rw [← mul_gramMatrix_conjTranspose ha S⁻¹, hS.inv.isHermitian.eq, hSinv]
  let b : Unit → D → ℂ := fun _ _ ↦ 1
  have hb : ∀ k : Unit, MemLp (b k) 2 μ := fun _ ↦ memLp_const (1 : ℂ)
  have hsum : Summable fun k : Unit ↦ ∫ y, ‖b k y‖ ^ 2 ∂μ := Summable.of_finite
  have heval_norm : ∀ y : D, ‖evalEll2 b y‖ = 1 := fun y ↦ by
    have hmem_y : Memℓp (fun k : Unit ↦ b k y) 2 := by
      rw [memℓp_gen_iff (by norm_num)]; exact Summable.of_finite
    have hsq : ‖evalEll2 b y‖ ^ 2 = 1 := by
      rw [norm_sq_evalEll2_of_memℓp hmem_y, tsum_fintype]; simp [b]
    nlinarith [norm_nonneg (evalEll2 b y)]
  have hJ : IsTraceClassPosDef (gramOperator μ b) := by
    rw [isTraceClassPosDef_gramOperator_iff hb hsum]; intro v hv
    have hv_unit : (v : Unit → ℂ) () ≠ 0 := fun h0 ↦ hv (by ext ⟨⟩; exact h0)
    have hinner_eq : ∀ y : D, ⟪evalEll2 b y, v⟫_ℂ = (v : Unit → ℂ) () := fun y ↦ by
      have hmem_y : Memℓp (fun k : Unit ↦ b k y) 2 := by
        rw [memℓp_gen_iff (by norm_num)]; exact Summable.of_finite
      rw [← ((ell2Basis Unit).hasSum_inner_mul_inner (evalEll2 b y) v).tsum_eq, tsum_fintype]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ell2Basis_apply]
      rw [← inner_conj_symm (evalEll2 b y) (lp.single 2 () (1 : ℂ)),
        lp.inner_single_left, lp.inner_single_left, evalEll2_apply_of_memℓp hmem_y ()]
      simp [b]
    simp_rw [hinner_eq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv_unit)
  have htrJ : realTrace (gramOperator μ b) = 1 := by
    rw [realTrace_gramOperator hb hsum, tsum_fintype]; simp [b, Measure.real]
  have hlmaxJ : opMaxEigenvalue (gramOperator μ b) = 1 := by
    have := nontrivial_ell2 Unit
    have hle : opMaxEigenvalue (gramOperator μ b) ≤ 1 :=
      htrJ ▸ opMaxEigenvalue_le_realTrace_of_isPositive hJ.isPositive hJ.nuclearENorm_lt_top
    have hge : 1 ≤ opMaxEigenvalue (gramOperator μ b) := by
      let e₀ := ell2Basis Unit ()
      have he₀_norm : ‖e₀‖ = 1 := (ell2Basis Unit).orthonormal.1 ()
      have h1 := re_inner_le_opMaxEigenvalue_mul_norm_sq (T := gramOperator μ b) e₀
      rw [he₀_norm, one_pow, mul_one, re_inner_gramOperator_eq_integral hb hsum] at h1
      have hinner_e₀ : ∀ y : D, ‖⟪evalEll2 b y, e₀⟫_ℂ‖ ^ 2 = 1 := fun y ↦ by
        have hmem_y : Memℓp (fun k : Unit ↦ b k y) 2 := by
          rw [memℓp_gen_iff (by norm_num)]; exact Summable.of_finite
        rw [← ((ell2Basis Unit).hasSum_inner_mul_inner (evalEll2 b y) e₀).tsum_eq, tsum_fintype]
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, e₀,
          ell2Basis_apply]
        rw [← inner_conj_symm (evalEll2 b y) (lp.single 2 () (1 : ℂ)), lp.inner_single_left,
          lp.inner_single_left, evalEll2_apply_of_memℓp hmem_y (), lp.single_apply_self]
        simp [b]
      simp_rw [hinner_e₀, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul] at h1
      exact h1
    exact le_antisymm hle hge
  obtain ⟨x, w, hw, -, hlow, -, hw_eq⟩ :=
    spectralSparsification_step_orthonormal ha_tilde hI_tilde hb hsum hJ hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos.trans_le hn)
  have hw_const : w = fun _ ↦ (1 : ℝ) / n := by
    ext i
    have hM_lt : realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) <
        1 + 1 / (n : ℝ) := by rw [htrJ, hlmaxJ, div_one]; linarith [one_div_pos.mpr hn_pos]
    rw [hw_eq hM_lt i (by rw [heval_norm]; exact one_pos), htrJ, heval_norm, one_pow, mul_one]
  subst hw_const; refine ⟨x, ?_⟩
  have hG_eq : S * discreteGramMatrix a_tilde x (fun _ ↦ (1 : ℝ) / n) * S =
      discreteGramMatrix a x (fun _ ↦ (1 : ℝ) / n) := by
    nth_rw 2 [← hS.isHermitian.eq]; rw [mul_discreteGramMatrix_conjTranspose S a_tilde x _]
    have ha_back : (fun r y ↦ (S *ᵥ fun k ↦ a_tilde k y) r) = a := by
      ext r y; have h1 : (S *ᵥ fun k ↦ (S⁻¹ *ᵥ fun l ↦ a l y) k) = (S * S⁻¹) *ᵥ fun l ↦ a l y := by
        rw [mulVec_mulVec]
      simp [a_tilde, h1, Matrix.mul_nonsing_inv S hdetS]
    rw [ha_back]
  have hmin_I_pos : 0 < minEigenvalue (gramMatrix μ a) := minEigenvalue_pos_of_posDef hI
  have hconj := minEigenvalue_conj_posDef_sq_ge hI hS hSS
    (posSemidef_discreteGramMatrix a_tilde x fun _ ↦ (one_div_pos.mpr hn_pos).le)
  rw [hG_eq] at hconj; exact (mul_le_mul_of_nonneg_right hlow hmin_I_pos.le).trans hconj

/-- At critical budget $n = m \ge 1$, the lower factor satisfies
$1 - \sqrt{(m - 1) / m} > 1 / (2 m)$. -/
theorem one_div_two_mul_lt_one_sub_sqrt {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * (m : ℝ)) < 1 - √(((m : ℝ) - 1) / m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrhs_pos : 0 < 1 - 1 / (2 * (m : ℝ)) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlt1 : 1 / (2 * (m : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hsq : √(((m : ℝ) - 1) / m) < 1 - 1 / (2 * (m : ℝ)) := by
    refine (Real.sqrt_lt' hrhs_pos).mpr ?_
    have hdiff : (1 - 1 / (2 * (m : ℝ))) ^ 2 - ((m : ℝ) - 1) / m = 1 / (4 * (m : ℝ) ^ 2) := by
      field_simp [hm_pos.ne']; ring
    linarith [show (0 : ℝ) < 1 / (4 * (m : ℝ) ^ 2) by positivity]
  linarith

/-- Oversampling improvement inequality:
$\max(1 - \sqrt{m / n},\, \frac{1}{2 m}) < 1 - \sqrt{(m - 1) / n}$ for $1 \le m \le n$. -/
theorem one_sub_sqrt_pred_div_gt_max {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) < 1 - √(((m : ℝ) - 1) / n) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn_real : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine max_lt ?_ ?_
  · have hlt : √(((m : ℝ) - 1) / n) < √((m : ℝ) / n) :=
      Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hm_ge1) hn_pos.le)
        ((div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith))
    linarith
  · have hle : √(((m : ℝ) - 1) / n) ≤ √(((m : ℝ) - 1) / m) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (sub_nonneg.mpr hm_ge1) hm_pos hmn_real)
    linarith [one_div_two_mul_lt_one_sub_sqrt hm]

end MainTheorems

end Papers.arxiv_2602_18719
