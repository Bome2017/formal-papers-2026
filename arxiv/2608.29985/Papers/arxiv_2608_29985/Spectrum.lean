module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhdomi, Davod Khojasteh Salkuyeh,
   "A variant of the block preconditioner for indefinite complex symmetric linear systems",
   arXiv:2608.29985, https://arxiv.org/abs/2608.29985. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29985/README.md.
-/

public import Papers.arxiv_2608_29985.QuadraticBounds

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Enclosure, Minimal Polynomial Degree Bound, and GMRES Convergence for VBP

This module formalizes the eigenvalue enclosure of `Θ₁ = vbpTheta1 W T α`, the characteristic
polynomial factorization and unit-eigenvalue multiplicity of `(vbpPrecond W T α γ)⁻¹ *
cslBlockMatrix W T`, the repaired real and complex spectral enclosures, the `n + 1` minimal
polynomial degree bound, and exact-arithmetic GMRES termination in at most `n + 1` steps from
Section 3 of Mehdi Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the block preconditioner
for indefinite complex symmetric linear systems* (`arXiv:2608.29985v1`,
https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- **Spectral interval endpoints**: `vbpSpecLower`, `vbpSpecLower_def`, `vbpSpecUpper`,
  `vbpSpecUpper_def`, `vbpSpecLower_pos`, `vbpSpecLower_le_vbpSpecUpper`, `vbpSpecUpper_pos`.
- **Eigenvalue enclosure of `vbpTheta1 W T α`**: `vbpTheta1_eigenvalue_eq_div`,
  `vbpTheta1_eigenvalue_mem_Icc`, `vbpTheta1_charpoly_isRoot_mem_Icc`,
  `vbpTheta1_spectrum_complex_mem_Icc`, `vbpTheta1_spectrum_real_subset`.
- **Characteristic polynomial, unit eigenvalue multiplicity, and repaired enclosure**:
  `charpoly_vbpPrecond_inv_mul_cslBlockMatrix`,
  `charpoly_map_ofReal_vbpPrecond_inv_mul_cslBlockMatrix`, `one_mem_spectrum_vbpPrecond_inv_mul`,
  `card_le_rootMultiplicity_one_charpoly_vbpPrecond_inv_mul`,
  `charpoly_map_ofReal_vbpPrecond_inv_mul_isRoot_mem`, `vbp_precond_spectrum_complex_subset`,
  `vbp_precond_spectrum_real_subset`, `vbp_precond_eig_one_and_spectrum`,
  `vbp_theorem2_unrepaired_counterexample_fin_two`.
- **Annihilating polynomial, minimal polynomial degree bound, and GMRES termination**:
  `vbpAnnihilatingPoly`, `vbpAnnihilatingPoly_def`, `monic_vbpAnnihilatingPoly`,
  `natDegree_vbpAnnihilatingPoly`, `aeval_charpoly_mul_sub_one_fromBlocks`,
  `aeval_vbpAnnihilatingPoly_eq_zero`, `minpoly_natDegree_vbpPrecond_inv_mul_le`,
  `minpoly_natDegree_vbpPrecond_inv_mul_complex_le`, `vbp_left_precond_ne_upper_block_fin_two`,
  `vbp_gmres_residual_eq_zero`, `vbp_gmres_eq_exact_sol`,
  `vbp_gmres_terminates_in_card_add_one`.

## Source correspondence

Corresponds to `VBP.tex`, Section 3:
- Spectral interval endpoints and Rayleigh enclosure of `Θ₁` (`\label{spctt}`, lines 405--455):
  `vbpSpecLower`,
  `vbpSpecUpper`, `vbpSpecLower_pos`, `vbpSpecLower_le_vbpSpecUpper`,
  `vbpTheta1_eigenvalue_eq_div`, `vbpTheta1_eigenvalue_mem_Icc`, `vbpTheta1_spectrum_real_subset`.
- Unit eigenvalue of algebraic multiplicity at least `n` and repaired spectral inclusion
  (`\label{Theta}`, lines 457--476): `charpoly_vbpPrecond_inv_mul_cslBlockMatrix`,
  `vbp_precond_eig_one_and_spectrum`, `vbp_precond_spectrum_real_subset`,
  `vbp_theorem2_unrepaired_counterexample_fin_two`.
- Minimal polynomial degree bound (`\label{thm:minimal_poly}`,
  `\label{eq:char_poly}`--`\label{eq:product_step}`, lines 704--757): `vbpAnnihilatingPoly`,
  `aeval_vbpAnnihilatingPoly_eq_zero`, `minpoly_natDegree_vbpPrecond_inv_mul_le`,
  `vbp_left_precond_ne_upper_block_fin_two`.
- Exact-arithmetic GMRES termination in at most `n + 1` steps (lines 759--761):
  `vbp_gmres_residual_eq_zero`, `vbp_gmres_eq_exact_sol`, `vbp_gmres_terminates_in_card_add_one`.

## Formalization Notes

- In Section 3, the first spectral theorem (`\label{th3}`,
  lines 401--456) asserts `\sigma(\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}) \subset
  [vbpSpecLower, vbpSpecUpper]`, omitting the `n`-fold eigenvalue `1` from the `(2, 2)` identity
  block in `\label{Theta}`. As shown in the second theorem of Section 3 (lines 457--476) and
  witnessed on `Fin 2` in `vbp_theorem2_unrepaired_counterexample_fin_two`, `1` is an eigenvalue
  of algebraic multiplicity at least `n` (`vbpSpecUpper = 1 / 2 < 1` at `W = diag(1, -1)`,
  `T = I`, `α = 3`, `γ = 1`), so the repaired enclosure is `{1} ∪ [vbpSpecLower, vbpSpecUpper]`
  (`vbp_precond_spectrum_real_subset`, `vbp_precond_eig_one_and_spectrum`).
- In the minimal-polynomial proof (`\label{thm:minimal_poly}`, lines 708--757), Equation (28)
  writes `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` for
  `[[Θ₁, Θ₂], [0, I]]`, whereas `\label{Theta}` shows `[[Θ₁, Θ₂], [0, I]] =
  \mathscr{A}\mathscr{P}_{\mathrm{VBP}}^{-1}` (`cslBlockMatrix_mul_vbpPrecond_inv`) and differs
  from `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` (`vbp_left_precond_ne_upper_block_fin_two`);
  similarity restores the annihilating polynomial and `deg(minpoly) ≤ n + 1` bound
  (`aeval_vbpAnnihilatingPoly_eq_zero`, `minpoly_natDegree_vbpPrecond_inv_mul_le`).
-/

public section

namespace Matrix
export PaperLib.Matrix (maxSingularValue frobNorm)
end Matrix

namespace Papers.arxiv_2608_29985

open Matrix PaperLib.Matrix
open scoped Polynomial

/-! ### 1. Spectral interval endpoints -/

section SpectralEndpoints
/-- Lower spectral enclosure endpoint `(λ_min(T) + σ_min(W)² / λ_max(T)) / (α + λ_max(T))`. -/
noncomputable def vbpSpecLower {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) (α : ℝ) : ℝ :=
  (hT.isHermitian.isSymm.minEigenvalue +
      W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue) /
    (α + hT.isHermitian.isSymm.maxEigenvalue)
/-- Definitional expansion of `vbpSpecLower`. -/
theorem vbpSpecLower_def {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) (α : ℝ) :
    vbpSpecLower W hT α =
      (hT.isHermitian.isSymm.minEigenvalue +
          W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue) /
        (α + hT.isHermitian.isSymm.maxEigenvalue) := by rfl
/-- Upper spectral enclosure endpoint `(λ_max(T) + σ_max(W)² / λ_min(T)) / (α + λ_min(T))`. -/
noncomputable def vbpSpecUpper {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) (α : ℝ) : ℝ :=
  (hT.isHermitian.isSymm.maxEigenvalue +
      W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue) /
    (α + hT.isHermitian.isSymm.minEigenvalue)
/-- Definitional expansion of `vbpSpecUpper`. -/
theorem vbpSpecUpper_def {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) (α : ℝ) :
    vbpSpecUpper W hT α =
      (hT.isHermitian.isSymm.maxEigenvalue +
          W.maxSingularValue ^ 2 / hT.isHermitian.isSymm.minEigenvalue) /
        (α + hT.isHermitian.isSymm.minEigenvalue) := by rfl
private lemma isSymm_minEigenvalue_le_maxEigenvalue {I : Type*} [Fintype I] [Nonempty I]
    {T : Matrix I I ℝ} (hT : T.IsSymm) : hT.minEigenvalue ≤ hT.maxEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hT.exists_unit_eigenvector_minEigenvalue
  have hhi := hT.dotProduct_mulVec_le_maxEigenvalue_mul v
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hhi
private lemma minSingularValue_le_maxSingularValue {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) : W.minSingularValue ≤ W.maxSingularValue := by
  open scoped Matrix.Norms.L2Operator in
  rw [PaperLib.Matrix.maxSingularValue_eq_l2OpNorm W]
  exact W.minSingularValue_le_opNorm
section NonemptyBounds
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
/-- Strict positivity `0 < vbpSpecLower W hT α` when `[Nonempty I]`, `T.PosDef`, and `0 ≤ α`. -/
theorem vbpSpecLower_pos (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) {α : ℝ}
    (hα : 0 ≤ α) : 0 < vbpSpecLower W hT α := by
  rw [vbpSpecLower_def]
  have hmin : 0 < hT.isHermitian.isSymm.minEigenvalue := posDef_minEigenvalue_pos hT
  have hmax : 0 < hT.isHermitian.isSymm.maxEigenvalue := posDef_maxEigenvalue_pos hT
  have hterm : 0 ≤ W.minSingularValue ^ 2 / hT.isHermitian.isSymm.maxEigenvalue :=
    div_nonneg (sq_nonneg _) hmax.le
  exact div_pos (by linarith) (by linarith)
/-- Endpoint ordering `vbpSpecLower W hT α ≤ vbpSpecUpper W hT α` when `[Nonempty I]`,
`T.PosDef`, and `0 ≤ α`. -/
theorem vbpSpecLower_le_vbpSpecUpper (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef)
    {α : ℝ} (hα : 0 ≤ α) : vbpSpecLower W hT α ≤ vbpSpecUpper W hT α := by
  rw [vbpSpecLower_def, vbpSpecUpper_def]
  set hTs : T.IsSymm := hT.isHermitian.isSymm
  have hmin_pos : 0 < hTs.minEigenvalue := posDef_minEigenvalue_pos hT
  have hmax_pos : 0 < hTs.maxEigenvalue := posDef_maxEigenvalue_pos hT
  have hle_eig := isSymm_minEigenvalue_le_maxEigenvalue hTs
  have hσ_sq : W.minSingularValue ^ 2 ≤ W.maxSingularValue ^ 2 :=
    pow_le_pow_left₀ W.minSingularValue_nonneg (minSingularValue_le_maxSingularValue W) 2
  have hquot :
      W.minSingularValue ^ 2 / hTs.maxEigenvalue ≤
        W.maxSingularValue ^ 2 / hTs.minEigenvalue :=
    div_le_div₀ (sq_nonneg _) hσ_sq hmin_pos hle_eig
  exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
/-- Strict positivity `0 < vbpSpecUpper W hT α` when `[Nonempty I]`, `T.PosDef`, and `0 ≤ α`. -/
theorem vbpSpecUpper_pos (W : Matrix I I ℝ) {T : Matrix I I ℝ} (hT : T.PosDef) {α : ℝ}
    (hα : 0 ≤ α) : 0 < vbpSpecUpper W hT α :=
  (vbpSpecLower_pos W hT hα).trans_le (vbpSpecLower_le_vbpSpecUpper W hT hα)
end NonemptyBounds
end SpectralEndpoints

/-! ### 2. Eigenvalue enclosure of `vbpTheta1 W T α` -/

section Theta1Enclosure
variable {I : Type*} [Fintype I]
private lemma map_ofReal_mulVec (A : Matrix I I ℝ) (x : I → ℝ) :
    (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (A *ᵥ x) := by
  ext i; exact (Complex.ofRealHom.map_mulVec A x i).symm
private lemma complexQuadForm_add (A B : Matrix I I ℝ) (x : I → ℂ) :
    complexQuadForm (A + B) x = complexQuadForm A x + complexQuadForm B x := by
  simp only [complexQuadForm_def, Matrix.map_add Complex.ofReal Complex.ofReal_add, add_mulVec,
    dotProduct_add, Complex.add_re]
private lemma complexQuadForm_smul (r : ℝ) (A : Matrix I I ℝ) (x : I → ℂ) :
    complexQuadForm (r • A) x = r * complexQuadForm A x := by
  have hmap : (r • A).map Complex.ofReal = (r : ℂ) • A.map Complex.ofReal := by ext i j; simp
  simp only [complexQuadForm_def, hmap, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
variable [DecidableEq I]
/-- Rayleigh-quotient representation `ζ = ((c + b) / (c + α) : ℝ)` for every complex eigenvalue
`ζ` of `vbpTheta1 W T α`, realized at the unit vector `xUnit` normalizing
`((T + α • 1)⁻¹.map Complex.ofReal) *ᵥ u`. -/
theorem vbpTheta1_eigenvalue_eq_div {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ} {u : I → ℂ} (hu : u ≠ 0)
    (heig : ((vbpTheta1 W T α).map Complex.ofReal) *ᵥ u = ζ • u) :
    ∃ xUnit : EuclideanSpace ℂ I, ‖xUnit‖ = 1 ∧
      ζ = (((complexQuadForm T xUnit.ofLp + complexQuadForm (W * T⁻¹ * W) xUnit.ofLp) /
        (complexQuadForm T xUnit.ofLp + α) : ℝ) : ℂ) := by
  set M : Matrix I I ℝ := T + α • 1
  set S : Matrix I I ℝ := T + W * T⁻¹ * W
  have hM : M.PosDef := posDef_add_smul_one hT hα
  have hS : S.PosDef := posDef_add_mul_inv_mul_of_isSymm hW hT
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hMC_inv : (M.map Complex.ofReal) * (M⁻¹.map Complex.ofReal) = 1 := by
    change Complex.ofRealHom.mapMatrix M * Complex.ofRealHom.mapMatrix M⁻¹ = 1
    rw [← map_mul, mul_nonsing_inv M hM_det, map_one]
  set x : I → ℂ := (M⁻¹.map Complex.ofReal) *ᵥ u
  have hMx : (M.map Complex.ofReal) *ᵥ x = u := by
    simp only [x, mulVec_mulVec, hMC_inv, one_mulVec]
  have hx_ne : x ≠ 0 := fun hx0 ↦ hu (by rw [← hMx, hx0, mulVec_zero])
  have hgen : (S.map Complex.ofReal) *ᵥ x = ζ • ((M.map Complex.ofReal) *ᵥ x) := by
    have htheta : (vbpTheta1 W T α).map Complex.ofReal =
        (S.map Complex.ofReal) * (M⁻¹.map Complex.ofReal) := by
      rw [vbpTheta1_def]; exact map_mul Complex.ofRealHom.mapMatrix S M⁻¹
    calc
      (S.map Complex.ofReal) *ᵥ x
          = ((S.map Complex.ofReal) * (M⁻¹.map Complex.ofReal)) *ᵥ u := by
            simp only [x, mulVec_mulVec]
      _ = ((vbpTheta1 W T α).map Complex.ofReal) *ᵥ u := by rw [← htheta]
      _ = ζ • ((M.map Complex.ofReal) *ᵥ x) := by rw [heig, hMx]
  let xE : EuclideanSpace ℂ I := WithLp.toLp 2 x
  have hxE_ne : xE ≠ 0 := fun h0 ↦ hx_ne (congr_arg WithLp.ofLp h0)
  have hnorm_pos : 0 < ‖xE‖ := norm_pos_iff.mpr hxE_ne
  let xUnit : EuclideanSpace ℂ I := ‖xE‖⁻¹ • xE
  have hxUnit_norm : ‖xUnit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hxUnit_ofLp : xUnit.ofLp = ((‖xE‖⁻¹ : ℝ) : ℂ) • x := by
    ext i; simp [xUnit, xE, Complex.real_smul]
  have hgen_unit :
      (S.map Complex.ofReal) *ᵥ xUnit.ofLp = ζ • ((M.map Complex.ofReal) *ᵥ xUnit.ofLp) := by
    rw [hxUnit_ofLp, mulVec_smul, mulVec_smul, hgen, smul_comm]
  have hdot := congr_arg (star xUnit.ofLp ⬝ᵥ ·) hgen_unit
  rw [hS.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal xUnit.ofLp,
    dotProduct_smul, smul_eq_mul,
    hM.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal xUnit.ofLp] at hdot
  have hS_quad : complexQuadForm S xUnit.ofLp =
      complexQuadForm T xUnit.ofLp + complexQuadForm (W * T⁻¹ * W) xUnit.ofLp :=
    complexQuadForm_add T (W * T⁻¹ * W) xUnit.ofLp
  have hM_quad : complexQuadForm M xUnit.ofLp = complexQuadForm T xUnit.ofLp + α := by
    rw [complexQuadForm_add, complexQuadForm_smul, complexQuadForm_one,
      complexNormSq_ofLp_eq_norm_sq, hxUnit_norm, one_pow, mul_one]
  rw [hS_quad, hM_quad] at hdot
  have hc_pos : 0 < complexQuadForm T xUnit.ofLp :=
    complexQuadForm_pos_of_norm_eq_one hT hxUnit_norm
  have hdenom_ne : ((complexQuadForm T xUnit.ofLp + α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  refine ⟨xUnit, hxUnit_norm, ?_⟩
  rw [Complex.ofReal_div]
  exact eq_div_of_mul_eq hdenom_ne hdot.symm
/-- Every complex eigenvalue `ζ` of `vbpTheta1 W T α` satisfies `ζ.im = 0`, `0 < ζ.re`, and
`ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)`. -/
theorem vbpTheta1_eigenvalue_mem_Icc [Nonempty I] {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ} {u : I → ℂ} (hu : u ≠ 0)
    (heig : ((vbpTheta1 W T α).map Complex.ofReal) *ᵥ u = ζ • u) :
    ζ.im = 0 ∧ 0 < ζ.re ∧ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) := by
  obtain ⟨xUnit, hxUnit_norm, hζ⟩ := vbpTheta1_eigenvalue_eq_div hW hT hα hu heig
  set c : ℝ := complexQuadForm T xUnit.ofLp
  set b : ℝ := complexQuadForm (W * T⁻¹ * W) xUnit.ofLp
  set hTs : T.IsSymm := hT.isHermitian.isSymm
  have hc_pos : 0 < c := complexQuadForm_pos_of_norm_eq_one hT hxUnit_norm
  have hb_nonneg : 0 ≤ b := complexQuadForm_mul_inv_mul_nonneg hW hT xUnit.ofLp
  have hc_bounds := complexQuadForm_mem_Icc_of_norm_eq_one hTs hxUnit_norm
  have hb_bounds := complexQuadForm_mul_inv_mul_mem_Icc_of_norm_eq_one hW hT hxUnit_norm
  have hmin_pos : 0 < hTs.minEigenvalue := posDef_minEigenvalue_pos hT
  have hmax_pos : 0 < hTs.maxEigenvalue := posDef_maxEigenvalue_pos hT
  have hre : ζ.re = (c + b) / (c + α) := by rw [hζ, Complex.ofReal_re]
  refine ⟨by rw [hζ, Complex.ofReal_im], ?_, ?_, ?_⟩
  · rw [hre]; exact div_pos (by linarith) (by linarith)
  · rw [hre, vbpSpecLower_def]
    exact div_le_div₀ (by positivity) (by linarith [hc_bounds.1, hb_bounds.1])
      (by linarith) (by linarith [hc_bounds.2])
  · rw [hre, vbpSpecUpper_def]
    exact div_le_div₀ (by positivity) (by linarith [hc_bounds.2, hb_bounds.2])
      (by linarith) (by linarith [hc_bounds.1])
/-- Every complex root `ζ` of `((vbpTheta1 W T α).map Complex.ofReal).charpoly` satisfies
`ζ.im = 0`, `0 < ζ.re`, and `ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)`. -/
theorem vbpTheta1_charpoly_isRoot_mem_Icc [Nonempty I] {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ}
    (hroot : (((vbpTheta1 W T α).map Complex.ofReal).charpoly).IsRoot ζ) :
    ζ.im = 0 ∧ 0 < ζ.re ∧ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) := by
  have hmem : ζ ∈ spectrum ℂ ((vbpTheta1 W T α).map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  obtain ⟨u, hu, heig⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul).mp hmem
  exact vbpTheta1_eigenvalue_mem_Icc hW hT hα hu heig
/-- Every element `ζ ∈ spectrum ℂ ((vbpTheta1 W T α).map Complex.ofReal)` satisfies `ζ.im = 0`,
`0 < ζ.re`, and `ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)`. -/
theorem vbpTheta1_spectrum_complex_mem_Icc [Nonempty I] {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) {ζ : ℂ}
    (hζ : ζ ∈ spectrum ℂ ((vbpTheta1 W T α).map Complex.ofReal)) :
    ζ.im = 0 ∧ 0 < ζ.re ∧ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) :=
  vbpTheta1_charpoly_isRoot_mem_Icc hW hT hα (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hζ)
/-- Real spectrum inclusion `spectrum ℝ (vbpTheta1 W T α) ⊆ Set.Icc (vbpSpecLower W hT α)
(vbpSpecUpper W hT α)`. -/
theorem vbpTheta1_spectrum_real_subset [Nonempty I] {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    spectrum ℝ (vbpTheta1 W T α) ⊆ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) := by
  intro r hr
  obtain ⟨v, hv, heig⟩ := (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul).mp hr
  let u : I → ℂ := Complex.ofReal ∘ v
  have hu : u ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 i))
  have heigC : ((vbpTheta1 W T α).map Complex.ofReal) *ᵥ u = (r : ℂ) • u := by
    rw [map_ofReal_mulVec, heig]; ext i; simp [u]
  simpa using (vbpTheta1_eigenvalue_mem_Icc hW hT hα hu heigC).2.2
end Theta1Enclosure

/-! ### 3. Characteristic polynomial, unit eigenvalue multiplicity, and repaired enclosure -/

section PreconditionedSpectrum
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Exact characteristic polynomial factorization
`((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).charpoly =
(vbpTheta1 W T α).charpoly * (X - 1) ^ Fintype.card I`. -/
theorem charpoly_vbpPrecond_inv_mul_cslBlockMatrix {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).charpoly =
      (vbpTheta1 W T α).charpoly * (Polynomial.X - 1) ^ Fintype.card I := by
  rw [Matrix.charpoly_mul_comm, cslBlockMatrix_mul_vbpPrecond_inv hT hα,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one]

/-- Complexified characteristic polynomial factorization of
`((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal`. -/
theorem charpoly_map_ofReal_vbpPrecond_inv_mul_cslBlockMatrix {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal).charpoly =
      ((vbpTheta1 W T α).map Complex.ofReal).charpoly *
        (Polynomial.X - 1) ^ Fintype.card I := by
  have hmap₁ :=
    Matrix.charpoly_map ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) Complex.ofRealHom
  have hmap₂ := Matrix.charpoly_map (vbpTheta1 W T α) Complex.ofRealHom
  change ((((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofRealHom).charpoly) =
    (((vbpTheta1 W T α).map Complex.ofRealHom).charpoly) * (Polynomial.X - 1) ^ Fintype.card I
  rw [hmap₁, hmap₂, charpoly_vbpPrecond_inv_mul_cslBlockMatrix hT hα, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
/-- Algebraic multiplicity lower bound `Fintype.card I ≤ charpoly.rootMultiplicity 1` for the
eigenvalue `1` of `(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T`. -/
theorem card_le_rootMultiplicity_one_charpoly_vbpPrecond_inv_mul {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    Fintype.card I ≤
      (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).charpoly).rootMultiplicity 1 := by
  rw [charpoly_vbpPrecond_inv_mul_cslBlockMatrix hT hα]
  have hne : (vbpTheta1 W T α).charpoly * (Polynomial.X - 1 : ℝ[X]) ^ Fintype.card I ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1))
  rw [Polynomial.rootMultiplicity_mul hne,
    show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.rootMultiplicity_X_sub_C_pow]
  exact Nat.le_add_left _ _
/-- Membership `1 ∈ spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)` when `[Nonempty I]`,
`T.PosDef`, and `0 ≤ α`. -/
theorem one_mem_spectrum_vbpPrecond_inv_mul [Nonempty I] {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    (1 : ℝ) ∈ spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_vbpPrecond_inv_mul_cslBlockMatrix hT hα, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
    zero_pow Fintype.card_pos.ne', mul_zero]
/-- Every complex root `ζ` of `(((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map
Complex.ofReal).charpoly` satisfies `ζ.im = 0`, `0 < ζ.re`, and
`ζ = 1 ∨ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)`. -/
theorem charpoly_map_ofReal_vbpPrecond_inv_mul_isRoot_mem [Nonempty I] {W T : Matrix I I ℝ}
    (hW : W.IsSymm) (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) {ζ : ℂ}
    (hroot :
      ((((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal).charpoly).IsRoot ζ) :
    ζ.im = 0 ∧ 0 < ζ.re ∧
      (ζ = 1 ∨ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)) := by
  rw [Polynomial.IsRoot, charpoly_map_ofReal_vbpPrecond_inv_mul_cslBlockMatrix hT hα,
    Polynomial.eval_mul, mul_eq_zero] at hroot
  rcases hroot with htheta | hone
  · obtain ⟨him, hpos, hmem⟩ := vbpTheta1_charpoly_isRoot_mem_Icc hW hT hα htheta
    exact ⟨him, hpos, Or.inr hmem⟩
  · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      pow_eq_zero_iff (Fintype.card_pos).ne', sub_eq_zero] at hone
    subst hone
    exact ⟨by simp, by simp, Or.inl rfl⟩
/-- Complex spectrum enclosure for `((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map
Complex.ofReal`. -/
theorem vbp_precond_spectrum_complex_subset [Nonempty I] {W T : Matrix I I ℝ}
    (hW : W.IsSymm) (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) {ζ : ℂ}
    (hζ : ζ ∈ spectrum ℂ (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal)) :
    ζ.im = 0 ∧ 0 < ζ.re ∧
      (ζ = 1 ∨ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)) :=
  charpoly_map_ofReal_vbpPrecond_inv_mul_isRoot_mem hW hT hα γ
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hζ)
/-- Repaired real spectrum inclusion `spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ⊆
{1} ∪ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α)`. -/
theorem vbp_precond_spectrum_real_subset [Nonempty I] {W T : Matrix I I ℝ}
    (hW : W.IsSymm) (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ⊆
      {1} ∪ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) := by
  intro r hr
  have hrootR := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr
  have hrootC :
      ((((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal).charpoly).IsRoot
        (r : ℂ) := by
    have hmap :=
      Matrix.charpoly_map ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) Complex.ofRealHom
    change ((((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofRealHom).charpoly).IsRoot
      (r : ℂ)
    rw [Polynomial.IsRoot, hmap, Polynomial.eval_map]
    change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom r) _ = 0
    rw [Polynomial.eval₂_at_apply, hrootR, map_zero]
  rcases (charpoly_map_ofReal_vbpPrecond_inv_mul_isRoot_mem hW hT hα γ hrootC).2.2 with
    hr1 | hrIcc
  · exact Or.inl (Complex.ofReal_inj.mp hr1)
  · exact Or.inr hrIcc
/-- Unit-eigenvalue multiplicity (`≥ Fintype.card I`) and repaired real/complex spectral
enclosure under `IsSymmIndefinite W`, `T.PosDef`, and `0 < α`. -/
theorem vbp_precond_eig_one_and_spectrum {W T : Matrix I I ℝ} (hW : IsSymmIndefinite W)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (1 : ℝ) ∈ spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ∧
      Fintype.card I ≤
        (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).charpoly).rootMultiplicity 1 ∧
      (∀ ζ ∈ (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal).charpoly.roots,
        ζ.im = 0 ∧ 0 < ζ.re ∧
          (ζ = 1 ∨ ζ.re ∈ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α))) ∧
      spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ⊆
        {1} ∪ Set.Icc (vbpSpecLower W hT α) (vbpSpecUpper W hT α) := by
  have : Nonempty I := hW.nonempty
  refine ⟨one_mem_spectrum_vbpPrecond_inv_mul hT hα.le,
    card_le_rootMultiplicity_one_charpoly_vbpPrecond_inv_mul hT hα.le,
    fun ζ hζ ↦ charpoly_map_ofReal_vbpPrecond_inv_mul_isRoot_mem hW.isSymm hT hα.le γ
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hζ),
    vbp_precond_spectrum_real_subset hW.isSymm hT hα.le γ⟩
end PreconditionedSpectrum

section UnrepairedCounterexample
/-- Concrete `Fin 2` witness under `IsSymmIndefinite W`, `T.PosDef`, `0 < α`, `0 < γ`, and
`(b - c) / 2 < α` showing `1 ∈ spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)` while
`vbpSpecUpper W PosDef.one α = 1 / 2 < 1`, refuting the spectral enclosure without `{1}`. -/
theorem vbp_theorem2_unrepaired_counterexample_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 3
    let γ : ℝ := 1
    IsSymmIndefinite W ∧ T.PosDef ∧ 0 < α ∧ 0 < γ ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
        (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α) ∧
      (1 : ℝ) ∈ spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ∧
      ¬ (spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) ⊆
        Set.Icc (vbpSpecLower W PosDef.one α) (vbpSpecUpper W PosDef.one α)) := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
  set T : Matrix (Fin 2) (Fin 2) ℝ := 1
  set α : ℝ := 3
  set γ : ℝ := 1
  have hWTW : W * T⁻¹ * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hcond : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
      (complexQuadForm (W * T⁻¹ * W) x.ofLp - complexQuadForm T x.ofLp) / 2 < α := by
    intro x _; rw [hWTW]
    change (complexQuadForm 1 x.ofLp - complexQuadForm 1 x.ofLp) / 2 < 3; norm_num
  have h1_mem : (1 : ℝ) ∈ spectrum ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) :=
    one_mem_spectrum_vbpPrecond_inv_mul PosDef.one (by norm_num : (0 : ℝ) ≤ α)
  have hTs_min : (PosDef.one : T.PosDef).isHermitian.isSymm.minEigenvalue = 1 := by
    set hTs := (PosDef.one : T.PosDef).isHermitian.isSymm
    refine le_antisymm ?_ (hTs.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ by simp)
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
    exact (hTs.eigenvalue_mem_Icc_of_mulVec_eq_smul hv (by simp)).1
  have hTs_max : (PosDef.one : T.PosDef).isHermitian.isSymm.maxEigenvalue = 1 := by
    set hTs := (PosDef.one : T.PosDef).isHermitian.isSymm
    refine le_antisymm (hTs.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ by simp) ?_
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
    exact (hTs.eigenvalue_mem_Icc_of_mulVec_eq_smul hv (by simp)).2
  have hW_max : W.maxSingularValue = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [maxSingularValue_eq_l2OpNorm]
    change ‖diagonal ![1, (-1 : ℝ)]‖ = 1
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i <;> norm_num
    · calc (1 : ℝ) = ‖(![1, (-1 : ℝ)] : Fin 2 → ℝ) 0‖ := by norm_num
        _ ≤ ‖(![1, (-1 : ℝ)] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0
  have hupper : vbpSpecUpper W PosDef.one α = 1 / 2 := by
    rw [vbpSpecUpper_def, hTs_min, hTs_max, hW_max]; norm_num [α]
  refine ⟨isSymmIndefinite_diagonal_one_neg_one, PosDef.one, by norm_num, by norm_num,
    hcond, h1_mem, fun hsub ↦ ?_⟩
  have h1_le := (hsub h1_mem).2
  linarith

end UnrepairedCounterexample

/-! ### 4. Annihilating polynomial and minimal polynomial degree bound `≤ n + 1` -/

section MinimalPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Candidate annihilating polynomial `(vbpTheta1 W T α).charpoly * (X - 1)` of degree `n + 1`. -/
noncomputable def vbpAnnihilatingPoly (W T : Matrix I I ℝ) (α : ℝ) : Polynomial ℝ :=
  (vbpTheta1 W T α).charpoly * (Polynomial.X - 1)
/-- Definitional expansion of `vbpAnnihilatingPoly`. -/
theorem vbpAnnihilatingPoly_def (W T : Matrix I I ℝ) (α : ℝ) :
    vbpAnnihilatingPoly W T α = (vbpTheta1 W T α).charpoly * (Polynomial.X - 1) := by rfl
/-- `vbpAnnihilatingPoly W T α` is monic. -/
theorem monic_vbpAnnihilatingPoly (W T : Matrix I I ℝ) (α : ℝ) :
    (vbpAnnihilatingPoly W T α).Monic := by
  rw [vbpAnnihilatingPoly_def,
    show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp]
  exact (Matrix.charpoly_monic _).mul (Polynomial.monic_X_sub_C 1)
/-- The natural degree of `vbpAnnihilatingPoly W T α` equals `Fintype.card I + 1`. -/
theorem natDegree_vbpAnnihilatingPoly (W T : Matrix I I ℝ) (α : ℝ) :
    (vbpAnnihilatingPoly W T α).natDegree = Fintype.card I + 1 := by
  rw [vbpAnnihilatingPoly_def,
    show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.natDegree_mul (Matrix.charpoly_monic _).ne_zero (Polynomial.X_sub_C_ne_zero 1),
    Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_X_sub_C]
private lemma fromBlocks_upper_pow (Θ₁ Θ₂ : Matrix I I ℝ) (k : ℕ) :
    ∃ N₁₂ : Matrix I I ℝ,
      (fromBlocks Θ₁ Θ₂ (0 : Matrix I I ℝ) (1 : Matrix I I ℝ)) ^ k =
        fromBlocks (Θ₁ ^ k) N₁₂ 0 1 := by
  induction k with
  | zero => exact ⟨0, by simp [fromBlocks_one]⟩
  | succ k ih =>
    obtain ⟨N₁₂, hN⟩ := ih
    refine ⟨Θ₁ ^ k * Θ₂ + N₁₂, ?_⟩
    rw [pow_succ, hN, fromBlocks_multiply]; simp [pow_succ]
private lemma aeval_fromBlocks_upper (Θ₁ Θ₂ : Matrix I I ℝ) (p : Polynomial ℝ) :
    ∃ M₁₂ : Matrix I I ℝ,
      Polynomial.aeval (fromBlocks Θ₁ Θ₂ (0 : Matrix I I ℝ) (1 : Matrix I I ℝ)) p =
        fromBlocks (Polynomial.aeval Θ₁ p) M₁₂ 0 (Polynomial.eval 1 p • 1) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    obtain ⟨M₁, hM₁⟩ := hp; obtain ⟨M₂, hM₂⟩ := hq
    exact ⟨M₁ + M₂, by
      rw [map_add, hM₁, hM₂, fromBlocks_add, map_add, zero_add, Polynomial.eval_add, add_smul]⟩
  · intro n a
    obtain ⟨N₁₂, hN⟩ := fromBlocks_upper_pow Θ₁ Θ₂ n
    refine ⟨a • N₁₂, ?_⟩
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, hN, fromBlocks_smul, smul_zero, Polynomial.eval_monomial, one_pow, mul_one]
/-- Block upper-triangular annihilation identity: for any `Θ₁, Θ₂ : Matrix I I ℝ`,
`Polynomial.aeval (fromBlocks Θ₁ Θ₂ 0 1) (Θ₁.charpoly * (X - 1)) = 0`. -/
theorem aeval_charpoly_mul_sub_one_fromBlocks (Θ₁ Θ₂ : Matrix I I ℝ) :
    Polynomial.aeval (fromBlocks Θ₁ Θ₂ (0 : Matrix I I ℝ) (1 : Matrix I I ℝ))
        (Θ₁.charpoly * (Polynomial.X - 1)) = 0 := by
  set B := fromBlocks Θ₁ Θ₂ (0 : Matrix I I ℝ) (1 : Matrix I I ℝ)
  obtain ⟨M₁₂, hM₁₂⟩ := aeval_fromBlocks_upper Θ₁ Θ₂ Θ₁.charpoly
  rw [Matrix.aeval_self_charpoly Θ₁] at hM₁₂
  have hB_sub : Polynomial.aeval B (Polynomial.X - 1 : ℝ[X]) = fromBlocks (Θ₁ - 1) Θ₂ 0 0 := by
    rw [map_sub, Polynomial.aeval_X, map_one]; ext (i | i) (j | j) <;> simp [B, ← fromBlocks_one]
  rw [map_mul, hM₁₂, hB_sub, fromBlocks_multiply]; simp
private lemma aeval_conj_eq {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℝ} (hP : IsUnit P) (p : Polynomial ℝ) :
    Polynomial.aeval (P⁻¹ * M * P) p = P⁻¹ * Polynomial.aeval M p * P := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hpow : ∀ k : ℕ, (P⁻¹ * M * P) ^ k = P⁻¹ * M ^ k * P := by
    intro k; induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, nonsing_inv_mul P hdet]
    | succ k ih =>
      calc (P⁻¹ * M * P) ^ (k + 1)
          = (P⁻¹ * M ^ k * P) * (P⁻¹ * M * P) := by rw [pow_succ, ih]
        _ = P⁻¹ * M ^ k * (P * P⁻¹) * M * P := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * M ^ (k + 1) * P := by
          rw [mul_nonsing_inv P hdet, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq; rw [map_add, hp, hq, map_add, Matrix.mul_add, Matrix.add_mul]
  · intro k a
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, hpow k, Matrix.mul_smul]
/-- Annihilation identity `Polynomial.aeval ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)
(vbpAnnihilatingPoly W T α) = 0` when `T.PosDef` and `0 ≤ α`. -/
theorem aeval_vbpAnnihilatingPoly_eq_zero {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    Polynomial.aeval ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)
        (vbpAnnihilatingPoly W T α) = 0 := by
  set P := vbpPrecond W T α γ
  set A := cslBlockMatrix W T
  have hP : IsUnit P := isUnit_vbpPrecond hT hα
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hconj : P⁻¹ * A = P⁻¹ * (A * P⁻¹) * P := by
    calc P⁻¹ * A = P⁻¹ * A * 1 := by rw [Matrix.mul_one]
      _ = P⁻¹ * A * (P⁻¹ * P) := by rw [nonsing_inv_mul P hdet]
      _ = P⁻¹ * (A * P⁻¹) * P := by simp only [Matrix.mul_assoc]
  rw [hconj, aeval_conj_eq hP, cslBlockMatrix_mul_vbpPrecond_inv hT hα, vbpAnnihilatingPoly_def,
    aeval_charpoly_mul_sub_one_fromBlocks, Matrix.mul_zero, Matrix.zero_mul]
/-- Minimal polynomial degree bound
`(minpoly ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)).natDegree ≤ Fintype.card I + 1` when
`T.PosDef` and `0 ≤ α`. -/
theorem minpoly_natDegree_vbpPrecond_inv_mul_le {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    (minpoly ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)).natDegree ≤ Fintype.card I + 1 := by
  have hdeg := minpoly.degree_le_of_ne_zero ℝ ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)
    (monic_vbpAnnihilatingPoly W T α).ne_zero (aeval_vbpAnnihilatingPoly_eq_zero hT hα)
  exact (Polynomial.natDegree_le_natDegree hdeg).trans_eq (natDegree_vbpAnnihilatingPoly W T α)
/-- Complex minimal polynomial degree bound
`(minpoly ℂ (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal)).natDegree ≤
Fintype.card I + 1` when `T.PosDef` and `0 ≤ α`. -/
theorem minpoly_natDegree_vbpPrecond_inv_mul_complex_le {W T : Matrix I I ℝ} {α γ : ℝ}
    (hT : T.PosDef) (hα : 0 ≤ α) :
    (minpoly ℂ (((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T).map Complex.ofReal)).natDegree ≤
      Fintype.card I + 1 := by
  set M := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
  let pC : Polynomial ℂ := (vbpAnnihilatingPoly W T α).map Complex.ofRealHom
  have hpC_monic : pC.Monic := (monic_vbpAnnihilatingPoly W T α).map Complex.ofRealHom
  have hcomp :
      (algebraMap ℂ (Matrix (I ⊕ I) (I ⊕ I) ℂ)).comp Complex.ofRealHom =
        Complex.ofRealHom.mapMatrix.comp (algebraMap ℝ (Matrix (I ⊕ I) (I ⊕ I) ℝ)) := by
    ext r i j
    simp only [RingHom.coe_comp, Function.comp_apply, Algebra.algebraMap_eq_smul_one,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  have hannC : Polynomial.aeval (M.map Complex.ofReal) pC = 0 := by
    have hmap : M.map Complex.ofReal = Complex.ofRealHom.mapMatrix M := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, hmap,
      ← Polynomial.hom_eval₂ (vbpAnnihilatingPoly W T α)
        (algebraMap ℝ (Matrix (I ⊕ I) (I ⊕ I) ℝ)) Complex.ofRealHom.mapMatrix M,
      ← Polynomial.aeval_def, aeval_vbpAnnihilatingPoly_eq_zero hT hα, map_zero]
  have hdeg := minpoly.degree_le_of_ne_zero ℂ (M.map Complex.ofReal) hpC_monic.ne_zero hannC
  exact (Polynomial.natDegree_le_natDegree hdeg).trans_eq
    (((monic_vbpAnnihilatingPoly W T α).natDegree_map Complex.ofRealHom).trans
      (natDegree_vbpAnnihilatingPoly W T α))
end MinimalPolynomial

section PrecondBlockDiscrepancy
/-- Concrete `Fin 2` witness under `IsSymmIndefinite W`, `T.PosDef`, `0 < α`, and `0 < γ` showing
`(vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T ≠ fromBlocks (vbpTheta1 W T α) (vbpTheta2 W T α γ)
0 1`. -/
theorem vbp_left_precond_ne_upper_block_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 3
    let γ : ℝ := 1
    IsSymmIndefinite W ∧ T.PosDef ∧ 0 < α ∧ 0 < γ ∧
      (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T ≠
        fromBlocks (vbpTheta1 W T α) (vbpTheta2 W T α γ) 0 1 := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (-1 : ℝ)]
  set T : Matrix (Fin 2) (Fin 2) ℝ := 1
  set α : ℝ := 3
  set γ : ℝ := 1
  have hinv4 : (T + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (4 : ℝ)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, α, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  refine ⟨isSymmIndefinite_diagonal_one_neg_one, PosDef.one, by norm_num, by norm_num, fun h ↦ ?_⟩
  have h21 := congr_arg (fun M ↦ M (Sum.inr 0) (Sum.inl 0)) h
  rw [vbpPrecond_inv (PosDef.one : T.PosDef) (by norm_num : (0 : ℝ) ≤ α), hinv4,
    cslBlockMatrix_def, fromBlocks_multiply] at h21
  simp only [fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two] at h21
  norm_num [W, T, α, γ] at h21
end PrecondBlockDiscrepancy

/-! ### 5. Exact-arithmetic GMRES termination in at most `n + 1` steps -/

section GMRESTermination
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma isUnit_vbpPrecond_inv_mul_cslBlockMatrix {W T : Matrix I I ℝ} (hW : W.IsSymm)
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    IsUnit ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T) :=
  (isUnit_nonsing_inv_iff.mpr (isUnit_vbpPrecond hT hα)).mul (isUnit_cslBlockMatrix hW hT)
private lemma inv_vbpPrecond_inv_mul_toEuclideanLin {W T : Matrix I I ℝ}
    (hT : T.PosDef) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) (d : EuclideanSpace ℝ (I ⊕ I)) :
    ((vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T)⁻¹.toEuclideanLin
        (((vbpPrecond W T α γ)⁻¹).toEuclideanLin d) =
      (cslBlockMatrix W T)⁻¹.toEuclideanLin d := by
  have hP_det : IsUnit (vbpPrecond W T α γ).det :=
    (vbpPrecond W T α γ).isUnit_iff_isUnit_det.mp (isUnit_vbpPrecond hT hα)
  apply WithLp.ofLp_injective 2
  simp only [toLpLin_apply, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hP_det, mulVec_mulVec]
  rw [Matrix.mul_assoc, mul_nonsing_inv _ hP_det, Matrix.mul_one]
/-- Exact-arithmetic GMRES residual vanishing `b_prec - A_prec.toEuclideanLin
(A_prec.gmresIterate b_prec x₀ k) = 0` for `Fintype.card I + 1 ≤ k`. -/
theorem vbp_gmres_residual_eq_zero {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) (d x₀ : EuclideanSpace ℝ (I ⊕ I)) {k : ℕ}
    (hk : Fintype.card I + 1 ≤ k) :
    let A_prec := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
    let b_prec := ((vbpPrecond W T α γ)⁻¹).toEuclideanLin d
    b_prec - A_prec.toEuclideanLin (A_prec.gmresIterate b_prec x₀ k) = 0 :=
  (Matrix.gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le
    (isUnit_vbpPrecond_inv_mul_cslBlockMatrix hW hT hα γ)
    ((minpoly_natDegree_vbpPrecond_inv_mul_le hT hα).trans hk) _ x₀).1
/-- Exact-arithmetic GMRES solution agreement `A_prec.gmresIterate b_prec x₀ k =
(cslBlockMatrix W T)⁻¹.toEuclideanLin d` for `Fintype.card I + 1 ≤ k`. -/
theorem vbp_gmres_eq_exact_sol {W T : Matrix I I ℝ} (hW : W.IsSymm) (hT : T.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) (d x₀ : EuclideanSpace ℝ (I ⊕ I)) {k : ℕ}
    (hk : Fintype.card I + 1 ≤ k) :
    let A_prec := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
    let b_prec := ((vbpPrecond W T α γ)⁻¹).toEuclideanLin d
    A_prec.gmresIterate b_prec x₀ k = (cslBlockMatrix W T)⁻¹.toEuclideanLin d := by
  dsimp only
  exact (Matrix.gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le
    (isUnit_vbpPrecond_inv_mul_cslBlockMatrix hW hT hα γ)
    ((minpoly_natDegree_vbpPrecond_inv_mul_le hT hα).trans hk) _ x₀).2.trans
    (inv_vbpPrecond_inv_mul_toEuclideanLin hT hα γ d)
/-- Exact-arithmetic GMRES termination in `Fintype.card I + 1` steps under `IsSymmIndefinite W`,
`T.PosDef`, and `0 < α`. -/
theorem vbp_gmres_terminates_in_card_add_one {W T : Matrix I I ℝ} (hW : IsSymmIndefinite W)
    (hT : T.PosDef) {α : ℝ} (hα : 0 < α) (γ : ℝ) (d x₀ : EuclideanSpace ℝ (I ⊕ I)) :
    let A_prec := (vbpPrecond W T α γ)⁻¹ * cslBlockMatrix W T
    let b_prec := ((vbpPrecond W T α γ)⁻¹).toEuclideanLin d
    b_prec - A_prec.toEuclideanLin (A_prec.gmresIterate b_prec x₀ (Fintype.card I + 1)) = 0 ∧
      A_prec.gmresIterate b_prec x₀ (Fintype.card I + 1) =
        (cslBlockMatrix W T)⁻¹.toEuclideanLin d :=
  ⟨vbp_gmres_residual_eq_zero hW.isSymm hT hα.le γ d x₀ le_rfl,
    vbp_gmres_eq_exact_sol hW.isSymm hT hα.le γ d x₀ le_rfl⟩
end GMRESTermination

end Papers.arxiv_2608_29985
