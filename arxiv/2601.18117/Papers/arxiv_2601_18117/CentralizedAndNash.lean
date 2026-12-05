module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18117.Defs

import PaperLib.Analysis.Matrix.Perturbation

/-!
# Negative Definiteness, Centralized Optimum, and Nash Equilibrium

Formalizes Sections 2–3 and Appendices A, B.1–B.4 of `paper.tex`
(`arXiv:2601.18117v2`, Chen–Jiang–Jasin) without assuming symmetry of `B`: real/complex
Gershgorin localization and invertibility of `B` (`claim:eigenvalue`), Loewner bounds and negative
definiteness of `B_s = symmPart B` (`lem:B-negdef`), strict concavity and closed-form centralized
optimality (`thm:central-opt`), Nash FOCs (`prop:FOC-Nash`), negative definiteness of
`symmPart A^NE`, strong monotonicity, and invertibility of `A^NE` (`lem:A-negdef`,
`rem:learning`), unique Nash equilibrium (`thm:NE-characterization`), and a `2 × 2` witness.

## Main declarations

- `rowAbsSum_le_of_twoSided`, `colAbsSum_le_of_twoSided`, `claim_eigenvalue_gershgorin`,
  `claim_eigenvalue_gershgorin_complex`, `demandMatrix_complexEigenvalue_re_neg`,
  `demandMatrix_isUnit`, `symmPart_eigenvalues_mem_gershgorin` (`claim:eigenvalue`).
- `symmPart_offDiagAbsSum_le`, `neg_symmPart_quadratic_bounds`, `neg_symmPart_loewner_bounds`,
  `neg_symmPart_posDef`, `symmPart_eigenvalues_neg`, `symmPart_isUnit`, `neg_symmPart_inv_posDef`,
  `demandMatrix_dotProduct_neg` (`lem:B-negdef`).
- `revenue_sub_centralOptimal`, `revenue_centralOptimalPrice`, `revenue_centralOptimalPrice_pos`,
  `strictConcaveOn_revenue`, `centralOptimalPrice_uniqueMax`, `centralOptimalPrice_isMax`,
  `existsUnique_max_revenue` (`thm:central-opt`).
- `pricingPayoff_update_sub`, `bestResponse_unique`, `isPricingNashEquilibrium_iff_foc`,
  `foc_iff_nashMatrix_mulVec`, `isPricingNashEquilibrium_iff_nashMatrix_mulVec`,
  `symmPart_nashMatrix_eq`, `neg_symmPart_nashMatrix_quadratic_lo`,
  `neg_symmPart_nashMatrix_posDef`, `neg_marginalRevenue_stronglyMonotone`, `nashMatrix_isUnit`,
  `isPricingNashEquilibrium_iff_eq`, `existsUnique_isPricingNashEquilibrium`,
  `asymmetric_diagDom_pricing_witness`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2601_18117

/-! ### Gershgorin Localization, Dominance Helpers, and Negative Definiteness of `B_s` -/

section DemandNegDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row off-diagonal absolute sum bound extracted from two-sided diagonal dominance. -/
theorem rowAbsSum_le_of_twoSided {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, |B i j| ≤ μ * |B i i| :=
  (le_max_left _ _).trans (hB_dom i)

/-- Column off-diagonal absolute sum bound extracted from two-sided diagonal dominance. -/
theorem colAbsSum_le_of_twoSided {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, |B j i| ≤ μ * |B i i| :=
  (le_max_right _ _).trans (hB_dom i)

/-- **Gershgorin eigenvalue localization (real form)** (`claim:eigenvalue`). -/
theorem claim_eigenvalue_gershgorin (B : Matrix ι ι ℝ) {x : ι → ℝ} {lam : ℝ}
    (hx : x ≠ 0) (hBx : B *ᵥ x = lam • x) :
    ∃ i : ι, |lam - B i i| ≤ ∑ j ∈ Finset.univ.erase i, |B i j| := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hBx hx
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hi
  exact ⟨i, by simpa only [Real.norm_eq_abs] using hi⟩

/-- **Gershgorin eigenvalue localization (complex form)** (`claim:eigenvalue`): every complex
eigenvalue `lam` of `B` lies in a complex disk `‖lam - (B i i : ℂ)‖ ≤ ∑ j ≠ i, |B i j|`. -/
theorem claim_eigenvalue_gershgorin_complex (B : Matrix ι ι ℝ) {x : ι → ℂ} {lam : ℂ}
    (hx : x ≠ 0) (hBx : (B.map Complex.ofReal) *ᵥ x = lam • x) :
    ∃ i : ι, ‖lam - (B i i : ℂ)‖ ≤ ∑ j ∈ Finset.univ.erase i, |B i j| := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hBx hx
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hi
  exact ⟨i, by simpa only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs] using hi⟩

/-- Under negative own-price effects, `μ < 1`, and row dominance, every complex eigenvalue of `B`
has strictly negative real part (`claim:eigenvalue`). -/
theorem demandMatrix_complexEigenvalue_re_neg {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ μ * |B i i|)
    {x : ι → ℂ} {lam : ℂ} (hx : x ≠ 0) (hBx : (B.map Complex.ofReal) *ᵥ x = lam • x) :
    lam.re < 0 := by
  obtain ⟨i, hi⟩ := claim_eigenvalue_gershgorin_complex B hx hBx
  have hre : lam.re - B i i ≤ ‖lam - (B i i : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm (lam - (B i i : ℂ))
  have hle : lam.re - B i i ≤ μ * (-B i i) :=
    hre.trans (hi.trans ((hB_dom i).trans_eq (by rw [abs_of_neg (hB_neg i)])))
  nlinarith [mul_lt_mul_of_pos_right hμ1 (neg_pos.mpr (hB_neg i))]

/-- Under negative own-price effects and strict row diagonal dominance `μ < 1`, `-B` is strictly
row diagonally dominant. -/
theorem neg_demandMatrix_isStrictlyRowDiagDominant {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ μ * |B i i|) :
    (-B).IsStrictlyRowDiagDominant := fun i ↦ by
  rw [Matrix.offDiagRowSum_def, Matrix.neg_apply, Real.norm_eq_abs, abs_neg,
    abs_of_neg (hB_neg i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖(-B) i j‖ = ∑ j ∈ Finset.univ.erase i, |B i j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.neg_apply, norm_neg, Real.norm_eq_abs]
  rw [hsum]
  exact ((hB_dom i).trans_eq (by rw [abs_of_neg (hB_neg i)])).trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hμ1 (neg_pos.mpr (hB_neg i)))

/-- Under negative own-price effects and strict row diagonal dominance, possibly asymmetric `B` is
invertible (`claim:eigenvalue`). -/
theorem demandMatrix_isUnit {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ μ * |B i i|) :
    IsUnit B := by
  simpa only [neg_neg] using
    (neg_demandMatrix_isStrictlyRowDiagDominant hB_neg hμ1 hB_dom).isUnit.neg

/-- Every eigenvalue of `symmPart B` lies in one of its Gershgorin intervals. -/
theorem symmPart_eigenvalues_mem_gershgorin (B : Matrix ι ι ℝ) (k : ι) :
    ∃ i : ι, |(isHermitian_symmPart B).eigenvalues k - B i i| ≤
      ∑ j ∈ Finset.univ.erase i, |symmPart B i j| := by
  set hH := isHermitian_symmPart B
  have hne : (hH.eigenvectorBasis k).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hH.eigenvectorBasis.norm_eq_one k
    have hz : hH.eigenvectorBasis k = 0 := WithLp.ofLp_injective 2 h0
    rw [hz, norm_zero] at hnorm; exact zero_ne_one hnorm
  obtain ⟨i, hi⟩ := claim_eigenvalue_gershgorin (symmPart B) hne (hH.mulVec_eigenvectorBasis k)
  exact ⟨i, by simpa only [show symmPart B i i = B i i by rw [symmPart_apply]; ring] using hi⟩

/-- Under negative own-price effects and two-sided diagonal dominance, each row off-diagonal sum
of `symmPart B` is bounded by `μ * (-B i i)` (`lem:B-negdef`). -/
theorem symmPart_offDiagAbsSum_le {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, |symmPart B i j| ≤ μ * (-B i i) := by
  have hrow : ∑ j ∈ Finset.univ.erase i, |B i j| ≤ μ * (-B i i) := by
    simpa only [abs_of_neg (hB_neg i)] using rowAbsSum_le_of_twoSided hB_dom i
  have hcol : ∑ j ∈ Finset.univ.erase i, |B j i| ≤ μ * (-B i i) := by
    simpa only [abs_of_neg (hB_neg i)] using colAbsSum_le_of_twoSided hB_dom i
  have hpt : ∑ j ∈ Finset.univ.erase i, |symmPart B i j| ≤
      (∑ j ∈ Finset.univ.erase i, |B i j| + ∑ j ∈ Finset.univ.erase i, |B j i|) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [symmPart_apply, abs_div,
        abs_two]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  linarith

private lemma dotProduct_ownPriceDiag_mulVec_eq_norm_sq (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (ownPriceDiag B *ᵥ v) = ∑ i, (-B i i) * ‖v i‖ ^ 2 := by
  simp only [dotProduct, ownPriceDiag_def, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype ι] in
private lemma ownPriceDiag_posDef_aux {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    (ownPriceDiag B).PosDef := by
  rw [ownPriceDiag_def, Matrix.posDef_diagonal_iff]; exact fun i ↦ neg_pos.mpr (hB_neg i)

/-- Quadratic-form bounds `(1 - μ) vᵀ D v ≤ vᵀ (-B_s) v ≤ (1 + μ) vᵀ D v` (`lem:B-negdef`). -/
theorem neg_symmPart_quadratic_bounds {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    (v : ι → ℝ) :
    (1 - μ) * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) ≤ v ⬝ᵥ ((-symmPart B) *ᵥ v) ∧
      v ⬝ᵥ ((-symmPart B) *ᵥ v) ≤ (1 + μ) * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) := by
  have hD_eq := dotProduct_ownPriceDiag_mulVec_eq_norm_sq B v
  have hlo := (isHermitian_symmPart B).neg.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct v
  have hhi := (isHermitian_symmPart B).sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct v
  simp only [RCLike.re_to_real, star_trivial] at hlo hhi
  have hoff : ∀ i, (symmPart B).offDiagRowSum i ≤ μ * (-B i i) := fun i ↦ by
    simpa only [Matrix.offDiagRowSum_def, Real.norm_eq_abs] using
      symmPart_offDiagAbsSum_le hB_neg hB_dom i
  have hlo_sum : (1 - μ) * ∑ i, (-B i i) * ‖v i‖ ^ 2 ≤
      ∑ i, ((-symmPart B) i i - (-symmPart B).offDiagRowSum i) * ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (-symmPart B) i i = -B i i := by rw [Matrix.neg_apply, symmPart_apply]; ring
    have h2 : (-symmPart B).offDiagRowSum i = (symmPart B).offDiagRowSum i := by
      simp only [Matrix.offDiagRowSum_def, Matrix.neg_apply, norm_neg]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hoff i]) (sq_nonneg _)
  have hhi_sum : -(1 + μ) * ∑ i, (-B i i) * ‖v i‖ ^ 2 ≤
      ∑ i, (symmPart B i i - (symmPart B).offDiagRowSum i) * ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : symmPart B i i = B i i := by rw [symmPart_apply]; ring
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hoff i]) (sq_nonneg _)
  have hneg : v ⬝ᵥ ((-symmPart B) *ᵥ v) = -(v ⬝ᵥ (symmPart B *ᵥ v)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hD_eq]; exact ⟨hlo_sum.trans hlo, by linarith [hhi_sum.trans hhi, hneg]⟩

/-- Loewner matrix bounds `(1 - μ) • D ≤ -B_s ≤ (1 + μ) • D` (`lem:B-negdef`). -/
theorem neg_symmPart_loewner_bounds {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (1 - μ) • ownPriceDiag B ≤ -symmPart B ∧ -symmPart B ≤ (1 + μ) • ownPriceDiag B := by
  have hD : (ownPriceDiag B).IsHermitian := by
    rw [ownPriceDiag_def]; exact Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hH : (-symmPart B).IsHermitian := (isHermitian_symmPart B).neg
  rw [Matrix.le_iff, Matrix.le_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hH.sub (hD.smul (IsSelfAdjoint.all (1 - μ)))) fun v ↦ ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hD.smul (IsSelfAdjoint.all (1 + μ))).sub hH) fun v ↦ ?_⟩
  · simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul,
      smul_eq_mul, sub_nonneg] using (neg_symmPart_quadratic_bounds hB_neg hB_dom v).1
  · simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul,
      smul_eq_mul, sub_nonneg] using (neg_symmPart_quadratic_bounds hB_neg hB_dom v).2

/-- **Negative definiteness of the symmetric part** (`lem:B-negdef`): under negative own-price
effects and two-sided strict diagonal dominance `μ < 1`, `-B_s` is symmetric positive definite. -/
theorem neg_symmPart_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (-symmPart B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_symmPart B).neg fun v hv ↦ ?_
  have hD : 0 < v ⬝ᵥ (ownPriceDiag B *ᵥ v) := by
    simpa only [star_trivial] using (ownPriceDiag_posDef_aux hB_neg).dotProduct_mulVec_pos hv
  simpa only [star_trivial] using
    (mul_pos (sub_pos.mpr hμ1) hD).trans_le (neg_symmPart_quadratic_bounds hB_neg hB_dom v).1

/-- Every eigenvalue of `symmPart B` is strictly negative (`lem:B-negdef`). -/
theorem symmPart_eigenvalues_neg {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (k : ι) :
    (isHermitian_symmPart B).eigenvalues k < 0 := by
  obtain ⟨i, hi⟩ := symmPart_eigenvalues_mem_gershgorin B k
  have hle : (isHermitian_symmPart B).eigenvalues k - B i i ≤ μ * (-B i i) :=
    (le_abs_self _).trans (hi.trans (symmPart_offDiagAbsSum_le hB_neg hB_dom i))
  nlinarith [mul_lt_mul_of_pos_right hμ1 (neg_pos.mpr (hB_neg i))]

/-- Under negative own-price effects and two-sided strict diagonal dominance, `symmPart B` is
invertible (`lem:B-negdef`). -/
theorem symmPart_isUnit {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    IsUnit (symmPart B) := by
  simpa only [neg_neg] using (neg_symmPart_posDef hB_neg hμ1 hB_dom).isUnit.neg

private theorem inv_neg_matrix {A : Matrix ι ι ℝ} (hA : IsUnit A) : (-A)⁻¹ = -A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul _ hdet]

/-- Under negative own-price effects and two-sided strict diagonal dominance, `-B_s⁻¹` is
symmetric positive definite (`lem:B-negdef`). -/
theorem neg_symmPart_inv_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (-(symmPart B)⁻¹).PosDef := by
  have hneg := neg_symmPart_posDef hB_neg hμ1 hB_dom
  have hunit : IsUnit (symmPart B) := by simpa only [neg_neg] using hneg.isUnit.neg
  simpa only [inv_neg_matrix hunit] using hneg.inv

/-- The quadratic form `xᵀ B x` is strictly negative on nonzero vectors (`lem:B-negdef`). -/
theorem demandMatrix_dotProduct_neg {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    {x : ι → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ (B *ᵥ x) < 0 := by
  rw [← dotProduct_symmPart_mulVec]
  have hpos := (neg_symmPart_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos hx
  simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos] using hpos

end DemandNegDef

/-! ### Centralized Pricing Optimization -/

section CentralizedOptimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mulVec_inv_mulVec {A : Matrix ι ι ℝ} (hA : IsUnit A) (v : ι → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det A |>.mp hA),
    Matrix.one_mulVec]

omit [DecidableEq ι] in
private theorem symmetric_quadratic_expand {A : Matrix ι ι ℝ} (hA_symm : A.IsSymm)
    (x y : ι → ℝ) :
    (x - y) ⬝ᵥ (A *ᵥ (x - y)) =
      x ⬝ᵥ (A *ᵥ x) - 2 * (y ⬝ᵥ (A *ᵥ x)) + y ⬝ᵥ (A *ᵥ y) := by
  have hsym : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm.eq, dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring

/-- Completing-the-square identity for `revenue a B` around `centralOptimalPrice B a`. -/
theorem revenue_sub_centralOptimal {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (p : ι → ℝ) :
    revenue a B p = -(1 / 4 : ℝ) * (a ⬝ᵥ ((symmPart B)⁻¹ *ᵥ a)) -
        (p - centralOptimalPrice B a) ⬝ᵥ ((-symmPart B) *ᵥ (p - centralOptimalPrice B a)) := by
  have hunit := symmPart_isUnit hB_neg hμ1 hB_dom
  have hsymm := isSymm_symmPart B
  set pStar := centralOptimalPrice B a
  have hBp : symmPart B *ᵥ pStar = (-(1 / 2 : ℝ)) • a := by
    dsimp only [pStar]; rw [centralOptimalPrice_def, Matrix.mulVec_smul, mulVec_inv_mulVec hunit]
  have hquad : (p - pStar) ⬝ᵥ ((-symmPart B) *ᵥ (p - pStar)) =
      -(p ⬝ᵥ (symmPart B *ᵥ p) - 2 * (pStar ⬝ᵥ (symmPart B *ᵥ p)) +
        pStar ⬝ᵥ (symmPart B *ᵥ pStar)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, symmetric_quadratic_expand hsymm p pStar]
  have hcross : pStar ⬝ᵥ (symmPart B *ᵥ p) = -(1 / 2 : ℝ) * (a ⬝ᵥ p) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, hBp, smul_dotProduct,
      smul_eq_mul]
  have hself : pStar ⬝ᵥ (symmPart B *ᵥ pStar) = (1 / 4 : ℝ) * (a ⬝ᵥ ((symmPart B)⁻¹ *ᵥ a)) := by
    dsimp only [pStar]
    rw [hBp, centralOptimalPrice_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm]; ring
  rw [revenue_eq_symmPart, hquad, hcross, hself]; ring

/-- **Closed-form centralized optimal revenue** (`thm:central-opt`):
`R(p*) = -(1/4) aᵀ B_s⁻¹ a`. -/
theorem revenue_centralOptimalPrice {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    revenue a B (centralOptimalPrice B a) = -(1 / 4 : ℝ) * (a ⬝ᵥ ((symmPart B)⁻¹ *ᵥ a)) := by
  simpa only [sub_self, Matrix.mulVec_zero, dotProduct_zero, sub_zero] using
    revenue_sub_centralOptimal a hB_neg hμ1 hB_dom (centralOptimalPrice B a)

/-- **Positivity of centralized optimal revenue**: whenever `a ≠ 0`, `R(p*) > 0`. -/
theorem revenue_centralOptimalPrice_pos {B : Matrix ι ι ℝ} {μ : ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    0 < revenue a B (centralOptimalPrice B a) := by
  rw [revenue_centralOptimalPrice a hB_neg hμ1 hB_dom]
  have hpos := (neg_symmPart_inv_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos ha
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos] at hpos; linarith

/-- Strict concavity of total revenue `R(p)` on `ℝ^N`. -/
theorem strictConcaveOn_revenue {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    StrictConcaveOn ℝ Set.univ (revenue a B) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hpd := (neg_symmPart_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)
  have hsym : x ⬝ᵥ (symmPart B *ᵥ y) = y ⬝ᵥ (symmPart B *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_symmPart B).eq,
      dotProduct_comm]
  have hdiff : revenue a B (u • x + v • y) - (u * revenue a B x + v * revenue a B y) =
      u * v * ((x - y) ⬝ᵥ ((-symmPart B) *ᵥ (x - y))) := by
    have hv1 : v = 1 - u := by linarith
    subst hv1
    simp only [revenue_eq_symmPart, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.neg_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_neg,
      add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    rw [hsym]; ring
  have hpos : 0 < u * v * ((x - y) ⬝ᵥ ((-symmPart B) *ᵥ (x - y))) := by
    simpa only [star_trivial] using mul_pos (mul_pos hu hv) hpd
  rw [smul_eq_mul, smul_eq_mul]; linarith

/-- `centralOptimalPrice B a` strictly dominates every other price vector (`thm:central-opt`). -/
theorem centralOptimalPrice_uniqueMax {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    {p : ι → ℝ} (hp : p ≠ centralOptimalPrice B a) :
    revenue a B p < revenue a B (centralOptimalPrice B a) := by
  have hsub := revenue_sub_centralOptimal a hB_neg hμ1 hB_dom p
  have hopt := revenue_centralOptimalPrice a hB_neg hμ1 hB_dom
  have hpd := (neg_symmPart_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos (sub_ne_zero.mpr hp)
  simp only [star_trivial] at hpd; linarith

/-- `centralOptimalPrice B a` is a global maximizer of `revenue a B` (`thm:central-opt`). -/
theorem centralOptimalPrice_isMax {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    IsMaxOn (revenue a B) Set.univ (centralOptimalPrice B a) := fun p _ ↦
  if hp : p = centralOptimalPrice B a then hp ▸ le_rfl
  else (centralOptimalPrice_uniqueMax a hB_neg hμ1 hB_dom hp).le

/-- **Existence and uniqueness of centralized optimal prices** (`thm:central-opt`). -/
theorem existsUnique_max_revenue {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    ∃! p : ι → ℝ, IsMaxOn (revenue a B) Set.univ p :=
  ⟨centralOptimalPrice B a, centralOptimalPrice_isMax a hB_neg hμ1 hB_dom, fun _ hp ↦ by
    by_contra hne
    exact (centralOptimalPrice_uniqueMax a hB_neg hμ1 hB_dom hne).not_ge (hp (Set.mem_univ _))⟩

end CentralizedOptimization

/-! ### Decentralized Pricing Game, FOCs, and Nash Equilibrium -/

section DecentralizedGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic difference identity for unilateral price deviations by player `i`. -/
theorem pricingPayoff_update_sub (a : ι → ℝ) (B : Matrix ι ι ℝ) (i : ι) (p : ι → ℝ) (p' : ℝ) :
    pricingPayoff a B i (Function.update p i p') - pricingPayoff a B i p =
      (p' - p i) * (a i + 2 * B i i * p i + ∑ j ∈ Finset.univ.erase i, B i j * p j) +
        B i i * (p' - p i) ^ 2 := by
  rw [pricingPayoff_expanded, pricingPayoff_expanded, Function.update_self]
  rw [Finset.sum_congr rfl fun j hj ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]; ring

/-- Explicit unique best response of player `i` when `b_ii < 0`. -/
theorem bestResponse_unique (a : ι → ℝ) {B : Matrix ι ι ℝ} {i : ι} (hBii : B i i < 0)
    (p : ι → ℝ) :
    let pBest := (-a i - ∑ j ∈ Finset.univ.erase i, B i j * p j) / (2 * B i i)
    ∀ p' : ℝ, p' ≠ pBest →
      pricingPayoff a B i (Function.update p i p') <
        pricingPayoff a B i (Function.update p i pBest) := by
  intro pBest p' hp'
  set q := Function.update p i pBest
  have hqi : q i = pBest := Function.update_self i pBest p
  have hsumq : ∑ j ∈ Finset.univ.erase i, B i j * q j = ∑ j ∈ Finset.univ.erase i, B i j * p j :=
    Finset.sum_congr rfl fun j hj ↦ by simp only [q,
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hlin : a i + 2 * B i i * q i + ∑ j ∈ Finset.univ.erase i, B i j * q j = 0 := by
    rw [hqi, hsumq]; have hB0 := hBii.ne; dsimp only [pBest]; field_simp [hB0]; ring
  have hup : Function.update q i p' = Function.update p i p' := by
    ext j; by_cases hj : j = i <;> simp [q, hj]
  have hdiff := pricingPayoff_update_sub a B i q p'
  rw [hup, hlin, mul_zero, zero_add] at hdiff
  have hne : p' - q i ≠ 0 := sub_ne_zero.mpr (hqi.symm ▸ hp')
  linarith [mul_neg_of_neg_of_pos hBii (sq_pos_of_ne_zero hne)]

/-- **First-order conditions at a Nash equilibrium** (`prop:FOC-Nash`). -/
theorem isPricingNashEquilibrium_iff_foc {a : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) {p : ι → ℝ} :
    IsPricingNashEquilibrium a B p ↔
      ∀ i, a i + 2 * B i i * p i + ∑ j ∈ Finset.univ.erase i, B i j * p j = 0 := by
  rw [isPricingNashEquilibrium_iff]
  refine ⟨fun h i ↦ ?_, fun hfoc i p' ↦ ?_⟩
  · set c := a i + 2 * B i i * p i + ∑ j ∈ Finset.univ.erase i, B i j * p j
    by_contra hc
    set t := -c / (2 * B i i)
    have hle := h i (p i + t)
    have hsub := pricingPayoff_update_sub a B i p (p i + t)
    rw [add_sub_cancel_left] at hsub
    have h2 : 2 * B i i ≠ 0 := mul_ne_zero two_ne_zero (hB_neg i).ne
    have ht : t * c + B i i * t ^ 2 = -c ^ 2 / (4 * B i i) := by
      dsimp only [t]; field_simp [h2]; ring
    have hpos : 0 < -c ^ 2 / (4 * B i i) :=
      div_pos_of_neg_of_neg (neg_neg_iff_pos.mpr (sq_pos_of_ne_zero hc)) (by linarith [hB_neg i])
    linarith [hsub.trans ht]
  · have hsub := pricingPayoff_update_sub a B i p p'
    rw [hfoc i, mul_zero, zero_add] at hsub
    linarith [mul_nonpos_of_nonpos_of_nonneg (hB_neg i).le (sq_nonneg (p' - p i))]

/-- Matrix equivalence for the Nash first-order condition: `A^NE p = -a`. -/
theorem foc_iff_nashMatrix_mulVec (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    (∀ i, a i + 2 * B i i * p i + ∑ j ∈ Finset.univ.erase i, B i j * p j = 0) ↔
      nashMatrix B *ᵥ p = -a := by
  have hrow : ∀ i, (nashMatrix B *ᵥ p) i =
      2 * B i i * p i + ∑ j ∈ Finset.univ.erase i, B i j * p j := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), nashMatrix_apply]
    simp only [↓reduceIte]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [nashMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)]
  exact ⟨fun h ↦ by ext i; rw [hrow i, Pi.neg_apply]; linarith [h i],
    fun h i ↦ by have hi := congrFun h i; rw [hrow i, Pi.neg_apply] at hi; linarith⟩

/-- Under `b_ii < 0`, `p` is a Nash equilibrium iff `A^NE *ᵥ p = -a`. -/
theorem isPricingNashEquilibrium_iff_nashMatrix_mulVec {a : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) {p : ι → ℝ} :
    IsPricingNashEquilibrium a B p ↔ nashMatrix B *ᵥ p = -a :=
  (isPricingNashEquilibrium_iff_foc hB_neg).trans (foc_iff_nashMatrix_mulVec a B p)

omit [Fintype ι] in
/-- Symmetric part identity `(A^NE + (A^NE)ᵀ) / 2 = B_s - D` (`lem:A-negdef`). -/
theorem symmPart_nashMatrix_eq (B : Matrix ι ι ℝ) :
    symmPart (nashMatrix B) = symmPart B - ownPriceDiag B := by
  ext i j
  rw [symmPart_apply, Matrix.sub_apply, nashMatrix_apply, nashMatrix_apply, symmPart_apply,
    ownPriceDiag_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, Ne.symm hij, ↓reduceIte, sub_zero]

/-- Quadratic lower bound `(2 - μ) vᵀ D v ≤ vᵀ (-symmPart A^NE) v` (`lem:A-negdef`). -/
theorem neg_symmPart_nashMatrix_quadratic_lo {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (v : ι → ℝ) :
    (2 - μ) * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) ≤ v ⬝ᵥ ((-symmPart (nashMatrix B)) *ᵥ v) := by
  have heq : -symmPart (nashMatrix B) = -symmPart B + ownPriceDiag B := by
    rw [symmPart_nashMatrix_eq]; abel
  rw [heq, Matrix.add_mulVec, dotProduct_add]
  linarith [(neg_symmPart_quadratic_bounds hB_neg hB_dom v).1]

/-- **Negative definiteness of the symmetric part of `A^NE`** (`lem:A-negdef`, `rem:learning`). -/
theorem neg_symmPart_nashMatrix_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (-symmPart (nashMatrix B)).PosDef := by
  have heq : -symmPart (nashMatrix B) = -symmPart B + ownPriceDiag B := by
    rw [symmPart_nashMatrix_eq]; abel
  rw [heq]
  exact (neg_symmPart_posDef hB_neg hμ1 hB_dom).add (ownPriceDiag_posDef_aux hB_neg)

/-- Strong monotonicity of the negative marginal-revenue map `p ↦ -(a + A^NE p)`
(`rem:learning`). -/
theorem neg_marginalRevenue_stronglyMonotone {B : Matrix ι ι ℝ} {μ : ℝ}
    (a : ι → ℝ) (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (p q : ι → ℝ) :
    (2 - μ) * ((p - q) ⬝ᵥ (ownPriceDiag B *ᵥ (p - q))) ≤
      (p - q) ⬝ᵥ ((-(a + nashMatrix B *ᵥ p)) - (-(a + nashMatrix B *ᵥ q))) ∧
        (p ≠ q → 0 < (p - q) ⬝ᵥ ((-(a + nashMatrix B *ᵥ p)) - (-(a + nashMatrix B *ᵥ q)))) := by
  have hid : (p - q) ⬝ᵥ ((-(a + nashMatrix B *ᵥ p)) - (-(a + nashMatrix B *ᵥ q))) =
      (p - q) ⬝ᵥ ((-symmPart (nashMatrix B)) *ᵥ (p - q)) := by
    have hsub : -(a + nashMatrix B *ᵥ p) - -(a + nashMatrix B *ᵥ q) =
        -(nashMatrix B *ᵥ (p - q)) := by rw [Matrix.mulVec_sub]; abel
    rw [hsub, dotProduct_neg, ← dotProduct_symmPart_mulVec, ← dotProduct_neg, ← Matrix.neg_mulVec]
  rw [hid]
  refine ⟨neg_symmPart_nashMatrix_quadratic_lo hB_neg hB_dom (p - q), fun hpq ↦ ?_⟩
  simpa only [star_trivial] using
    (neg_symmPart_nashMatrix_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos (sub_ne_zero.mpr hpq)

/-- **Invertibility of `A^NE`** (`lem:A-negdef`): proved without symmetry via
`A^NE v = 0 → vᵀ (symmPart A^NE) v = 0 → v = 0`. -/
theorem nashMatrix_isUnit {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    IsUnit (nashMatrix B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  have hv0 : nashMatrix B *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hquad : (u - w) ⬝ᵥ ((-symmPart (nashMatrix B)) *ᵥ (u - w)) = 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_symmPart_mulVec, hv0, dotProduct_zero,
      neg_zero]
  by_contra hne
  have hpos := (neg_symmPart_nashMatrix_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos
    (sub_ne_zero.mpr hne)
  simp only [star_trivial] at hpos; linarith

/-- `p` is a Nash equilibrium iff `p = nashEquilibriumPrice B a`. -/
theorem isPricingNashEquilibrium_iff_eq {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (p : ι → ℝ) :
    IsPricingNashEquilibrium a B p ↔ p = nashEquilibriumPrice B a := by
  have hunit := nashMatrix_isUnit hB_neg hμ1 hB_dom
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [isPricingNashEquilibrium_iff_nashMatrix_mulVec hB_neg, nashEquilibriumPrice_def]
  refine ⟨fun hp ↦ ?_, fun hp ↦ by rw [hp, Matrix.mulVec_neg, mulVec_inv_mulVec hunit]⟩
  calc
    p = 1 *ᵥ p := (Matrix.one_mulVec p).symm
    _ = ((nashMatrix B)⁻¹ * nashMatrix B) *ᵥ p := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (nashMatrix B)⁻¹ *ᵥ (nashMatrix B *ᵥ p) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = -((nashMatrix B)⁻¹ *ᵥ a) := by rw [hp, Matrix.mulVec_neg]

/-- **Existence, uniqueness, and characterization of Nash equilibrium**
(`thm:NE-characterization`). -/
theorem existsUnique_isPricingNashEquilibrium {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (∃! p : ι → ℝ, IsPricingNashEquilibrium a B p) ∧
      IsPricingNashEquilibrium a B (nashEquilibriumPrice B a) := by
  have heq := isPricingNashEquilibrium_iff_eq a hB_neg hμ1 hB_dom
  exact ⟨⟨nashEquilibriumPrice B a, (heq _).mpr rfl, fun p hp ↦ (heq p).mp hp⟩, (heq _).mpr rfl⟩

end DecentralizedGame

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete `2 × 2` asymmetric mixed-sign witness satisfying all standing assumptions (`b_ii < 0`,
`0 ≤ μ < 1`, two-sided strict diagonal dominance), positive definiteness of `-B_s`, invertibility
of `A^NE`, unique centralized optimum, and unique Nash equilibrium. -/
theorem asymmetric_diagDom_pricing_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 4], ![-1 / 4, -1]]
    let μ : ℝ := 1 / 2
    let a : Fin 2 → ℝ := ![1, 1]
    ¬ B.IsSymm ∧ (0 < B 0 1 ∧ B 1 0 < 0) ∧ a ≠ 0 ∧ (∀ i, B i i < 0) ∧
      (0 ≤ μ ∧ μ < 1) ∧
      (∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
        (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) ∧
      (-symmPart B).PosDef ∧ IsUnit (nashMatrix B) ∧
      (∃! p : Fin 2 → ℝ, IsMaxOn (revenue a B) Set.univ p) ∧
      (∃! p : Fin 2 → ℝ, IsPricingNashEquilibrium a B p) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 4], ![-1 / 4, -1]]
  set μ : ℝ := 1 / 2; set a : Fin 2 → ℝ := ![1, 1]
  have hB_neg : ∀ i, B i i < 0 := fun i ↦ by fin_cases i <;> norm_num [B]
  have hμ1 : μ < 1 := by norm_num [μ]
  have hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i| := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
        Finset.sum_singleton]; norm_num [B, μ]
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
        Finset.sum_singleton]; norm_num [B, μ]
  exact ⟨fun h ↦ by have h01 := h.apply 0 1; norm_num [B] at h01,
    ⟨by norm_num [B], by norm_num [B]⟩,
    fun h ↦ by have h0 := congrFun h 0; norm_num [a] at h0,
    hB_neg, ⟨by norm_num [μ], hμ1⟩, hB_dom, neg_symmPart_posDef hB_neg hμ1 hB_dom,
    nashMatrix_isUnit hB_neg hμ1 hB_dom, existsUnique_max_revenue a hB_neg hμ1 hB_dom,
    (existsUnique_isPricingNashEquilibrium a hB_neg hμ1 hB_dom).1⟩

end Witness

end Papers.arxiv_2601_18117
