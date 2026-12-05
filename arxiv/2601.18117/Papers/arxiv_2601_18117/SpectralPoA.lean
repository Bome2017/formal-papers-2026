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

public import Papers.arxiv_2601_18117.CentralizedAndNash

/-!
# Spectral Representation of the Price of Anarchy

Formalizes Sections 4.1–4.2 and Appendices B.4–B.6 of `paper.tex`
(`arXiv:2601.18117v2`, Chen–Jiang–Jasin) for general asymmetric price sensitivity matrices `B` under
negative own-price effects and two-sided strict diagonal dominance (`μ < 1`): the quadratic-form
ratio representation of the Price of Anarchy (`prop:PoA-ratio`), positive definiteness and
invertibility of the auxiliary matrices `D`, `H`, `G`, `L̃`, and `K̃`, the congruence and
square-completion characterizations of the symmetric Price-of-Anarchy matrix `M` (`lem:M-matrix`),
and the Rayleigh-quotient and extremal-eigenvalue characterization of `PoA(a)`, `PoA_min`, and
`PoA_max` (`thm:PoA-spectral`).

## Main declarations

- `isSymm_nashRevenueMatrix`, `isHermitian_nashRevenueMatrix`, `revenue_nashEquilibriumPrice`,
  `priceOfAnarchy_eq_ratio`, `priceOfAnarchy_eq_tilde_ratio`, `priceOfAnarchy_le_one`:
  symmetry of `K`, Nash equilibrium revenue formula, and PoA ratio representation.
- `ownPriceDiag_posDef`, `symmPart_demandPosG_sub_demandPosH_posDef`, `demandPosH_posDef`,
  `demandPosG_isUnit`, `posDefRevL_posDef`, `posDefRevL_eq_inv_demandPosH`,
  `posDefRevL_inv_eq_demandPosH`, `posDefRevK_eq_conj_ownPriceDiag`, `posDefRevK_eq_symm_sub`:
  positive definiteness, invertibility, and algebraic identities for `D`, `H`, `G`, `L̃`, and `K̃`.
- `isSymm_poaMatrix`, `isHermitian_poaMatrix`, `poaMatrix_eq_four_conj_ownPriceDiag`,
  `poaMatrix_posDef`, `posDefRevK_posDef`, `auxMatrixY_transpose_eq`,
  `poaMatrix_eq_symm_auxMatrixY`, `poaMatrix_eq_one_sub_sq`, `poaMatrix_le_one`,
  `poaMatrix_eigenvalues_mem_Ioc`:
  positive definiteness, Loewner upper bound `M ≤ I`, and `(0, 1]` spectrum of `M`.
- `priceOfAnarchy_eq_rayleighQuotient`, `priceOfAnarchy_pos`,
  `minPriceOfAnarchy_eq_minEigenvalue`, `maxPriceOfAnarchy_eq_maxEigenvalue`: Rayleigh quotient
  representation and exact min/max PoA.

## Source correspondence

Formalizes results from `paper.tex` (`arXiv:2601.18117v2`):
- `\label{def:K-matrix}`, `\label{prop:PoA-ratio}`: `isSymm_nashRevenueMatrix`,
  `isHermitian_nashRevenueMatrix`, `revenue_nashEquilibriumPrice`, `priceOfAnarchy_eq_ratio`,
  `priceOfAnarchy_eq_tilde_ratio`, `priceOfAnarchy_le_one`.
- `\label{def:Ltilde-Ktilde}`,
  `\label{def:Y-matrix}`: `ownPriceDiag_posDef`, `symmPart_demandPosG_sub_demandPosH_posDef`,
  `demandPosH_posDef`, `demandPosG_isUnit`, `posDefRevL_posDef`, `posDefRevL_eq_inv_demandPosH`,
  `posDefRevL_inv_eq_demandPosH`, `posDefRevK_eq_conj_ownPriceDiag`, `posDefRevK_eq_symm_sub`.
- `\label{lem:M-matrix}`: `isSymm_poaMatrix`, `isHermitian_poaMatrix`,
  `poaMatrix_eq_four_conj_ownPriceDiag`, `poaMatrix_posDef`, `posDefRevK_posDef`,
  `auxMatrixY_transpose_eq`, `poaMatrix_eq_symm_auxMatrixY`, `poaMatrix_eq_one_sub_sq`,
  `poaMatrix_le_one`, `poaMatrix_eigenvalues_mem_Ioc`.
- `\label{thm:PoA-spectral}`: `priceOfAnarchy_eq_rayleighQuotient`, `priceOfAnarchy_pos`,
  `minPriceOfAnarchy_eq_minEigenvalue`, `maxPriceOfAnarchy_eq_maxEigenvalue`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18117

open scoped Matrix MatrixOrder

section Helpers

private lemma inv_neg_eq_neg_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul A hA]
  · have hneg : ¬ IsUnit (-A).det := by
      rw [Matrix.det_neg, IsUnit.mul_iff]
      intro h
      exact hA h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit (-A) hneg,
      Matrix.nonsing_inv_apply_not_isUnit A hA, neg_zero]

private lemma mulVec_dotProduct_mulVec_mulVec {ι : Type*} [Fintype ι]
    (A M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (A *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = u ⬝ᵥ ((Aᵀ * M * A) *ᵥ v) := by
  calc
    (A *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ v))
        = (Aᵀᵀ *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by rw [Matrix.transpose_transpose]
    _ = (u ᵥ* Aᵀ) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (Aᵀ *ᵥ (M *ᵥ (A *ᵥ v))) := (Matrix.dotProduct_mulVec u Aᵀ (M *ᵥ (A *ᵥ v))).symm
    _ = u ⬝ᵥ ((Aᵀ * M * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma eigenvectorBasis_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    (⇑(hA.eigenvectorBasis i) : ι → ℝ) ≠ 0 := by
  intro h0
  have hnorm := hA.eigenvectorBasis.norm_eq_one i
  have hz : hA.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
  rw [hz, norm_zero] at hnorm
  exact zero_ne_one hnorm

end Helpers

/-! ### Ratio Representation of the Price of Anarchy -/

section PoARatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of the Nash revenue matrix `K = -4 (A^NE)⁻ᵀ D (A^NE)⁻¹` for any real matrix `B`. -/
theorem isSymm_nashRevenueMatrix (B : Matrix ι ι ℝ) : (nashRevenueMatrix B).IsSymm := by
  have hD : (ownPriceDiag B).IsSymm := by
    rw [ownPriceDiag_def]
    exact Matrix.isSymm_diagonal _
  rw [nashRevenueMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hD.eq, Matrix.mul_assoc]

/-- Hermiticity of the Nash revenue matrix `K` for any real matrix `B`. -/
theorem isHermitian_nashRevenueMatrix (B : Matrix ι ι ℝ) : (nashRevenueMatrix B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_nashRevenueMatrix B)

/-- Closed-form Nash equilibrium revenue `R(p^NE) = -(1 / 4) aᵀ K a` for possibly asymmetric
`B` (`prop:PoA-ratio`). -/
theorem revenue_nashEquilibriumPrice {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    revenue a B (nashEquilibriumPrice B a) = -(1 / 4 : ℝ) * (a ⬝ᵥ (nashRevenueMatrix B *ᵥ a)) := by
  have hdet : IsUnit (nashMatrix B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (nashMatrix_isUnit hB_neg hμ1 hB_dom)
  set v : ι → ℝ := (nashMatrix B)⁻¹ *ᵥ a
  have hAv : nashMatrix B *ᵥ v = a := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hav : a ⬝ᵥ v = v ⬝ᵥ (symmPart B *ᵥ v) - v ⬝ᵥ (ownPriceDiag B *ᵥ v) := by
    calc
      a ⬝ᵥ v = (nashMatrix B *ᵥ v) ⬝ᵥ v := by rw [hAv]
      _ = v ⬝ᵥ (nashMatrix B *ᵥ v) := dotProduct_comm _ _
      _ = v ⬝ᵥ (symmPart (nashMatrix B) *ᵥ v) := (dotProduct_symmPart_mulVec _ _).symm
      _ = v ⬝ᵥ ((symmPart B - ownPriceDiag B) *ᵥ v) := by rw [symmPart_nashMatrix_eq]
      _ = v ⬝ᵥ (symmPart B *ᵥ v) - v ⬝ᵥ (ownPriceDiag B *ᵥ v) := by
            rw [Matrix.sub_mulVec, dotProduct_sub]
  have hlhs : revenue a B (nashEquilibriumPrice B a) = v ⬝ᵥ (ownPriceDiag B *ᵥ v) := by
    rw [revenue_eq_symmPart, nashEquilibriumPrice_def]
    change a ⬝ᵥ (-v) + (-v) ⬝ᵥ (symmPart B *ᵥ (-v)) = _
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hav]
    ring
  have hrhs : -(1 / 4 : ℝ) * (a ⬝ᵥ (nashRevenueMatrix B *ᵥ a)) =
      v ⬝ᵥ (ownPriceDiag B *ᵥ v) := by
    rw [nashRevenueMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← mulVec_dotProduct_mulVec_mulVec (nashMatrix B)⁻¹ (ownPriceDiag B) a a]
    change -(1 / 4 : ℝ) * (-4 * (v ⬝ᵥ (ownPriceDiag B *ᵥ v))) = _
    ring
  exact hlhs.trans hrhs.symm

/-- Quadratic-form ratio expression `PoA(a) = (aᵀ K a) / (aᵀ B_s⁻¹ a)` (`prop:PoA-ratio`). -/
theorem priceOfAnarchy_eq_ratio {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    priceOfAnarchy B a =
      (a ⬝ᵥ (nashRevenueMatrix B *ᵥ a)) / (a ⬝ᵥ ((symmPart B)⁻¹ *ᵥ a)) := by
  rw [priceOfAnarchy_def, revenue_nashEquilibriumPrice a hB_neg hμ1 hB_dom,
    revenue_centralOptimalPrice a hB_neg hμ1 hB_dom]
  exact mul_div_mul_left _ _ (by norm_num)

/-- Positive-definite quadratic-form ratio expression `PoA(a) = (aᵀ K̃ a) / (aᵀ L̃ a)`. -/
theorem priceOfAnarchy_eq_tilde_ratio {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    priceOfAnarchy B a = (a ⬝ᵥ (posDefRevK B *ᵥ a)) / (a ⬝ᵥ (posDefRevL B *ᵥ a)) := by
  rw [priceOfAnarchy_eq_ratio a hB_neg hμ1 hB_dom, posDefRevK_def, posDefRevL_def,
    Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg, neg_div_neg_eq]

/-- For every nonzero demand intercept vector `a`, `PoA(a) ≤ 1` since centralized optimal prices
globally maximize revenue and yield strictly positive revenue. -/
theorem priceOfAnarchy_le_one {B : Matrix ι ι ℝ} {μ : ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    priceOfAnarchy B a ≤ 1 := by
  have hmax : revenue a B (nashEquilibriumPrice B a) ≤ revenue a B (centralOptimalPrice B a) :=
    centralOptimalPrice_isMax a hB_neg hμ1 hB_dom (Set.mem_univ _)
  have hpos : 0 < revenue a B (centralOptimalPrice B a) :=
    revenue_centralOptimalPrice_pos ha hB_neg hμ1 hB_dom
  rw [priceOfAnarchy_def]
  exact (div_le_one hpos).mpr hmax

end PoARatio

/-! ### Positive Definiteness, Invertibility, and Identities of Auxiliary Matrices -/

section PositiveDefiniteAndInvertibility

/-- Diagonal matrix `D = diag(-b_11, ..., -b_NN)` of own-price effect magnitudes is positive
definite when every diagonal entry of `B` is strictly negative. -/
theorem ownPriceDiag_posDef {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) : (ownPriceDiag B).PosDef := by
  rw [ownPriceDiag_def, Matrix.posDef_diagonal_iff]
  exact fun i ↦ neg_pos.mpr (hB_neg i)

/-- `symmPart G - H = D` is positive definite when every diagonal entry of `B` is strictly
negative (`def:H-G-matrices`). -/
theorem symmPart_demandPosG_sub_demandPosH_posDef {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) : (symmPart (demandPosG B) - demandPosH B).PosDef := by
  rw [symmPart_demandPosG_eq, add_sub_cancel_left]
  exact ownPriceDiag_posDef hB_neg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive definiteness of `H = -B_s` (`def:H-G-matrices`). -/
theorem demandPosH_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (demandPosH B).PosDef := by
  rw [demandPosH_def]
  exact neg_symmPart_posDef hB_neg hμ1 hB_dom

/-- Invertibility of `G = -A^NE` (`def:H-G-matrices`). -/
theorem demandPosG_isUnit {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    IsUnit (demandPosG B) := by
  rw [demandPosG_def]
  exact (nashMatrix_isUnit hB_neg hμ1 hB_dom).neg

/-- Positive definiteness of `L̃ = -B_s⁻¹` (`def:Ltilde-Ktilde`). -/
theorem posDefRevL_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (posDefRevL B).PosDef := by
  rw [posDefRevL_def]
  exact neg_symmPart_inv_posDef hB_neg hμ1 hB_dom

/-- Identity `L̃ = H⁻¹`. -/
theorem posDefRevL_eq_inv_demandPosH (B : Matrix ι ι ℝ) :
    posDefRevL B = (demandPosH B)⁻¹ := by
  rw [posDefRevL_def, demandPosH_def, inv_neg_eq_neg_inv]

/-- Identity `L̃⁻¹ = H` under standing assumptions. -/
theorem posDefRevL_inv_eq_demandPosH {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (posDefRevL B)⁻¹ = demandPosH B := by
  rw [posDefRevL_eq_inv_demandPosH]
  let _ := (demandPosH_posDef hB_neg hμ1 hB_dom).isUnit.invertible
  exact Matrix.inv_inv_of_invertible (demandPosH B)

/-- Congruence identity `K̃ = 4 G⁻ᵀ D G⁻¹` (`lem:M-matrix`). -/
theorem posDefRevK_eq_conj_ownPriceDiag (B : Matrix ι ι ℝ) :
    posDefRevK B = (4 : ℝ) • ((demandPosG B)⁻¹ᵀ * ownPriceDiag B * (demandPosG B)⁻¹) := by
  rw [posDefRevK_def, nashRevenueMatrix_def, demandPosG_def, inv_neg_eq_neg_inv]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_smul]

/-- Symmetric-difference identity `K̃ = 2 (G⁻ᵀ + G⁻¹) - 4 G⁻ᵀ H G⁻¹` (`lem:M-matrix`). -/
theorem posDefRevK_eq_symm_sub {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    posDefRevK B =
      (2 : ℝ) • ((demandPosG B)⁻¹ᵀ + (demandPosG B)⁻¹) -
        (4 : ℝ) • ((demandPosG B)⁻¹ᵀ * demandPosH B * (demandPosG B)⁻¹) := by
  set G := demandPosG B
  set H := demandPosH B
  set D := ownPriceDiag B
  have hG : IsUnit G := demandPosG_isUnit hB_neg hμ1 hB_dom
  let _ : Invertible G := hG.invertible
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_inv_of_invertible G
  have hGTinv : G⁻¹ᵀ * Gᵀ = 1 := by
    rw [← Matrix.transpose_mul, hGGinv, Matrix.transpose_one]
  have hD : D = (1 / 2 : ℝ) • (G + Gᵀ) - H := by
    have hsym := symmPart_demandPosG_eq B
    rw [symmPart_def] at hsym
    dsimp only [G, H, D]
    rw [hsym, add_sub_cancel_left]
  have hconj : G⁻¹ᵀ * D * G⁻¹ = (1 / 2 : ℝ) • (G⁻¹ᵀ + G⁻¹) - G⁻¹ᵀ * H * G⁻¹ := by
    calc
      G⁻¹ᵀ * D * G⁻¹
          = G⁻¹ᵀ * ((1 / 2 : ℝ) • (G + Gᵀ) - H) * G⁻¹ := by rw [hD]
      _ = (1 / 2 : ℝ) • (G⁻¹ᵀ * (G * G⁻¹) + (G⁻¹ᵀ * Gᵀ) * G⁻¹) - G⁻¹ᵀ * H * G⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (G⁻¹ᵀ + G⁻¹) - G⁻¹ᵀ * H * G⁻¹ := by
            rw [hGGinv, hGTinv, Matrix.mul_one, Matrix.one_mul]
  rw [posDefRevK_eq_conj_ownPriceDiag, hconj, smul_sub, smul_smul]
  norm_num

end PositiveDefiniteAndInvertibility

/-! ### Spectral Characterization of the Price-of-Anarchy Matrix `M` -/

section PoAMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of the Price-of-Anarchy matrix `M = L̃^{-1/2} K̃ L̃^{-1/2}` for any real matrix `B`. -/
theorem isSymm_poaMatrix (B : Matrix ι ι ℝ) : (poaMatrix B).IsSymm := by
  have hR : (CFC.sqrt (posDefRevL B)⁻¹).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (posDefRevL B)⁻¹)).isHermitian
  have hK : (posDefRevK B).IsSymm := by
    rw [posDefRevK_def, Matrix.IsSymm, Matrix.transpose_neg, (isSymm_nashRevenueMatrix B).eq]
  rw [poaMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hR.eq, hK.eq,
    Matrix.mul_assoc]

/-- Hermiticity of the Price-of-Anarchy matrix `M` for any real matrix `B`. -/
theorem isHermitian_poaMatrix (B : Matrix ι ι ℝ) : (poaMatrix B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_poaMatrix B)

/-- Congruence identity `M = 4 H^{1/2} G⁻ᵀ D G⁻¹ H^{1/2}` (`lem:M-matrix`). -/
theorem poaMatrix_eq_four_conj_ownPriceDiag {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaMatrix B =
      (4 : ℝ) •
        (CFC.sqrt (demandPosH B) * (demandPosG B)⁻¹ᵀ * ownPriceDiag B * (demandPosG B)⁻¹ *
          CFC.sqrt (demandPosH B)) := by
  rw [poaMatrix_def, posDefRevL_inv_eq_demandPosH hB_neg hμ1 hB_dom,
    posDefRevK_eq_conj_ownPriceDiag]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Positive definiteness of the Price-of-Anarchy matrix `M` (`lem:M-matrix`). -/
theorem poaMatrix_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (poaMatrix B).PosDef := by
  set R := CFC.sqrt (demandPosH B)
  have hR_unit : IsUnit R :=
    (demandPosH_posDef hB_neg hμ1 hB_dom).isStrictlyPositive.isUnit_cfcSqrt (demandPosH B)
  have hGinv_unit : IsUnit (demandPosG B)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (demandPosG_isUnit hB_neg hμ1 hB_dom)
  have hC_unit : IsUnit ((demandPosG B)⁻¹ * R) := hGinv_unit.mul hR_unit
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (demandPosH B))).isHermitian
  have hstar : star ((demandPosG B)⁻¹ * R) = R * (demandPosG B)⁻¹ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hR_symm.eq]
  have hconj : star ((demandPosG B)⁻¹ * R) * ownPriceDiag B * ((demandPosG B)⁻¹ * R) =
      R * (demandPosG B)⁻¹ᵀ * ownPriceDiag B * (demandPosG B)⁻¹ * R := by
    rw [hstar]
    simp only [Matrix.mul_assoc]
  rw [poaMatrix_eq_four_conj_ownPriceDiag hB_neg hμ1 hB_dom, ← hconj]
  exact ((Matrix.IsUnit.posDef_star_left_conjugate_iff hC_unit).mpr
    (ownPriceDiag_posDef hB_neg)).smul (by positivity)

/-- Positive definiteness of the negated Nash revenue matrix `K̃ = -K` (`def:K-matrix`). -/
theorem posDefRevK_posDef {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (posDefRevK B).PosDef := by
  have hGinv_unit : IsUnit (demandPosG B)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (demandPosG_isUnit hB_neg hμ1 hB_dom)
  have hstar : star (demandPosG B)⁻¹ = (demandPosG B)⁻¹ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [posDefRevK_eq_conj_ownPriceDiag, ← hstar]
  exact ((Matrix.IsUnit.posDef_star_left_conjugate_iff hGinv_unit).mpr
    (ownPriceDiag_posDef hB_neg)).smul (by positivity)

/-- Transpose formula `Yᵀ = H^{1/2} G⁻ᵀ H^{1/2}` for the auxiliary matrix `Y`. -/
theorem auxMatrixY_transpose_eq (B : Matrix ι ι ℝ) :
    (auxMatrixY B)ᵀ = CFC.sqrt (demandPosH B) * (demandPosG B)⁻¹ᵀ * CFC.sqrt (demandPosH B) := by
  have hR_symm : (CFC.sqrt (demandPosH B)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (demandPosH B))).isHermitian
  rw [auxMatrixY_def, Matrix.transpose_mul, Matrix.transpose_mul, hR_symm.eq, Matrix.mul_assoc]

/-- Fundamental non-symmetric matrix identity `M = 2 (Y + Yᵀ) - 4 Yᵀ Y` (`lem:M-matrix`). -/
theorem poaMatrix_eq_symm_auxMatrixY {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaMatrix B =
      (2 : ℝ) • (auxMatrixY B + (auxMatrixY B)ᵀ) - (4 : ℝ) • ((auxMatrixY B)ᵀ * auxMatrixY B) := by
  have hH := demandPosH_posDef hB_neg hμ1 hB_dom
  set R := CFC.sqrt (demandPosH B)
  have hR_sq : R * R = demandPosH B := CFC.sqrt_mul_sqrt_self _ hH.posSemidef.nonneg
  have hYY : (auxMatrixY B)ᵀ * auxMatrixY B =
      R * (demandPosG B)⁻¹ᵀ * demandPosH B * (demandPosG B)⁻¹ * R := by
    rw [auxMatrixY_transpose_eq, auxMatrixY_def]
    calc
      R * (demandPosG B)⁻¹ᵀ * R * (R * (demandPosG B)⁻¹ * R)
          = R * (demandPosG B)⁻¹ᵀ * (R * R) * (demandPosG B)⁻¹ * R := by
            simp only [Matrix.mul_assoc]
      _ = R * (demandPosG B)⁻¹ᵀ * demandPosH B * (demandPosG B)⁻¹ * R := by rw [hR_sq]
  rw [poaMatrix_def, posDefRevL_inv_eq_demandPosH hB_neg hμ1 hB_dom,
    posDefRevK_eq_symm_sub hB_neg hμ1 hB_dom]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
  rw [← auxMatrixY_def, ← auxMatrixY_transpose_eq, add_comm (auxMatrixY B)ᵀ (auxMatrixY B), hYY]

/-- Square-completion identity `M = I - (I - 2 Y)ᵀ (I - 2 Y)` (`lem:M-matrix`). -/
theorem poaMatrix_eq_one_sub_sq {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaMatrix B = 1 - (1 - (2 : ℝ) • auxMatrixY B)ᵀ * (1 - (2 : ℝ) • auxMatrixY B) := by
  rw [poaMatrix_eq_symm_auxMatrixY hB_neg hμ1 hB_dom, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  norm_num
  abel

/-- Loewner upper bound `M ≤ I` (`lem:M-matrix`). -/
theorem poaMatrix_le_one {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaMatrix B ≤ 1 := by
  rw [Matrix.le_iff]
  have hsq : 1 - poaMatrix B =
      (1 - (2 : ℝ) • auxMatrixY B)ᴴ * (1 - (2 : ℝ) • auxMatrixY B) := by
    rw [poaMatrix_eq_one_sub_sq hB_neg hμ1 hB_dom, sub_sub_cancel,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every eigenvalue of `M` lies in `(0, 1]` (`lem:M-matrix`). -/
theorem poaMatrix_eigenvalues_mem_Ioc {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (i : ι) :
    (isHermitian_poaMatrix B).eigenvalues i ∈ Set.Ioc (0 : ℝ) 1 := by
  have hM := isHermitian_poaMatrix B
  have hpos : 0 < hM.eigenvalues i :=
    (poaMatrix_posDef hB_neg hμ1 hB_dom).eigenvalues_pos i
  set v : ι → ℝ := ⇑(hM.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := eigenvectorBasis_ne_zero hM i
  have hvv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      Matrix.PosDef.one.dotProduct_mulVec_pos hv_ne
  have hle : (1 - poaMatrix B).PosSemidef := by
    rw [← Matrix.le_iff]
    exact poaMatrix_le_one hB_neg hμ1 hB_dom
  have hpsd : 0 ≤ v ⬝ᵥ ((1 - poaMatrix B) *ᵥ v) := by
    simpa only [star_trivial] using hle.dotProduct_mulVec_nonneg v
  have hmul : v ⬝ᵥ ((1 - poaMatrix B) *ᵥ v) = (1 - hM.eigenvalues i) * (v ⬝ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis i, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [hmul] at hpsd
  have hle1 : hM.eigenvalues i ≤ 1 := sub_nonneg.mp (nonneg_of_mul_nonneg_left hpsd hvv_pos)
  exact ⟨hpos, hle1⟩

end PoAMatrix

/-! ### Spectral Representation of the Price of Anarchy -/

section SpectralPoA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Spectral representation of `PoA(a)`** (`thm:PoA-spectral`): for `a ≠ 0` and
`x = L̃^{1/2} a`, we have `x ≠ 0` and `PoA(a) = (xᵀ M x) / (xᵀ x)`. -/
theorem priceOfAnarchy_eq_rayleighQuotient {B : Matrix ι ι ℝ} {μ : ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    let x := CFC.sqrt (posDefRevL B) *ᵥ a
    x ≠ 0 ∧ priceOfAnarchy B a = Matrix.rayleighQuotient (poaMatrix B) x := by
  intro x
  have hL := posDefRevL_posDef hB_neg hμ1 hB_dom
  set S := CFC.sqrt (posDefRevL B)
  set T := CFC.sqrt (posDefRevL B)⁻¹
  have hS_unit : IsUnit S := hL.isStrictlyPositive.isUnit_cfcSqrt (posDefRevL B)
  let _ : Invertible S := hS_unit.invertible
  have hT_eq : T = S⁻¹ := (hL.posSemidef.inv_sqrt).symm
  have hT_symm : T.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (posDefRevL B)⁻¹)).isHermitian
  have hS_sq : S * S = posDefRevL B := CFC.sqrt_mul_sqrt_self _ hL.posSemidef.nonneg
  have hx_ne : x ≠ 0 := fun h0 ↦
    ha (Matrix.mulVec_injective_of_isUnit hS_unit (h0.trans (Matrix.mulVec_zero S).symm))
  have ha_eq : a = T *ᵥ x := by
    rw [hT_eq]
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have hnum : a ⬝ᵥ (posDefRevK B *ᵥ a) = x ⬝ᵥ (poaMatrix B *ᵥ x) := by
    conv_lhs => rw [ha_eq]
    rw [mulVec_dotProduct_mulVec_mulVec T (posDefRevK B) x x, hT_symm.eq, poaMatrix_def]
  have hTLT : T * posDefRevL B * T = 1 := by
    rw [hT_eq, ← hS_sq]
    calc
      S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hden : a ⬝ᵥ (posDefRevL B *ᵥ a) = x ⬝ᵥ x := by
    conv_lhs => rw [ha_eq]
    rw [mulVec_dotProduct_mulVec_mulVec T (posDefRevL B) x x, hT_symm.eq, hTLT, Matrix.one_mulVec]
  refine ⟨hx_ne, ?_⟩
  rw [priceOfAnarchy_eq_tilde_ratio a hB_neg hμ1 hB_dom, hnum, hden, Matrix.rayleighQuotient_def]

/-- Strict positivity `0 < PoA(a)` for every nonzero `a`. -/
theorem priceOfAnarchy_pos {B : Matrix ι ι ℝ} {μ : ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    0 < priceOfAnarchy B a := by
  obtain ⟨hx_ne, hray⟩ := priceOfAnarchy_eq_rayleighQuotient ha hB_neg hμ1 hB_dom
  set x := CFC.sqrt (posDefRevL B) *ᵥ a
  have hnum : 0 < x ⬝ᵥ (poaMatrix B *ᵥ x) := by
    simpa only [star_trivial] using
      (poaMatrix_posDef hB_neg hμ1 hB_dom).dotProduct_mulVec_pos hx_ne
  have hden : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      Matrix.PosDef.one.dotProduct_mulVec_pos hx_ne
  rw [hray, Matrix.rayleighQuotient_def]
  exact div_pos hnum hden

/-- Attainment of a Rayleigh quotient at an eigenvector of a real symmetric matrix. -/
private lemma rayleighQuotient_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    Matrix.rayleighQuotient A ⇑(hA.eigenvectorBasis k) = hA.eigenvalues k := by
  set v : ι → ℝ := ⇑(hA.eigenvectorBasis k)
  have hv_ne : v ≠ 0 := eigenvectorBasis_ne_zero hA k
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      Matrix.PosDef.one.dotProduct_mulVec_pos hv_ne
  rw [Matrix.rayleighQuotient_def, hA.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hvv.ne']

/-- Attainment of `PoA(a) = λ_k(M)` at the preimage `a = L̃^{-1/2} v_k` of the `k`-th eigenvector
of `M`. -/
private lemma exists_priceOfAnarchy_eq_eigenvalue {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (k : ι) :
    ∃ a ≠ 0, priceOfAnarchy B a = (isHermitian_poaMatrix B).eigenvalues k := by
  have hM := isHermitian_poaMatrix B
  have hL := posDefRevL_posDef hB_neg hμ1 hB_dom
  set S := CFC.sqrt (posDefRevL B)
  have hS_unit : IsUnit S := hL.isStrictlyPositive.isUnit_cfcSqrt (posDefRevL B)
  have hSinv_unit : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS_unit
  let _ : Invertible S := hS_unit.invertible
  set v : ι → ℝ := ⇑(hM.eigenvectorBasis k)
  have hv_ne : v ≠ 0 := eigenvectorBasis_ne_zero hM k
  set a₀ : ι → ℝ := S⁻¹ *ᵥ v
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦
    hv_ne (Matrix.mulVec_injective_of_isUnit hSinv_unit (h0.trans (Matrix.mulVec_zero S⁻¹).symm))
  have hray := (priceOfAnarchy_eq_rayleighQuotient ha₀_ne hB_neg hμ1 hB_dom).2
  have hSa₀ : S *ᵥ a₀ = v := by
    dsimp only [a₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  refine ⟨a₀, ha₀_ne, ?_⟩
  rw [hray, show CFC.sqrt (posDefRevL B) *ᵥ a₀ = v from hSa₀,
    rayleighQuotient_eigenvectorBasis hM k]

/-- **Worst-case Price of Anarchy** (`thm:PoA-spectral`): `inf_{a ≠ 0} PoA(a) = λ_min(M)`, and
the infimum is attained at a nonzero vector `a`. -/
theorem minPriceOfAnarchy_eq_minEigenvalue [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    minPriceOfAnarchy B = (isHermitian_poaMatrix B).minEigenvalue ∧
      ∃ a ≠ 0, priceOfAnarchy B a = (isHermitian_poaMatrix B).minEigenvalue := by
  have hM := isHermitian_poaMatrix B
  obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨a₀, ha₀_ne, ha₀_eig⟩ := exists_priceOfAnarchy_eq_eigenvalue hB_neg hμ1 hB_dom k
  have ha₀_eq : priceOfAnarchy B a₀ = hM.minEigenvalue := ha₀_eig.trans hk
  have hlow : ∀ r ∈ {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r},
      hM.minEigenvalue ≤ r := by
    rintro r ⟨a, ha, rfl⟩
    obtain ⟨hx_ne, hray⟩ := priceOfAnarchy_eq_rayleighQuotient ha hB_neg hμ1 hB_dom
    rw [hray, hM.minEigenvalue_def]
    exact hM.eigenvaluesInc_zero_le_rayleighQuotient hx_ne
  refine ⟨?_, ⟨a₀, ha₀_ne, ha₀_eq⟩⟩
  rw [minPriceOfAnarchy_def]
  exact le_antisymm (csInf_le ⟨hM.minEigenvalue, hlow⟩ ⟨a₀, ha₀_ne, ha₀_eq⟩)
    (le_csInf ⟨hM.minEigenvalue, ⟨a₀, ha₀_ne, ha₀_eq⟩⟩ hlow)

/-- **Best-case Price of Anarchy** (`thm:PoA-spectral`): `sup_{a ≠ 0} PoA(a) = λ_max(M)`, and
the supremum is attained at a nonzero vector `a`. -/
theorem maxPriceOfAnarchy_eq_maxEigenvalue [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    maxPriceOfAnarchy B = (isHermitian_poaMatrix B).maxEigenvalue ∧
      ∃ a ≠ 0, priceOfAnarchy B a = (isHermitian_poaMatrix B).maxEigenvalue := by
  have hM := isHermitian_poaMatrix B
  obtain ⟨k, hk⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨a₀, ha₀_ne, ha₀_eig⟩ := exists_priceOfAnarchy_eq_eigenvalue hB_neg hμ1 hB_dom k
  have ha₀_eq : priceOfAnarchy B a₀ = hM.maxEigenvalue := ha₀_eig.trans hk
  have hup : ∀ r ∈ {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r},
      r ≤ hM.maxEigenvalue := by
    rintro r ⟨a, ha, rfl⟩
    obtain ⟨hx_ne, hray⟩ := priceOfAnarchy_eq_rayleighQuotient ha hB_neg hμ1 hB_dom
    rw [hray, hM.maxEigenvalue_eq_eigenvaluesInc_last]
    exact hM.rayleighQuotient_le_eigenvaluesInc_last hx_ne
  refine ⟨?_, ⟨a₀, ha₀_ne, ha₀_eq⟩⟩
  rw [maxPriceOfAnarchy_def]
  exact le_antisymm (csSup_le ⟨hM.maxEigenvalue, ⟨a₀, ha₀_ne, ha₀_eq⟩⟩ hup)
    (le_csSup ⟨hM.maxEigenvalue, hup⟩ ⟨a₀, ha₀_ne, ha₀_eq⟩)

end SpectralPoA

end Papers.arxiv_2601_18117
