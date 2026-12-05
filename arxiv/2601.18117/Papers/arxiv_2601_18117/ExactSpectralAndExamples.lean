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

public import Papers.arxiv_2601_18117.WorstCaseBound

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Exact Spectral Characterization of the Price of Anarchy

Formalizes Sections 5.1–5.2 and Appendix D of `paper.tex`
(`arXiv:2601.18117v2`, Chen–Jiang–Jasin): spectral interaction bounds (`lem:M-norm-properties`),
externality matrix `Q = M_norm (I - S)⁻¹ M_normᵀ` and revenue-gap identity (`lem:revenue-gap`),
exact spectral PoA formula and attainment (`thm:PoA-spectral-exact`), and symmetric specialization
with direct nonnegative Rayleigh proof.

## Source correspondence

- `\label{def:M-norm}`, `\label{lem:M-norm-properties}`:
  `spectralInteractionParam_nonneg`, `spectralInteractionParam_le_sup'_localDiagDomTwoSided`,
  `sup'_localDiagDomTwoSided_le`, `spectralInteractionParam_nonneg_and_lt_one`,
  `normInteractionSymm_eigenvalues_mem_Icc`.
- `\label{eq:externality-matrix}`, `\label{lem:revenue-gap}`: `isSymm_externalityMatrix`,
  `isHermitian_externalityMatrix`, `externalityMatrix_posSemidef`,
  `offDiagPart_conj_demandPosH_inv_eq_externalityMatrix`,
  `externalityMatrix_quadratic_le_spectral`, `revenue_gap_eq_externality`.
- `\label{thm:PoA-spectral-exact}`, `\label{eq:PoA-spectral-norm-bound}`:
  `externalityMatrix_maxEigenvalue_eq_l2OpNorm_sq`,
  `minPriceOfAnarchy_eq_externality_maxEigenvalue`,
  `minPriceOfAnarchy_attained_at_externality_eigenvector`,
  `poaBoundFun_spectral_le_minPriceOfAnarchy`.
- Section 5.2 symmetric specialization (`lines 2080–2095`, Appendix D.3 `lines 3475–3502`):
  `externalityMatrix_mulVec_of_isSymm`, `minPriceOfAnarchy_eq_min_poaBoundFun_extrema_of_isSymm`,
  `maxEigenvalue_normInteractionMatrix_eq_spectral_of_isSymm_nonneg`,
  `minPriceOfAnarchy_eq_poaBoundFun_spectral_of_isSymm_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18117

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section Helpers

private lemma eigenvectorBasis_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    (⇑(hA.eigenvectorBasis k) : ι → ℝ) ≠ 0 := fun h0 ↦ by
  have hnorm := hA.eigenvectorBasis.norm_eq_one k
  rw [show hA.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
  exact zero_ne_one hnorm
private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  classical
  simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
private lemma dotProduct_conj_transpose_mulVec {ι : Type*} [Fintype ι] (C M : Matrix ι ι ℝ)
    (v : ι → ℝ) : v ⬝ᵥ ((C * M * Cᵀ) *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Cᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
private lemma sqrt_mul_sqrt_inv_ownPriceDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    CFC.sqrt (ownPriceDiag B) * CFC.sqrt (ownPriceDiag B)⁻¹ = 1 := by
  rw [sqrt_ownPriceDiag_eq_diagonal hB_neg, sqrt_inv_ownPriceDiag_eq_diagonal hB_neg,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (neg_pos.mpr (hB_neg i))).ne'
private lemma sqrt_inv_mul_sqrt_ownPriceDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    CFC.sqrt (ownPriceDiag B)⁻¹ * CFC.sqrt (ownPriceDiag B) = 1 := by
  rw [sqrt_ownPriceDiag_eq_diagonal hB_neg, sqrt_inv_ownPriceDiag_eq_diagonal hB_neg,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (neg_pos.mpr (hB_neg i))).ne'
private lemma one_add_quarter_mul_sq_div_one_sub {t : ℝ} (ht : t < 1) :
    (1 + (1 / 4 : ℝ) * (t ^ 2 / (1 - t)))⁻¹ = poaBoundFun t := by
  rw [poaBoundFun_def]
  have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'; have h2 : 2 - t ≠ 0 := by linarith
  field_simp; ring
private lemma nashEquilibriumPrice_eq_inv_demandPosG {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ) (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    nashEquilibriumPrice B a = (demandPosG B)⁻¹ *ᵥ a := by
  rw [nashEquilibriumPrice_def, demandPosG_def]
  let _ := (nashMatrix_isUnit hB_neg hμ1 hB_dom).invertible
  have hinv : (-(nashMatrix B))⁻¹ = -(nashMatrix B)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_inv_of_invertible]
  rw [hinv, Matrix.neg_mulVec]

end Helpers

/-! ### Properties of `M_norm` and `μ_spectral` (`lem:M-norm-properties`) -/

section NormalizedInteractionProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the spectral interaction parameter `0 ≤ μ_spectral`. -/
theorem spectralInteractionParam_nonneg (B : Matrix ι ι ℝ) : 0 ≤ spectralInteractionParam B := by
  rw [spectralInteractionParam_def]; exact norm_nonneg _
/-- Upper bound `μ_spectral ≤ max_i μ_i` via two-sided local diagonal dominance
(`lem:M-norm-properties`). -/
theorem spectralInteractionParam_le_sup'_localDiagDomTwoSided [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) :
    spectralInteractionParam B ≤
      Finset.univ.sup' Finset.univ_nonempty (localDiagDomTwoSided B) := by
  set μhat := Finset.univ.sup' Finset.univ_nonempty (localDiagDomTwoSided B)
  have hdom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μhat * |B i i| := fun i ↦ by
    have hi := Finset.le_sup' (localDiagDomTwoSided B) (Finset.mem_univ i)
    rw [localDiagDomTwoSided_def, div_le_iff₀ (neg_pos.mpr (hB_neg i))] at hi
    simpa only [abs_of_neg (hB_neg i)] using hi
  exact spectralInteractionParam_le_of_twoSided hB_neg (nonneg_of_twoSided_diagDom hB_neg hdom)
    hdom
/-- Maximum local two-sided dominance parameter bounded above by `μ`. -/
theorem sup'_localDiagDomTwoSided_le [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    Finset.univ.sup' Finset.univ_nonempty (localDiagDomTwoSided B) ≤ μ :=
  Finset.sup'_le _ _ fun i _ ↦ by
    rw [localDiagDomTwoSided_def, div_le_iff₀ (neg_pos.mpr (hB_neg i))]
    simpa only [abs_of_neg (hB_neg i)] using hB_dom i
/-- Summary chain `0 ≤ μ_spectral ≤ max_i μ_i ≤ μ < 1` (`lem:M-norm-properties`). -/
theorem spectralInteractionParam_nonneg_and_lt_one [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    0 ≤ spectralInteractionParam B ∧
      spectralInteractionParam B ≤
        Finset.univ.sup' Finset.univ_nonempty (localDiagDomTwoSided B) ∧
      spectralInteractionParam B ≤ μ ∧ spectralInteractionParam B < 1 :=
  let h2 := spectralInteractionParam_le_sup'_localDiagDomTwoSided hB_neg
  let h3 := h2.trans (sup'_localDiagDomTwoSided_le hB_neg hB_dom)
  ⟨spectralInteractionParam_nonneg B, h2, h3, h3.trans_lt hμ1⟩
private lemma spectralInteractionParam_lt_one_of_twoSided {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    spectralInteractionParam B < 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [spectralInteractionParam_def, Subsingleton.elim (normInteractionMatrix B) 0, norm_zero]
    exact zero_lt_one
  · exact (spectralInteractionParam_nonneg_and_lt_one hB_neg hμ1 hB_dom).2.2.2

end NormalizedInteractionProperties

/-! ### Externality Matrix `Q` and Revenue-Gap Representation (`lem:revenue-gap`) -/

section ExternalityAndRevenueGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of the externality matrix `Q = M_norm (I - S)⁻¹ M_normᵀ`. -/
theorem isSymm_externalityMatrix (B : Matrix ι ι ℝ) : (externalityMatrix B).IsSymm := by
  have hS := Matrix.isSymm_one.sub (isSymm_normInteractionSymm B)
  rw [externalityMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hS.eq, Matrix.mul_assoc]
/-- Hermiticity of the externality matrix `Q = M_norm (I - S)⁻¹ M_normᵀ`. -/
theorem isHermitian_externalityMatrix (B : Matrix ι ι ℝ) : (externalityMatrix B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_externalityMatrix B)
private lemma externalityMatrix_posSemidef_of_lt_one {B : Matrix ι ι ℝ}
    (hμs : spectralInteractionParam B < 1) : (externalityMatrix B).PosSemidef := by
  simpa only [externalityMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (one_sub_normInteractionSymm_posDef hμs).inv.posSemidef.mul_mul_conjTranspose_same
      (normInteractionMatrix B)
/-- Positive semidefiniteness `Q ⪰ 0` under Assumptions `assump:own-price` and `assump:diagdom`
(`eq:externality-matrix`). -/
theorem externalityMatrix_posSemidef {B : Matrix ι ι ℝ} {μ : ℝ} (hB_neg : ∀ i, B i i < 0)
    (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (externalityMatrix B).PosSemidef :=
  externalityMatrix_posSemidef_of_lt_one
    (spectralInteractionParam_lt_one_of_twoSided hB_neg hμ1 hB_dom)

/-- Congruence identity `C H⁻¹ Cᵀ = D^{1/2} Q D^{1/2}` (`lem:revenue-gap`). -/
theorem offDiagPart_conj_demandPosH_inv_eq_externalityMatrix {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμs : spectralInteractionParam B < 1) :
    offDiagPart B * (demandPosH B)⁻¹ * (offDiagPart B)ᵀ =
      CFC.sqrt (ownPriceDiag B) * externalityMatrix B * CFC.sqrt (ownPriceDiag B) := by
  have hD_symm : (CFC.sqrt (ownPriceDiag B)).IsSymm := by
    rw [sqrt_ownPriceDiag_eq_diagonal hB_neg]; exact Matrix.isSymm_diagonal _
  have hCT : (offDiagPart B)ᵀ =
      CFC.sqrt (ownPriceDiag B) * (normInteractionMatrix B)ᵀ * CFC.sqrt (ownPriceDiag B) := by
    rw [offDiagPart_eq_conj_normInteractionMatrix hB_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, hD_symm.eq, Matrix.mul_assoc]
  rw [hCT, offDiagPart_eq_conj_normInteractionMatrix hB_neg,
    demandPosH_inv_eq_conj_normInteractionSymm hB_neg hμs, externalityMatrix_def]
  set S := CFC.sqrt (ownPriceDiag B); set T := CFC.sqrt (ownPriceDiag B)⁻¹
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S T, sqrt_mul_sqrt_inv_ownPriceDiag hB_neg, Matrix.one_mul,
    ← Matrix.mul_assoc T S, sqrt_inv_mul_sqrt_ownPriceDiag hB_neg, Matrix.one_mul,
    ← Matrix.mul_assoc (normInteractionMatrix B), ← Matrix.mul_assoc S]

/-- Quadratic-form bound `vᵀ Q v ≤ (μ_spectral^2 / (1 - μ_spectral)) (vᵀ v)` for
`μ_spectral < 1`. -/
theorem externalityMatrix_quadratic_le_spectral {B : Matrix ι ι ℝ}
    (hμs : spectralInteractionParam B < 1) (v : ι → ℝ) :
    v ⬝ᵥ (externalityMatrix B *ᵥ v) ≤
      (spectralInteractionParam B ^ 2 / (1 - spectralInteractionParam B)) * (v ⬝ᵥ v) := by
  set M := normInteractionMatrix B; set r := spectralInteractionParam B; set w := Mᵀ *ᵥ v
  have hQ : v ⬝ᵥ (externalityMatrix B *ᵥ v) = w ⬝ᵥ ((1 - normInteractionSymm B)⁻¹ *ᵥ w) := by
    rw [externalityMatrix_def]; exact dotProduct_conj_transpose_mulVec M _ v
  have hinv_le : w ⬝ᵥ ((1 - normInteractionSymm B)⁻¹ *ᵥ w) ≤ (1 - r)⁻¹ * (w ⬝ᵥ w) := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
      (Matrix.le_iff.mp (inv_one_sub_normInteractionSymm_le hμs)).dotProduct_mulVec_nonneg w
  have hnorm_w : w ⬝ᵥ w ≤ r ^ 2 * (v ⬝ᵥ v) := by
    let ve : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hnorm_sq : ∀ u : ι → ℝ, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 = u ⬝ᵥ u :=
      fun u ↦ by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖u i‖ ^ 2 = u i * u i; rw [Real.norm_eq_abs, sq_abs, sq]
    have hMt : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Mᵀ‖ = r := by
      rw [Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.l2_opNorm_conjTranspose, ← spectralInteractionParam_def]
    have hle := hMt ▸ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Mᵀ).le_opNorm ve
    have hw_eq : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Mᵀ ve = WithLp.toLp 2 w :=
      WithLp.ofLp_injective 2 (Matrix.ofLp_toEuclideanCLM Mᵀ ve)
    rw [← hnorm_sq w, ← hw_eq, ← hnorm_sq v, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hMt ▸ norm_nonneg _) (norm_nonneg _))).mpr hle
  calc v ⬝ᵥ (externalityMatrix B *ᵥ v) = w ⬝ᵥ ((1 - normInteractionSymm B)⁻¹ *ᵥ w) := hQ
    _ ≤ (1 - r)⁻¹ * (w ⬝ᵥ w) := hinv_le
    _ ≤ (1 - r)⁻¹ * (r ^ 2 * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left hnorm_w (inv_nonneg.mpr (sub_nonneg.mpr hμs.le))
    _ = (r ^ 2 / (1 - r)) * (v ⬝ᵥ v) := by ring

/-- **Revenue-gap and PoA representation via `Q`** (`lem:revenue-gap`): for `a ≠ 0`,
`x = nashEquilibriumPrice B a`, and `z = D^{1/2} x`, we have `z ≠ 0`, `R(x) = zᵀ z > 0`,
`R(p*) = zᵀ z + (1 / 4) zᵀ Q z`, and `PoA(a) = (1 + (zᵀ Q z) / (4 zᵀ z))⁻¹`. -/
theorem revenue_gap_eq_externality {B : Matrix ι ι ℝ} {μ : ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    let x := nashEquilibriumPrice B a
    let z := CFC.sqrt (ownPriceDiag B) *ᵥ x
    z ≠ 0 ∧ revenue a B x = z ⬝ᵥ z ∧ 0 < z ⬝ᵥ z ∧
      revenue a B (centralOptimalPrice B a) =
        z ⬝ᵥ z + (1 / 4 : ℝ) * (z ⬝ᵥ (externalityMatrix B *ᵥ z)) ∧
      priceOfAnarchy B a =
        (1 + (z ⬝ᵥ (externalityMatrix B *ᵥ z)) / (4 * (z ⬝ᵥ z)))⁻¹ := by
  intro x z
  have hx_ne : x ≠ 0 := fun h0 ↦ ha (Matrix.mulVec_injective_of_isUnit
    (Matrix.isUnit_nonsing_inv_iff.mpr (demandPosG_isUnit hB_neg hμ1 hB_dom))
    (((nashEquilibriumPrice_eq_inv_demandPosG a hB_neg hμ1 hB_dom).symm.trans h0).trans
      (Matrix.mulVec_zero _).symm))
  have hD := ownPriceDiag_posDef hB_neg
  have hz_ne : z ≠ 0 := fun h0 ↦ hx_ne (Matrix.mulVec_injective_of_isUnit
    (hD.isStrictlyPositive.isUnit_cfcSqrt (ownPriceDiag B)) (h0.trans (Matrix.mulVec_zero _).symm))
  have hS_symm : (CFC.sqrt (ownPriceDiag B)).IsSymm := by
    rw [sqrt_ownPriceDiag_eq_diagonal hB_neg]; exact Matrix.isSymm_diagonal _
  have hRx : revenue a B x = z ⬝ᵥ z := by
    rw [revenue_nashEquilibriumPrice_eq_ownPriceDiag a hB_neg hμ1 hB_dom,
      ← CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg]; dsimp only [z]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm.eq]
  have hzz_pos := dotProduct_self_pos hz_ne
  have hRp : revenue a B (centralOptimalPrice B a) =
      z ⬝ᵥ z + (1 / 4 : ℝ) * (z ⬝ᵥ (externalityMatrix B *ᵥ z)) := by
    have hgap := revenue_centralOptimal_sub_nash a hB_neg hμ1 hB_dom
    rw [offDiagPart_conj_demandPosH_inv_eq_externalityMatrix hB_neg
      (spectralInteractionParam_lt_one_of_twoSided hB_neg hμ1 hB_dom)] at hgap
    have hc := dotProduct_conj_transpose_mulVec (CFC.sqrt (ownPriceDiag B)) (externalityMatrix B) x
    rw [hS_symm.eq] at hc; linarith
  refine ⟨hz_ne, hRx, hzz_pos, hRp, ?_⟩
  rw [priceOfAnarchy_def, hRx, hRp]
  have hzz_ne := hzz_pos.ne'
  have hQ_nn : 0 ≤ z ⬝ᵥ (externalityMatrix B *ᵥ z) := by
    simpa only [star_trivial] using
      (externalityMatrix_posSemidef hB_neg hμ1 hB_dom).dotProduct_mulVec_nonneg z
  have hden : 0 < z ⬝ᵥ z + (1 / 4 : ℝ) * (z ⬝ᵥ (externalityMatrix B *ᵥ z)) := by linarith
  field_simp

end ExternalityAndRevenueGap

/-! ### Exact Spectral Formula for the Price of Anarchy (`thm:PoA-spectral-exact`) -/

section ExactSpectralPoA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Largest eigenvalue of `Q = W Wᵀ` equals `‖W‖_2^2` where
`W = M_norm (I - S)^{-1/2}` (`eq:PoA-exact`). -/
theorem externalityMatrix_maxEigenvalue_eq_l2OpNorm_sq [Nonempty ι] {B : Matrix ι ι ℝ}
    (hμs : spectralInteractionParam B < 1) :
    (isHermitian_externalityMatrix B).maxEigenvalue =
      ‖normInteractionMatrix B * CFC.sqrt (1 - normInteractionSymm B)⁻¹‖ ^ 2 := by
  set R := CFC.sqrt (1 - normInteractionSymm B)⁻¹; set W := normInteractionMatrix B * R
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hR_sq : R * R = (1 - normInteractionSymm B)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (one_sub_normInteractionSymm_posDef hμs).inv.posSemidef.nonneg
  have hQ_eq : externalityMatrix B = Wᵀᴴ * Wᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      externalityMatrix_def]; dsimp only [W]
    rw [Matrix.transpose_mul, hR_symm.eq, ← hR_sq]; simp only [Matrix.mul_assoc]
  calc (isHermitian_externalityMatrix B).maxEigenvalue = ‖externalityMatrix B‖ := by
        simpa only [Matrix.IsHermitian.maxEigenvalue_def] using
          ((externalityMatrix_posSemidef_of_lt_one hμs).l2_opNorm_eq_eigenvalues₀_zero).symm
    _ = ‖Wᵀᴴ * Wᵀ‖ := by rw [hQ_eq]
    _ = ‖Wᵀ‖ * ‖Wᵀ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Wᵀ
    _ = ‖W‖ ^ 2 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, sq]

private lemma priceOfAnarchy_at_externality_eigenvector {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    {v : ι → ℝ} {lam : ℝ} (hv : v ≠ 0) (hQv : externalityMatrix B *ᵥ v = lam • v) :
    let a := demandPosG B *ᵥ ((CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ v)
    a ≠ 0 ∧ priceOfAnarchy B a = (1 + (1 / 4 : ℝ) * lam)⁻¹ := by
  intro a
  have hS_unit := (ownPriceDiag_posDef hB_neg).isStrictlyPositive.isUnit_cfcSqrt (ownPriceDiag B)
  have hG_unit := demandPosG_isUnit hB_neg hμ1 hB_dom
  let _ := hS_unit.invertible; let _ := hG_unit.invertible
  have ha_ne : a ≠ 0 := fun h0 ↦ hv (Matrix.mulVec_injective_of_isUnit
    (Matrix.isUnit_nonsing_inv_iff.mpr hS_unit) ((Matrix.mulVec_injective_of_isUnit hG_unit
      (h0.trans (Matrix.mulVec_zero _).symm)).trans (Matrix.mulVec_zero _).symm))
  have hz_eq : CFC.sqrt (ownPriceDiag B) *ᵥ nashEquilibriumPrice B a = v := by
    have h1 : (demandPosG B)⁻¹ *ᵥ (demandPosG B *ᵥ ((CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ v)) =
        (CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    rw [nashEquilibriumPrice_eq_inv_demandPosG a hB_neg hμ1 hB_dom]
    change CFC.sqrt (ownPriceDiag B) *ᵥ
      ((demandPosG B)⁻¹ *ᵥ (demandPosG B *ᵥ ((CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ v))) = v
    rw [h1, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  obtain ⟨_, _, _, _, hpoa⟩ := revenue_gap_eq_externality ha_ne hB_neg hμ1 hB_dom
  rw [hz_eq, hQv, dotProduct_smul, smul_eq_mul] at hpoa
  have hvv := (dotProduct_self_pos hv).ne'
  refine ⟨ha_ne, ?_⟩; rw [hpoa]; congr 1; congr 1; field_simp

/-- **Exact spectral formula for the worst-case Price of Anarchy** (`thm:PoA-spectral-exact`,
`eq:PoA-exact`). -/
theorem minPriceOfAnarchy_eq_externality_maxEigenvalue [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    let hQ := isHermitian_externalityMatrix B
    minPriceOfAnarchy B = (1 + (1 / 4 : ℝ) * hQ.maxEigenvalue)⁻¹ ∧
      minPriceOfAnarchy B =
        4 / (4 + ‖normInteractionMatrix B * CFC.sqrt (1 - normInteractionSymm B)⁻¹‖ ^ 2) := by
  intro hQ
  have hQ_psd := externalityMatrix_posSemidef hB_neg hμ1 hB_dom
  have hlow : ∀ r ∈ {r : ℝ | ∃ a : ι → ℝ, a ≠ 0 ∧ priceOfAnarchy B a = r},
      (1 + (1 / 4 : ℝ) * hQ.maxEigenvalue)⁻¹ ≤ r := by
    rintro r ⟨a, ha, rfl⟩
    obtain ⟨_, _, hzz_pos, _, hpoa⟩ := revenue_gap_eq_externality ha hB_neg hμ1 hB_dom
    set z := CFC.sqrt (ownPriceDiag B) *ᵥ nashEquilibriumPrice B a
    have hQz_nn : 0 ≤ z ⬝ᵥ (externalityMatrix B *ᵥ z) := by
      simpa only [star_trivial] using hQ_psd.dotProduct_mulVec_nonneg z
    have hdiv_le : (z ⬝ᵥ (externalityMatrix B *ᵥ z)) / (4 * (z ⬝ᵥ z)) ≤
        (1 / 4 : ℝ) * hQ.maxEigenvalue := by
      rw [div_le_iff₀ (by positivity)]; linarith [hQ.dotProduct_le_maxEigenvalue_mul z]
    have hdiv_nn : 0 ≤ (z ⬝ᵥ (externalityMatrix B *ᵥ z)) / (4 * (z ⬝ᵥ z)) := by positivity
    rw [hpoa]; exact inv_anti₀ (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := hQ.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨haStar_ne, haStar_poa⟩ := priceOfAnarchy_at_externality_eigenvector hB_neg hμ1 hB_dom
    (eigenvectorBasis_ne_zero hQ k) (by rw [hQ.mulVec_eigenvectorBasis k, hk])
  set aStar := demandPosG B *ᵥ ((CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ ⇑(hQ.eigenvectorBasis k))
  have hmin : minPriceOfAnarchy B = (1 + (1 / 4 : ℝ) * hQ.maxEigenvalue)⁻¹ := by
    rw [minPriceOfAnarchy_def]
    exact le_antisymm (csInf_le ⟨_, hlow⟩ ⟨aStar, haStar_ne, haStar_poa⟩)
      (le_csInf ⟨_, ⟨aStar, haStar_ne, haStar_poa⟩⟩ hlow)
  refine ⟨hmin, hmin.trans ?_⟩
  rw [externalityMatrix_maxEigenvalue_eq_l2OpNorm_sq
    (spectralInteractionParam_lt_one_of_twoSided hB_neg hμ1 hB_dom)]
  have h4 : 4 + ‖normInteractionMatrix B * CFC.sqrt (1 - normInteractionSymm B)⁻¹‖ ^ 2 ≠ 0 := by
    positivity
  field_simp
/-- **Attainment of the worst-case Price of Anarchy** (`thm:PoA-spectral-exact`): if `v ≠ 0` is a
`λ_max(Q)`-eigenvector of `Q`, then `a* = G D^{-1/2} v` is nonzero and attains
`minPriceOfAnarchy B`. -/
theorem minPriceOfAnarchy_attained_at_externality_eigenvector [Nonempty ι] {B : Matrix ι ι ℝ}
    {μ : ℝ} (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    {v : ι → ℝ} (hv : v ≠ 0)
    (hQv : externalityMatrix B *ᵥ v = (isHermitian_externalityMatrix B).maxEigenvalue • v) :
    let a := demandPosG B *ᵥ ((CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ v)
    a ≠ 0 ∧ priceOfAnarchy B a = minPriceOfAnarchy B :=
  let ⟨ha_ne, hpoa⟩ := priceOfAnarchy_at_externality_eigenvector hB_neg hμ1 hB_dom hv hQv
  ⟨ha_ne, hpoa.trans (minPriceOfAnarchy_eq_externality_maxEigenvalue hB_neg hμ1 hB_dom).1.symm⟩
/-- **Spectral-norm PoA lower bound** (`eq:PoA-spectral-norm-bound`):
`poaBoundFun μ ≤ poaBoundFun μ_spectral ≤ minPriceOfAnarchy B`. -/
theorem poaBoundFun_spectral_le_minPriceOfAnarchy [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaBoundFun μ ≤ poaBoundFun (spectralInteractionParam B) ∧
      poaBoundFun (spectralInteractionParam B) ≤ minPriceOfAnarchy B := by
  obtain ⟨hμs0, _, hle, hμs1⟩ := spectralInteractionParam_nonneg_and_lt_one hB_neg hμ1 hB_dom
  set hQ := isHermitian_externalityMatrix B
  obtain ⟨k, hk⟩ := hQ.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hquad := externalityMatrix_quadratic_le_spectral hμs1 ⇑(hQ.eigenvectorBasis k)
  rw [hQ.mulVec_eigenvectorBasis k, hk, dotProduct_smul, smul_eq_mul] at hquad
  have hmax_le :=
    (mul_le_mul_iff_left₀ (dotProduct_self_pos (eigenvectorBasis_ne_zero hQ k))).mp hquad
  have hQ_nn := (hQ.posSemidef_iff_minEigenvalue_nonneg.mp
    (externalityMatrix_posSemidef hB_neg hμ1 hB_dom)).trans hQ.minEigenvalue_le_maxEigenvalue
  refine ⟨antitoneOn_poaBoundFun ⟨hμs0, hμs1⟩ ⟨hμs0.trans hle, hμ1⟩ hle, ?_⟩
  rw [(minPriceOfAnarchy_eq_externality_maxEigenvalue hB_neg hμ1 hB_dom).1,
    ← one_add_quarter_mul_sq_div_one_sub hμs1]
  exact inv_anti₀ (by linarith) (by linarith)

end ExactSpectralPoA

/-! ### Symmetric Specialization (`M_norm = M_normᵀ`) and Direct Nonnegative Rayleigh Proof -/

section SymmetricSpecialization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `poaBoundFun` is strictly increasing on `(-2, 0]`. -/
theorem strictMonoOn_poaBoundFun_Ioc : StrictMonoOn poaBoundFun (Set.Ioc (-2 : ℝ) 0) := by
  intro x hx y hy hxy; rw [Set.mem_Ioc] at hx hy
  have hx2 : 0 < 2 - x := by linarith [hx.1]
  have hy2 : 0 < 2 - y := by linarith [hy.1]
  rw [poaBoundFun_eq_one_sub_sq (by linarith), poaBoundFun_eq_one_sub_sq (by linarith)]
  have hy_np : y / (2 - y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.2 hy2.le
  have hflt : x / (2 - x) < y / (2 - y) := by rw [div_lt_div_iff₀ hx2 hy2]; nlinarith
  nlinarith [sq_nonneg (y / (2 - y) - x / (2 - x))]
/-- `poaBoundFun` is strictly decreasing on `[0, 2)`. -/
theorem strictAntiOn_poaBoundFun_Ico : StrictAntiOn poaBoundFun (Set.Ico (0 : ℝ) 2) := by
  intro x hx y hy hxy; rw [Set.mem_Ico] at hx hy
  have hx2 : 0 < 2 - x := by linarith [hx.2]
  have hy2 : 0 < 2 - y := by linarith [hy.2]
  rw [poaBoundFun_eq_one_sub_sq (by linarith), poaBoundFun_eq_one_sub_sq (by linarith)]
  have hx_nn : 0 ≤ x / (2 - x) := div_nonneg hx.1 hx2.le
  have hflt : x / (2 - x) < y / (2 - y) := by rw [div_lt_div_iff₀ hx2 hy2]; nlinarith
  nlinarith [sq_nonneg (y / (2 - y) - x / (2 - x))]
/-- Exact sign-asymmetry identity `poaBoundFun a - poaBoundFun (-a) = -8 a^3 / (4 - a^2)^2`. -/
theorem poaBoundFun_sub_neg {a : ℝ} (ha : a ^ 2 ≠ 4) :
    poaBoundFun a - poaBoundFun (-a) = -8 * a ^ 3 / (4 - a ^ 2) ^ 2 := by
  have h1 : 2 - a ≠ 0 := fun h ↦ ha (by nlinarith)
  have h2 : 2 - -a ≠ 0 := fun h ↦ ha (by nlinarith)
  have h3 : 4 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha.symm
  rw [poaBoundFun_def, poaBoundFun_def]; field_simp; ring
/-- Sign-asymmetry inequality `poaBoundFun a ≤ poaBoundFun (-a)` for `0 ≤ a < 2`. -/
theorem poaBoundFun_le_poaBoundFun_neg {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 2) :
    poaBoundFun a ≤ poaBoundFun (-a) := by
  have hdiff := poaBoundFun_sub_neg (a := a) (by nlinarith)
  have hnp : -8 * a ^ 3 / (4 - a ^ 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_nonneg ha0 3]) (sq_nonneg _)
  linarith
/-- Strict sign-asymmetry inequality `poaBoundFun a < poaBoundFun (-a)` for `0 < a < 2`. -/
theorem poaBoundFun_lt_poaBoundFun_neg {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    poaBoundFun a < poaBoundFun (-a) := by
  have hdiff := poaBoundFun_sub_neg (a := a) (by nlinarith)
  have hn : -8 * a ^ 3 / (4 - a ^ 2) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [pow_pos ha0 3]) (sq_pos_of_ne_zero (by nlinarith))
  linarith

private lemma min_poaBoundFun_le_on_Icc {lo hi lam : ℝ} (hlo : -2 < lo) (hhi : hi < 2)
    (hlam : lam ∈ Set.Icc lo hi) : min (poaBoundFun hi) (poaBoundFun lo) ≤ poaBoundFun lam := by
  rcases le_total lam 0 with hle0 | hge0
  · exact (min_le_right _ _).trans (strictMonoOn_poaBoundFun_Ioc.monotoneOn
      ⟨hlo, hlam.1.trans hle0⟩ ⟨hlo.trans_le hlam.1, hle0⟩ hlam.1)
  · exact (min_le_left _ _).trans (strictAntiOn_poaBoundFun_Ico.antitoneOn
      ⟨hge0, hlam.2.trans_lt hhi⟩ ⟨hge0.trans hlam.2, hhi⟩ hlam.2)
private lemma mem_Icc_spectralInteractionParam_of_isSymm [Nonempty ι] {B : Matrix ι ι ℝ}
    (hM_symm : (normInteractionMatrix B).IsSymm) :
    let hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
    hM.minEigenvalue ∈ Set.Icc (-spectralInteractionParam B) (spectralInteractionParam B) ∧
      hM.maxEigenvalue ∈ Set.Icc (-spectralInteractionParam B) (spectralInteractionParam B) := by
  intro hM; rw [spectralInteractionParam_def, hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [neg_abs_le hM.minEigenvalue, le_abs_self hM.minEigenvalue,
      neg_abs_le hM.maxEigenvalue, le_abs_self hM.maxEigenvalue,
      le_max_left |hM.minEigenvalue| |hM.maxEigenvalue|,
      le_max_right |hM.minEigenvalue| |hM.maxEigenvalue|]

/-- When `M_norm` is symmetric and `μ_spectral < 1`, any nonzero `lam`-eigenvector of `M_norm` is
an eigenvector of `Q` with eigenvalue `lam ^ 2 / (1 - lam)`. -/
theorem externalityMatrix_mulVec_of_isSymm {B : Matrix ι ι ℝ}
    (hM_symm : (normInteractionMatrix B).IsSymm) (hμs : spectralInteractionParam B < 1)
    {v : ι → ℝ} {lam : ℝ} (hv : v ≠ 0) (hMv : normInteractionMatrix B *ᵥ v = lam • v) :
    externalityMatrix B *ᵥ v = (lam ^ 2 / (1 - lam)) • v := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv; have : Nonempty ι := ⟨i₀⟩
  set hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  have hS_eq : normInteractionSymm B = normInteractionMatrix B := by
    rw [normInteractionSymm_def, symmPart_eq_self hM_symm]
  obtain ⟨k, rfl⟩ := hM.spectrum_real_eq_range_eigenvalues ▸
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hMv⟩
  have h1lam : 1 - hM.eigenvalues k ≠ 0 := by
    linarith [hM.eigenvalues_le_maxEigenvalue k,
      (mem_Icc_spectralInteractionParam_of_isSymm hM_symm).2.2]
  have hI_M_pd : (1 - normInteractionMatrix B).PosDef :=
    hS_eq ▸ one_sub_normInteractionSymm_posDef hμs
  let _ : Invertible (1 - normInteractionMatrix B) := hI_M_pd.isUnit.invertible
  have hinv_v : (1 - normInteractionMatrix B)⁻¹ *ᵥ v = (1 - hM.eigenvalues k)⁻¹ • v := by
    have h1Mv : (1 - normInteractionMatrix B) *ᵥ v = (1 - hM.eigenvalues k) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv, sub_smul, one_smul]
    have h := congrArg ((1 - normInteractionMatrix B)⁻¹ *ᵥ ·) h1Mv
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    have h' := congrArg ((1 - hM.eigenvalues k)⁻¹ • ·) h
    rwa [smul_smul, inv_mul_cancel₀ h1lam, one_smul, eq_comm] at h'
  rw [externalityMatrix_def, hS_eq, hM_symm.eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hMv, Matrix.mulVec_smul, hinv_v, Matrix.mulVec_smul, Matrix.mulVec_smul, hMv, smul_smul,
    smul_smul]
  congr 1; ring

/-- Exact symmetric spectral formula (`paper.tex:2080–2095`): when `M_norm` is symmetric,
`minPriceOfAnarchy B = min (poaBoundFun λ_max(M_norm)) (poaBoundFun λ_min(M_norm))`, and
`minPriceOfAnarchy B = poaBoundFun μ_spectral ↔ λ_max(M_norm) = μ_spectral`. -/
theorem minPriceOfAnarchy_eq_min_poaBoundFun_extrema_of_isSymm [Nonempty ι] {B : Matrix ι ι ℝ}
    {μ : ℝ} (hM_symm : (normInteractionMatrix B).IsSymm) (hB_neg : ∀ i, B i i < 0)
    (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    let hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
    minPriceOfAnarchy B = min (poaBoundFun hM.maxEigenvalue) (poaBoundFun hM.minEigenvalue) ∧
      (minPriceOfAnarchy B = poaBoundFun (spectralInteractionParam B) ↔
        hM.maxEigenvalue = spectralInteractionParam B) := by
  intro hM
  set hQ := isHermitian_externalityMatrix B; set μs := spectralInteractionParam B
  obtain ⟨hμs0, _, _, hμs1⟩ := spectralInteractionParam_nonneg_and_lt_one hB_neg hμ1 hB_dom
  obtain ⟨hmin_Icc, hmax_Icc⟩ := mem_Icc_spectralInteractionParam_of_isSymm hM_symm
  have hS_eq : normInteractionSymm B = normInteractionMatrix B := by
    rw [normInteractionSymm_def, symmPart_eq_self hM_symm]
  have hQ_min := (minPriceOfAnarchy_eq_externality_maxEigenvalue hB_neg hμ1 hB_dom).1
  set q : ι → ℝ := fun i ↦ (hM.eigenvalues i) ^ 2 / (1 - hM.eigenvalues i)
  have heig_lt1 : ∀ i : ι, hM.eigenvalues i < 1 := fun i ↦
    (hM.eigenvalues_le_maxEigenvalue i).trans_lt (hmax_Icc.2.trans_lt hμs1)
  have hmin_le_poa : ∀ i : ι, minPriceOfAnarchy B ≤ poaBoundFun (hM.eigenvalues i) := fun i ↦ by
    obtain ⟨j, hj⟩ := hQ.spectrum_real_eq_range_eigenvalues ▸
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, eigenvectorBasis_ne_zero hM i,
        externalityMatrix_mulVec_of_isSymm hM_symm hμs1 (eigenvectorBasis_ne_zero hM i)
          (hM.mulVec_eigenvectorBasis i)⟩
    have hq := hj ▸ hQ.eigenvalues_le_maxEigenvalue j
    have hqi : 0 ≤ q i := div_nonneg (sq_nonneg _) (sub_pos.mpr (heig_lt1 i)).le
    rw [hQ_min, ← one_add_quarter_mul_sq_div_one_sub (heig_lt1 i)]
    exact inv_anti₀ (by linarith) (by linarith)
  obtain ⟨i_max, hi_max⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨i_min, hi_min⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  have hle_min := le_min (hi_max ▸ hmin_le_poa i_max) (hi_min ▸ hmin_le_poa i_min)
  have hQ_spec : externalityMatrix B =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary (Matrix.diagonal q) := by
    set φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary
    have hM_spec : normInteractionMatrix B = φ (Matrix.diagonal hM.eigenvalues) := by
      simpa only [φ, RCLike.ofReal_real_eq_id, Function.id_comp] using hM.spectral_theorem
    have h1Minv : (1 - normInteractionMatrix B)⁻¹ =
        φ (Matrix.diagonal fun i ↦ (1 - hM.eigenvalues i)⁻¹) := by
      rw [show 1 - normInteractionMatrix B = φ (Matrix.diagonal fun i ↦ 1 - hM.eigenvalues i) by
        conv_lhs => rw [hM_spec]
        rw [← map_one φ, ← map_sub φ, ← Matrix.diagonal_one, Matrix.diagonal_sub]]
      apply Matrix.inv_eq_right_inv
      rw [← map_mul, Matrix.diagonal_mul_diagonal, ← map_one φ, ← Matrix.diagonal_one]
      congr 2; ext i; exact mul_inv_cancel₀ (sub_pos.mpr (heig_lt1 i)).ne'
    have hprod : φ (Matrix.diagonal hM.eigenvalues) *
        φ (Matrix.diagonal fun i ↦ (1 - hM.eigenvalues i)⁻¹) *
        φ (Matrix.diagonal hM.eigenvalues) = φ (Matrix.diagonal q) := by
      rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 2; ext i; dsimp only [q]; ring
    rw [externalityMatrix_def, hS_eq, hM_symm.eq, ← hprod, h1Minv, ← hM_spec]
  have hs' : hQ.maxEigenvalue ∈ spectrum ℝ (Matrix.diagonal q) := by
    rw [← AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hM.eigenvectorUnitary),
      ← hQ_spec]
    exact hQ.spectrum_real_eq_range_eigenvalues ▸ hQ.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hs'
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hrow := congrFun hw_eq i₀; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
  have hmin_ge : min (poaBoundFun hM.maxEigenvalue) (poaBoundFun hM.minEigenvalue) ≤
      minPriceOfAnarchy B := by
    rw [hQ_min, (mul_left_injective₀ hi₀ hrow).symm,
      one_add_quarter_mul_sq_div_one_sub (heig_lt1 i₀)]
    exact min_poaBoundFun_le_on_Icc (by linarith [hmin_Icc.1]) (by linarith [hmax_Icc.2])
      ⟨hM.minEigenvalue_le_eigenvalues i₀, hM.eigenvalues_le_maxEigenvalue i₀⟩
  have hmin_eq := le_antisymm hle_min hmin_ge
  refine ⟨hmin_eq, ⟨fun heq ↦ ?_, fun hmax_eq ↦ ?_⟩⟩
  · by_contra hne
    have hlt_max : hM.maxEigenvalue < μs := lt_of_le_of_ne hmax_Icc.2 hne
    have hμs_pos : 0 < μs :=
      (eq_or_lt_of_le hμs0).resolve_left fun h0 ↦ hne (by linarith [hmax_Icc.1, hmax_Icc.2, h0])
    have hstrict : ∀ lam ∈ Set.Icc (-μs) μs, lam < μs → poaBoundFun μs < poaBoundFun lam :=
      fun lam hlam hlt ↦ (le_or_gt 0 lam).elim
        (fun h0 ↦ strictAntiOn_poaBoundFun_Ico ⟨h0, by linarith⟩ ⟨hμs_pos.le, by linarith⟩ hlt)
        (fun hneg ↦ (poaBoundFun_lt_poaBoundFun_neg hμs_pos (by linarith)).trans_le
          (strictMonoOn_poaBoundFun_Ioc.monotoneOn ⟨by linarith, by linarith⟩
            ⟨by linarith [hlam.1], hneg.le⟩ hlam.1))
    linarith [show poaBoundFun μs < minPriceOfAnarchy B from by
      rw [hmin_eq]; exact lt_min (hstrict _ hmax_Icc hlt_max)
        (hstrict _ hmin_Icc (hM.minEigenvalue_le_maxEigenvalue.trans_lt hlt_max))]
  · exact le_antisymm (by rw [hmin_eq, hmax_eq]; exact min_le_left _ _)
      (poaBoundFun_spectral_le_minPriceOfAnarchy hB_neg hμ1 hB_dom).2

/-- Direct Rayleigh-quotient proof with `w i = |v i|`: when `M_norm` is symmetric and has
nonnegative entries (`0 ≤ B i j` for `i ≠ j`), `λ_max(M_norm) = spectralInteractionParam B`. -/
theorem maxEigenvalue_normInteractionMatrix_eq_spectral_of_isSymm_nonneg [Nonempty ι]
    {B : Matrix ι ι ℝ} (hM_symm : (normInteractionMatrix B).IsSymm)
    (hB_sub : ∀ i j, i ≠ j → 0 ≤ B i j) :
    (Matrix.isHermitian_iff_isSymm.mpr hM_symm).maxEigenvalue = spectralInteractionParam B := by
  set hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  have hnn : ∀ i j, 0 ≤ normInteractionMatrix B i j := fun i j ↦ by
    rw [normInteractionMatrix_apply]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (hB_sub i j h) (Real.sqrt_nonneg _)
  have h_abs_le : ∀ k : ι, |hM.eigenvalues k| ≤ hM.maxEigenvalue := fun k ↦ by
    set v : ι → ℝ := ⇑(hM.eigenvectorBasis k); set w : ι → ℝ := fun i ↦ |v i|
    have hvv := dotProduct_self_pos (eigenvectorBasis_ne_zero hM k)
    have hww : w ⬝ᵥ w = v ⬝ᵥ v := Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self (v i)
    have hvMv : |v ⬝ᵥ (normInteractionMatrix B *ᵥ v)| = |hM.eigenvalues k| * (v ⬝ᵥ v) := by
      rw [hM.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hvv]
    have htri : |v ⬝ᵥ (normInteractionMatrix B *ᵥ v)| ≤ w ⬝ᵥ (normInteractionMatrix B *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]
    have hray := hM.dotProduct_le_maxEigenvalue_mul w
    rw [hww] at hray; exact (mul_le_mul_iff_left₀ hvv).mp (hvMv ▸ htri.trans hray)
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨k_min, hk_min⟩ :=
    hM.isLeast_range_eigenvalues_minEigenvalue.1
  rw [spectralInteractionParam_def, hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue,
    abs_of_nonneg ((abs_nonneg _).trans (h_abs_le i₀)), max_eq_right (hk_min ▸ h_abs_le k_min)]

/-- Exact spectral PoA formula for symmetric weak-substitutes models (`M_norm = M_normᵀ`,
`b_{ij} ≥ 0` for `i ≠ j`): `λ_max(M_norm) = μ_spectral`, `PoA_min = poaBoundFun μ_spectral`, and
every nonzero `λ_max(M_norm)`-eigenvector `v` yields an attaining vector
`a* = G D^{-1/2} v`. -/
theorem minPriceOfAnarchy_eq_poaBoundFun_spectral_of_isSymm_nonneg [Nonempty ι]
    {B : Matrix ι ι ℝ} {μ : ℝ} (hM_symm : (normInteractionMatrix B).IsSymm)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|)
    (hB_sub : ∀ i j, i ≠ j → 0 ≤ B i j) :
    let hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
    hM.maxEigenvalue = spectralInteractionParam B ∧
      minPriceOfAnarchy B = poaBoundFun (spectralInteractionParam B) ∧
      (∃ v : ι → ℝ, v ≠ 0 ∧ normInteractionMatrix B *ᵥ v = hM.maxEigenvalue • v) ∧
      (∀ v : ι → ℝ, v ≠ 0 → normInteractionMatrix B *ᵥ v = hM.maxEigenvalue • v →
        let a := demandPosG B *ᵥ ((CFC.sqrt (ownPriceDiag B))⁻¹ *ᵥ v)
        a ≠ 0 ∧ priceOfAnarchy B a = minPriceOfAnarchy B) := by
  intro hM
  have hmax_eq := maxEigenvalue_normInteractionMatrix_eq_spectral_of_isSymm_nonneg hM_symm hB_sub
  have hmin_poa := (minPriceOfAnarchy_eq_min_poaBoundFun_extrema_of_isSymm
    hM_symm hB_neg hμ1 hB_dom).2.mpr hmax_eq
  obtain ⟨k, hk⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hμs1 := (spectralInteractionParam_nonneg_and_lt_one hB_neg hμ1 hB_dom).2.2.2
  have hQ_max : (isHermitian_externalityMatrix B).maxEigenvalue =
      hM.maxEigenvalue ^ 2 / (1 - hM.maxEigenvalue) := by
    have h1 : (1 + (1 / 4 : ℝ) * (isHermitian_externalityMatrix B).maxEigenvalue)⁻¹ =
        (1 + (1 / 4 : ℝ) * (hM.maxEigenvalue ^ 2 / (1 - hM.maxEigenvalue)))⁻¹ := by
      rw [← (minPriceOfAnarchy_eq_externality_maxEigenvalue hB_neg hμ1 hB_dom).1, hmin_poa,
        hmax_eq, one_add_quarter_mul_sq_div_one_sub hμs1]
    linarith [inv_inj.mp h1]
  refine ⟨hmax_eq, hmin_poa, ⟨⇑(hM.eigenvectorBasis k), eigenvectorBasis_ne_zero hM k,
    by rw [hM.mulVec_eigenvectorBasis k, hk]⟩, fun v hv hMv ↦ ?_⟩
  exact minPriceOfAnarchy_attained_at_externality_eigenvector hB_neg hμ1 hB_dom hv
    (by rw [hQ_max]; exact externalityMatrix_mulVec_of_isSymm hM_symm hμs1 hv hMv)

end SymmetricSpecialization

end Papers.arxiv_2601_18117
