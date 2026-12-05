module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04989.LaplacianResolvent
public import Papers.arxiv_2610_04989.PropagationIdentity

import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple

/-!
# Sign Rigidity, Soft-Update Propagation, and Posterior Predictive Variance

Formalization of Proposition 1 (`\label{prop:rigid}`), the positive-nugget soft-update extension,
the Section 5 UCB posterior predictive covariance matrix, and the Supplement S1.2 $3 \times 3$
sharpness counterexample from Robert Richardson, *"When Is a Graph a Covariance? Bayesian Residual
Propagation under Covariance Uncertainty"* (`arXiv:2610.04989v1`):

1. **Sign rigidity (`exactPropCoeff`)**: $C(K) = K_{US} K_{SS}^{-1}$ (`optLinearPropMatrix K S 0`),
   precision block identity $K_{US} K_{SS}^{-1} = -A_{UU}^{-1} A_{US}$ for $A \succ 0$, entrywise
   nonnegativity for Stieltjes precisions and graph Laplacian resolvents, and strict single-reveal
   harm $\Delta_i(c_{ij}) < 0$ when $c_{ij} \ne 0$ and $\Sigma^\star_{ij} < 0$.
2. **Coordinate selector and soft-update extension (`coordSelectorMatrix`)**: selector $E_S$ with
   $E_S^\top r = r_S$ and $E_S E_S^\top = \mathrm{diag}(\mathbf{1}_S)$, resolvent identity
   $K E_S (K_{SS} + \tau I)^{-1} = (A + \tau^{-1} E_S E_S^\top)^{-1} (\tau^{-1} E_S)$ ($\tau > 0$),
   Stieltjes / nonsingular M-matrix preservation, and soft-update sign rigidity.
3. **Posterior predictive covariance (`postPredCovMatrix`)**: Schur complement
   $K - K_{:S}(K_{SS} + \tau I)^{-1} K_{S:}$, Woodbury identity $(A + \tau^{-1} E_S E_S^\top)^{-1}$,
   symmetry, positive semidefiniteness, diagonal variance nonnegativity guarding UCB
   $\sqrt{\mathrm{diag}(\cdot)}$, and entrywise nonnegativity for Laplacian resolvents.
4. **Sharpness counterexample (`posDefEntrywisePosCounterexample`)**: $3 \times 3$ symmetric,
   positive-definite, entrywise positive covariance matrix with propagation vector $(-1/5, 3/5)$.

## Main declarations

* `exactPropCoeff` (`_def`, `exactPropCoeff_eq_optLinearPropMatrix_zero`, `exactPropCoeff_inv`,
  `isEntrywiseNonneg_exactPropCoeff_inv`),
  `exactPropCoeff_graphLaplacianResolvent_isEntrywiseNonneg` (`_nonneg`, `lapMatrix` forms),
  `single_reveal_quadraticGain_neg_of_exactPropCoeff_ne_zero`,
  `singleRevealPropGain_neg_of_exactPropCoeff_ne_zero`,
  `singleRevealPropGain_lapMatrix_neg_of_exactPropCoeff_ne_zero`.
* `coordSelectorMatrix` (`_def`, `_apply`, `isEntrywiseNonneg_coordSelectorMatrix`,
  `coordSelectorMatrix_mul_transpose`, `transpose_coordSelectorMatrix_mulVec`,
  `mul_coordSelectorMatrix_apply`, `transpose_coordSelectorMatrix_mul_mul_coordSelectorMatrix`),
  `inv_mul_coordSelectorMatrix_mul_add_smul_one_inv`,
  `isStieltjes_add_inv_smul_coordSelectorMatrix_mul_transpose`,
  `isStieltjes_one_add_smul_weightedGraphLaplacian_add_nugget` (`isNonsingularMMatrix_*`,
  `lapMatrix` forms), `isEntrywiseNonneg_softPropFull_graphLaplacianResolvent` (`_softPropBlock_*`,
  `lapMatrix` forms).
* `postPredCovMatrix` (`_def`, `_apply`, `_sq`, `isSymm_postPredCovMatrix`,
  `postPredCovMatrix_inv_eq_woodbury`, `posSemidef_postPredCovMatrix`,
  `posSemidef_postPredCovMatrix_of_posDef`, `postPredCovMatrix_diag_nonneg`,
  `postPredCovMatrix_diag_nonneg_of_posDef`, `sq_sqrt_postPredCovMatrix_diag`,
  `isEntrywiseNonneg_postPredCovMatrix_graphLaplacianResolvent`).
* `posDefEntrywisePosCounterexample` (`_def`, `isSymm_*`, `*_apply_pos`, `posDef_*`,
  `exactPropCoeff_*_zero`, `*_zero_neg`, `*_one`, `exists_posDef_entrywise_pos_exactPropCoeff_neg`).

## Source correspondence

* Section 3 (`\label{sec:gmrf}`, `\label{prop:rigid}`, lines 206–284) and Supplement S1.2 (lines
  983–1023) of `arXiv:2610.04989v1`: Sections 1, 2, and 4.
* Section 5 UCB exploration bonus (lines 510–517) of `arXiv:2610.04989v1`: Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2610_04989

open Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Sign rigidity and precision block identity -/

section ExactPropCoeff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact-observation linear residual propagation matrix `C(K) = K_{US} K_{SS}⁻¹` for revealed set
`S : Finset V` and complement `U = Sᶜ`. -/
noncomputable def exactPropCoeff (K : Matrix V V ℝ) (S : Finset V) : Matrix ↥(Sᶜ) ↥S ℝ :=
  K.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) *
    (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V))⁻¹

/-- Definitional expansion of `exactPropCoeff`. -/
theorem exactPropCoeff_def (K : Matrix V V ℝ) (S : Finset V) :
    exactPropCoeff K S =
      K.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) *
        (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V))⁻¹ := rfl

/-- Zero-noise bridge: `exactPropCoeff K S` agrees with `optLinearPropMatrix K S 0`. -/
theorem exactPropCoeff_eq_optLinearPropMatrix_zero (K : Matrix V V ℝ) (S : Finset V) :
    exactPropCoeff K S = optLinearPropMatrix K S 0 := by
  rw [exactPropCoeff_def, optLinearPropMatrix_zero_noise]

/-- **Precision block identity**: for positive-definite `A : Matrix V V ℝ` and `S : Finset V`,
`K_{US} K_{SS}⁻¹ = -(A_{UU})⁻¹ A_{US}` where `K = A⁻¹`. -/
theorem exactPropCoeff_inv {A : Matrix V V ℝ} (hA : A.PosDef) (S : Finset V) :
    exactPropCoeff A⁻¹ S =
      -(A.submatrix (Subtype.val : ↥(Sᶜ) → V) Subtype.val)⁻¹ *
        A.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) := by
  let AUU : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ := A.submatrix (Subtype.val : ↥(Sᶜ) → V) Subtype.val
  let AUS : Matrix ↥(Sᶜ) ↥S ℝ := A.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V)
  let KUS : Matrix ↥(Sᶜ) ↥S ℝ := A⁻¹.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V)
  let KSS : Matrix ↥S ↥S ℝ := A⁻¹.submatrix (Subtype.val : ↥S → V) Subtype.val
  have hA_det : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAUU_det : IsUnit AUU.det :=
    (isUnit_iff_isUnit_det AUU).mp (hA.submatrix Subtype.val_injective).isUnit
  have hKSS_det : IsUnit KSS.det :=
    (isUnit_iff_isUnit_det KSS).mp (hA.inv.submatrix Subtype.val_injective).isUnit
  have hblock_zero : AUU * KUS + AUS * KSS = 0 := by
    ext i j
    have hij : (i : V) ≠ (j : V) := fun h ↦ Finset.mem_compl.mp i.2 (h ▸ j.2)
    have hmul0 : (A * A⁻¹) i.1 j.1 = 0 := by rw [mul_nonsing_inv A hA_det, one_apply_ne hij]
    rw [Matrix.mul_apply, ← Finset.sum_compl_add_sum S (fun v ↦ A i.1 v * A⁻¹ v j.1)] at hmul0
    have h1 : (∑ v ∈ Sᶜ, A i.1 v * A⁻¹ v j.1) = (AUU * KUS) i j := by
      rw [Matrix.mul_apply, ← Finset.sum_coe_sort Sᶜ]; rfl
    have h2 : (∑ v ∈ S, A i.1 v * A⁻¹ v j.1) = (AUS * KSS) i j := by
      rw [Matrix.mul_apply, ← Finset.sum_coe_sort S]; rfl
    simpa [h1, h2] using hmul0
  have hAUU_KUS : AUU * KUS = -(AUS * KSS) := eq_neg_of_add_eq_zero_left hblock_zero
  calc exactPropCoeff A⁻¹ S = KUS * KSS⁻¹ := rfl
    _ = (AUU⁻¹ * AUU) * KUS * KSS⁻¹ := by rw [nonsing_inv_mul AUU hAUU_det, Matrix.one_mul]
    _ = AUU⁻¹ * (-(AUS * KSS)) * KSS⁻¹ := by rw [Matrix.mul_assoc AUU⁻¹ AUU KUS, hAUU_KUS]
    _ = -(AUU⁻¹ * AUS) * (KSS * KSS⁻¹) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -AUU⁻¹ * AUS := by rw [mul_nonsing_inv KSS hKSS_det, Matrix.mul_one, Matrix.neg_mul]

/-- For every real Stieltjes matrix `A` and `S : Finset V`, `exactPropCoeff A⁻¹ S` is entrywise
nonnegative. -/
theorem isEntrywiseNonneg_exactPropCoeff_inv {A : Matrix V V ℝ} (hA : A.IsStieltjes)
    (S : Finset V) : (exactPropCoeff A⁻¹ S).IsEntrywiseNonneg := by
  let AUU : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ := A.submatrix (Subtype.val : ↥(Sᶜ) → V) Subtype.val
  let AUS : Matrix ↥(Sᶜ) ↥S ℝ := A.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V)
  have hAUU_st : AUU.IsStieltjes := hA.submatrix_of_injective Subtype.val_injective
  have hAUU_inv_nn : AUU⁻¹.IsEntrywiseNonneg :=
    isEntrywiseNonneg_iff.mpr fun i u ↦ hAUU_st.inv_apply_nonneg i u
  have hneg_AUS_nn : (-AUS).IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]; intro u s
    have hus : (u : V) ≠ (s : V) := fun h ↦ Finset.mem_compl.mp u.2 (h ▸ s.2)
    simpa [AUS] using neg_nonneg.mpr (hA.isZMatrix.offDiag_nonpos hus)
  rw [show exactPropCoeff A⁻¹ S = AUU⁻¹ * (-AUS) by
    rw [exactPropCoeff_inv hA.posDef S, Matrix.neg_mul, Matrix.mul_neg]]
  exact hAUU_inv_nn.mul hneg_AUS_nn

/-- **Sign rigidity of Laplacian residual propagation**: for symmetric, entrywise nonnegative `W`,
`0 < lam`, and `S : Finset V`,
`exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) S` is nonnegative. -/
theorem exactPropCoeff_graphLaplacianResolvent_isEntrywiseNonneg {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (S : Finset V) :
    (exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam)
      S).IsEntrywiseNonneg := by
  rw [graphLaplacianResolvent_def]
  exact isEntrywiseNonneg_exactPropCoeff_inv
    (isStieltjes_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam) S

/-- Entrywise sign rigidity: every coefficient `c_{ij}` of
`exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) S` is nonnegative. -/
theorem exactPropCoeff_graphLaplacianResolvent_nonneg {W : Matrix V V ℝ} {lam : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (S : Finset V)
    (i : ↥(Sᶜ)) (j : ↥S) :
    0 ≤ exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) S i j :=
  (exactPropCoeff_graphLaplacianResolvent_isEntrywiseNonneg hW_symm hW_nonneg hlam S).apply i j

/-- Unweighted sign rigidity (`IsEntrywiseNonneg` form) for `G.lapMatrix ℝ`. -/
theorem exactPropCoeff_graphLaplacianResolvent_lapMatrix_isEntrywiseNonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam) (S : Finset V) :
    (exactPropCoeff (graphLaplacianResolvent (G.lapMatrix ℝ) lam) S).IsEntrywiseNonneg := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact exactPropCoeff_graphLaplacianResolvent_isEntrywiseNonneg G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam S

/-- Unweighted sign rigidity (entrywise form) for `G.lapMatrix ℝ`. -/
theorem exactPropCoeff_graphLaplacianResolvent_lapMatrix_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam) (S : Finset V) (i : ↥(Sᶜ)) (j : ↥S) :
    0 ≤ exactPropCoeff (graphLaplacianResolvent (G.lapMatrix ℝ) lam) S i j :=
  (exactPropCoeff_graphLaplacianResolvent_lapMatrix_isEntrywiseNonneg G hlam S).apply i j

private lemma single_reveal_gain_neg_of_exactPropCoeff_ne_zero {W : Matrix V V ℝ}
    {lam sig_ij var_j : ℝ} (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam)
    (j : V) (i : ↥(({j} : Finset V)ᶜ))
    (hc_ne : exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩ ≠ 0)
    (hsig : sig_ij < 0) (hvar : 0 < var_j) :
    let c := exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩
    0 < c ∧ 2 * c * sig_ij - var_j * c ^ 2 < 0 := by
  dsimp only
  set c := exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
    ⟨j, Finset.mem_singleton_self j⟩
  have hc_pos : 0 < c := lt_of_le_of_ne
    (exactPropCoeff_graphLaplacianResolvent_nonneg hW_symm hW_nonneg hlam {j} i
      ⟨j, Finset.mem_singleton_self j⟩) hc_ne.symm
  have h1 : 2 * c * sig_ij < 0 := mul_neg_of_pos_of_neg (by positivity) hsig
  have h2 : 0 < var_j * c ^ 2 := mul_pos hvar (sq_pos_of_pos hc_pos)
  exact ⟨hc_pos, by linarith⟩

/-- Single-reveal sign-rigidity harm expressed directly in terms of `quadraticSingleRevealGain`
when `M i.1 j < 0` and `0 < M j j + σ ^ 2`. -/
theorem single_reveal_quadraticGain_neg_of_exactPropCoeff_ne_zero {W M : Matrix V V ℝ}
    {lam σ : ℝ} (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam)
    (j : V) (i : ↥(({j} : Finset V)ᶜ))
    (hc_ne : exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩ ≠ 0)
    (hM_neg : M i.1 j < 0) (hvar : 0 < M j j + σ ^ 2) :
    let c := exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩
    0 < c ∧ quadraticSingleRevealGain M σ j i.1 c < 0 := by
  dsimp only; rw [quadraticSingleRevealGain_def]
  exact single_reveal_gain_neg_of_exactPropCoeff_ne_zero hW_symm hW_nonneg hlam j i hc_ne hM_neg
    hvar

/-- **Probabilistic single-reveal sign-rigidity harm**: for centred square-integrable residuals
$r$ and independent zero-mean noise $\varepsilon_j$ of variance $\sigma^2$, any nonzero Laplacian
propagation coefficient $c_{ij}$ on $S = \{j\}$ is strictly positive and yields
$\Delta_i(c_{ij}) < 0$ whenever $\Sigma^\star_{ij} < 0$. -/
theorem singleRevealPropGain_neg_of_exactPropCoeff_ne_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {r : Ω → V → ℝ} {εj : Ω → ℝ} {μ : MeasureTheory.Measure Ω} {W : Matrix V V ℝ} {lam σ : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam)
    (hr_lp : ∀ v, MeasureTheory.MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : ProbabilityTheory.IndepFun r εj μ)
    (hε_lp : MeasureTheory.MemLp εj 2 μ) (hε_mean : ∫ ω, εj ω ∂μ = 0)
    (hε_var : ∫ ω, (εj ω) ^ 2 ∂μ = σ ^ 2) (j : V) (i : ↥(({j} : Finset V)ᶜ))
    (hc_ne : exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩ ≠ 0)
    (hcov_neg : residualCovMatrix r μ i.1 j < 0) :
    let c := exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩
    0 < c ∧ singleRevealPropGain r εj μ j i.1 c < 0 := by
  dsimp only
  have hc_pos : 0 < exactPropCoeff (graphLaplacianResolvent (weightedGraphLaplacian W) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩ := lt_of_le_of_ne
    (exactPropCoeff_graphLaplacianResolvent_nonneg hW_symm hW_nonneg hlam {j} i
      ⟨j, Finset.mem_singleton_self j⟩) hc_ne.symm
  exact ⟨hc_pos, singleRevealPropGain_lt_zero_of_cov_neg hr_lp hr_mean h_indep hε_lp hε_mean
    hε_var hcov_neg hc_pos⟩

/-- Unweighted `G.lapMatrix ℝ` specialization of
`singleRevealPropGain_neg_of_exactPropCoeff_ne_zero`. -/
theorem singleRevealPropGain_lapMatrix_neg_of_exactPropCoeff_ne_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : Ω → V → ℝ} {εj : Ω → ℝ} {μ : MeasureTheory.Measure Ω} {lam σ : ℝ} (hlam : 0 < lam)
    (hr_lp : ∀ v, MeasureTheory.MemLp (fun ω ↦ r ω v) 2 μ)
    (hr_mean : ∀ v, ∫ ω, r ω v ∂μ = 0) (h_indep : ProbabilityTheory.IndepFun r εj μ)
    (hε_lp : MeasureTheory.MemLp εj 2 μ) (hε_mean : ∫ ω, εj ω ∂μ = 0)
    (hε_var : ∫ ω, (εj ω) ^ 2 ∂μ = σ ^ 2) (j : V) (i : ↥(({j} : Finset V)ᶜ))
    (hc_ne : exactPropCoeff (graphLaplacianResolvent (G.lapMatrix ℝ) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩ ≠ 0)
    (hcov_neg : residualCovMatrix r μ i.1 j < 0) :
    let c := exactPropCoeff (graphLaplacianResolvent (G.lapMatrix ℝ) lam) {j} i
      ⟨j, Finset.mem_singleton_self j⟩
    0 < c ∧ singleRevealPropGain r εj μ j i.1 c < 0 := by
  dsimp only; rw [← weightedGraphLaplacian_adjMatrix G] at hc_ne ⊢
  exact singleRevealPropGain_neg_of_exactPropCoeff_ne_zero G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam hr_lp hr_mean h_indep hε_lp hε_mean hε_var j i hc_ne
    hcov_neg

end ExactPropCoeff

/-! ### 2. Coordinate selector and positive-nugget soft-update extension -/

section CoordSelectorBasic

variable {V : Type*} [DecidableEq V]

/-- Coordinate selector matrix `E_S : Matrix V ↥S ℝ` whose columns are the coordinate basis
vectors for nodes in `S : Finset V`. -/
def coordSelectorMatrix (S : Finset V) : Matrix V ↥S ℝ :=
  Matrix.of fun v j ↦ if v = j.1 then 1 else 0

/-- Definitional expansion of `coordSelectorMatrix`. -/
theorem coordSelectorMatrix_def (S : Finset V) :
    coordSelectorMatrix S = Matrix.of fun v j ↦ if v = j.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `coordSelectorMatrix`. -/
@[simp, grind =]
theorem coordSelectorMatrix_apply (S : Finset V) (v : V) (j : ↥S) :
    coordSelectorMatrix S v j = if v = j.1 then 1 else 0 := rfl

/-- Every entry of `coordSelectorMatrix S` is nonnegative. -/
theorem isEntrywiseNonneg_coordSelectorMatrix (S : Finset V) :
    (coordSelectorMatrix S).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]; intro v j; rw [coordSelectorMatrix_apply]; split_ifs <;> norm_num

/-- Outer product `E_S E_Sᵀ` equals the diagonal indicator matrix of `S`. -/
theorem coordSelectorMatrix_mul_transpose (S : Finset V) :
    coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ =
      Matrix.diagonal (fun v ↦ if v ∈ S then 1 else 0) := by
  ext u v; rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv; rw [diagonal_apply_eq]
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨u, hu⟩ : ↥S)]
      · simp
      · intro j _ hj; simp [show u ≠ j.1 from fun h ↦ hj (Subtype.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hu, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show u ≠ j.1 from fun h ↦ hu (h ▸ j.2)]
  · rw [diagonal_apply_ne _ huv]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases huj : u = j.1
    · simp [huj, show v ≠ j.1 from fun h ↦ huv (huj.trans h.symm)]
    · simp [huj]

private lemma posSemidef_coordSelectorMatrix_mul_transpose (S : Finset V) :
    (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ).PosSemidef := by
  rw [coordSelectorMatrix_mul_transpose S]
  exact PosSemidef.diagonal fun v ↦ by
    change 0 ≤ if v ∈ S then (1 : ℝ) else 0; split_ifs <;> norm_num

end CoordSelectorBasic

section SoftUpdate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Applying `(coordSelectorMatrix S)ᵀ` to `r : V → ℝ` extracts its restriction `r_S`. -/
@[simp]
theorem transpose_coordSelectorMatrix_mulVec (S : Finset V) (r : V → ℝ) :
    (coordSelectorMatrix S)ᵀ *ᵥ r = fun j : ↥S ↦ r j.1 := by
  ext j; simp [Matrix.mulVec, dotProduct]

/-- Right multiplication by `coordSelectorMatrix S` extracts the columns indexed by `S`. -/
@[simp]
theorem mul_coordSelectorMatrix_apply {m : Type*} (M : Matrix m V ℝ) (S : Finset V)
    (i : m) (j : ↥S) : (M * coordSelectorMatrix S) i j = M i j.1 := by simp [Matrix.mul_apply]

/-- Conjugating `M` by `coordSelectorMatrix S` extracts `M_{SS}` (`E_Sᵀ M E_S = M_{SS}`). -/
@[simp]
theorem transpose_coordSelectorMatrix_mul_mul_coordSelectorMatrix (M : Matrix V V ℝ)
    (S : Finset V) :
    (coordSelectorMatrix S)ᵀ * M * coordSelectorMatrix S =
      M.submatrix (Subtype.val : ↥S → V) Subtype.val := by
  ext i j; simp [Matrix.mul_apply]

/-- **Positive-nugget soft-update precision identity**: for positive-definite `A`, `S : Finset V`,
and `0 < τ`, `A⁻¹ E_S (A⁻¹_{SS} + τ I)⁻¹ = (A + τ⁻¹ E_S E_Sᵀ)⁻¹ (τ⁻¹ E_S)`. -/
theorem inv_mul_coordSelectorMatrix_mul_add_smul_one_inv {A : Matrix V V ℝ} (hA : A.PosDef)
    (S : Finset V) {τ : ℝ} (hτ : 0 < τ) :
    A⁻¹ * coordSelectorMatrix S *
        (A⁻¹.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹ =
      (A + τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ))⁻¹ *
        (τ⁻¹ • coordSelectorMatrix S) := by
  let E : Matrix V ↥S ℝ := coordSelectorMatrix S
  let KSS : Matrix ↥S ↥S ℝ := A⁻¹.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V)
  let M : Matrix V V ℝ := A + τ⁻¹ • (E * Eᵀ)
  let N : Matrix ↥S ↥S ℝ := KSS + τ • 1
  have hA_det : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hM_pd : M.PosDef := hA.add_posSemidef
    ((posSemidef_coordSelectorMatrix_mul_transpose S).smul (inv_nonneg.mpr hτ.le))
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hN_pd : N.PosDef := (hA.inv.submatrix Subtype.val_injective).add (PosDef.one.smul hτ)
  have hN_det : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN_pd.isUnit
  have hcross : M * (A⁻¹ * E) = (τ⁻¹ • E) * N := by
    have hEKE : Eᵀ * (A⁻¹ * E) = KSS := by
      rw [← Matrix.mul_assoc, transpose_coordSelectorMatrix_mul_mul_coordSelectorMatrix]
    have h1 : M * (A⁻¹ * E) = E + τ⁻¹ • (E * KSS) := by
      rw [Matrix.add_mul, ← Matrix.mul_assoc A A⁻¹ E, mul_nonsing_inv A hA_det, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_assoc E Eᵀ, hEKE]
    have h2 : (τ⁻¹ • E) * N = E + τ⁻¹ • (E * KSS) := by
      rw [Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, add_comm]
    rw [h1, h2]
  calc A⁻¹ * E * N⁻¹ = (M⁻¹ * M) * (A⁻¹ * E) * N⁻¹ := by
        rw [nonsing_inv_mul M hM_det, Matrix.one_mul]
    _ = M⁻¹ * ((τ⁻¹ • E) * N) * N⁻¹ := by rw [Matrix.mul_assoc M⁻¹ M, hcross]
    _ = M⁻¹ * (τ⁻¹ • E) := by
        simp only [Matrix.mul_assoc]; rw [mul_nonsing_inv N hN_det, Matrix.mul_one]

/-- Adding `τ⁻¹ • (E_S E_Sᵀ)` (`0 < τ`) preserves the real Stieltjes property. -/
theorem isStieltjes_add_inv_smul_coordSelectorMatrix_mul_transpose {A : Matrix V V ℝ}
    (hA : A.IsStieltjes) (S : Finset V) {τ : ℝ} (hτ : 0 < τ) :
    (A + τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ)).IsStieltjes := by
  rw [isStieltjes_iff_posDef]
  refine ⟨?_, hA.posDef.add_posSemidef
    ((posSemidef_coordSelectorMatrix_mul_transpose S).smul (inv_nonneg.mpr hτ.le))⟩
  rw [coordSelectorMatrix_mul_transpose S]
  exact hA.isZMatrix.add ((isZMatrix_diagonal _).smul_of_nonneg (inv_nonneg.mpr hτ.le))

/-- For symmetric, nonnegative `W`, `0 < lam`, and `0 < τ`,
`1 + lam • weightedGraphLaplacian W + τ⁻¹ • (E_S E_Sᵀ)` is a Stieltjes matrix. -/
theorem isStieltjes_one_add_smul_weightedGraphLaplacian_add_nugget {W : Matrix V V ℝ} {lam τ : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (hτ : 0 < τ)
    (S : Finset V) :
    (1 + lam • weightedGraphLaplacian W +
      τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ)).IsStieltjes :=
  isStieltjes_add_inv_smul_coordSelectorMatrix_mul_transpose
    (isStieltjes_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam) S hτ

/-- For symmetric, nonnegative `W`, `0 < lam`, and `0 < τ`,
`1 + lam • weightedGraphLaplacian W + τ⁻¹ • (E_S E_Sᵀ)` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_one_add_smul_weightedGraphLaplacian_add_nugget {W : Matrix V V ℝ}
    {lam τ : ℝ} (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam)
    (hτ : 0 < τ) (S : Finset V) :
    (1 + lam • weightedGraphLaplacian W +
      τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ)).IsNonsingularMMatrix :=
  (isStieltjes_one_add_smul_weightedGraphLaplacian_add_nugget hW_symm hW_nonneg hlam hτ
    S).isNonsingularMMatrix

/-- **Sign rigidity with positive nugget (all nodes)**: for `K = (1 + lam • L)⁻¹` (`0 < lam`)
and `0 < τ`, `K E_S (K_{SS} + τ I)⁻¹` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_softPropFull_graphLaplacianResolvent {W : Matrix V V ℝ} {lam τ : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (hτ : 0 < τ)
    (S : Finset V) :
    let K := graphLaplacianResolvent (weightedGraphLaplacian W) lam
    (K * coordSelectorMatrix S *
      (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) +
        τ • 1)⁻¹).IsEntrywiseNonneg := by
  dsimp only
  have hA_st := isStieltjes_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam
  rw [graphLaplacianResolvent_def,
    inv_mul_coordSelectorMatrix_mul_add_smul_one_inv hA_st.posDef S hτ]
  have hM_st := isStieltjes_one_add_smul_weightedGraphLaplacian_add_nugget hW_symm hW_nonneg hlam
    hτ S
  exact (isEntrywiseNonneg_iff.mpr fun i j ↦ hM_st.inv_apply_nonneg i j).mul
    ((isEntrywiseNonneg_coordSelectorMatrix S).smul (inv_nonneg.mpr hτ.le))

/-- **Sign rigidity with positive nugget (unrevealed `U = Sᶜ` block)**: for `K = (1 + lam • L)⁻¹`
(`0 < lam`) and `0 < τ`, `K_{US} (K_{SS} + τ I)⁻¹` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_softPropBlock_graphLaplacianResolvent {W : Matrix V V ℝ} {lam τ : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (hτ : 0 < τ)
    (S : Finset V) :
    let K := graphLaplacianResolvent (weightedGraphLaplacian W) lam
    (K.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) *
      (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) +
        τ • 1)⁻¹).IsEntrywiseNonneg := by
  dsimp only
  let K := graphLaplacianResolvent (weightedGraphLaplacian W) lam
  have hfull := isEntrywiseNonneg_softPropFull_graphLaplacianResolvent hW_symm hW_nonneg hlam hτ S
  dsimp only at hfull
  rw [isEntrywiseNonneg_iff]; intro i j
  have hrow : (K.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) *
        (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹) i j =
      (K * coordSelectorMatrix S *
        (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹) i.1 j := by
    simp [Matrix.mul_apply]
  rw [hrow]; exact hfull.apply i.1 j

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ + τ⁻¹ • (E_S E_Sᵀ)` is Stieltjes. -/
theorem isStieltjes_one_add_smul_lapMatrix_add_nugget (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (S : Finset V) :
    (1 + lam • G.lapMatrix ℝ +
      τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ)).IsStieltjes := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isStieltjes_one_add_smul_weightedGraphLaplacian_add_nugget G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam hτ S

/-- Unweighted specialization: `1 + lam • G.lapMatrix ℝ + τ⁻¹ • (E_S E_Sᵀ)` is a nonsingular
M-matrix. -/
theorem isNonsingularMMatrix_one_add_smul_lapMatrix_add_nugget (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (S : Finset V) :
    (1 + lam • G.lapMatrix ℝ +
      τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ)).IsNonsingularMMatrix := by
  rw [← weightedGraphLaplacian_adjMatrix G]
  exact isNonsingularMMatrix_one_add_smul_weightedGraphLaplacian_add_nugget G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam hτ S

/-- Unweighted specialization: all-node soft-update matrix `K E_S (K_{SS} + τ I)⁻¹` for
`K = graphLaplacianResolvent (G.lapMatrix ℝ) lam` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_softPropFull_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (S : Finset V) :
    let K := graphLaplacianResolvent (G.lapMatrix ℝ) lam
    (K * coordSelectorMatrix S *
      (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) +
        τ • 1)⁻¹).IsEntrywiseNonneg := by
  dsimp only; rw [← weightedGraphLaplacian_adjMatrix G]
  exact isEntrywiseNonneg_softPropFull_graphLaplacianResolvent G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam hτ S

/-- Unweighted specialization: unrevealed-node soft-update matrix `K_{US} (K_{SS} + τ I)⁻¹` for
`K = graphLaplacianResolvent (G.lapMatrix ℝ) lam` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_softPropBlock_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (S : Finset V) :
    let K := graphLaplacianResolvent (G.lapMatrix ℝ) lam
    (K.submatrix (Subtype.val : ↥(Sᶜ) → V) (Subtype.val : ↥S → V) *
      (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) +
        τ • 1)⁻¹).IsEntrywiseNonneg := by
  dsimp only; rw [← weightedGraphLaplacian_adjMatrix G]
  exact isEntrywiseNonneg_softPropBlock_graphLaplacianResolvent G.isSymm_adjMatrix
    (isEntrywiseNonneg_adjMatrix G) hlam hτ S

end SoftUpdate

/-! ### 3. Posterior predictive covariance matrix and UCB exploration variance -/

section PostPredCov

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Posterior predictive covariance matrix `K - K_{:S} (K_{SS} + τ I)⁻¹ K_{S:}` under
regularisation nugget `τ : ℝ`, where `K_{:S} = K * coordSelectorMatrix S` and
`K_{S:} = (K * coordSelectorMatrix S)ᵀ`. -/
noncomputable def postPredCovMatrix (K : Matrix V V ℝ) (S : Finset V) (τ : ℝ) :
    Matrix V V ℝ :=
  let E := coordSelectorMatrix S
  K - (K * E) * (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹ *
    (K * E)ᵀ

/-- Definitional expansion of `postPredCovMatrix`. -/
theorem postPredCovMatrix_def (K : Matrix V V ℝ) (S : Finset V) (τ : ℝ) :
    postPredCovMatrix K S τ =
      K - (K * coordSelectorMatrix S) *
        (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹ *
        (K * coordSelectorMatrix S)ᵀ := rfl

/-- Entrywise expansion of `postPredCovMatrix`. -/
theorem postPredCovMatrix_apply (K : Matrix V V ℝ) (S : Finset V) (τ : ℝ) (u v : V) :
    postPredCovMatrix K S τ u v =
      K u v - ∑ a : ↥S, ∑ b : ↥S,
        K u a.1 * (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹ a b *
          K v b.1 := by
  rw [postPredCovMatrix_def, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  calc ∑ b : ↥S, ((K * coordSelectorMatrix S) *
          (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹) u b *
        (K * coordSelectorMatrix S)ᵀ b v
      = ∑ b : ↥S, (∑ a : ↥S, K u a.1 *
          (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1)⁻¹ a b) *
        K v b.1 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.mul_apply, transpose_apply, mul_coordSelectorMatrix_apply]
          simp only [mul_coordSelectorMatrix_apply]
    _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]

/-- Bridge between `postPredCovMatrix` at nugget `σ ^ 2` and `obsDispersionMatrix`. -/
theorem postPredCovMatrix_sq (K : Matrix V V ℝ) (S : Finset V) (σ : ℝ) :
    postPredCovMatrix K S (σ ^ 2) =
      K - (K * coordSelectorMatrix S) * (obsDispersionMatrix K S σ)⁻¹ *
        (K * coordSelectorMatrix S)ᵀ := by
  rw [postPredCovMatrix_def, obsDispersionMatrix_def]

/-- If `K` is symmetric, then `postPredCovMatrix K S τ` is symmetric for every nugget `τ : ℝ`. -/
theorem isSymm_postPredCovMatrix {K : Matrix V V ℝ} (hK : K.IsSymm) (S : Finset V) (τ : ℝ) :
    (postPredCovMatrix K S τ).IsSymm := by
  let D : Matrix ↥S ↥S ℝ :=
    K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1
  have hD : D.IsSymm := (hK.submatrix Subtype.val).add (isSymm_one.smul τ)
  have hDinv : D⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hD.eq]
  dsimp only [D] at hDinv
  simp only [postPredCovMatrix_def, IsSymm, transpose_sub, transpose_mul, transpose_transpose,
    hK.eq, hDinv.eq, Matrix.mul_assoc]

/-- **Woodbury precision identity for posterior predictive covariance**: for positive-definite
`A : Matrix V V ℝ`, `S : Finset V`, and `0 < τ`,
`postPredCovMatrix A⁻¹ S τ = (A + τ⁻¹ • (E_S E_Sᵀ))⁻¹`. -/
theorem postPredCovMatrix_inv_eq_woodbury {A : Matrix V V ℝ} (hA : A.PosDef) (S : Finset V)
    {τ : ℝ} (hτ : 0 < τ) :
    postPredCovMatrix A⁻¹ S τ =
      (A + τ⁻¹ • (coordSelectorMatrix S * (coordSelectorMatrix S)ᵀ))⁻¹ := by
  let E : Matrix V ↥S ℝ := coordSelectorMatrix S
  let M : Matrix V V ℝ := A + τ⁻¹ • (E * Eᵀ)
  let N : Matrix ↥S ↥S ℝ :=
    A⁻¹.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1
  have hA_det : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hM_pd : M.PosDef := hA.add_posSemidef
    ((posSemidef_coordSelectorMatrix_mul_transpose S).smul (inv_nonneg.mpr hτ.le))
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hK_symm : (A⁻¹).IsSymm := (isHermitian_iff_isSymm (A := A⁻¹)).mp hA.inv.isHermitian
  have hsoft : A⁻¹ * E * N⁻¹ = M⁻¹ * (τ⁻¹ • E) :=
    inv_mul_coordSelectorMatrix_mul_add_smul_one_inv hA S hτ
  have hmul : M * postPredCovMatrix A⁻¹ S τ = 1 := by
    calc M * postPredCovMatrix A⁻¹ S τ
        = M * A⁻¹ - M * (A⁻¹ * E * N⁻¹) * (A⁻¹ * E)ᵀ := by
          rw [postPredCovMatrix_def, Matrix.mul_sub, Matrix.mul_assoc M (A⁻¹ * E * N⁻¹)]
      _ = (A * A⁻¹ + τ⁻¹ • (E * Eᵀ) * A⁻¹) -
            (M * M⁻¹) * (τ⁻¹ • E) * (Eᵀ * A⁻¹) := by
          rw [hsoft, Matrix.add_mul, transpose_mul, hK_symm.eq, ← Matrix.mul_assoc M M⁻¹]
      _ = (1 + τ⁻¹ • (E * (Eᵀ * A⁻¹))) - (τ⁻¹ • E) * (Eᵀ * A⁻¹) := by
          rw [mul_nonsing_inv A hA_det, mul_nonsing_inv M hM_det, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_assoc E Eᵀ A⁻¹]
      _ = 1 := by rw [Matrix.smul_mul, add_sub_cancel_right]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma posSemidef_postPredCovMatrix_of_obsPosDef {K : Matrix V V ℝ} (hK : K.PosSemidef)
    {S : Finset V} {τ : ℝ} (hτ : 0 ≤ τ)
    (hD : (K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1).PosDef) :
    (postPredCovMatrix K S τ).PosSemidef := by
  let E : Matrix V ↥S ℝ := coordSelectorMatrix S
  let D : Matrix ↥S ↥S ℝ :=
    K.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥S → V) + τ • 1
  let P : Matrix V (V ⊕ ↥S) ℝ := Matrix.of fun v z ↦ z.elim (fun u ↦ if v = u then 1 else 0) (E v)
  let _ := hD.isUnit.invertible
  have hK_symm : K.IsSymm := (isHermitian_iff_isSymm (A := K)).mp hK.isHermitian
  have hPKP_eq : Pᴴ * K * P = Matrix.fromBlocks K (K * E) (K * E)ᴴ (Eᵀ * K * E) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext (u | a) (v | b)
    · simp [P, Matrix.mul_apply, fromBlocks, Function.swap]
    · simp [P, Matrix.mul_apply, fromBlocks, Function.swap]
    · simp [P, Matrix.mul_apply, fromBlocks, Function.swap, hK_symm.apply]
    · simp [P, Matrix.mul_apply, fromBlocks, Function.swap, Finset.sum_mul]
  have hdiag_psd :
      (Matrix.fromBlocks (0 : Matrix V V ℝ) 0 0 (τ • (1 : Matrix ↥S ↥S ℝ))).PosSemidef := by
    rw [show Matrix.fromBlocks (0 : Matrix V V ℝ) 0 0 (τ • (1 : Matrix ↥S ↥S ℝ)) =
        Matrix.diagonal (Sum.elim (fun _ ↦ 0) (fun _ ↦ τ)) by
      ext (u | a) (v | b) <;> simp [fromBlocks, Matrix.diagonal_apply, Matrix.one_apply]]
    exact PosSemidef.diagonal fun z ↦ by cases z <;> simp [hτ]
  have hblk_eq : Pᴴ * K * P + Matrix.fromBlocks 0 0 0 (τ • 1) =
      Matrix.fromBlocks K (K * E) (K * E)ᴴ D := by
    rw [hPKP_eq, fromBlocks_add, add_zero, add_zero, add_zero,
      transpose_coordSelectorMatrix_mul_mul_coordSelectorMatrix]
  have hschur := (Matrix.PosDef.fromBlocks₂₂ K (K * E) hD).mp
    (hblk_eq ▸ (hK.conjTranspose_mul_mul_same P).add hdiag_psd)
  rwa [conjTranspose_eq_transpose_of_trivial] at hschur

/-- For any positive semidefinite kernel `K` and strictly positive nugget `0 < τ`,
`postPredCovMatrix K S τ` is positive semidefinite. -/
theorem posSemidef_postPredCovMatrix {K : Matrix V V ℝ} (hK : K.PosSemidef) (S : Finset V)
    {τ : ℝ} (hτ : 0 < τ) : (postPredCovMatrix K S τ).PosSemidef :=
  posSemidef_postPredCovMatrix_of_obsPosDef hK hτ.le
    (PosDef.posSemidef_add (hK.submatrix Subtype.val) (PosDef.one.smul hτ))

/-- For any positive definite kernel `K` and nonnegative nugget `0 ≤ τ`,
`postPredCovMatrix K S τ` is positive semidefinite. -/
theorem posSemidef_postPredCovMatrix_of_posDef {K : Matrix V V ℝ} (hK : K.PosDef) (S : Finset V)
    {τ : ℝ} (hτ : 0 ≤ τ) : (postPredCovMatrix K S τ).PosSemidef :=
  posSemidef_postPredCovMatrix_of_obsPosDef hK.posSemidef hτ
    ((hK.submatrix Subtype.val_injective).add_posSemidef (PosSemidef.one.smul hτ))

/-- UCB posterior predictive variance nonnegativity: for `K.PosSemidef` and `0 < τ`,
`0 ≤ postPredCovMatrix K S τ v v` (guarding `Real.sqrt`). -/
theorem postPredCovMatrix_diag_nonneg {K : Matrix V V ℝ} (hK : K.PosSemidef) (S : Finset V)
    {τ : ℝ} (hτ : 0 < τ) (v : V) : 0 ≤ postPredCovMatrix K S τ v v :=
  (posSemidef_postPredCovMatrix hK S hτ).diag_nonneg

/-- UCB posterior predictive variance nonnegativity for positive-definite `K` and `0 ≤ τ`. -/
theorem postPredCovMatrix_diag_nonneg_of_posDef {K : Matrix V V ℝ} (hK : K.PosDef) (S : Finset V)
    {τ : ℝ} (hτ : 0 ≤ τ) (v : V) : 0 ≤ postPredCovMatrix K S τ v v :=
  (posSemidef_postPredCovMatrix_of_posDef hK S hτ).diag_nonneg

/-- Squaring `Real.sqrt (postPredCovMatrix K S τ v v)` recovers `postPredCovMatrix K S τ v v`
for `K.PosSemidef` and `0 < τ`. -/
theorem sq_sqrt_postPredCovMatrix_diag {K : Matrix V V ℝ} (hK : K.PosSemidef) (S : Finset V)
    {τ : ℝ} (hτ : 0 < τ) (v : V) :
    Real.sqrt (postPredCovMatrix K S τ v v) ^ 2 = postPredCovMatrix K S τ v v :=
  Real.sq_sqrt (postPredCovMatrix_diag_nonneg hK S hτ v)

/-- For `K = (1 + lam • weightedGraphLaplacian W)⁻¹` (`0 < lam`) and `0 < τ`,
`postPredCovMatrix K S τ` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_postPredCovMatrix_graphLaplacianResolvent {W : Matrix V V ℝ} {lam τ : ℝ}
    (hW_symm : W.IsSymm) (hW_nonneg : W.IsEntrywiseNonneg) (hlam : 0 < lam) (hτ : 0 < τ)
    (S : Finset V) :
    (postPredCovMatrix (graphLaplacianResolvent (weightedGraphLaplacian W) lam) S
      τ).IsEntrywiseNonneg := by
  rw [graphLaplacianResolvent_def, postPredCovMatrix_inv_eq_woodbury
    (posDef_one_add_smul_weightedGraphLaplacian hW_symm hW_nonneg hlam) S hτ]
  exact isEntrywiseNonneg_iff.mpr fun i j ↦
    (isStieltjes_one_add_smul_weightedGraphLaplacian_add_nugget hW_symm hW_nonneg hlam hτ
      S).inv_apply_nonneg i j

end PostPredCov

/-! ### 4. Supplement S1.2 `3 × 3` sharpness counterexample -/

section Counterexample

/-- Explicit `3 × 3` symmetric, positive-definite, entrywise positive covariance matrix
`[[1, 1/2, 1/10], [1/2, 1, 1/2], [1/10, 1/2, 1]]` whose exact propagation vector from `S = {0, 1}`
to `U = {2}` has entries `(-1/5, 3/5)`. -/
noncomputable def posDefEntrywisePosCounterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 10
    else 1 / 2

/-- Definitional expansion of `posDefEntrywisePosCounterexample`. -/
theorem posDefEntrywisePosCounterexample_def :
    posDefEntrywisePosCounterexample =
      Matrix.of fun (i j : Fin 3) ↦
        if i = j then (1 : ℝ)
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 10
        else 1 / 2 := rfl

/-- `posDefEntrywisePosCounterexample` is symmetric. -/
theorem isSymm_posDefEntrywisePosCounterexample :
    posDefEntrywisePosCounterexample.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [posDefEntrywisePosCounterexample]

/-- Every entry of `posDefEntrywisePosCounterexample` is strictly positive. -/
theorem posDefEntrywisePosCounterexample_apply_pos (i j : Fin 3) :
    0 < posDefEntrywisePosCounterexample i j := by
  fin_cases i <;> fin_cases j <;> norm_num [posDefEntrywisePosCounterexample]

/-- `posDefEntrywisePosCounterexample` is positive definite. -/
theorem posDef_posDefEntrywisePosCounterexample :
    posDefEntrywisePosCounterexample.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr isSymm_posDefEntrywisePosCounterexample) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ posDefEntrywisePosCounterexample *ᵥ x =
      (x 1 + (x 0 + x 2) / 2) ^ 2 + (3 / 4) * (x 0 - x 2 / 5) ^ 2 + (18 / 25) * x 2 ^ 2 := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      posDefEntrywisePosCounterexample, Matrix.of_apply]
    norm_num; ring
  rw [hquad]
  by_contra! hle
  have h1 := sq_nonneg (x 1 + (x 0 + x 2) / 2)
  have h0 := sq_nonneg (x 0 - x 2 / 5)
  have h2 := sq_nonneg (x 2)
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0 : x 0 = 0 := by have heq : x 0 - x 2 / 5 = 0 := sq_eq_zero_iff.mp (by linarith); linarith
  have hx1 : x 1 = 0 := by
    have heq : x 1 + (x 0 + x 2) / 2 = 0 := sq_eq_zero_iff.mp (by linarith); linarith
  apply hx; ext i; fin_cases i <;> assumption

private def counterexampleRevealedEquiv : Fin 2 ≃ ↥({0, 1} : Finset (Fin 3)) where
  toFun i := if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  invFun x := if x.1 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv := fun ⟨x, hx⟩ ↦ by
    rcases (by simpa using hx : x = 0 ∨ x = 1) with rfl | rfl <;> simp

private lemma inv_submatrix_posDefEntrywisePosCounterexample :
    (posDefEntrywisePosCounterexample.submatrix
        (Subtype.val : ↥({0, 1} : Finset (Fin 3)) → Fin 3)
        (Subtype.val : ↥({0, 1} : Finset (Fin 3)) → Fin 3))⁻¹ =
      Matrix.of fun (a b : ↥({0, 1} : Finset (Fin 3))) ↦
        if a = b then (4 / 3 : ℝ) else -2 / 3 := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨a, ha⟩ ⟨b, hb⟩
  rw [Matrix.mul_apply, ← counterexampleRevealedEquiv.sum_comp, Fin.sum_univ_two]
  rcases (by simpa using ha : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by simpa using hb : b = 0 ∨ b = 1) with rfl | rfl <;>
    · simp only [counterexampleRevealedEquiv, Equiv.coe_fn_mk, submatrix_apply, of_apply,
        Fin.isValue]
      norm_num [posDefEntrywisePosCounterexample]

/-- On `S = {0, 1}` and unrevealed node `2`, the propagation coefficient from `0` to `2` under
`posDefEntrywisePosCounterexample` equals `-1 / 5`. -/
theorem exactPropCoeff_posDefEntrywisePosCounterexample_zero :
    exactPropCoeff posDefEntrywisePosCounterexample ({0, 1} : Finset (Fin 3))
      ⟨2, by simp⟩ ⟨0, by simp⟩ = -1 / 5 := by
  rw [exactPropCoeff_def, inv_submatrix_posDefEntrywisePosCounterexample, Matrix.mul_apply,
    ← counterexampleRevealedEquiv.sum_comp, Fin.sum_univ_two]
  simp only [counterexampleRevealedEquiv, Equiv.coe_fn_mk, submatrix_apply, of_apply, Fin.isValue]
  norm_num [posDefEntrywisePosCounterexample]

/-- The `(2, 0)` propagation coefficient of `posDefEntrywisePosCounterexample` on `S = {0, 1}` is
strictly negative. -/
theorem exactPropCoeff_posDefEntrywisePosCounterexample_zero_neg :
    exactPropCoeff posDefEntrywisePosCounterexample ({0, 1} : Finset (Fin 3))
      ⟨2, by simp⟩ ⟨0, by simp⟩ < 0 := by
  rw [exactPropCoeff_posDefEntrywisePosCounterexample_zero]; norm_num

/-- On `S = {0, 1}` and unrevealed node `2`, the propagation coefficient from `1` to `2` under
`posDefEntrywisePosCounterexample` equals `3 / 5`. -/
theorem exactPropCoeff_posDefEntrywisePosCounterexample_one :
    exactPropCoeff posDefEntrywisePosCounterexample ({0, 1} : Finset (Fin 3))
      ⟨2, by simp⟩ ⟨1, by simp⟩ = 3 / 5 := by
  rw [exactPropCoeff_def, inv_submatrix_posDefEntrywisePosCounterexample, Matrix.mul_apply,
    ← counterexampleRevealedEquiv.sum_comp, Fin.sum_univ_two]
  simp only [counterexampleRevealedEquiv, Equiv.coe_fn_mk, submatrix_apply, of_apply, Fin.isValue]
  norm_num [posDefEntrywisePosCounterexample]

/-- **Sharpness of sign rigidity**: there exists a `3 × 3` symmetric, positive-definite, entrywise
strictly positive covariance matrix `K` and a revealed set `S` for which `exactPropCoeff K S` has a
strictly negative entry. -/
theorem exists_posDef_entrywise_pos_exactPropCoeff_neg :
    ∃ (K : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3)) (i : ↥(Sᶜ)) (j : ↥S),
      K.IsSymm ∧ K.PosDef ∧ (∀ u v, 0 < K u v) ∧ exactPropCoeff K S i j < 0 :=
  ⟨posDefEntrywisePosCounterexample, {0, 1}, ⟨2, by simp⟩, ⟨0, by simp⟩,
    isSymm_posDefEntrywisePosCounterexample, posDef_posDefEntrywisePosCounterexample,
    posDefEntrywisePosCounterexample_apply_pos,
    exactPropCoeff_posDefEntrywisePosCounterexample_zero_neg⟩

end Counterexample

end Papers.arxiv_2610_04989
