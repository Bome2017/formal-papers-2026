module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.LinearAlgebra.Determinant.PseudoDet
public import Papers.arxiv_2601_21931.Defs
public import Papers.arxiv_2601_21931.GaussianMultiinfo
public import Papers.arxiv_2601_21931.Preliminaries

import PaperLib.Combinatorics.MatrixTree.ForestCharpoly
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The Hüsler–Reiss Multiinformation Function $m^{\mathrm{HR}}$ and Extremal Conditional Independence

This module formalizes Section 3.2 of Devriendt, Echave-Sustaeta Rodríguez, and Röttger,
*Extremal conditional independence for Hüsler–Reiss distributions via modular functions*
(`arXiv:2601.21931v1`) under standard Lean axioms:

1. **Standardization remark**: relates $m^{\mathrm{HR}}(I) + \frac{1}{2}\sum_{i \in I \setminus k}
   \log(\Sigma^{(k)}_{ii})$ to the Gaussian multiinformation of the standardized correlation matrix
   $R^{(k)}$ and proves its nonnegativity.
2. **Lemma 3.4**: establishes all remaining equivalent representations of $m^{\mathrm{HR}}(I)$:
   - (ii) precision submatrix determinant
     $\frac{1}{2}\log\det(\Theta(I)_{\setminus k,\setminus k})$;
   - (v) weighted spanning-tree sum via the weighted Matrix–Tree Theorem;
   - (iii) pseudo-determinant $\frac{1}{2}\log\mathrm{Det}(\Theta(I)) - \frac{1}{2}\log|I|$
     (with $\mathrm{Det}(\Theta(I))$ equal to the product of nonzero eigenvalues);
   - (iv) canonical halfspace integral representation via the conditional Gaussian factorization
     of the Hüsler–Reiss exponent measure density.
3. **Theorem 3.5 (`THM:MULTIINFO`)**: proves supermodularity of $m^{\mathrm{HR}}$ and characterizes
   modularity $m^{\mathrm{HR}}(ABC) + m^{\mathrm{HR}}(C) =
   m^{\mathrm{HR}}(AC) + m^{\mathrm{HR}}(BC)$
   as extremal conditional independence $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$.
4. **Corollary 3.6 (`COR:HRMI`)**: characterizes $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid
   \mathbf{Y}_C$ by the Cayley–Menger determinant identity
   $\det\mathrm{CM}(\Gamma_{ABC})\det\mathrm{CM}(\Gamma_C) -
   \det\mathrm{CM}(\Gamma_{AC})\det\mathrm{CM}(\Gamma_{BC}) = 0$.
5. **Example 3 (Four-cycle)**: proves the exact polynomial identities for both four-cycle
   conditional independence relations, links them to the vanishing Cayley–Menger minors and
   $m^{\mathrm{HR}}$ modularity, and verifies all identities on `fourCycleVariogram`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Polynomial

namespace Papers.arxiv_2601_21931

/-! ### 1. Standardization Remark -/

/-- Anchor-standardized Hüsler–Reiss set function equals $-\frac{1}{2}\log\det(R^{(k)})$ for the
correlation matrix $R^{(k)}$ of the anchor covariance matrix $\Sigma^{(k)}$. -/
theorem mHR_standardized_eq_neg_half_log_det_corr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    mHR Γ I +
        (1 / 2 : ℝ) *
          ∑ i : {x : I // x ≠ ⟨k, hk⟩},
            Real.log (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩ i i) =
      -(1 / 2 : ℝ) *
        Real.log (corrMatrixOfPosDef (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩)).det := by
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have hS : (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩).PosDef := posDef_sigmaK hΓI ⟨k, hk⟩
  rw [mHR_eq_neg_half_log_det_sigmaK hk (hΓ.diag_eq_zero k), log_det_corrMatrixOfPosDef hS]
  ring

/-- **Standardization remark**: adding
$\frac{1}{2}\sum_{i \in I \setminus k}\log(\Sigma^{(k)}_{ii})$ to $m^{\mathrm{HR}}(I)$ yields
the Gaussian multiinformation of the standardized correlation matrix $R^{(k)}$ on
$I \setminus \{k\}$. -/
theorem mHR_standardized_eq_gaussianMultiinfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    mHR Γ I +
        (1 / 2 : ℝ) *
          ∑ i : {x : I // x ≠ ⟨k, hk⟩},
            Real.log (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩ i i) =
      multiinformationReal
        ((multivariateGaussian 0
          (corrMatrixOfPosDef (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩))).map WithLp.ofLp)
        Finset.univ := by
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have hS : (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩).PosDef := posDef_sigmaK hΓI ⟨k, hk⟩
  set Rk := corrMatrixOfPosDef (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩)
  rw [mHR_standardized_eq_neg_half_log_det_corr hΓ hk,
    multiinformationReal_multivariateGaussian 0 (posDef_corrMatrixOfPosDef hS)
      (corrMatrixOfPosDef_diag hS) Finset.univ]
  let e : ↥(Finset.univ : Finset {x : I // x ≠ ⟨k, hk⟩}) ≃ {x : I // x ≠ ⟨k, hk⟩} :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  have hsub : Rk.submatrix (Subtype.val : ↥(Finset.univ : Finset _) → _) Subtype.val =
      Rk.submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- **Standardization remark (nonnegativity)**: the anchor-standardized Hüsler–Reiss
multiinformation $m^{\mathrm{HR}}(I) + \frac{1}{2}\sum_{i \in I \setminus k}
\log(\Sigma^{(k)}_{ii})$ is nonnegative. -/
theorem mHR_standardized_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    0 ≤ mHR Γ I +
        (1 / 2 : ℝ) *
          ∑ i : {x : I // x ≠ ⟨k, hk⟩},
            Real.log (sigmaK (marginalVariogram Γ I) ⟨k, hk⟩ i i) := by
  rw [mHR_standardized_eq_gaussianMultiinfo hΓ hk]
  exact multiinformationReal_nonneg _ _

/-! ### 2. Lemma 3.4: Equivalent Representations of $m^{\mathrm{HR}}$ -/

/-- **Lemma 3.4(ii)**: for any nonempty $I \subseteq \iota$ and any $k \in I$,
$$m^{\mathrm{HR}}(I) = \frac{1}{2}\log\det\bigl(\Theta(I)_{\setminus k, \setminus k}\bigr).$$ -/
theorem mHR_eq_half_log_det_marginalPrecision_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    mHR Γ I =
      (1 / 2 : ℝ) *
        Real.log
          ((marginalPrecision Γ I).submatrix
            (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  rw [mHR_eq_neg_half_log_neg_det_cayleyMenger Γ ⟨k, hk⟩, marginalPrecision_def,
    det_precisionMatrix_submatrix_ne hΓI ⟨k, hk⟩, ← inv_neg, Real.log_inv]
  ring

/-- The marginal precision matrix $\Theta(I)$ is the weighted graph Laplacian of any graph $G$
on $I$ containing its off-diagonal support, with edge weights $-\Theta(I)_{ij}$. -/
theorem marginalPrecision_eq_weightedLapMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty)
    (G : SimpleGraph I)
    (hsupp : ∀ i j : I, i ≠ j → ¬G.Adj i j → marginalPrecision Γ I i j = 0) :
    marginalPrecision Γ I =
      SimpleGraph.weightedLapMatrix G (fun i j ↦ -marginalPrecision Γ I i j) := by
  have : Nonempty I := hI.to_subtype
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have hcol : (fun j : I ↦ ∑ i : I, marginalPrecision Γ I i j) = fun _ ↦ 0 := by
    ext j
    have h := congrFun (onesVec_vecMul_precisionMatrix hΓI) j
    simpa [marginalPrecision_def, vecMul, dotProduct, onesVec_apply] using h
  conv_lhs =>
    rw [SimpleGraph.eq_groundedLapMatrix_of_support G hsupp,
      SimpleGraph.groundedLapMatrix_def, hcol, Matrix.diagonal_zero, add_zero]

/-- Weighted Matrix–Tree Theorem for $\Theta(I)$: for any graph $G$ on $I$ containing the
off-diagonal support of $\Theta(I)$ and any $k \in I$,
$$\det\bigl(\Theta(I)_{\setminus k, \setminus k}\bigr) =
  \sum_{T} \prod_{e \in E(T)} (-\Theta(I)_e).$$ -/
theorem det_marginalPrecision_submatrix_eq_sum_spanningTrees {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I)
    (G : SimpleGraph I)
    (hsupp : ∀ i j : I, i ≠ j → ¬G.Adj i j → marginalPrecision Γ I i j = 0) :
    ((marginalPrecision Γ I).submatrix
        (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det =
      ∑ T : G.SpanningTree,
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
          SimpleGraph.sym2Weight (fun i j ↦ -marginalPrecision Γ I i j) e := by
  classical
  have : Nonempty I := ⟨⟨k, hk⟩⟩
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  let eFin : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let _ : LinearOrder I := LinearOrder.lift' eFin eFin.injective
  let k₀ : I := ⟨k, hk⟩
  let f : Fin (Fintype.card I - 1) → {x : I // x ≠ k₀} :=
    fun m ↦ ⟨SimpleGraph.eraseOrderEmb k₀ m, SimpleGraph.eraseOrderEmb_ne k₀ m⟩
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦
    (SimpleGraph.eraseOrderEmb k₀).injective (congrArg (Subtype.val : {x : I // x ≠ k₀} → I) h)
  have hf_card : Fintype.card (Fin (Fintype.card I - 1)) = Fintype.card {x : I // x ≠ k₀} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let eqSub : Fin (Fintype.card I - 1) ≃ {x : I // x ≠ k₀} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩)
  have hsub : ((marginalPrecision Γ I).submatrix
      (Subtype.val : {x : I // x ≠ k₀} → I) Subtype.val).submatrix eqSub eqSub =
      (marginalPrecision Γ I).submatrix (SimpleGraph.eraseOrderEmb k₀)
        (SimpleGraph.eraseOrderEmb k₀) := by
    ext i j; rfl
  have hw : ∀ i j : I, -marginalPrecision Γ I i j = -marginalPrecision Γ I j i := fun i j ↦ by
    rw [marginalPrecision_def, (isSymm_precisionMatrix hΓI.isSymm).apply j i]
  have hsign : (-1 : ℝ) ^ (SimpleGraph.ordRank k₀ + SimpleGraph.ordRank k₀) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have hlap := marginalPrecision_eq_weightedLapMatrix hΓ ⟨k, hk⟩ G hsupp
  rw [← Matrix.det_submatrix_equiv_self eqSub, hsub,
    SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate, hsign, one_mul]
  conv_lhs => rw [hlap]
  convert SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G hw k₀ k₀

/-- **Lemma 3.4(v)**: for any nonempty $I \subseteq \iota$ and any graph $G$ on $I$ containing the
off-diagonal support of $\Theta(I)$,
$$m^{\mathrm{HR}}(I) = \frac{1}{2}\log\left(\sum_{T} \prod_{e \in E(T)} (-\Theta(I)_e)\right).$$ -/
theorem mHR_eq_half_log_sum_spanningTrees {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty)
    (G : SimpleGraph I)
    (hsupp : ∀ i j : I, i ≠ j → ¬G.Adj i j → marginalPrecision Γ I i j = 0) :
    mHR Γ I =
      (1 / 2 : ℝ) *
        Real.log
          (∑ T : G.SpanningTree,
            ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
              SimpleGraph.sym2Weight (fun i j ↦ -marginalPrecision Γ I i j) e) := by
  obtain ⟨k, hk⟩ := hI
  rw [mHR_eq_half_log_det_marginalPrecision_submatrix hΓ hk,
    det_marginalPrecision_submatrix_eq_sum_spanningTrees hΓ hk G hsupp]

/-- Pseudo-determinant identity for the marginal precision matrix $\Theta(I)$:
$\mathrm{Det}(\Theta(I)) = |I| \det(\Theta(I)_{\setminus k, \setminus k})$. -/
theorem pseudoDet_marginalPrecision_eq_card_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    PaperLib.Matrix.pseudoDet (marginalPrecision Γ I) =
      (I.card : ℝ) *
        ((marginalPrecision Γ I).submatrix
          (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
  have : Nonempty I := ⟨⟨k, hk⟩⟩
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have hsupp : ∀ i j : I, i ≠ j → ¬(⊤ : SimpleGraph I).Adj i j →
      marginalPrecision Γ I i j = 0 := fun _ _ hij hna ↦ absurd hij hna
  have hw : ∀ i j : I, -marginalPrecision Γ I i j = -marginalPrecision Γ I j i := fun i j ↦ by
    rw [marginalPrecision_def, (isSymm_precisionMatrix hΓI.isSymm).apply j i]
  have hlap := marginalPrecision_eq_weightedLapMatrix hΓ ⟨k, hk⟩ (⊤ : SimpleGraph I) hsupp
  have hdet_sum := det_marginalPrecision_submatrix_eq_sum_spanningTrees hΓ hk
    (⊤ : SimpleGraph I) hsupp
  have hcoeff0 : (marginalPrecision Γ I).charpoly.coeff 0 = 0 := by
    rw [hlap]
    exact SimpleGraph.coeff_zero_charpoly_weightedLapMatrix (⊤ : SimpleGraph I) hw
  have hcoeff1 : (marginalPrecision Γ I).charpoly.coeff 1 =
      (-1 : ℝ) ^ (I.card - 1) * (I.card : ℝ) *
        ((marginalPrecision Γ I).submatrix
          (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
    rw [hdet_sum]
    conv_lhs => rw [hlap]
    rw [SimpleGraph.coeff_one_charpoly_weightedLapMatrix (⊤ : SimpleGraph I) hw, Fintype.card_coe]
  have hdet_pos : 0 < ((marginalPrecision Γ I).submatrix
      (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
    rw [marginalPrecision_def]
    exact (posDef_precisionMatrix_submatrix_ne hΓI ⟨k, hk⟩).det_pos
  have hcard_ne : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨k, hk⟩).ne'
  have hcoeff1_ne : (marginalPrecision Γ I).charpoly.coeff 1 ≠ 0 := by
    rw [hcoeff1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hcard_ne) hdet_pos.ne'
  have hp_ne : (marginalPrecision Γ I).charpoly ≠ 0 := fun h ↦ by
    rw [h, Polynomial.coeff_zero] at hcoeff1_ne
    exact hcoeff1_ne rfl
  have hmult_ge : 1 ≤ (marginalPrecision Γ I).charpoly.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hp_ne, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro d hd
    have hd0 : d = 0 := by omega
    subst hd0
    exact hcoeff0
  have hmult_lt : ¬(2 ≤ (marginalPrecision Γ I).charpoly.rootMultiplicity 0) := by
    rw [Polynomial.le_rootMultiplicity_iff hp_ne, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro h
    exact hcoeff1_ne (h 1 (by omega))
  have hmult : (marginalPrecision Γ I).charpoly.rootMultiplicity 0 = 1 := by omega
  rw [PaperLib.Matrix.pseudoDet_def, hmult, Fintype.card_coe, hcoeff1]
  have hsq : (-1 : ℝ) ^ (I.card - 1) * (-1 : ℝ) ^ (I.card - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ (I.card - 1) *
        ((-1 : ℝ) ^ (I.card - 1) * (I.card : ℝ) *
          ((marginalPrecision Γ I).submatrix
            (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det)
        = ((-1 : ℝ) ^ (I.card - 1) * (-1 : ℝ) ^ (I.card - 1)) *
            ((I.card : ℝ) *
              ((marginalPrecision Γ I).submatrix
                (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det) := by ring
    _ = (I.card : ℝ) *
          ((marginalPrecision Γ I).submatrix
            (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
          rw [hsq, one_mul]

/-- The pseudo-determinant of the symmetric marginal precision matrix $\Theta(I)$ equals the
product of all its nonzero eigenvalues. -/
theorem pseudoDet_marginalPrecision_eq_prod_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (I : Finset ι) :
    let hH : (marginalPrecision Γ I).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr
        (by
          rw [marginalPrecision_def]
          exact isSymm_precisionMatrix (isVariogram_marginalVariogram hΓ I).isSymm)
    PaperLib.Matrix.pseudoDet (marginalPrecision Γ I) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0), hH.eigenvalues i := by
  intro hH
  simpa using PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hH

/-- **Lemma 3.4(iii)**: for any nonempty $I \subseteq \iota$,
$$m^{\mathrm{HR}}(I) = \frac{1}{2}\log\mathrm{Det}(\Theta(I)) - \frac{1}{2}\log(|I|).$$ -/
theorem mHR_eq_half_log_pseudoDet_sub_half_log_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    mHR Γ I =
      (1 / 2 : ℝ) * Real.log (PaperLib.Matrix.pseudoDet (marginalPrecision Γ I)) -
        (1 / 2 : ℝ) * Real.log (I.card : ℝ) := by
  obtain ⟨k, hk⟩ := hI
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have hdet_pos : 0 < ((marginalPrecision Γ I).submatrix
      (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
    rw [marginalPrecision_def]
    exact (posDef_precisionMatrix_submatrix_ne hΓI ⟨k, hk⟩).det_pos
  have hcard_ne : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨k, hk⟩).ne'
  rw [mHR_eq_half_log_det_marginalPrecision_submatrix hΓ hk,
    pseudoDet_marginalPrecision_eq_card_mul_det hΓ hk,
    Real.log_mul hcard_ne hdet_pos.ne']
  ring

/-- Helper: one-dimensional marginal exponent density $\lambda_{\{k\}}(y_k) = e^{-y_k}$. -/
private lemma hrMarginalDensity_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) (y : ι → ℝ) :
    hrMarginalDensity Γ {k} (fun i ↦ y i.1) = Real.exp (-y k) := by
  rw [hrMarginalDensity_def, hrExponentDensity_def]
  set M : Matrix (↥({k} : Finset ι) ⊕ Unit) (↥({k} : Finset ι) ⊕ Unit) ℝ :=
    cayleyMenger (marginalVariogram Γ {k})
  have hM_sq : M * M = 1 := by
    ext (⟨a, ha⟩ | ⟨⟩) (⟨b, hb⟩ | ⟨⟩)
    · rcases Finset.mem_singleton.mp ha with rfl
      rcases Finset.mem_singleton.mp hb with rfl
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, hΓ.diag_eq_zero]
    · rcases Finset.mem_singleton.mp ha with rfl
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, hΓ.diag_eq_zero]
    · rcases Finset.mem_singleton.mp hb with rfl
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, hΓ.diag_eq_zero]
    · simp [M, Matrix.mul_apply, Fintype.sum_sum_type]
  have hM_inv : M⁻¹ = M := Matrix.inv_eq_right_inv hM_sq
  have hM_det : M.det = -1 := by
    have hkk : marginalVariogram Γ {k} ⟨k, Finset.mem_singleton_self k⟩
        ⟨k, Finset.mem_singleton_self k⟩ = 0 := by simp [hΓ.diag_eq_zero]
    rw [det_cayleyMenger_eq_neg_det_sigmaK hkk]
    have : IsEmpty {x : ({k} : Finset ι) // x ≠ ⟨k, Finset.mem_singleton_self k⟩} :=
      ⟨fun ⟨⟨x, hx⟩, hne⟩ ↦ hne (Subtype.ext (Finset.mem_singleton.mp hx))⟩
    rw [Matrix.det_isEmpty]
  have hcard : Fintype.card ↥({k} : Finset ι) = 1 := by simp
  have hquad : Sum.elim (fun i : ({k} : Finset ι) ↦ y i.1) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
      (M⁻¹ *ᵥ Sum.elim (fun i : ({k} : Finset ι) ↦ y i.1) (fun _ : Unit ↦ 1)) = 2 * y k := by
    rw [hM_inv]
    simp [M, dotProduct, mulVec, Fintype.sum_sum_type, hΓ.diag_eq_zero]
    ring
  rw [hcard, hM_det, hquad]
  simp only [Nat.cast_one, sub_self, zpow_zero, div_neg, div_one, neg_neg, Real.sqrt_one, one_mul]
  congr 1
  ring

/-- Helper: marginal exponent density on `Finset.univ.erase k ∪ {k}` equals the full
`hrExponentDensity Γ y`. -/
private lemma hrMarginalDensity_erase_union_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (k : ι) (y : ι → ℝ) :
    hrMarginalDensity Γ (Finset.univ.erase k ∪ {k}) (fun i ↦ y i.1) =
      hrExponentDensity Γ y := by
  have huniv : Finset.univ.erase k ∪ {k} = Finset.univ := by
    ext x; simp
  let e : ↥(Finset.univ.erase k ∪ {k}) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, huniv.symm ▸ Finset.mem_univ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  have hCM : cayleyMenger (marginalVariogram Γ (Finset.univ.erase k ∪ {k})) =
      (cayleyMenger Γ).submatrix (Equiv.sumCongr e (Equiv.refl Unit))
        (Equiv.sumCongr e (Equiv.refl Unit)) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [e]
  rw [hrMarginalDensity_def, hrExponentDensity_def, hrExponentDensity_def,
    Fintype.card_congr e, hCM, Matrix.det_submatrix_equiv_self, Matrix.inv_submatrix_equiv]
  congr 2
  have hvec : Sum.elim (fun i : ↥(Finset.univ.erase k ∪ {k}) ↦ y i.1) (fun _ : Unit ↦ (1 : ℝ)) =
      Sum.elim y (fun _ : Unit ↦ 1) ∘ Equiv.sumCongr e (Equiv.refl Unit) := by
    ext (i | ⟨⟩) <;> rfl
  rw [hvec]
  let σ := Equiv.sumCongr e (Equiv.refl Unit)
  have hdot : ∀ (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (v : ι ⊕ Unit → ℝ),
      (v ∘ σ) ⬝ᵥ ((M.submatrix σ σ) *ᵥ (v ∘ σ)) = v ⬝ᵥ (M *ᵥ v) := fun M v ↦ by
    simp only [dotProduct, mulVec, Function.comp_apply, Matrix.submatrix_apply]
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
    congr 1
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  rw [hdot]

/-- Helper: volume-preserving measurable equivalence splitting `ι → ℝ` into the anchor
coordinate `ℝ` and the remaining coordinates `EuclideanSpace ℝ (Finset.univ.erase k)`. -/
private def splitAnchorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    (ι → ℝ) ≃ᵐ ℝ × EuclideanSpace ℝ ↥(Finset.univ.erase k) :=
  let e₁ : (ι → ℝ) ≃ᵐ ({i : ι // i = k} → ℝ) × ({i : ι // ¬i = k} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i = k)
  let e₂ : ({i : ι // i = k} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique {i : ι // i = k} ℝ
  let eIdx : {i : ι // ¬i = k} ≃ ↥(Finset.univ.erase k) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  let e₃ : ({i : ι // ¬i = k} → ℝ) ≃ᵐ (↥(Finset.univ.erase k) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.univ.erase k) ↦ ℝ) eIdx
  let e₄ : (↥(Finset.univ.erase k) → ℝ) ≃ᵐ EuclideanSpace ℝ ↥(Finset.univ.erase k) :=
    MeasurableEquiv.toLp 2 (↥(Finset.univ.erase k) → ℝ)
  e₁.trans (e₂.prodCongr (e₃.trans e₄))

private lemma volume_preserving_splitAnchorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    MeasurePreserving (splitAnchorEquiv k) volume volume := by
  let eIdx : {i : ι // ¬i = k} ≃ ↥(Finset.univ.erase k) :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i = k))
      volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i = k)
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique {i : ι // i = k} ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique {i : ι // i = k} ℝ
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.univ.erase k) ↦ ℝ) eIdx) volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ↥(Finset.univ.erase k) ↦ ℝ) eIdx
  have h4 : MeasurePreserving
      (MeasurableEquiv.toLp 2 (↥(Finset.univ.erase k) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := ↥(Finset.univ.erase k))).symm
  rw [Measure.volume_eq_prod]
  exact (h2.prod (h4.comp h3)).comp h1

/-- The Hüsler–Reiss exponent measure density $\lambda(\mathbf{y})$ integrates to $1$ on every
canonical halfspace $\mathcal{L}^k = \{y \in \mathbb{R}^\iota \mid y_k > 0\}$. -/
theorem integral_hrExponentDensity_canonicalHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) :
    ∫ y : ι → ℝ in canonicalHalfspace k, hrExponentDensity Γ y = 1 := by
  have : Nonempty ι := ⟨k⟩
  set A : Finset ι := Finset.univ.erase k
  set C : Finset ι := {k}
  have hC : C.Nonempty := Finset.singleton_nonempty k
  have hAC : Disjoint A C := by simp [A, C]
  set S : Matrix A A ℝ := condCovMatrix Γ A C
  have hS : S.PosDef := posDef_condCovMatrix hΓ hC hAC
  let μ : ℝ → EuclideanSpace ℝ A := fun t ↦
    (WithLp.equiv 2 (A → ℝ)).symm (condMeanVec Γ A C (fun _ : C ↦ t))
  let Φ := splitAnchorEquiv k
  have hΦ : MeasurePreserving Φ volume volume := volume_preserving_splitAnchorEquiv k
  have hΦ_fst : ∀ y : ι → ℝ, (Φ y).1 = y k := fun _ ↦ rfl
  have hΦ_snd : ∀ (y : ι → ℝ) (a : A), (Φ y).2 a = y a.1 := fun _ _ ↦ rfl
  have hpre : canonicalHalfspace k = Φ ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    ext y
    simp [mem_canonicalHalfspace_iff, hΦ_fst]
  have hfact : ∀ y : ι → ℝ,
      ENNReal.ofReal (hrExponentDensity Γ y) =
        ENNReal.ofReal (Real.exp (-(Φ y).1)) *
          TauCeti.Probability.multivariateGaussianPDF (μ (Φ y).1) S (Φ y).2 := by
    intro y
    have hmul : hrExponentDensity Γ y = Real.exp (-y k) * hrConditionalDensity Γ A C y := by
      rw [hrConditionalDensity_def, hrMarginalDensity_erase_union_singleton,
        hrMarginalDensity_singleton hΓ k y, mul_div_cancel₀ _ (Real.exp_pos _).ne']
    have hcond := hrConditionalDensity_eq_multivariateGaussianPDFReal hΓ hC hAC y
    have hyC : (fun c : C ↦ y c.1) = fun _ : C ↦ y k := by
      ext ⟨c, hc⟩
      exact congrArg y (Finset.mem_singleton.mp hc)
    have hyA : ((WithLp.equiv 2 (A → ℝ)).symm (fun a : A ↦ y a.1)) = (Φ y).2 := by
      ext a
      exact (hΦ_snd y a).symm
    rw [hmul, hcond, hyC, hyA, ← hΦ_fst y,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      TauCeti.Probability.multivariateGaussianPDF_def]
  let g : ℝ × EuclideanSpace ℝ A → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-p.1)) * TauCeti.Probability.multivariateGaussianPDF (μ p.1) S p.2
  have hg_meas : Measurable g := by
    have hμ_cont : Continuous μ := by
      have h1 : Continuous (fun s : ℝ ↦ condMeanVec Γ A C (fun _ : C ↦ s)) := by
        refine continuous_pi fun a ↦ ?_
        simp only [condMeanVec_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
        fun_prop
      exact (PiLp.continuous_toLp 2 (fun _ : A ↦ ℝ)).comp h1
    have hpdf_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ A ↦
        TauCeti.Probability.multivariateGaussianPDFReal (μ p.1) S p.2) := by
      simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      refine Continuous.mul continuous_const ?_
      refine Real.continuous_exp.comp ?_
      refine Continuous.div_const ?_ 2
      refine Continuous.neg ?_
      have hdiff : Continuous (fun p : ℝ × EuclideanSpace ℝ A ↦ p.2 - μ p.1) :=
        continuous_snd.sub (hμ_cont.comp continuous_fst)
      exact hdiff.inner ((LinearMap.continuous_of_finiteDimensional S⁻¹.toEuclideanLin).comp hdiff)
    have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ A ↦ ENNReal.ofReal (Real.exp (-p.1))) :=
      (Real.continuous_exp.comp continuous_fst.neg).measurable.ennreal_ofReal
    have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ A ↦
        TauCeti.Probability.multivariateGaussianPDF (μ p.1) S p.2) := by
      simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
      exact hpdf_cont.measurable.ennreal_ofReal
    exact h1.mul h2
  have hlint : ∫⁻ y in canonicalHalfspace k, ENNReal.ofReal (hrExponentDensity Γ y) = 1 := by
    have hcomp : ∫⁻ y in canonicalHalfspace k, ENNReal.ofReal (hrExponentDensity Γ y) =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ A)), g p := by
      rw [hpre]
      have heq : (fun y ↦ ENNReal.ofReal (hrExponentDensity Γ y)) = g ∘ Φ := funext hfact
      rw [heq]
      exact hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding g _
    rw [hcomp, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
      MeasureTheory.lintegral_prod g hg_meas.aemeasurable]
    have hinner : ∀ t : ℝ, ∫⁻ w : EuclideanSpace ℝ A, g (t, w) =
        ENNReal.ofReal (Real.exp (-t)) := fun t ↦ by
      simp only [g]
      rw [MeasureTheory.lintegral_const_mul _
        (TauCeti.Probability.measurable_multivariateGaussianPDF (μ t) S)]
      have hprob : ∫⁻ w : EuclideanSpace ℝ A,
          TauCeti.Probability.multivariateGaussianPDF (μ t) S w = 1 := by
        have hwd := congrArg (fun m : Measure (EuclideanSpace ℝ A) ↦ m Set.univ)
          (TauCeti.Probability.multivariateGaussian_eq_withDensity hS (μ t))
        rw [measure_univ, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
          MeasureTheory.setLIntegral_univ] at hwd
        exact hwd.symm
      rw [hprob, mul_one]
    simp_rw [hinner]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun t ↦ (Real.exp_pos _).le),
      integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  have hcont : Continuous (fun y : ι → ℝ ↦ hrExponentDensity Γ y) := by
    simp_rw [hrExponentDensity_def]
    refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
    have hsum : ∀ y : ι → ℝ,
        Sum.elim y (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
          ((cayleyMenger Γ)⁻¹ *ᵥ Sum.elim y (fun _ : Unit ↦ 1)) =
        ∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit,
          Sum.elim y (fun _ : Unit ↦ (1 : ℝ)) a *
            (cayleyMenger Γ)⁻¹ a b * Sum.elim y (fun _ : Unit ↦ 1) b := fun y ↦ by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    simp_rw [hsum]
    have hcoord : ∀ a : ι ⊕ Unit,
        Continuous (fun y : ι → ℝ ↦ Sum.elim y (fun _ : Unit ↦ (1 : ℝ)) a) := fun a ↦ by
      cases a with
      | inl i => exact continuous_apply i
      | inr _ => exact continuous_const
    fun_prop
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ (hrExponentDensity_pos hΓ y).le)
    hcont.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- **Lemma 3.4(iv) (integral normalization)**: for any nonempty $I \subseteq \iota$ and $k \in I$,
$$\int_{y_k > 0} \exp\!\left(-\frac{1}{2} (y_I, 1)\,\mathrm{CM}(\Gamma_{I,I})^{-1}
  \begin{pmatrix} y_I \\ 1 \end{pmatrix}\right) dy_I =
  \bigl((2\pi)^{1 - |I|} \det(\Theta(I)_{\setminus k, \setminus k})\bigr)^{-1/2}.$$ -/
theorem integral_exp_neg_half_quadForm_halfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    ∫ y : I → ℝ in canonicalHalfspace (⟨k, hk⟩ : I),
      Real.exp (-(1 / 2 : ℝ) *
        (Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
          ((cayleyMenger (marginalVariogram Γ I))⁻¹ *ᵥ
            Sum.elim y (fun _ : Unit ↦ 1)))) =
      ((2 * Real.pi) ^ (1 - (I.card : ℤ)) *
        ((marginalPrecision Γ I).submatrix
          (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det) ^ (-(1 / 2 : ℝ)) := by
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  set k₀ : I := ⟨k, hk⟩
  set c : ℝ := (2 * Real.pi) ^ (1 - (I.card : ℤ)) *
    ((marginalPrecision Γ I).submatrix
      (Subtype.val : {x : I // x ≠ k₀} → I) Subtype.val).det
  have hdet_pos : 0 < ((marginalPrecision Γ I).submatrix
      (Subtype.val : {x : I // x ≠ k₀} → I) Subtype.val).det := by
    rw [marginalPrecision_def]
    exact (posDef_precisionMatrix_submatrix_ne hΓI k₀).det_pos
  have hc_pos : 0 < c := mul_pos (zpow_pos (by positivity) _) hdet_pos
  have hcoeff : Real.sqrt (-(2 * Real.pi) ^ (1 - (Fintype.card I : ℤ)) /
      (cayleyMenger (marginalVariogram Γ I)).det) = Real.sqrt c := by
    congr 1
    rw [Fintype.card_coe]
    have hdet := det_precisionMatrix_submatrix_ne hΓI k₀
    rw [← marginalPrecision_def] at hdet
    simp only [c, hdet]
    ring
  have hdens : ∀ y : I → ℝ,
      hrExponentDensity (marginalVariogram Γ I) y =
        Real.sqrt c * Real.exp (-(1 / 2 : ℝ) *
          (Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
            ((cayleyMenger (marginalVariogram Γ I))⁻¹ *ᵥ
              Sum.elim y (fun _ : Unit ↦ 1)))) := fun y ↦ by
    rw [hrExponentDensity_def, hcoeff]
  have hint := integral_hrExponentDensity_canonicalHalfspace hΓI k₀
  simp_rw [hdens] at hint
  rw [MeasureTheory.integral_const_mul] at hint
  have hval : ∫ y : I → ℝ in canonicalHalfspace k₀,
      Real.exp (-(1 / 2 : ℝ) *
        (Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
          ((cayleyMenger (marginalVariogram Γ I))⁻¹ *ᵥ
            Sum.elim y (fun _ : Unit ↦ 1)))) = (Real.sqrt c)⁻¹ :=
    eq_inv_of_mul_eq_one_right hint
  rw [hval, Real.sqrt_eq_rpow, ← Real.rpow_neg hc_pos.le]

/-- **Lemma 3.4(iv)**: for any nonempty $I \subseteq \iota$ and any $k \in I$,
$$m^{\mathrm{HR}}(I) = -\log\int_{y_k > 0}
  \exp\!\left(-\frac{1}{2}(y_I, 1)\,\mathrm{CM}(\Gamma_{I,I})^{-1}
  \begin{pmatrix} y_I \\ 1 \end{pmatrix}\right) dy_I + \frac{|I| - 1}{2}\log(2\pi).$$ -/
theorem mHR_eq_neg_log_integral_halfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    mHR Γ I =
      -Real.log (∫ y : I → ℝ in canonicalHalfspace (⟨k, hk⟩ : I),
        Real.exp (-(1 / 2 : ℝ) *
          (Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
            ((cayleyMenger (marginalVariogram Γ I))⁻¹ *ᵥ
              Sum.elim y (fun _ : Unit ↦ 1))))) +
        ((I.card : ℝ) - 1) / 2 * Real.log (2 * Real.pi) := by
  have hΓI : IsVariogram (marginalVariogram Γ I) := isVariogram_marginalVariogram hΓ I
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet_pos : 0 < ((marginalPrecision Γ I).submatrix
      (Subtype.val : {x : I // x ≠ ⟨k, hk⟩} → I) Subtype.val).det := by
    rw [marginalPrecision_def]
    exact (posDef_precisionMatrix_submatrix_ne hΓI ⟨k, hk⟩).det_pos
  rw [integral_exp_neg_half_quadForm_halfspace hΓ hk,
    Real.log_rpow (mul_pos (zpow_pos h2pi_pos _) hdet_pos),
    Real.log_mul (zpow_pos h2pi_pos _).ne' hdet_pos.ne',
    Real.log_zpow, mHR_eq_half_log_det_marginalPrecision_submatrix hΓ hk]
  push_cast
  ring

/-! ### 3. Theorem 3.5: Supermodularity and Modularity Characterization of Extremal CI -/

/-- Schur-complement log-determinant identity relating the conditional covariance matrix
$\Sigma^*(D \mid C)$ to $m^{\mathrm{HR}}$:
$-\frac{1}{2}\log\det\Sigma^*(D \mid C) = m^{\mathrm{HR}}(D \cup C) - m^{\mathrm{HR}}(C)$. -/
theorem neg_half_log_det_condCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {D C : Finset ι}
    (hC : C.Nonempty) (hDC : Disjoint D C) :
    -(1 / 2 : ℝ) * Real.log (condCovMatrix Γ D C).det =
      mHR Γ (D ∪ C) - mHR Γ C := by
  have hDC_ne : (D ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have : Nonempty C := hC.to_subtype
  have : Nonempty ↥(D ∪ C) := hDC_ne.to_subtype
  have hdetC_neg := det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ C)
  have hdetDC_neg := det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ (D ∪ C))
  rw [det_condCovMatrix hΓ hC hDC,
    ← neg_div_neg_eq (cayleyMenger (marginalVariogram Γ (D ∪ C))).det,
    Real.log_div (neg_pos.mpr hdetDC_neg).ne' (neg_pos.mpr hdetC_neg).ne',
    mHR_eq_neg_half_log_neg_det_cayleyMenger Γ hDC_ne,
    mHR_eq_neg_half_log_neg_det_cayleyMenger Γ hC]
  ring

/-- Helper: principal submatrix of `condCovMatrix Γ U C` on any subset `S ⊆ U` equals
`condCovMatrix Γ S C` up to the canonical reindexing equivalence. -/
private lemma det_condCovMatrix_submatrix_subset {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {S U C : Finset ι} (hSU : S ⊆ U) :
    ((condCovMatrix Γ U C).submatrix
      (Subtype.val : ↥(Finset.univ.filter fun x : U ↦ x.1 ∈ S) → U)
      Subtype.val).det = (condCovMatrix Γ S C).det := by
  let S' : Finset U := Finset.univ.filter fun x ↦ x.1 ∈ S
  let e : S ≃ S' :=
    { toFun := fun s ↦ ⟨⟨s.1, hSU s.2⟩, by simp [S', s.2]⟩
      invFun := fun s' ↦ ⟨s'.1.1, (Finset.mem_filter.mp s'.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hcb : ∀ (s : S) (j : C ⊕ Unit),
      condBorderBlock Γ U C (e s).1 j = condBorderBlock Γ S C s j := fun s j ↦ by
    cases j <;> simp [e]
  have hsub : ((condCovMatrix Γ U C).submatrix
      (Subtype.val : S' → U) Subtype.val).submatrix e e =
      condCovMatrix Γ S C := by
    ext s₁ s₂
    simp only [Matrix.submatrix_apply, condCovMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
      marginalVariogram_apply, Matrix.mul_apply, Matrix.transpose_apply, hcb]
    rfl
  rw [← Matrix.det_submatrix_equiv_self e, hsub]

/-- Helper: expresses the supermodularity gap of $m^{\mathrm{HR}}$ as the Gaussian
log-determinant gap of the conditional covariance matrix $\Sigma^*(A \cup B \mid C)$. -/
private lemma mHR_gap_eq_gaussian_logDet_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let S := condCovMatrix Γ (A ∪ B) C
    let A' : Finset ↥(A ∪ B) := Finset.univ.filter fun x ↦ x.1 ∈ A
    let B' : Finset ↥(A ∪ B) := Finset.univ.filter fun x ↦ x.1 ∈ B
    mHR Γ (A ∪ B ∪ C) + mHR Γ C - mHR Γ (A ∪ C) - mHR Γ (B ∪ C) =
      -(1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : ↥(A' ∪ B') → ↥(A ∪ B)) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : A' → ↥(A ∪ B)) Subtype.val).det +
        (1 / 2 : ℝ) * Real.log (S.submatrix (Subtype.val : B' → ↥(A ∪ B)) Subtype.val).det := by
  intro S A' B'
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hA'uB' : A' ∪ B' = Finset.univ := by
    ext ⟨x, hx⟩
    simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [Finset.mem_union.mp hx]
  let eU : ↥(A ∪ B) ≃ ↥(A' ∪ B') :=
    { toFun := fun x ↦ ⟨x, hA'uB' ▸ Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hdetU : (S.submatrix (Subtype.val : ↥(A' ∪ B') → ↥(A ∪ B)) Subtype.val).det = S.det := by
    rw [← Matrix.det_submatrix_equiv_self eU]
    rfl
  rw [hdetU, det_condCovMatrix_submatrix_subset Γ Finset.subset_union_left,
    det_condCovMatrix_submatrix_subset Γ Finset.subset_union_right]
  have h1 := neg_half_log_det_condCovMatrix hΓ hC hABC
  have h2 := neg_half_log_det_condCovMatrix hΓ hC hAC
  have h3 := neg_half_log_det_condCovMatrix hΓ hC hBC
  linarith

/-- **Theorem 3.5 (Supermodularity of $m^{\mathrm{HR}}$)**: for any variogram $\Gamma$ and
pairwise disjoint subsets $A, B, C$ with $C \neq \emptyset$,
$$m^{\mathrm{HR}}(A \cup B \cup C) + m^{\mathrm{HR}}(C) \ge
  m^{\mathrm{HR}}(A \cup C) + m^{\mathrm{HR}}(B \cup C).$$ -/
theorem mHR_supermodular {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    mHR Γ (A ∪ B ∪ C) + mHR Γ C ≥ mHR Γ (A ∪ C) + mHR Γ (B ∪ C) := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hS : (condCovMatrix Γ (A ∪ B) C).PosDef := posDef_condCovMatrix hΓ hC hABC
  let A' : Finset ↥(A ∪ B) := Finset.univ.filter fun x ↦ x.1 ∈ A
  let B' : Finset ↥(A ∪ B) := Finset.univ.filter fun x ↦ x.1 ∈ B
  have hA'B' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
  have hge := gaussian_logDet_supermodular hS hA'B'
  have hgap := mHR_gap_eq_gaussian_logDet_gap hΓ hC hAC hBC
  linarith

/-- **Theorem 3.5 (Modularity characterization of extremal conditional independence)**: for any
variogram $\Gamma$ and pairwise disjoint subsets $A, B, C$ with $C \neq \emptyset$,
$$m^{\mathrm{HR}}(A \cup B \cup C) + m^{\mathrm{HR}}(C) =
  m^{\mathrm{HR}}(A \cup C) + m^{\mathrm{HR}}(B \cup C)
  \iff \mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C.$$ -/
theorem mHR_modular_iff_extremalCondIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    mHR Γ (A ∪ B ∪ C) + mHR Γ C = mHR Γ (A ∪ C) + mHR Γ (B ∪ C) ↔
      ExtremalCondIndep Γ A B C := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hS : (condCovMatrix Γ (A ∪ B) C).PosDef := posDef_condCovMatrix hΓ hC hABC
  let A' : Finset ↥(A ∪ B) := Finset.univ.filter fun x ↦ x.1 ∈ A
  let B' : Finset ↥(A ∪ B) := Finset.univ.filter fun x ↦ x.1 ∈ B
  have hA'B' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
  have hsub_zero : mHR Γ (A ∪ B ∪ C) + mHR Γ C = mHR Γ (A ∪ C) + mHR Γ (B ∪ C) ↔
      mHR Γ (A ∪ B ∪ C) + mHR Γ C - mHR Γ (A ∪ C) - mHR Γ (B ∪ C) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub_zero, mHR_gap_eq_gaussian_logDet_gap hΓ hC hAC hBC,
    gaussian_logDet_supermodular_eq_zero_iff hS hA'B',
    extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero hΓ hC hAB hAC hBC]
  constructor
  · intro h a ha b hb
    exact h ⟨a, Finset.mem_union_left B ha⟩ (by simp [A', ha])
      ⟨b, Finset.mem_union_right A hb⟩ (by simp [B', hb])
  · intro h a ha b hb
    exact h a.1 (Finset.mem_filter.mp ha).2 b.1 (Finset.mem_filter.mp hb).2

/-! ### 4. Corollary 3.6: Cayley–Menger Determinant Characterization of Extremal CI -/

/-- **Corollary 3.6**: for any variogram $\Gamma$ and pairwise disjoint subsets $A, B, C$ with
$C \neq \emptyset$,
$$\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C \iff
  \det\mathrm{CM}(\Gamma_{ABC, ABC})\det\mathrm{CM}(\Gamma_{C, C}) -
  \det\mathrm{CM}(\Gamma_{AC, AC})\det\mathrm{CM}(\Gamma_{BC, BC}) = 0.$$ -/
theorem extremalCondIndep_iff_det_cayleyMenger_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExtremalCondIndep Γ A B C ↔
      (cayleyMenger (marginalVariogram Γ (A ∪ B ∪ C))).det *
          (cayleyMenger (marginalVariogram Γ C)).det -
        (cayleyMenger (marginalVariogram Γ (A ∪ C))).det *
          (cayleyMenger (marginalVariogram Γ (B ∪ C))).det = 0 := by
  have hABC_ne : (A ∪ B ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have hAC_ne : (A ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have hBC_ne : (B ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have : Nonempty ↥(A ∪ B ∪ C) := hABC_ne.to_subtype
  have : Nonempty C := hC.to_subtype
  have : Nonempty ↥(A ∪ C) := hAC_ne.to_subtype
  have : Nonempty ↥(B ∪ C) := hBC_ne.to_subtype
  set d₁ := (cayleyMenger (marginalVariogram Γ (A ∪ B ∪ C))).det
  set d₂ := (cayleyMenger (marginalVariogram Γ C)).det
  set d₃ := (cayleyMenger (marginalVariogram Γ (A ∪ C))).det
  set d₄ := (cayleyMenger (marginalVariogram Γ (B ∪ C))).det
  have hd₁ : 0 < -d₁ := neg_pos.mpr (det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ _))
  have hd₂ : 0 < -d₂ := neg_pos.mpr (det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ _))
  have hd₃ : 0 < -d₃ := neg_pos.mpr (det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ _))
  have hd₄ : 0 < -d₄ := neg_pos.mpr (det_cayleyMenger_neg (isVariogram_marginalVariogram hΓ _))
  rw [← mHR_modular_iff_extremalCondIndep hΓ hC hAB hAC hBC,
    mHR_eq_neg_half_log_neg_det_cayleyMenger Γ hABC_ne,
    mHR_eq_neg_half_log_neg_det_cayleyMenger Γ hC,
    mHR_eq_neg_half_log_neg_det_cayleyMenger Γ hAC_ne,
    mHR_eq_neg_half_log_neg_det_cayleyMenger Γ hBC_ne]
  constructor
  · intro heq
    have hlog : Real.log ((-d₁) * (-d₂)) = Real.log ((-d₃) * (-d₄)) := by
      rw [Real.log_mul hd₁.ne' hd₂.ne', Real.log_mul hd₃.ne' hd₄.ne']
      linarith
    have hmul := Real.log_injOn_pos (mul_pos hd₁ hd₂) (mul_pos hd₃ hd₄) hlog
    linarith
  · intro hsub
    have hmul : (-d₁) * (-d₂) = (-d₃) * (-d₄) := by linarith
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul hd₁.ne' hd₂.ne', Real.log_mul hd₃.ne' hd₄.ne'] at hlog
    linarith

/-! ### 5. Example 3: Four-Cycle Polynomial Equations and Minor Identities -/

/-- The 10-term polynomial encoding $Y_1 \perp_e Y_3 \mid \mathbf{Y}_{24}$ (0-indexed:
$Y_0 \perp_e Y_2 \mid \mathbf{Y}_{13}$) for a $4 \times 4$ variogram $\Gamma$. -/
def fourCyclePoly13 (Γ : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Γ 0 1 * Γ 1 2 - Γ 0 3 * Γ 1 2 - Γ 0 1 * Γ 1 3 + 2 * Γ 0 2 * Γ 1 3 - Γ 0 3 * Γ 1 3 -
    Γ 1 2 * Γ 1 3 + Γ 1 3 ^ 2 - Γ 0 1 * Γ 2 3 + Γ 0 3 * Γ 2 3 - Γ 1 3 * Γ 2 3

theorem fourCyclePoly13_def (Γ : Matrix (Fin 4) (Fin 4) ℝ) :
    fourCyclePoly13 Γ =
      Γ 0 1 * Γ 1 2 - Γ 0 3 * Γ 1 2 - Γ 0 1 * Γ 1 3 + 2 * Γ 0 2 * Γ 1 3 - Γ 0 3 * Γ 1 3 -
        Γ 1 2 * Γ 1 3 + Γ 1 3 ^ 2 - Γ 0 1 * Γ 2 3 + Γ 0 3 * Γ 2 3 - Γ 1 3 * Γ 2 3 := by rfl

/-- The 10-term polynomial encoding $Y_2 \perp_e Y_4 \mid \mathbf{Y}_{13}$ (0-indexed:
$Y_1 \perp_e Y_3 \mid \mathbf{Y}_{02}$) for a $4 \times 4$ variogram $\Gamma$. -/
def fourCyclePoly24 (Γ : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Γ 0 1 * Γ 0 2 - Γ 0 2 ^ 2 - Γ 0 1 * Γ 0 3 + Γ 0 2 * Γ 0 3 + Γ 0 2 * Γ 1 2 + Γ 0 3 * Γ 1 2 -
    2 * Γ 0 2 * Γ 1 3 + Γ 0 1 * Γ 2 3 + Γ 0 2 * Γ 2 3 - Γ 1 2 * Γ 2 3

theorem fourCyclePoly24_def (Γ : Matrix (Fin 4) (Fin 4) ℝ) :
    fourCyclePoly24 Γ =
      Γ 0 1 * Γ 0 2 - Γ 0 2 ^ 2 - Γ 0 1 * Γ 0 3 + Γ 0 2 * Γ 0 3 + Γ 0 2 * Γ 1 2 + Γ 0 3 * Γ 1 2 -
        2 * Γ 0 2 * Γ 1 3 + Γ 0 1 * Γ 2 3 + Γ 0 2 * Γ 2 3 - Γ 1 2 * Γ 2 3 := by rfl

/-- Helper: Cayley–Menger determinant of a 2-element subset `{a, b}` of a symmetric
zero-diagonal matrix equals $-\Gamma_{ab}$. -/
private lemma det_cm_pair {ι : Type*} [DecidableEq ι] {Γ : Matrix ι ι ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) {a b : ι} (hab : a ≠ b) :
    (cayleyMenger (marginalVariogram Γ {a, b})).det = -Γ a b := by
  have ha : a ∈ ({a, b} : Finset ι) := by simp
  have hb : b ∈ ({a, b} : Finset ι) := by simp
  have haa : marginalVariogram Γ {a, b} ⟨a, ha⟩ ⟨a, ha⟩ = 0 := by simp [hdiag]
  rw [det_cayleyMenger_eq_neg_det_sigmaK haa]
  let b₀ : {x : ({a, b} : Finset ι) // x ≠ ⟨a, ha⟩} :=
    ⟨⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h).symm⟩
  let _ : Unique {x : ({a, b} : Finset ι) // x ≠ ⟨a, ha⟩} :=
    { default := b₀
      uniq := fun ⟨⟨x, hx⟩, hne⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact absurd rfl hne
        · exact Subtype.ext (Subtype.ext (Finset.mem_singleton.mp hx')) }
  rw [Matrix.det_unique]
  change -(sigmaK (marginalVariogram Γ {a, b}) ⟨a, ha⟩ b₀ b₀) = -Γ a b
  simp only [sigmaK_apply, marginalVariogram_apply, b₀, hdiag b, hsymm.apply a b]
  ring

/-- Helper: Cayley–Menger determinant of a 3-element subset `{a, b, c}` of a symmetric
zero-diagonal matrix via the $2 \times 2$ anchor covariance matrix $\Sigma^{(a)}$. -/
private lemma det_cm_triple {ι : Type*} [DecidableEq ι] {Γ : Matrix ι ι ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cayleyMenger (marginalVariogram Γ {a, b, c})).det =
      -(1 / 4 : ℝ) *
        (2 * Γ a b * Γ a c + 2 * Γ a b * Γ b c + 2 * Γ a c * Γ b c -
          Γ a b ^ 2 - Γ a c ^ 2 - Γ b c ^ 2) := by
  have ha : a ∈ ({a, b, c} : Finset ι) := by simp
  have hb : b ∈ ({a, b, c} : Finset ι) := by simp
  have hc : c ∈ ({a, b, c} : Finset ι) := by simp
  have haa : marginalVariogram Γ {a, b, c} ⟨a, ha⟩ ⟨a, ha⟩ = 0 := by simp [hdiag]
  rw [det_cayleyMenger_eq_neg_det_sigmaK haa]
  let b₀ : {x : ({a, b, c} : Finset ι) // x ≠ ⟨a, ha⟩} :=
    ⟨⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h).symm⟩
  let c₀ : {x : ({a, b, c} : Finset ι) // x ≠ ⟨a, ha⟩} :=
    ⟨⟨c, hc⟩, fun h ↦ hac (congrArg Subtype.val h).symm⟩
  let e : Fin 2 ≃ {x : ({a, b, c} : Finset ι) // x ≠ ⟨a, ha⟩} :=
    { toFun := fun i ↦ if i = 0 then b₀ else c₀
      invFun := fun x ↦ if x.1.1 = b then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [b₀, c₀, hbc.symm]
      right_inv := fun ⟨⟨x, hx⟩, hne⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · simp [b₀]
          · rcases Finset.mem_singleton.mp hx'' with rfl
            simp [c₀, hbc.symm] }
  have he0 : (e 0).1.1 = b := rfl
  have he1 : (e 1).1.1 = c := by simp [e, c₀]
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, sigmaK_apply, marginalVariogram_apply, he0, he1,
    hdiag b, hdiag c, hsymm.apply a b, hsymm.apply a c, hsymm.apply b c]
  ring

/-- Helper: Cayley–Menger determinant of a $4 \times 4$ zero-diagonal matrix via
the $3 \times 3$ anchor covariance matrix $\Sigma^{(0)}$. -/
private lemma det_cm_four {Γ : Matrix (Fin 4) (Fin 4) ℝ} (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMenger (marginalVariogram Γ ({0, 1, 2, 3} : Finset (Fin 4)))).det =
      -(sigmaK Γ 0).det := by
  have huniv : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
  let e : ↥({0, 1, 2, 3} : Finset (Fin 4)) ≃ Fin 4 :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, huniv.symm ▸ Finset.mem_univ i⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  have hCM : cayleyMenger (marginalVariogram Γ ({0, 1, 2, 3} : Finset (Fin 4))) =
      (cayleyMenger Γ).submatrix (Equiv.sumCongr e (Equiv.refl Unit))
        (Equiv.sumCongr e (Equiv.refl Unit)) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [e]
  rw [hCM, Matrix.det_submatrix_equiv_self, det_cayleyMenger_eq_neg_det_sigmaK (hdiag 0)]

private lemma det_sigmaK_four_expand {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (sigmaK Γ 0).det =
      Γ 0 1 * Γ 0 2 * Γ 0 3 +
        2 * ((1 / 2 : ℝ) * (Γ 0 1 + Γ 0 2 - Γ 1 2)) *
          ((1 / 2 : ℝ) * (Γ 0 1 + Γ 0 3 - Γ 1 3)) *
          ((1 / 2 : ℝ) * (Γ 0 2 + Γ 0 3 - Γ 2 3)) -
        Γ 0 1 * ((1 / 2 : ℝ) * (Γ 0 2 + Γ 0 3 - Γ 2 3)) ^ 2 -
        Γ 0 2 * ((1 / 2 : ℝ) * (Γ 0 1 + Γ 0 3 - Γ 1 3)) ^ 2 -
        Γ 0 3 * ((1 / 2 : ℝ) * (Γ 0 1 + Γ 0 2 - Γ 1 2)) ^ 2 := by
  let e : Fin 3 ≃ {i : Fin 4 // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  have he0 : (e 0).1 = (1 : Fin 4) := rfl
  have he1 : (e 1).1 = (2 : Fin 4) := rfl
  have he2 : (e 2).1 = (3 : Fin 4) := rfl
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, sigmaK_apply, he0, he1, he2,
    hdiag 1, hdiag 2, hdiag 3, hsymm.apply 0 1, hsymm.apply 0 2, hsymm.apply 0 3,
    hsymm.apply 1 2, hsymm.apply 1 3, hsymm.apply 2 3]
  ring

/-- **Example 3 (Polynomial identity 1)**: for any symmetric zero-diagonal $4 \times 4$ matrix
$\Gamma$,
$$\det\mathrm{CM}(\Gamma_{0123})\det\mathrm{CM}(\Gamma_{13}) -
  \det\mathrm{CM}(\Gamma_{013})\det\mathrm{CM}(\Gamma_{123}) =
  -\frac{1}{16}\bigl(\mathrm{fourCyclePoly13}(\Gamma)\bigr)^2.$$ -/
theorem fourCycle_det_cm_diff_13_eq_sq {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMenger (marginalVariogram Γ ({0, 1, 2, 3} : Finset (Fin 4)))).det *
        (cayleyMenger (marginalVariogram Γ ({1, 3} : Finset (Fin 4)))).det -
      (cayleyMenger (marginalVariogram Γ ({0, 1, 3} : Finset (Fin 4)))).det *
        (cayleyMenger (marginalVariogram Γ ({1, 2, 3} : Finset (Fin 4)))).det =
      -(1 / 16 : ℝ) * (fourCyclePoly13 Γ) ^ 2 := by
  rw [det_cm_four hdiag, det_sigmaK_four_expand hsymm hdiag,
    det_cm_pair hsymm hdiag (by decide : (1 : Fin 4) ≠ 3),
    det_cm_triple hsymm hdiag (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide),
    det_cm_triple hsymm hdiag (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide),
    fourCyclePoly13_def]
  ring

/-- **Example 3 (Polynomial identity 2)**: for any symmetric zero-diagonal $4 \times 4$ matrix
$\Gamma$,
$$\det\mathrm{CM}(\Gamma_{0123})\det\mathrm{CM}(\Gamma_{02}) -
  \det\mathrm{CM}(\Gamma_{012})\det\mathrm{CM}(\Gamma_{023}) =
  -\frac{1}{16}\bigl(\mathrm{fourCyclePoly24}(\Gamma)\bigr)^2.$$ -/
theorem fourCycle_det_cm_diff_24_eq_sq {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMenger (marginalVariogram Γ ({0, 1, 2, 3} : Finset (Fin 4)))).det *
        (cayleyMenger (marginalVariogram Γ ({0, 2} : Finset (Fin 4)))).det -
      (cayleyMenger (marginalVariogram Γ ({0, 1, 2} : Finset (Fin 4)))).det *
        (cayleyMenger (marginalVariogram Γ ({0, 2, 3} : Finset (Fin 4)))).det =
      -(1 / 16 : ℝ) * (fourCyclePoly24 Γ) ^ 2 := by
  rw [det_cm_four hdiag, det_sigmaK_four_expand hsymm hdiag,
    det_cm_pair hsymm hdiag (by decide : (0 : Fin 4) ≠ 2),
    det_cm_triple hsymm hdiag (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide),
    det_cm_triple hsymm hdiag (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide),
    fourCyclePoly24_def]
  ring

/-- Helper: expands the $4 \times 4$ determinant of `cayleyMengerSubmatrix Γ r c` for
`r c : Fin 3 → ι`. -/
private lemma det_cayleyMengerSubmatrix_fin3 {ι : Type*} (Γ : Matrix ι ι ℝ) (r c : Fin 3 → ι) :
    (cayleyMengerSubmatrix Γ r c).det =
      -(1 / 4 : ℝ) *
        (Γ (r 1) (c 1) * Γ (r 2) (c 2) - Γ (r 1) (c 2) * Γ (r 2) (c 1) -
          Γ (r 1) (c 0) * Γ (r 2) (c 2) + Γ (r 1) (c 2) * Γ (r 2) (c 0) +
          Γ (r 1) (c 0) * Γ (r 2) (c 1) - Γ (r 1) (c 1) * Γ (r 2) (c 0) -
          Γ (r 0) (c 1) * Γ (r 2) (c 2) + Γ (r 0) (c 2) * Γ (r 2) (c 1) +
          Γ (r 0) (c 0) * Γ (r 2) (c 2) - Γ (r 0) (c 2) * Γ (r 2) (c 0) -
          Γ (r 0) (c 0) * Γ (r 2) (c 1) + Γ (r 0) (c 1) * Γ (r 2) (c 0) +
          Γ (r 0) (c 1) * Γ (r 1) (c 2) - Γ (r 0) (c 2) * Γ (r 1) (c 1) -
          Γ (r 0) (c 0) * Γ (r 1) (c 2) + Γ (r 0) (c 2) * Γ (r 1) (c 0) +
          Γ (r 0) (c 0) * Γ (r 1) (c 1) - Γ (r 0) (c 1) * Γ (r 1) (c 0)) := by
  let e : Fin 4 ≃ Fin 3 ⊕ Unit :=
    { toFun := fun i ↦
        if i = 0 then Sum.inr ()
        else if i = 1 then Sum.inl 0
        else if i = 2 then Sum.inl 1
        else Sum.inl 2
      invFun := fun s ↦ match s with
        | Sum.inr () => 0
        | Sum.inl 0 => 1
        | Sum.inl 1 => 2
        | Sum.inl 2 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with i | ⟨⟩
        · fin_cases i <;> rfl
        · rfl }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, e, cayleyMengerSubmatrix_def, Fin.isValue]
  norm_num [Fin.lt_def]
  ring

/-- Helper: reindexes the `Option {u, v}`-indexed Cayley–Menger submatrix to `Fin 3`. -/
private lemma det_cayleyMengerSubmatrix_option_pair {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (a b u v : ι) (huv : u ≠ v) :
    (cayleyMengerSubmatrix Γ
      (Option.elim' a Subtype.val : Option ↥({u, v} : Finset ι) → ι)
      (Option.elim' b Subtype.val : Option ↥({u, v} : Finset ι) → ι)).det =
      (cayleyMengerSubmatrix Γ ![a, u, v] ![b, u, v]).det := by
  let e : Fin 3 ≃ Option ↥({u, v} : Finset ι) :=
    { toFun := fun i ↦
        if i = 0 then none
        else if i = 1 then some ⟨u, by simp⟩
        else some ⟨v, by simp⟩
      invFun := fun o ↦ match o with
        | none => 0
        | some ⟨x, _⟩ => if x = u then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm]
      right_inv := fun o ↦ by
        rcases o with _ | ⟨x, hx⟩
        · rfl
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · rcases Finset.mem_singleton.mp hx' with rfl
            simp [huv.symm] }
  have hsub : (cayleyMengerSubmatrix Γ
      (Option.elim' a Subtype.val : Option ↥({u, v} : Finset ι) → ι)
      (Option.elim' b Subtype.val : Option ↥({u, v} : Finset ι) → ι)).submatrix
        (Equiv.sumCongr e (Equiv.refl Unit)) (Equiv.sumCongr e (Equiv.refl Unit)) =
      cayleyMengerSubmatrix Γ ![a, u, v] ![b, u, v] := by
    rw [cayleyMengerSubmatrix_def, cayleyMengerSubmatrix_def]
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> simp [e]
    · fin_cases j <;> simp [e]
    · simp [e]
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCongr e (Equiv.refl Unit)), hsub]

/-- **Example 3 (Minor identity 1, `Option` indexing)**: for any symmetric zero-diagonal
$4 \times 4$ matrix $\Gamma$, the off-diagonal Cayley–Menger minor for $Y_0 \perp_e Y_2 \mid
\mathbf{Y}_{13}$ equals $\frac{1}{4}\mathrm{fourCyclePoly13}(\Gamma)$. -/
theorem fourCycle_minor_13_eq_poly {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMengerSubmatrix Γ
      (Option.elim' (0 : Fin 4) Subtype.val : Option ↥({1, 3} : Finset (Fin 4)) → Fin 4)
      (Option.elim' (2 : Fin 4) Subtype.val : Option ↥({1, 3} : Finset (Fin 4)) → Fin 4)).det =
      (1 / 4 : ℝ) * fourCyclePoly13 Γ := by
  rw [det_cayleyMengerSubmatrix_option_pair Γ 0 2 1 3 (by decide),
    det_cayleyMengerSubmatrix_fin3, fourCyclePoly13_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hdiag 1, hdiag 3, hsymm.apply 1 3, hsymm.apply 2 3]
  ring

/-- **Example 3 (Minor identity 2, `Option` indexing)**: for any symmetric zero-diagonal
$4 \times 4$ matrix $\Gamma$, the off-diagonal Cayley–Menger minor for $Y_1 \perp_e Y_3 \mid
\mathbf{Y}_{02}$ equals $-\frac{1}{4}\mathrm{fourCyclePoly24}(\Gamma)$. -/
theorem fourCycle_minor_24_eq_poly {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMengerSubmatrix Γ
      (Option.elim' (1 : Fin 4) Subtype.val : Option ↥({0, 2} : Finset (Fin 4)) → Fin 4)
      (Option.elim' (3 : Fin 4) Subtype.val : Option ↥({0, 2} : Finset (Fin 4)) → Fin 4)).det =
      -(1 / 4 : ℝ) * fourCyclePoly24 Γ := by
  rw [det_cayleyMengerSubmatrix_option_pair Γ 1 3 0 2 (by decide),
    det_cayleyMengerSubmatrix_fin3, fourCyclePoly24_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hdiag 0, hdiag 2, hsymm.apply 0 1, hsymm.apply 0 2]
  ring

/-- **Example 3 (Ordered minor identity 1)**: $\det\mathrm{CM}(\Gamma_{013, 123}) =
-\frac{1}{4}\mathrm{fourCyclePoly13}(\Gamma)$. -/
theorem fourCycle_ordered_minor_13_eq_poly {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMengerSubmatrix Γ ![0, 1, 3] ![1, 2, 3]).det =
      -(1 / 4 : ℝ) * fourCyclePoly13 Γ := by
  rw [det_cayleyMengerSubmatrix_fin3, fourCyclePoly13_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hdiag 1, hdiag 3, hsymm.apply 1 3, hsymm.apply 2 3]
  ring

/-- **Example 3 (Ordered minor identity 2)**: $\det\mathrm{CM}(\Gamma_{012, 023}) =
\frac{1}{4}\mathrm{fourCyclePoly24}(\Gamma)$. -/
theorem fourCycle_ordered_minor_24_eq_poly {Γ : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : Γ.IsSymm) (hdiag : ∀ i, Γ i i = 0) :
    (cayleyMengerSubmatrix Γ ![0, 1, 2] ![0, 2, 3]).det =
      (1 / 4 : ℝ) * fourCyclePoly24 Γ := by
  rw [det_cayleyMengerSubmatrix_fin3, fourCyclePoly24_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hdiag 0, hdiag 2, hsymm.apply 0 1, hsymm.apply 0 2]
  ring

/-- **Example 3 (Four-way equivalence for $Y_0 \perp_e Y_2 \mid \mathbf{Y}_{13}$)**:
extremal conditional independence, $m^{\mathrm{HR}}$ modularity, Cayley–Menger minor vanishing,
and vanishing of `fourCyclePoly13` are all equivalent for any $4 \times 4$ variogram $\Gamma$. -/
theorem fourCycle_ci_13_tfae {Γ : Matrix (Fin 4) (Fin 4) ℝ} (hΓ : IsVariogram Γ) :
    List.TFAE
      [ ExtremalCondIndep Γ {0} {2} {1, 3},
        mHR Γ {0, 1, 2, 3} + mHR Γ {1, 3} - mHR Γ {0, 1, 3} - mHR Γ {1, 2, 3} = 0,
        (cayleyMengerSubmatrix Γ
          (Option.elim' (0 : Fin 4) Subtype.val : Option ↥({1, 3} : Finset (Fin 4)) → Fin 4)
          (Option.elim' (2 : Fin 4) Subtype.val : Option ↥({1, 3} : Finset (Fin 4)) → Fin 4)).det
          = 0,
        fourCyclePoly13 Γ = 0 ] := by
  tfae_have 1 ↔ 2 := by
    have hmod := mHR_modular_iff_extremalCondIndep hΓ (A := {0}) (B := {2}) (C := {1, 3})
      (by decide) (by decide) (by decide) (by decide)
    have h1 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {1, 3} = {0, 1, 2, 3} := by decide
    have h2 : ({0} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
    have h3 : ({2} : Finset (Fin 4)) ∪ {1, 3} = {1, 2, 3} := by decide
    rw [h1, h2, h3] at hmod; rw [← hmod]
    constructor <;> intro h <;> linarith
  tfae_have 1 ↔ 3 :=
    (lemma_appendixCEGR_tfae hΓ (by decide : (0 : Fin 4) ≠ 2) (C := {1, 3})
      (by decide) (by decide) (by decide)).out 1 3
  tfae_have 3 ↔ 4 := by
    rw [fourCycle_minor_13_eq_poly hΓ.isSymm hΓ.diag_eq_zero]
    constructor <;> intro h <;> linarith
  tfae_finish

/-- **Example 3 (Four-way equivalence for $Y_1 \perp_e Y_3 \mid \mathbf{Y}_{02}$)**:
extremal conditional independence, $m^{\mathrm{HR}}$ modularity, Cayley–Menger minor vanishing,
and vanishing of `fourCyclePoly24` are all equivalent for any $4 \times 4$ variogram $\Gamma$. -/
theorem fourCycle_ci_24_tfae {Γ : Matrix (Fin 4) (Fin 4) ℝ} (hΓ : IsVariogram Γ) :
    List.TFAE
      [ ExtremalCondIndep Γ {1} {3} {0, 2},
        mHR Γ {0, 1, 2, 3} + mHR Γ {0, 2} - mHR Γ {0, 1, 2} - mHR Γ {0, 2, 3} = 0,
        (cayleyMengerSubmatrix Γ
          (Option.elim' (1 : Fin 4) Subtype.val : Option ↥({0, 2} : Finset (Fin 4)) → Fin 4)
          (Option.elim' (3 : Fin 4) Subtype.val : Option ↥({0, 2} : Finset (Fin 4)) → Fin 4)).det
          = 0,
        fourCyclePoly24 Γ = 0 ] := by
  tfae_have 1 ↔ 2 := by
    have hmod := mHR_modular_iff_extremalCondIndep hΓ (A := {1}) (B := {3}) (C := {0, 2})
      (by decide) (by decide) (by decide) (by decide)
    have h1 : ({1} : Finset (Fin 4)) ∪ {3} ∪ {0, 2} = {0, 1, 2, 3} := by decide
    have h2 : ({1} : Finset (Fin 4)) ∪ {0, 2} = {0, 1, 2} := by decide
    have h3 : ({3} : Finset (Fin 4)) ∪ {0, 2} = {0, 2, 3} := by decide
    rw [h1, h2, h3] at hmod; rw [← hmod]
    constructor <;> intro h <;> linarith
  tfae_have 1 ↔ 3 :=
    (lemma_appendixCEGR_tfae hΓ (by decide : (1 : Fin 4) ≠ 3) (C := {0, 2})
      (by decide) (by decide) (by decide)).out 1 3
  tfae_have 3 ↔ 4 := by
    rw [fourCycle_minor_24_eq_poly hΓ.isSymm hΓ.diag_eq_zero]
    constructor <;> intro h <;> linarith
  tfae_finish

/-- Evaluation of `fourCyclePoly13` on `fourCycleVariogram`: vanishes identically. -/
theorem fourCyclePoly13_fourCycleVariogram :
    fourCyclePoly13 fourCycleVariogram = 0 := by
  rw [fourCyclePoly13_def, fourCycleVariogram_def]
  norm_num

/-- Evaluation of `fourCyclePoly24` on `fourCycleVariogram`: vanishes identically. -/
theorem fourCyclePoly24_fourCycleVariogram :
    fourCyclePoly24 fourCycleVariogram = 0 := by
  rw [fourCyclePoly24_def, fourCycleVariogram_def]
  norm_num

/-- `fourCycleVariogram` satisfies the modularity equation for $Y_0 \perp_e Y_2 \mid
\mathbf{Y}_{13}$. -/
theorem mHR_fourCycleVariogram_modular_13 :
    mHR fourCycleVariogram {0, 1, 2, 3} + mHR fourCycleVariogram {1, 3} -
      mHR fourCycleVariogram {0, 1, 3} - mHR fourCycleVariogram {1, 2, 3} = 0 :=
  ((fourCycle_ci_13_tfae isVariogram_fourCycleVariogram).out 4 2).mp
    fourCyclePoly13_fourCycleVariogram

/-- `fourCycleVariogram` satisfies the modularity equation for $Y_1 \perp_e Y_3 \mid
\mathbf{Y}_{02}$. -/
theorem mHR_fourCycleVariogram_modular_24 :
    mHR fourCycleVariogram {0, 1, 2, 3} + mHR fourCycleVariogram {0, 2} -
      mHR fourCycleVariogram {0, 1, 2} - mHR fourCycleVariogram {0, 2, 3} = 0 :=
  ((fourCycle_ci_24_tfae isVariogram_fourCycleVariogram).out 4 2).mp
    fourCyclePoly24_fourCycleVariogram

/-- `fourCycleVariogram` satisfies $Y_0 \perp_e Y_2 \mid \mathbf{Y}_{13}$. -/
theorem extremalCondIndep_fourCycleVariogram_13 :
    ExtremalCondIndep fourCycleVariogram {0} {2} {1, 3} :=
  ((fourCycle_ci_13_tfae isVariogram_fourCycleVariogram).out 4 1).mp
    fourCyclePoly13_fourCycleVariogram

/-- `fourCycleVariogram` satisfies $Y_1 \perp_e Y_3 \mid \mathbf{Y}_{02}$. -/
theorem extremalCondIndep_fourCycleVariogram_24 :
    ExtremalCondIndep fourCycleVariogram {1} {3} {0, 2} :=
  ((fourCycle_ci_24_tfae isVariogram_fourCycleVariogram).out 4 1).mp
    fourCyclePoly24_fourCycleVariogram

/-- Parametric characterization of the undirected extremal pairwise Markov property
(`arxiv_v1.tex:294`): for a Hüsler–Reiss variogram $\Gamma$ on at least $3$ variables, $\Gamma$
satisfies the pairwise extremal Markov property with respect to $G$ if and only if
$\Theta(\Gamma)_{ij} = 0$ for every distinct non-edge $ij \notin E(G)$. -/
theorem hasExtremalPairwiseMarkov_iff_precisionMatrix_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 3 ≤ Fintype.card V) {Γ : Matrix V V ℝ} (hΓ : IsVariogram Γ)
    (G : SimpleGraph V) :
    HasExtremalPairwiseMarkov Γ G ↔
      ∀ i j : V, i ≠ j → ¬G.Adj i j → precisionMatrix Γ i j = 0 := by
  rw [hasExtremalPairwiseMarkov_def]
  have hne : ∀ i j : V, i ≠ j → (Finset.univ \ ({i, j} : Finset V)).Nonempty := by
    intro i j hij
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_le : (Finset.univ : Finset V).card ≤ ({i, j} : Finset V).card :=
      Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hpair : ({i, j} : Finset V).card = 2 := Finset.card_pair hij
    have huniv : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    omega
  constructor
  · intro h i j hij hna
    exact (extremalCondIndep_pair_compl_iff hΓ hij (hne i j hij)).mp (h i j hij hna)
  · intro h i j hij hna
    exact (extremalCondIndep_pair_compl_iff hΓ hij (hne i j hij)).mpr (h i j hij hna)

/-- `fourCycleVariogram` satisfies the extremal pairwise Markov condition for every distinct
non-edge of `fourCycleGraph`. -/
theorem fourCycleVariogram_pairwise_markov (i j : Fin 4) (hij : i ≠ j)
    (hna : ¬fourCycleGraph.Adj i j) :
    ExtremalCondIndep fourCycleVariogram {i} {j} (Finset.univ \ {i, j}) := by
  have hne : (Finset.univ \ ({i, j} : Finset (Fin 4))).Nonempty := by
    fin_cases i <;> fin_cases j <;> decide
  rw [extremalCondIndep_pair_compl_iff isVariogram_fourCycleVariogram hij hne,
    precisionMatrix_fourCycleVariogram]
  fin_cases i <;> fin_cases j <;> simp_all [fourCycleGraph_adj]

/-- `fourCycleVariogram` satisfies `HasExtremalPairwiseMarkov` with respect to
`fourCycleGraph` (`arxiv_v1.tex:296-309`). -/
theorem hasExtremalPairwiseMarkov_fourCycleVariogram :
    HasExtremalPairwiseMarkov fourCycleVariogram fourCycleGraph :=
  hasExtremalPairwiseMarkov_def _ _ |>.mpr fourCycleVariogram_pairwise_markov

end Papers.arxiv_2601_21931

end
