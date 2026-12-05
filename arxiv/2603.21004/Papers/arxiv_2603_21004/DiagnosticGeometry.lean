module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21004.ImpossibilityDesigns

/-!
# Empirical Diagnostic Geometry for Impossibility Designs

This module formalizes the geometric diagnostic framework from Section 5 of
Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`) under standard Lean axioms:

1. **Semi-algebraic confidence intersection and confidence bound (`\eqref{semi-algebraic set}`,
   `\eqref{obj}`)**: `idHermitianMat`, `idConfidenceSet`, `idConfidenceBound`, and
   `idConfidenceBound_eq_mahalanobisForm_zero_of_notMem` proving $\widetilde{\mu} = 0$ when $0$
   lies outside the convex hull of the spectrum of $H$.
2. **First-order optimality and whitened pencil identities (`\eqref{foc}`,
   `\eqref{foc invertible}`, `\eqref{constraint}`, eq. 5.7)**: `idFocCandidate`, `idFoc_eq`,
   `idWhitenedConstraint_eq`, and `idWhitenedObjective_eq`.
3. **Ray intersection and symmetry (`\eqref{conf}`, eq. 5.9, lines 1088–1090)**: `idRayScale`,
   `mahalanobisForm_sub_smul_idRayScale_eq`, `idRayScale_smul_mem_idConfidenceSet`,
   `idRayScale_sq_le_of_mem_confidence_ray`, and `mem_idConfidenceSet_neg_of_center_zero`.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 5
(`\label{regions}`, lines 864–1128): `\eqref{semi-algebraic set}`, `\eqref{obj}`,
`\eqref{foc}`, `\eqref{foc invertible}`, `\eqref{constraint}`, eq. 5.7, `\eqref{conf}`,
eq. 5.9, and reflection symmetry of the impossibility design locus.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

private lemma inner_toEuclideanLin_two_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

section DiagnosticGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric matrix $H = \frac{1}{2}(\Sigma_{11}^{-1}\Sigma_{12}\Sigma_{11}^{-1} +
\Sigma_{11}^{-1}\Sigma_{21}\Sigma_{11}^{-1})$ from equation (5.3). -/
def idHermitianMat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  Matrix.symmPart ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹)

lemma idHermitianMat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    idHermitianMat S β₀ =
      Matrix.symmPart ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹) := by
  unfold idHermitianMat; rfl

theorem isHermitian_idHermitianMat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    (idHermitianMat S β₀).IsHermitian := Matrix.symmPart_isHermitian _

theorem idHermitianMat_eq_avg {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    idHermitianMat S β₀ =
      (1 / 2 : ℝ) • ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ +
        (sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹) := by
  have h11_invT : ((sigma11 S β₀)⁻¹)ᵀ = (sigma11 S β₀)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_sigma11 hS β₀).inv.isHermitian.eq
  have h21T : (sigma21 S β₀)ᵀ = sigma12 S β₀ := by
    rw [sigma21_eq_transpose hS β₀, Matrix.transpose_transpose]
  rw [idHermitianMat_def, Matrix.symmPart_def]
  congr 1; rw [add_comm]; congr 1
  simp only [Matrix.transpose_mul, h11_invT, h21T, Matrix.mul_assoc]

theorem isImpossibilityDesign_iff_idHermitianMat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    IsImpossibilityDesign S β₀ μ ↔ μ.ofLp ⬝ᵥ (idHermitianMat S β₀ *ᵥ μ.ofLp) = 0 := by
  rw [isImpossibilityDesign_iff_dotProduct, idHermitianMat_def, Matrix.dotProduct_mulVec_symmPart]

/-- Semi-algebraic intersection of the $1-\alpha$ confidence ellipsoid for $\mu$ with the
impossibility design set (`\eqref{semi-algebraic set}`). -/
def idConfidenceSet (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) (α : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {μ | ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - μ) ≤
        chiSqQuantile (Fintype.card ι) α ∧
      IsImpossibilityDesign S β₀ μ}

lemma mem_idConfidenceSet_iff (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μHat μ : EuclideanSpace ℝ ι) (α : ℝ) :
    μ ∈ idConfidenceSet S β₀ μHat α ↔
      ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - μ) ≤
        chiSqQuantile (Fintype.card ι) α ∧
      IsImpossibilityDesign S β₀ μ := by rfl

/-- Confidence bound `\eqref{obj}`:
$\min_{\mu} (\widehat{\mu} - \mu)' \Sigma_{22}^{-1} (\widehat{\mu} - \mu)$
subject to $\mu' H \mu = 0$. -/
def idConfidenceBound (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) : ℝ :=
  sInf {v : ℝ | ∃ μ : EuclideanSpace ℝ ι, IsImpossibilityDesign S β₀ μ ∧
    v = ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - μ)}

lemma idConfidenceBound_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) :
    idConfidenceBound S β₀ μHat =
      sInf {v : ℝ | ∃ μ : EuclideanSpace ℝ ι, IsImpossibilityDesign S β₀ μ ∧
        v = ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - μ)} := by
  unfold idConfidenceBound; rfl

theorem bddBelow_idConfidenceBound_set {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) (μHat : EuclideanSpace ℝ ι) :
    BddBelow {v : ℝ | ∃ μ : EuclideanSpace ℝ ι, IsImpossibilityDesign S β₀ μ ∧
      v = ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - μ)} := by
  refine ⟨0, ?_⟩; rintro v ⟨μ, _, rfl⟩
  exact ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma22 hS β₀) _

theorem idConfidenceBound_le_mahalanobisForm_zero
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) :
    idConfidenceBound S β₀ μHat ≤ ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat := by
  rw [idConfidenceBound_def]
  refine csInf_le (bddBelow_idConfidenceBound_set hS β₀ μHat)
    ⟨0, isImpossibilityDesign_zero S β₀, ?_⟩
  simp

theorem idConfidenceBound_le_chiSqQuantile_of_mem
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {μHat μ : EuclideanSpace ℝ ι} {α : ℝ} (hmem : μ ∈ idConfidenceSet S β₀ μHat α) :
    idConfidenceBound S β₀ μHat ≤ chiSqQuantile (Fintype.card ι) α := by
  rcases (mem_idConfidenceSet_iff S β₀ μHat μ α).mp hmem with ⟨hle, hID⟩
  rw [idConfidenceBound_def]
  exact (csInf_le (bddBelow_idConfidenceBound_set hS β₀ μHat) ⟨μ, hID, rfl⟩).trans hle

/-- If the confidence bound exceeds $q_{1-\alpha}(k)$, the intersection of the $1-\alpha$
confidence set and the impossibility design set is empty (lines 910–912). -/
theorem idConfidenceSet_eq_empty_of_chiSqQuantile_lt_idConfidenceBound
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) {α : ℝ}
    (hlt : chiSqQuantile (Fintype.card ι) α < idConfidenceBound S β₀ μHat) :
    idConfidenceSet S β₀ μHat α = ∅ := by
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  exact hlt.not_ge (idConfidenceBound_le_chiSqQuantile_of_mem hS β₀ hmem)

/-- When $0$ does not lie in the convex hull of the spectrum of $H$, the only point in the
impossibility design set is $\widetilde{\mu} = 0$, so the confidence bound equals
$\widehat{\mu}' \Sigma_{22}^{-1} \widehat{\mu}$ (lines 914–915). -/
theorem idConfidenceBound_eq_mahalanobisForm_zero_of_notMem
    (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) (μHat : EuclideanSpace ℝ ι)
    (h0 : (0 : ℝ) ∉ convexHull ℝ (Set.range (isHermitian_idHermitianMat S β₀).eigenvalues)) :
    idConfidenceBound S β₀ μHat = ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat := by
  have hset : {v : ℝ | ∃ μ : EuclideanSpace ℝ ι, IsImpossibilityDesign S β₀ μ ∧
      v = ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - μ)} =
      {ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, hID, rfl⟩
      have hμ0 := eq_zero_of_isImpossibilityDesign_of_zero_notMem_convexHull_spectrum S β₀ h0 hID
      simp [hμ0]
    · rintro rfl; exact ⟨0, isImpossibilityDesign_zero S β₀, by simp⟩
  rw [idConfidenceBound_def, hset, csInf_singleton]

/-- Stationary-point candidate
$\widetilde{\mu} = (\Sigma_{22}^{-1} + \kappa H)^{-1} \Sigma_{22}^{-1} \widehat{\mu}$
from `\eqref{foc invertible}`. -/
def idFocCandidate (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ κ : ℝ)
    (μHat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Matrix.mahalanobisQuadSolution (sigma22 S β₀) (idHermitianMat S β₀) κ μHat.ofLp)

lemma idFocCandidate_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ κ : ℝ)
    (μHat : EuclideanSpace ℝ ι) :
    idFocCandidate S β₀ κ μHat =
      WithLp.toLp 2
        (Matrix.mahalanobisQuadSolution (sigma22 S β₀) (idHermitianMat S β₀) κ μHat.ofLp) := by
  unfold idFocCandidate; rfl

/-- First-order optimality condition `\eqref{foc}`:
$(\Sigma_{22}^{-1} + \kappa H)\widetilde{\mu} = \Sigma_{22}^{-1}\widehat{\mu}$. -/
theorem idFoc_eq (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ κ : ℝ)
    (μHat : EuclideanSpace ℝ ι)
    (hinv : IsUnit ((sigma22 S β₀)⁻¹ + κ • idHermitianMat S β₀).det) :
    ((sigma22 S β₀)⁻¹ + κ • idHermitianMat S β₀).toEuclideanLin (idFocCandidate S β₀ κ μHat) =
      (sigma22 S β₀)⁻¹.toEuclideanLin μHat := by
  ext i
  have hfoc := Matrix.mahalanobisQuadSolution_foc (sigma22 S β₀) (idHermitianMat S β₀) κ
    μHat.ofLp hinv
  simpa [idFocCandidate_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.add_mulVec, Matrix.smul_mulVec] using congr_fun hfoc i

/-- Whitened scalar constraint equation `\eqref{constraint}`. -/
theorem idWhitenedConstraint_eq {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ κ : ℝ) (μHat : EuclideanSpace ℝ ι)
    (hunit : IsUnit
      (1 + κ • Matrix.whitenedSymmMatrix (sigma22 S β₀) (idHermitianMat S β₀)).det) :
    let Hbar := Matrix.whitenedSymmMatrix (sigma22 S β₀) (idHermitianMat S β₀)
    let z := ((CFC.sqrt (sigma22 S β₀))⁻¹).toEuclideanLin μHat
    ⟪idFocCandidate S β₀ κ μHat,
      (idHermitianMat S β₀).toEuclideanLin (idFocCandidate S β₀ κ μHat)⟫ =
    ⟪z, ((1 + κ • Hbar)⁻¹ * Hbar * (1 + κ • Hbar)⁻¹).toEuclideanLin z⟫ := by
  intro Hbar z
  have hquad := Matrix.mahalanobisQuadSolution_quad_eq_whitened (posDef_sigma22 hS β₀)
    (isHermitian_idHermitianMat S β₀) κ μHat.ofLp hunit
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  simpa [idFocCandidate_def, Hbar, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hquad

/-- Whitened objective identity (eq. 5.7). -/
theorem idWhitenedObjective_eq {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ κ : ℝ) (μHat : EuclideanSpace ℝ ι)
    (hunit : IsUnit
      (1 + κ • Matrix.whitenedSymmMatrix (sigma22 S β₀) (idHermitianMat S β₀)).det) :
    let Hbar := Matrix.whitenedSymmMatrix (sigma22 S β₀) (idHermitianMat S β₀)
    let z := ((CFC.sqrt (sigma22 S β₀))⁻¹).toEuclideanLin μHat
    ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - idFocCandidate S β₀ κ μHat) =
      κ ^ 2 * ⟪z, (Hbar * ((1 + κ • Hbar)⁻¹ * (1 + κ • Hbar)⁻¹) * Hbar).toEuclideanLin z⟫ := by
  intro Hbar z
  have hobj := Matrix.sub_mahalanobisQuadSolution_quad_eq_whitened (posDef_sigma22 hS β₀)
    (isHermitian_idHermitianMat S β₀) κ μHat.ofLp hunit
  rw [ProbabilityTheory.mahalanobisForm_def, inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct]
  simpa [idFocCandidate_def, Hbar, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hobj

/-- Minimum-norm ray scaling parameter $\eta$ from equation (5.9). -/
def idRayScale (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μHat μTilde : EuclideanSpace ℝ ι) (c : ℝ) : ℝ :=
  let a := ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde
  let b := ⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫
  let d := ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat
  b / a - Real.sqrt ((b / a) ^ 2 - (d - c) / a)

lemma idRayScale_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μHat μTilde : EuclideanSpace ℝ ι) (c : ℝ) :
    idRayScale S β₀ μHat μTilde c =
      let a := ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde
      let b := ⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫
      let d := ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat
      b / a - Real.sqrt ((b / a) ^ 2 - (d - c) / a) := by
  unfold idRayScale; rfl

theorem mahalanobisForm_sub_smul_idRayScale_eq
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) {μTilde : EuclideanSpace ℝ ι} (hμTilde : μTilde ≠ 0) (c : ℝ)
    (hdisc : 0 ≤ (⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫ /
        ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde) ^ 2 -
      (ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat - c) /
        ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde) :
    ProbabilityTheory.mahalanobisForm (sigma22 S β₀)
      (μHat - idRayScale S β₀ μHat μTilde c • μTilde) = c := by
  have hS22_inv : ((sigma22 S β₀)⁻¹).IsHermitian := (posDef_sigma22 hS β₀).inv.isHermitian
  have ha_pos : 0 < ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde :=
    ProbabilityTheory.mahalanobisForm_pos_of_ne_zero (posDef_sigma22 hS β₀) hμTilde
  have hexp := Matrix.dotProduct_sub_mahalanobis_quad_eq hS22_inv μHat.ofLp μTilde.ofLp
    (idRayScale S β₀ μHat μTilde c)
  have hquad := Matrix.quadratic_level_boundary_eq ha_pos hdisc
  simp only [ProbabilityTheory.mahalanobisForm_def, inner_toEuclideanLin_two_eq_dotProduct,
    idRayScale_def] at hexp hquad ⊢
  exact hexp.trans hquad

/-- Membership of the scaled vector $\eta \cdot \widetilde{\mu}$ in the confidence region
`\eqref{conf}` when $\widetilde{\mu} \neq 0$ lies in the impossibility design set. -/
theorem idRayScale_smul_mem_idConfidenceSet
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) {μTilde : EuclideanSpace ℝ ι} (hμTilde : μTilde ≠ 0)
    (hID : IsImpossibilityDesign S β₀ μTilde) (α : ℝ)
    (hdisc : 0 ≤ (⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫ /
        ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde) ^ 2 -
      (ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat -
          chiSqQuantile (Fintype.card ι) α) /
        ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde) :
    idRayScale S β₀ μHat μTilde (chiSqQuantile (Fintype.card ι) α) • μTilde ∈
      idConfidenceSet S β₀ μHat α := by
  rw [mem_idConfidenceSet_iff]
  refine ⟨?_, isImpossibilityDesign_smul hID _⟩
  rw [mahalanobisForm_sub_smul_idRayScale_eq hS β₀ μHat hμTilde _ hdisc]


/-- When the confidence region does not contain $0$
($\widehat{\mu}'\Sigma_{22}^{-1}\widehat{\mu} > c$) and
$\widetilde{\mu}'\Sigma_{22}^{-1}\widehat{\mu} > 0$, `idRayScale` attains the minimum squared
scale $\eta^2$ among all rays $\eta \cdot \widetilde{\mu}$ inside the confidence ellipsoid
`\eqref{conf}` (eq. 5.9, lines 1008–1021). -/
theorem idRayScale_sq_le_of_mem_confidence_ray
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μHat : EuclideanSpace ℝ ι) {μTilde : EuclideanSpace ℝ ι} (hμTilde : μTilde ≠ 0) {c : ℝ}
    (houtside : c < ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat)
    (hb_pos : 0 < ⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫)
    (hdisc : 0 ≤ (⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫ /
        ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde) ^ 2 -
      (ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat - c) /
        ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde)
    {η : ℝ}
    (hη : ProbabilityTheory.mahalanobisForm (sigma22 S β₀) (μHat - η • μTilde) ≤ c) :
    idRayScale S β₀ μHat μTilde c ^ 2 ≤ η ^ 2 := by
  set a := ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μTilde
  set b := ⟪μTilde, (sigma22 S β₀)⁻¹.toEuclideanLin μHat⟫
  set d := ProbabilityTheory.mahalanobisForm (sigma22 S β₀) μHat
  have ha_pos : 0 < a :=
    ProbabilityTheory.mahalanobisForm_pos_of_ne_zero (posDef_sigma22 hS β₀) hμTilde
  have hS22_inv : ((sigma22 S β₀)⁻¹).IsHermitian := (posDef_sigma22 hS β₀).inv.isHermitian
  have hexp := Matrix.dotProduct_sub_mahalanobis_quad_eq hS22_inv μHat.ofLp μTilde.ofLp η
  rw [ProbabilityTheory.mahalanobisForm_def, inner_toEuclideanLin_two_eq_dotProduct] at hη
  have hquad_le : a * η ^ 2 - 2 * b * η + d ≤ c := by
    dsimp [a, b, d]
    simp only [ProbabilityTheory.mahalanobisForm_def, inner_toEuclideanLin_two_eq_dotProduct]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul] at hη
    linarith [hexp, hη]
  set r := Real.sqrt ((b / a) ^ 2 - (d - c) / a)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (b / a) ^ 2 - (d - c) / a := Real.sq_sqrt hdisc
  have hr_lt : r < b / a := by
    have hlt : r ^ 2 < (b / a) ^ 2 := by
      rw [hr_sq]; have hpos : 0 < (d - c) / a := div_pos (sub_pos.mpr houtside) ha_pos; linarith
    nlinarith [div_pos hb_pos ha_pos]
  have hfac : (η - (b / a - r)) * (η - (b / a + r)) ≤ 0 := by
    have hid : a * ((η - (b / a - r)) * (η - (b / a + r))) =
        (a * η ^ 2 - 2 * b * η + d) - c - a * (r ^ 2 - ((b / a) ^ 2 - (d - c) / a)) := by
      field_simp [ha_pos.ne']; ring
    rw [hr_sq, sub_self, mul_zero, sub_zero] at hid
    nlinarith
  have hlow : b / a - r ≤ η := by
    by_contra hlt; push Not at hlt
    have h1 : η - (b / a - r) < 0 := sub_neg.mpr hlt
    have h2 : η - (b / a + r) < 0 := by linarith
    nlinarith
  rw [idRayScale_def]
  change (b / a - r) ^ 2 ≤ η ^ 2
  have h0_le : 0 ≤ b / a - r := sub_nonneg.mpr hr_lt.le
  nlinarith

/-- Reflection symmetry of the impossibility design set: if $\mu$ lies in the impossibility
design set, then so does $-\mu$ (lines 1088–1090). -/
theorem mem_idConfidenceSet_neg_of_center_zero
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (β₀ : ℝ)
    {μ : EuclideanSpace ℝ ι} (α : ℝ) (hmem : μ ∈ idConfidenceSet S β₀ 0 α) :
    -μ ∈ idConfidenceSet S β₀ 0 α := by
  rw [mem_idConfidenceSet_iff] at hmem ⊢
  rcases hmem with ⟨hle, hID⟩
  refine ⟨?_, isImpossibilityDesign_neg hID⟩
  simpa only [zero_sub, neg_neg, ProbabilityTheory.mahalanobisForm_neg] using hle

end DiagnosticGeometry

end Papers.arxiv_2603_21004

end
