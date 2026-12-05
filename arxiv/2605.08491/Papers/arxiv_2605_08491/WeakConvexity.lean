module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Palaisti, "Local Nonconvexity
   Indices for \(C^{1,1}\) Functions via Generalized Hessians", arXiv:2605.08491,
   https://arxiv.org/abs/2605.08491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Papers.arxiv_2605_08491.Mollification

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Relation with Weak Convexity

Formalization of Section 6 ("Relation with weak convexity") of Marina Palaisti,
*Local Nonconvexity Indices for \(C^{1,1}\) Functions via Generalized Hessians*
(`arXiv:2605.08491`).

## Main declarations

* `minEigenvalue`, `minEigenvalue_def`, `minEigenvalue_eq_of_isHermitian`: minimum eigenvalue of a
  real `d × d` matrix (zero off the symmetric locus).
* `pointwiseWeakConvexity`, `pointwiseWeakConvexity_def`, `pointwiseWeakConvexity_nonneg`,
  `add_smul_one_posSemidef_of_mem_generalizedHessian`,
  `pointwiseWeakConvexity_le_of_forall_posSemidef`: pointwise weak-convexity curvature `\rho(h; x)`
  and its variational characterization as the least `\rho \ge 0` with `Q + \rho I \succeq 0` for
  all `Q \in \Hess(h; x)`.
* `pointwiseWeakConvexity_le_upperLoc`, `upperLoc_le_dim_mul_pointwiseWeakConvexity`,
  `pointwiseWeakConvexity_le_and_le`: comparison
  `\rho(h; x) \le \overline{\LOC}(h; x) \le d \rho(h; x)` between the pointwise weak-convexity
  curvature and the upper local nonconvexity endpoint.
* `convexOn_add_half_mul_norm_sq`, `isWeaklyConvexOn_of_generalizedHessian_bound`: local quadratic
  shift convexity and weak convexity on open convex subsets.

## Source correspondence

Corresponds to Section 6 of `arXiv:2605.08491`:
* Definition 6.1 (Pointwise weak-convexity curvature): `minEigenvalue`,
  `pointwiseWeakConvexity`, `pointwiseWeakConvexity_nonneg`,
  `add_smul_one_posSemidef_of_mem_generalizedHessian`,
  `pointwiseWeakConvexity_le_of_forall_posSemidef`.
* `\label{prop:weak-comparison}` (Comparison with the upper endpoint):
  `pointwiseWeakConvexity_le_upperLoc`, `upperLoc_le_dim_mul_pointwiseWeakConvexity`,
  `pointwiseWeakConvexity_le_and_le`.
* `\label{prop:quadratic-shift}` (Local quadratic shift): `convexOn_add_half_mul_norm_sq`,
  `isWeaklyConvexOn_of_generalizedHessian_bound`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Matrix InnerProductSpace NNReal Gradient

namespace Papers.arxiv_2605_08491

/-! ### Pointwise Weak-Convexity Curvature -/

/-- Minimum eigenvalue `\lambda_{\min}(Q)` of a real `d × d` matrix `Q` (zero off the
symmetric locus). -/
noncomputable def minEigenvalue {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hQ : Q.IsHermitian then ⨅ i : Fin d, hQ.eigenvalues i else 0

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue Q = if hQ : Q.IsHermitian then ⨅ i : Fin d, hQ.eigenvalues i else 0 := rfl

/-- On a Hermitian matrix `Q`, `minEigenvalue Q` equals `⨅ i : Fin d, hQ.eigenvalues i`. -/
theorem minEigenvalue_eq_of_isHermitian {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    minEigenvalue Q = ⨅ i : Fin d, hQ.eigenvalues i := by
  rw [minEigenvalue_def]
  split_ifs
  rfl

/-- Pointwise weak-convexity curvature
`\rho(h; x) = \sup_{Q \in \Hess(h; x)} \max(0, -\lambda_{\min}(Q))`. -/
noncomputable def pointwiseWeakConvexity {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun Q ↦ max 0 (-minEigenvalue Q)) '' generalizedHessian h x)

/-- Definitional unfolding of `pointwiseWeakConvexity`. -/
theorem pointwiseWeakConvexity_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseWeakConvexity h x =
      sSup ((fun Q ↦ max 0 (-minEigenvalue Q)) '' generalizedHessian h x) := rfl

/-- Nonnegativity of `pointwiseWeakConvexity h x`. -/
theorem pointwiseWeakConvexity_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ pointwiseWeakConvexity h x := by
  rw [pointwiseWeakConvexity_def]
  exact Real.sSup_nonneg fun r hr ↦ by
    rcases hr with ⟨Q, _, rfl⟩
    exact le_max_left 0 _

private lemma max_zero_neg_minEigenvalue_le_spectralNonconvexity {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    max 0 (-minEigenvalue Q) ≤ spectralNonconvexity Q := by
  rw [spectralNonconvexity_eq_sum_negPart_eigenvalues hQ]
  refine max_le (Finset.sum_nonneg fun i _ ↦ le_max_right _ 0) ?_
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · rw [minEigenvalue_eq_of_isHermitian hQ, Real.iInf_of_isEmpty, neg_zero]
    exact Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
  · obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := hQ.eigenvalues)
    rw [minEigenvalue_eq_of_isHermitian hQ, ← hi₀]
    exact (le_max_left (-hQ.eigenvalues i₀) 0).trans
      (Finset.single_le_sum (f := fun i ↦ max (-hQ.eigenvalues i) 0)
        (fun i _ ↦ le_max_right _ 0) (Finset.mem_univ i₀))

private lemma bddAbove_weakConvexityImage {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    BddAbove ((fun Q ↦ max 0 (-minEigenvalue Q)) '' generalizedHessian h x) := by
  refine ⟨upperLoc h x, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact (max_zero_neg_minEigenvalue_le_spectralNonconvexity
    (isHermitian_of_mem_generalizedHessian hG hC11 hx hQ)).trans
    (le_upperLoc_of_mem hG hC11 hx hQ)

private lemma posSemidef_add_smul_one_of_eigenvalues {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) {ρ : ℝ}
    (hρ : ∀ i : Fin d, 0 ≤ hQ.eigenvalues i + ρ) :
    (Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  let Um : Matrix (Fin d) (Fin d) ℝ := hQ.eigenvectorUnitary
  have hD : (Matrix.diagonal (fun i ↦ hQ.eigenvalues i + ρ)).PosSemidef :=
    Matrix.PosSemidef.diagonal hρ
  have hP : (Um * Matrix.diagonal (fun i ↦ hQ.eigenvalues i + ρ) * Umᴴ).PosSemidef :=
    hD.mul_mul_conjTranspose_same Um
  have hQspec : Q = Um * Matrix.diagonal hQ.eigenvalues * Umᴴ := by
    simpa [Um, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hQ.spectral_theorem
  have hUm : Um * star Um = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hEq : Um * Matrix.diagonal (fun i ↦ hQ.eigenvalues i + ρ) * Umᴴ =
      Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    calc Um * Matrix.diagonal (fun i ↦ hQ.eigenvalues i + ρ) * Umᴴ
        = Um * (Matrix.diagonal hQ.eigenvalues + ρ • 1) * Umᴴ := by
            congr 2; ext i j
            rcases eq_or_ne i j with rfl | hij
            · simp
            · simp [hij]
      _ = (Um * Matrix.diagonal hQ.eigenvalues * Umᴴ) + ρ • (Um * 1 * Umᴴ) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
            rw [← hQspec, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hUm]
  exact hEq ▸ hP

/-- Every generalized Hessian `Q ∈ \Hess(h; x)` satisfies `Q + \rho(h; x) I \succeq 0`. -/
theorem add_smul_one_posSemidef_of_mem_generalizedHessian {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    ∀ Q ∈ generalizedHessian h x,
      (Q + pointwiseWeakConvexity h x • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  intro Q hQ_mem
  have hQ : Q.IsHermitian := isHermitian_of_mem_generalizedHessian hG hC11 hx hQ_mem
  refine posSemidef_add_smul_one_of_eigenvalues hQ fun i ↦ ?_
  have : Nonempty (Fin d) := ⟨i⟩
  have hmin : minEigenvalue Q ≤ hQ.eigenvalues i := by
    rw [minEigenvalue_eq_of_isHermitian hQ]
    exact ciInf_le (Set.finite_range hQ.eigenvalues).bddBelow i
  have hsup : max 0 (-minEigenvalue Q) ≤ pointwiseWeakConvexity h x := by
    rw [pointwiseWeakConvexity_def]
    exact le_csSup (bddAbove_weakConvexityImage hG hC11 hx) ⟨Q, hQ_mem, rfl⟩
  linarith [le_max_right (0 : ℝ) (-minEigenvalue Q)]

/-- Minimality of `\rho(h; x)`: any `\rho \ge 0` with `Q + \rho I \succeq 0` for all
`Q ∈ \Hess(h; x)` satisfies `\rho(h; x) \le \rho`. -/
theorem pointwiseWeakConvexity_le_of_forall_posSemidef {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : ∀ Q ∈ generalizedHessian h x,
      (Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    pointwiseWeakConvexity h x ≤ ρ := by
  rw [pointwiseWeakConvexity_def]
  refine csSup_le ((nonempty_generalizedHessian hG hC11 hx).image _) ?_
  rintro _ ⟨Q, hQ_mem, rfl⟩
  refine max_le hρ ?_
  have hQ : Q.IsHermitian := isHermitian_of_mem_generalizedHessian hG hC11 hx hQ_mem
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · rw [minEigenvalue_eq_of_isHermitian hQ, Real.iInf_of_isEmpty, neg_zero]
    exact hρ
  · rw [minEigenvalue_eq_of_isHermitian hQ, neg_le]
    refine le_ciInf fun i ↦ ?_
    let v : Fin d → ℝ := ⇑(hQ.eigenvectorBasis i)
    have hv_dot : dotProduct v v = 1 := by
      have h1 : ⟪hQ.eigenvectorBasis i, hQ.eigenvectorBasis i⟫_ℝ = 1 :=
        hQ.eigenvectorBasis.inner_eq_one i
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have hquad := (hpos Q hQ_mem).dotProduct_mulVec_nonneg v
    have hmulVec : (Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v =
        (hQ.eigenvalues i + ρ) • v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hQ.mulVec_eigenvectorBasis i, ← add_smul]
    rw [hmulVec, dotProduct_smul, smul_eq_mul, star_trivial, hv_dot, mul_one] at hquad
    linarith

/-! ### Comparison with the Upper Endpoint -/

private lemma spectralNonconvexity_le_dim_mul_max_zero_neg_minEigenvalue {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    spectralNonconvexity Q ≤ (d : ℝ) * max 0 (-minEigenvalue Q) := by
  rw [spectralNonconvexity_eq_sum_negPart_eigenvalues hQ]
  calc ∑ i : Fin d, max (-hQ.eigenvalues i) 0
      ≤ ∑ _i : Fin d, max 0 (-minEigenvalue Q) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have : Nonempty (Fin d) := ⟨i⟩
        have hmin : minEigenvalue Q ≤ hQ.eigenvalues i := by
          rw [minEigenvalue_eq_of_isHermitian hQ]
          exact ciInf_le (Set.finite_range hQ.eigenvalues).bddBelow i
        exact max_le ((neg_le_neg hmin).trans (le_max_right 0 _)) (le_max_left 0 _)
    _ = (d : ℝ) * max 0 (-minEigenvalue Q) := by simp

/-- Comparison lower bound: `\rho(h; x) \le \overline{\LOC}(h; x)`. -/
theorem pointwiseWeakConvexity_le_upperLoc {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    pointwiseWeakConvexity h x ≤ upperLoc h x := by
  rw [pointwiseWeakConvexity_def]
  refine csSup_le ((nonempty_generalizedHessian hG hC11 hx).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact (max_zero_neg_minEigenvalue_le_spectralNonconvexity
    (isHermitian_of_mem_generalizedHessian hG hC11 hx hQ)).trans
    (le_upperLoc_of_mem hG hC11 hx hQ)

/-- Comparison upper bound: `\overline{\LOC}(h; x) \le d \rho(h; x)`. -/
theorem upperLoc_le_dim_mul_pointwiseWeakConvexity {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    upperLoc h x ≤ (d : ℝ) * pointwiseWeakConvexity h x := by
  rw [upperLoc_def]
  refine csSup_le ((nonempty_generalizedHessian hG hC11 hx).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hle1 := spectralNonconvexity_le_dim_mul_max_zero_neg_minEigenvalue
    (isHermitian_of_mem_generalizedHessian hG hC11 hx hQ)
  have hle2 : max 0 (-minEigenvalue Q) ≤ pointwiseWeakConvexity h x := by
    rw [pointwiseWeakConvexity_def]
    exact le_csSup (bddAbove_weakConvexityImage hG hC11 hx) ⟨Q, hQ, rfl⟩
  exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg d))

/-- Two-sided comparison between pointwise weak-convexity curvature and the upper local
nonconvexity index: `\rho(h; x) \le \overline{\LOC}(h; x) \le d \rho(h; x)`. -/
theorem pointwiseWeakConvexity_le_and_le {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    pointwiseWeakConvexity h x ≤ upperLoc h x ∧
      upperLoc h x ≤ (d : ℝ) * pointwiseWeakConvexity h x :=
  ⟨pointwiseWeakConvexity_le_upperLoc hG hC11 hx,
    upperLoc_le_dim_mul_pointwiseWeakConvexity hG hC11 hx⟩

/-! ### Local Quadratic Shift -/

private lemma hasGradientAt_half_mul_norm_sq {d : ℕ} (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (ρ / 2) * ‖w‖ ^ 2) (ρ • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (ρ / 2) using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma gradient_add_half_mul_norm_sq {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ G) (ρ : ℝ) :
    gradient (fun w ↦ h w + (ρ / 2) * ‖w‖ ^ 2) y = gradient h y + ρ • y := by
  have hd_h : DifferentiableAt ℝ h y :=
    ((hC11.contDiffOn y hy).differentiableWithinAt one_ne_zero).differentiableAt (hG.mem_nhds hy)
  have hd_q := hasGradientAt_half_mul_norm_sq ρ y
  change gradient (h + fun w ↦ (ρ / 2) * ‖w‖ ^ 2) y = gradient h y + ρ • y
  rw [TauCeti.gradient_add hd_h hd_q.differentiableAt, hd_q.gradient]

private lemma euclideanCLMToMatrix_id (d : ℕ) :
    VariationalAnalysis.euclideanCLMToMatrix d d
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = 1 := by
  ext i j
  rw [VariationalAnalysis.euclideanCLMToMatrix_apply]
  simp [EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]

private lemma hessianMatrix_add_half_mul_norm_sq {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ G)
    (hd : DifferentiableAt ℝ (gradient h) y) (ρ : ℝ) :
    hessianMatrix (fun w ↦ h w + (ρ / 2) * ‖w‖ ^ 2) y =
      hessianMatrix h y + ρ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hev : gradient (fun w ↦ h w + (ρ / 2) * ‖w‖ ^ 2) =ᶠ[𝓝 y]
      fun w ↦ gradient h w + ρ • w :=
    eventually_of_mem (hG.mem_nhds hy) fun w hw ↦ gradient_add_half_mul_norm_sq hG hC11 hw ρ
  have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ρ • w)
      (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).const_smul ρ
  have hfd : fderiv ℝ (gradient (fun w ↦ h w + (ρ / 2) * ‖w‖ ^ 2)) y =
      fderiv ℝ (gradient h) y + ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hev.fderiv_eq]
    exact (hd.hasFDerivAt.add hsmul).fderiv
  rw [hessianMatrix_def, hessianMatrix_def, hfd, map_add, map_smul, euclideanCLMToMatrix_id]

private lemma inner_fderiv_gradient_eq_dotProduct {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (z v : EuclideanSpace ℝ (Fin d)) :
    ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ = dotProduct v.ofLp (hessianMatrix F z *ᵥ v.ofLp) := by
  let A := VariationalAnalysis.euclideanCLMToMatrix d d (fderiv ℝ (gradient F) z)
  have hMv : (fderiv ℝ (gradient F) z v).ofLp = A *ᵥ v.ofLp := by
    conv_lhs =>
      rw [← (VariationalAnalysis.euclideanCLMToMatrix d d).symm_apply_apply
        (fderiv ℝ (gradient F) z)]
    exact VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply A v
  rw [hessianMatrix_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hMv]

private lemma tendsto_mollify_nhdsWithin {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g U)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) :
    Tendsto (fun ε ↦ mollify φ ε g y) (𝓝[>] (0 : ℝ)) (𝓝 (g y)) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨R, hR_pos, hR⟩ := hφ.2.1.isBounded.subset_closedBall_lt 0 0
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (hU.mem_nhds hy))
    (η / 2) (half_pos hη)
  set δ := min r₀ δ₀
  have hδ : 0 < δ := lt_min hr₀ hδ₀
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR_pos)] with ε ⟨hε_pos, hε_lt⟩
  have hεR : ε * R < δ := (lt_div_iff₀ hR_pos).mp hε_lt
  have hsupp_ball : ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball y δ := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := tsupport_scaledMollifier_subset φ hε_pos hz
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hw)) hε_pos.le).trans_lt hεR
  have hint_g : Integrable (fun z ↦ g (y - z) * scaledMollifier φ ε z) := by
    have hcont_sub : Continuous fun z ↦ scaledMollifier φ ε z • g (y - z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
      · exact (contDiff_scaledMollifier hφ ε).continuous.continuousAt.smul
          ((hg.continuousAt (hU.mem_nhds
            (hball₀ (Metric.ball_subset_ball (min_le_left r₀ δ₀) (hsupp_ball z hz))))).comp
            (continuous_const.sub continuous_id).continuousAt)
      · have hev : (fun z' ↦ scaledMollifier φ ε z' • g (y - z')) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport (scaledMollifier φ ε)).isOpen_compl.mem_nhds hz]
            with z' hz'
          have h0 : scaledMollifier φ ε z' = 0 :=
            Function.notMem_support.mp fun hs ↦ hz' (subset_tsupport _ hs)
          simp [h0]
        exact hev.continuousAt
    refine (hcont_sub.congr fun z ↦ mul_comm _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_scaledMollifier hφ hε_pos).isCompact fun z hz ↦ ?_)
    by_contra hnot
    have h0 : scaledMollifier φ ε z = 0 :=
      Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
    simp [h0] at hz
  have hint_c : Integrable (fun z ↦ g y * scaledMollifier φ ε z) :=
    (continuous_const.mul
      (contDiff_scaledMollifier hφ ε).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledMollifier hφ hε_pos).mul_left
  have hint_bd : Integrable (fun z ↦ (η / 2) * scaledMollifier φ ε z) :=
    (continuous_const.mul
      (contDiff_scaledMollifier hφ ε).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledMollifier hφ hε_pos).mul_left
  have hsub_eq : mollify φ ε g y - g y =
      ∫ z, (g (y - z) - g y) * scaledMollifier φ ε z := by
    rw [mollify_def]
    have hgy : g y = ∫ z, g y * scaledMollifier φ ε z := by
      rw [integral_const_mul, integral_scaledMollifier_eq_one hφ hε_pos, mul_one]
    conv_lhs => rhs; rw [hgy]
    rw [← integral_sub hint_g hint_c]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    ring
  rw [Real.dist_eq, hsub_eq]
  have habs_le : |∫ z, (g (y - z) - g y) * scaledMollifier φ ε z| ≤
      ∫ z, (η / 2) * scaledMollifier φ ε z := by
    refine (abs_integral_le_integral_abs).trans
      (integral_mono_ae ((hint_g.sub hint_c).congr
        (.of_forall fun z ↦ (sub_mul (g (y - z)) (g y) (scaledMollifier φ ε z)).symm)).norm
        hint_bd ?_)
    refine .of_forall fun z ↦ ?_
    dsimp only
    rw [abs_mul, abs_of_nonneg (scaledMollifier_nonneg hφ hε_pos.le z)]
    by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
    · have hlt : dist (g (y - z)) (g y) < η / 2 :=
        hcont (Metric.ball_subset_ball (min_le_right r₀ δ₀) (hsupp_ball z hz))
      rw [Real.dist_eq] at hlt
      exact mul_le_mul_of_nonneg_right hlt.le (scaledMollifier_nonneg hφ hε_pos.le z)
    · have h0 : scaledMollifier φ ε z = 0 :=
        Function.notMem_support.mp fun hs ↦ hz (subset_tsupport _ hs)
      simp [h0]
  have hrhs : (∫ z, (η / 2) * scaledMollifier φ ε z) = η / 2 := by
    rw [integral_const_mul, integral_scaledMollifier_eq_one hφ hε_pos, mul_one]
  linarith

private lemma convexOn_ball_add_half_mul_norm_sq {d : ℕ}
    {G U : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) (hU_open : IsOpen U) (hUG : U ⊆ G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : ∀ y ∈ U, ∀ Q ∈ generalizedHessian h y,
      (Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ConvexOn ℝ (Metric.ball x₀ r) (fun y ↦ h y + (ρ / 2) * ‖y‖ ^ 2) := by
  let htilde : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h y + (ρ / 2) * ‖y‖ ^ 2
  have hhtilde_G : IsC11On G htilde := hC11.add_half_mul_norm_sq hG ρ
  have hhtilde_U : IsC11On U htilde := hhtilde_G.mono hUG
  obtain ⟨φ, hφ⟩ := exists_isMollifier d
  obtain ⟨r, hr, ε₀, hε₀, hsub, hball, hsmooth⟩ :=
    exists_ball_contDiffOn_mollify hU_open hhtilde_U hx₀ hφ
  refine ⟨r, hr, ?_⟩
  have hmoll_conv : ∀ ε ∈ Set.Ioo 0 ε₀, ConvexOn ℝ (Metric.ball x₀ r) (mollify φ ε htilde) := by
    intro ε hε
    let F := mollify φ ε htilde
    refine TauCeti.convexOn_of_hasFDerivAt_gradient (convex_ball x₀ r) Metric.isOpen_ball
      (H := fun y ↦ fderiv ℝ (gradient F) y) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy v ↦ ?_)
    · exact (((hsmooth ε hε).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le
        (by simp)).differentiableAt one_ne_zero
    · exact (((hsmooth ε hε).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).gradient_right
        (m := 1) (by simp)).differentiableAt one_ne_zero |>.hasFDerivAt
    · rw [inner_fderiv_gradient_eq_dotProduct F y v,
        dotProduct_hessianMatrix_mollify_mulVec hU_open hhtilde_U hφ hsub hε.1 y
          (hball ε hε y hy) v.ofLp]
      refine integral_nonneg_of_ae ?_
      have hae := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae
        (hC11.locallyLipschitzOn_gradient.ae_differentiableAt_of_mem hG (μ := volume))
      filter_upwards [hae] with z hz_diff
      simp only [Pi.zero_apply]
      by_cases hzt : z ∈ tsupport (scaledMollifier φ ε)
      · have hyz_U : y - z ∈ U := hsub (Metric.ball_subset_closedBall (hball ε hε y hy z hzt))
        have hd : DifferentiableAt ℝ (gradient h) (y - z) := hz_diff (hUG hyz_U)
        rw [hessianMatrix_add_half_mul_norm_sq hG hC11 (hUG hyz_U) hd ρ]
        have hpwc_le : pointwiseWeakConvexity h (y - z) ≤ ρ :=
          pointwiseWeakConvexity_le_of_forall_posSemidef hG hC11 (hUG hyz_U) hρ
            (hpos (y - z) hyz_U)
        have hpsd₁ := add_smul_one_posSemidef_of_mem_generalizedHessian hG hC11 (hUG hyz_U)
          (hessianMatrix h (y - z)) (hessianMatrix_mem_generalizedHessian hd)
        have hpsd₂ : ((ρ - pointwiseWeakConvexity h (y - z)) •
            (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          Matrix.PosSemidef.one.smul (sub_nonneg.mpr hpwc_le)
        have hpsd : (hessianMatrix h (y - z) +
            ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
          convert hpsd₁.add hpsd₂ using 1
          rw [add_assoc, ← add_smul, add_sub_cancel]
        exact mul_nonneg (scaledMollifier_nonneg hφ hε.1.le z)
          (hpsd.dotProduct_mulVec_nonneg v.ofLp)
      · have h0 : scaledMollifier φ ε z = 0 :=
          Function.notMem_support.mp fun hs ↦ hzt (subset_tsupport _ hs)
        rw [h0, zero_mul]
  refine ⟨convex_ball x₀ r, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hy₁₂ : a • y₁ + b • y₂ ∈ Metric.ball x₀ r := (convex_ball x₀ r) hy₁ hy₂ ha hb hab
  have hU_mem : ∀ z ∈ Metric.ball x₀ r, z ∈ U := fun z hz ↦
    hsub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))
  have htend_lhs := tendsto_mollify_nhdsWithin hU_open hhtilde_U.contDiffOn.continuousOn hφ
    (hU_mem _ hy₁₂)
  have htend_rhs :=
    ((tendsto_const_nhds (x := a)).mul
      (tendsto_mollify_nhdsWithin hU_open hhtilde_U.contDiffOn.continuousOn hφ
        (hU_mem _ hy₁))).add
    ((tendsto_const_nhds (x := b)).mul
      (tendsto_mollify_nhdsWithin hU_open hhtilde_U.contDiffOn.continuousOn hφ
        (hU_mem _ hy₂)))
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ (hmoll_conv ε hε).2 hy₁ hy₂ ha hb hab)

private lemma monotoneOn_of_locally_monotoneOn {D : Set ℝ} (hD : Convex ℝ D) {f' : ℝ → ℝ}
    (hloc : ∀ t₀ ∈ D, ∃ δ > 0, MonotoneOn f' (Metric.ball t₀ δ)) :
    MonotoneOn f' D := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · exact le_rfl
  let E : Set ℝ := {u ∈ Set.Icc s t | MonotoneOn f' (Set.Icc s u)}
  have hsE : s ∈ E := ⟨⟨le_rfl, hst⟩, fun a ha b hb _ ↦ by
    have ha' : a = s := le_antisymm ha.2 ha.1
    have hb' : b = s := le_antisymm hb.2 hb.1
    rw [ha', hb']⟩
  have hE_bdd : BddAbove E := ⟨t, fun _ hu ↦ hu.1.2⟩
  set u₀ := sSup E
  have hu₀_Icc : u₀ ∈ Set.Icc s t := ⟨le_csSup hE_bdd hsE, csSup_le ⟨s, hsE⟩ fun _ hu ↦ hu.1.2⟩
  have hu₀_D : u₀ ∈ D := (hD.ordConnected.out hs ht) hu₀_Icc
  obtain ⟨δ, hδ, hmono_δ⟩ := hloc u₀ hu₀_D
  have hu₀_mono : MonotoneOn f' (Set.Icc s u₀) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · exact le_rfl
    rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
    · set c := max a (u₀ - δ / 2)
      have hac : a ≤ c := le_max_left _ _
      have hcu₀ : c < u₀ := max_lt hab_lt (sub_lt_self u₀ (half_pos hδ))
      have hc_ball : c ∈ Metric.ball u₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hcu₀), neg_sub]
        linarith [le_max_right a (u₀ - δ / 2)]
      obtain ⟨u, huE, hcu⟩ := lt_csSup_iff hE_bdd ⟨s, hsE⟩ |>.mp hcu₀
      have hac_mono := huE.2 ⟨ha.1, hac.trans hcu.le⟩ ⟨ha.1.trans hac, hcu.le⟩ hac
      have hcu_mono := hmono_δ hc_ball (Metric.mem_ball_self hδ) hcu₀.le
      exact hac_mono.trans hcu_mono
    · obtain ⟨u, huE, hbu⟩ := lt_csSup_iff hE_bdd ⟨s, hsE⟩ |>.mp hb_lt
      exact huE.2 ⟨ha.1, hab.trans hbu.le⟩ ⟨ha.1.trans hab, hbu.le⟩ hab
  have hu₀_eq : u₀ = t := by
    by_contra hne
    have hu₀_lt : u₀ < t := lt_of_le_of_ne hu₀_Icc.2 hne
    set u₁ := min t (u₀ + δ / 2)
    have hu₀_u₁ : u₀ < u₁ := lt_min hu₀_lt (lt_add_of_pos_right u₀ (half_pos hδ))
    have hu₁_E : u₁ ∈ E := by
      refine ⟨⟨hu₀_Icc.1.trans hu₀_u₁.le, min_le_left _ _⟩, fun a ha b hb hab ↦ ?_⟩
      rcases le_total b u₀ with hbu₀ | hu₀b
      · exact hu₀_mono ⟨ha.1, hab.trans hbu₀⟩ ⟨ha.1.trans hab, hbu₀⟩ hab
      · rcases le_total u₀ a with hu₀a | hau₀
        · have ha_ball : a ∈ Metric.ball u₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu₀a)]
            linarith [hb.2, min_le_right t (u₀ + δ / 2)]
          have hb_ball : b ∈ Metric.ball u₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu₀a.trans hab))]
            linarith [hb.2, min_le_right t (u₀ + δ / 2)]
          exact hmono_δ ha_ball hb_ball hab
        · have hb_ball : b ∈ Metric.ball u₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu₀b)]
            linarith [hb.2, min_le_right t (u₀ + δ / 2)]
          exact (hu₀_mono ⟨ha.1, hau₀⟩ ⟨hu₀_Icc.1, le_rfl⟩ hau₀).trans
            (hmono_δ (Metric.mem_ball_self hδ) hb_ball hu₀b)
    exact not_le.mpr hu₀_u₁ (le_csSup hE_bdd hu₁_E)
  rw [← hu₀_eq]
  exact hu₀_mono ⟨le_rfl, hu₀_Icc.1⟩ ⟨hu₀_Icc.1, le_rfl⟩ hu₀_Icc.1

private lemma convexOn_of_locally_convexOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hloc : ∀ z ∈ U, ∃ r > 0, ConvexOn ℝ (Metric.ball z r) f) :
    ConvexOn ℝ U f := by
  refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let ℓ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := AffineMap.lineMap x y
  let D : Set ℝ := ℓ ⁻¹' U
  have hD_conv : Convex ℝ D := hU_conv.affine_preimage ℓ
  have hD_open : IsOpen D := hU_open.preimage (AffineMap.lineMap_continuous (R := ℝ))
  have h0D : (0 : ℝ) ∈ D := by simpa [D, ℓ] using hx
  have h1D : (1 : ℝ) ∈ D := by simpa [D, ℓ] using hy
  have hIcc_D : Set.Icc (0 : ℝ) 1 ⊆ D := hD_conv.ordConnected.out h0D h1D
  let g : ℝ → ℝ := f ∘ ℓ
  have hg_diff_D : ∀ t ∈ D, DifferentiableAt ℝ g t := fun t ht ↦
    (hf_diff (ℓ t) ht).comp t (AffineMap.hasDerivAt_lineMap (x := t)).differentiableAt
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_diff_D t (hIcc_D ht)).continuousAt.continuousWithinAt
  have hg_diff_int : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) 1)) :=
    fun t ht ↦ (hg_diff_D t (hIcc_D (interior_subset ht))).differentiableWithinAt
  have hmono_D : MonotoneOn (deriv g) D := by
    refine monotoneOn_of_locally_monotoneOn hD_conv fun t₀ ht₀ ↦ ?_
    obtain ⟨r, hr, hconv_r⟩ := hloc (ℓ t₀) ht₀
    have hnhds : D ∩ ℓ ⁻¹' Metric.ball (ℓ t₀) r ∈ 𝓝 t₀ :=
      inter_mem (hD_open.mem_nhds ht₀)
        ((AffineMap.lineMap_continuous (R := ℝ)).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds (ℓ t₀) hr))
    obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ, ?_⟩
    have hconv_δ : ConvexOn ℝ (Metric.ball t₀ δ) g :=
      (hconv_r.comp_affineMap ℓ).subset (fun t ht ↦ (hball_δ ht).2) (convex_ball t₀ δ)
    exact hconv_δ.monotoneOn_deriv fun t ht ↦ hg_diff_D t (hball_δ ht).1
  have hconv_Icc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
    (hmono_D.mono (interior_subset.trans hIcc_D)).convexOn_of_deriv
      (convex_Icc 0 1) hg_cont hg_diff_int
  have heval := hconv_Icc.2 (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one) ha hb hab
  simp only [g, ℓ, Function.comp_apply, smul_eq_mul, mul_zero, zero_add,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at heval
  rwa [AffineMap.lineMap_apply_module, mul_one, show 1 - b = a by linarith] at heval

/-- Local quadratic shift convexity: if `U ⊆ G` is open and convex and `Q + \rho I \succeq 0`
for all `y ∈ U` and `Q ∈ \Hess(h; y)`, then `y \mapsto h(y) + \frac{\rho}{2} \|y\|^2` is convex
on `U`. -/
theorem convexOn_add_half_mul_norm_sq {d : ℕ}
    {G U : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hUG : U ⊆ G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : ∀ y ∈ U, ∀ Q ∈ generalizedHessian h y,
      (Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ConvexOn ℝ U (fun y ↦ h y + (ρ / 2) * ‖y‖ ^ 2) := by
  let htilde : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h y + (ρ / 2) * ‖y‖ ^ 2
  have hhtilde_U : IsC11On U htilde := (hC11.add_half_mul_norm_sq hG ρ).mono hUG
  refine convexOn_of_locally_convexOn hU_open hU_conv (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact ((hhtilde_U.contDiffOn z hz).differentiableWithinAt one_ne_zero).differentiableAt
      (hU_open.mem_nhds hz)
  · exact convexOn_ball_add_half_mul_norm_sq hG hU_open hUG hC11 hρ hpos hz

/-- Local weak convexity from a generalized Hessian lower bound: if `U ⊆ G` is open and convex
and `Q + \rho I \succeq 0` for all `y ∈ U` and `Q ∈ \Hess(h; y)` with `\rho \ge 0`, then `h` is
`\rho`-weakly convex on `U`. -/
theorem isWeaklyConvexOn_of_generalizedHessian_bound {d : ℕ}
    {G U : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hUG : U ⊆ G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : ∀ y ∈ U, ∀ Q ∈ generalizedHessian h y,
      (Q + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    NonsmoothOptimization.IsWeaklyConvexOn ρ U h :=
  NonsmoothOptimization.isWeaklyConvexOn_iff.mpr
    (convexOn_add_half_mul_norm_sq hG hU_open hU_conv hUG hC11 hρ hpos)

end Papers.arxiv_2605_08491
