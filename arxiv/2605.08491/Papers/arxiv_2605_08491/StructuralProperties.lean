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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2605_08491.Mollification

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Convex.Hessian

/-!
# Basic Structural Properties of Generalized Hessian Nonconvexity Indices

Formalization of Section 5 ("Basic structural properties": Propositions 5.1, 5.2, 5.4, 5.5
and Theorem 5.7) of Marina Palaisti, *Local Nonconvexity Indices for \(C^{1,1}\) Functions via
Generalized Hessians* (`arXiv:2605.08491`).

## Main declarations

* Subsection 5.1 (Reduction to the smooth case): `lowerLoc_eq_smoothLoc_of_contDiffAt`,
  `upperLoc_eq_smoothLoc_of_contDiffAt`, `lowerNloc_eq_smoothNloc_of_contDiffAt`,
  `upperNloc_eq_smoothNloc_of_contDiffAt`, `lowerNloc_eq_zero_of_contDiffAt_hessian_eq_zero`, and
  `upperNloc_eq_zero_of_contDiffAt_hessian_eq_zero`.
* Subsection 5.2 (Convex `C^{1,1}` functions): `posSemidef_of_mem_generalizedHessian_of_convexOn`,
  `lowerLoc_eq_zero_of_convexOn`, `upperLoc_eq_zero_of_convexOn`, `lowerNloc_eq_zero_of_convexOn`,
  and `upperNloc_eq_zero_of_convexOn`.
* Subsection 5.3 (Orthogonal invariance): `lowerLoc_comp_orthMap`, `upperLoc_comp_orthMap`,
  `lowerNloc_comp_orthMap`, `upperNloc_comp_orthMap`, `lowerConv_comp_orthMap`, and
  `upperConv_comp_orthMap`.
* Subsection 5.4 (Subadditivity under sums): `upperLoc_add_le`.
* Subsection 5.5 (Upper semicontinuity): `upperSemicontinuousAt_upperLoc` and
  `upperSemicontinuousOn_upperLoc`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2605.08491`:
* Subsection 5.1 (`\label{prop:smooth-reduction}`): `lowerLoc_eq_smoothLoc_of_contDiffAt`,
  `upperLoc_eq_smoothLoc_of_contDiffAt`, `lowerNloc_eq_smoothNloc_of_contDiffAt`,
  `upperNloc_eq_smoothNloc_of_contDiffAt`, `lowerNloc_eq_zero_of_contDiffAt_hessian_eq_zero`,
  `upperNloc_eq_zero_of_contDiffAt_hessian_eq_zero`.
* Subsection 5.2 (`\label{prop:convex}`): `posSemidef_of_mem_generalizedHessian_of_convexOn`,
  `lowerLoc_eq_zero_of_convexOn`, `upperLoc_eq_zero_of_convexOn`, `lowerNloc_eq_zero_of_convexOn`,
  `upperNloc_eq_zero_of_convexOn`.
* Subsection 5.3 (`\label{prop:orthogonal}`): `lowerLoc_comp_orthMap`, `upperLoc_comp_orthMap`,
  `lowerNloc_comp_orthMap`, `upperNloc_comp_orthMap`, `lowerConv_comp_orthMap`,
  `upperConv_comp_orthMap`.
* Subsection 5.4 (`\label{prop:sum}`): `upperLoc_add_le`.
* Subsection 5.5 (`\label{thm:usc}`): `upperSemicontinuousAt_upperLoc`,
  `upperSemicontinuousOn_upperLoc`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2605_08491

/-! ### Subsection 5.1: Reduction to the Smooth Case -/

/-- At a `C²` point `x`, `lowerLoc h x` coincides with `smoothLoc h x`. -/
theorem lowerLoc_eq_smoothLoc_of_contDiffAt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ContDiffAt ℝ 2 h x) :
    lowerLoc h x = smoothLoc h x := by
  rw [lowerLoc_def, generalizedHessian_eq_singleton_of_contDiffAt hx,
    Set.image_singleton, csInf_singleton, smoothLoc_def]

/-- At a `C²` point `x`, `upperLoc h x` coincides with `smoothLoc h x`. -/
theorem upperLoc_eq_smoothLoc_of_contDiffAt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ContDiffAt ℝ 2 h x) :
    upperLoc h x = smoothLoc h x := by
  rw [upperLoc_def, generalizedHessian_eq_singleton_of_contDiffAt hx,
    Set.image_singleton, csSup_singleton, smoothLoc_def]

/-- At a `C²` point `x`, `lowerNloc h x` coincides with `smoothNloc h x`. -/
theorem lowerNloc_eq_smoothNloc_of_contDiffAt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ContDiffAt ℝ 2 h x) :
    lowerNloc h x = smoothNloc h x := by
  by_cases h0 : hessianMatrix h x = 0
  · have hsub : generalizedHessian h x ⊆ {0} := by
      rw [generalizedHessian_eq_singleton_of_contDiffAt hx, h0]
    rw [lowerNloc_eq_zero_of_subset_singleton hsub, smoothNloc_eq_zero_of_hessian_eq_zero h0]
  · have hdiff : generalizedHessian h x \ {0} = {hessianMatrix h x} := by
      rw [generalizedHessian_eq_singleton_of_contDiffAt hx,
        Set.sdiff_singleton_eq_self (by simpa [eq_comm] using h0)]
    rw [lowerNloc_def, hdiff, ite_eq_left_of_eq_true _ _ (eq_true (Set.singleton_nonempty _)),
      Set.image_singleton, csInf_singleton, smoothNloc_eq_div_of_hessian_ne_zero h0,
      smoothLoc_def]

/-- At a `C²` point `x`, `upperNloc h x` coincides with `smoothNloc h x`. -/
theorem upperNloc_eq_smoothNloc_of_contDiffAt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ContDiffAt ℝ 2 h x) :
    upperNloc h x = smoothNloc h x := by
  by_cases h0 : hessianMatrix h x = 0
  · have hsub : generalizedHessian h x ⊆ {0} := by
      rw [generalizedHessian_eq_singleton_of_contDiffAt hx, h0]
    rw [upperNloc_eq_zero_of_subset_singleton hsub, smoothNloc_eq_zero_of_hessian_eq_zero h0]
  · have hdiff : generalizedHessian h x \ {0} = {hessianMatrix h x} := by
      rw [generalizedHessian_eq_singleton_of_contDiffAt hx,
        Set.sdiff_singleton_eq_self (by simpa [eq_comm] using h0)]
    rw [upperNloc_def, hdiff, ite_eq_left_of_eq_true _ _ (eq_true (Set.singleton_nonempty _)),
      Set.image_singleton, csSup_singleton, smoothNloc_eq_div_of_hessian_ne_zero h0,
      smoothLoc_def]

/-- At a `C²` point `x` with `hessianMatrix h x = 0`, `lowerNloc h x = 0`. -/
theorem lowerNloc_eq_zero_of_contDiffAt_hessian_eq_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ContDiffAt ℝ 2 h x) (h0 : hessianMatrix h x = 0) :
    lowerNloc h x = 0 := by
  rw [lowerNloc_eq_smoothNloc_of_contDiffAt hx, smoothNloc_eq_zero_of_hessian_eq_zero h0]

/-- At a `C²` point `x` with `hessianMatrix h x = 0`, `upperNloc h x = 0`. -/
theorem upperNloc_eq_zero_of_contDiffAt_hessian_eq_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ContDiffAt ℝ 2 h x) (h0 : hessianMatrix h x = 0) :
    upperNloc h x = 0 := by
  rw [upperNloc_eq_smoothNloc_of_contDiffAt hx, smoothNloc_eq_zero_of_hessian_eq_zero h0]

/-! ### Subsection 5.2: Convex `C^{1,1}` Functions -/

private lemma posSemidef_hessianMatrix_of_convexOn {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) (hconv : ConvexOn ℝ G h)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ G)
    (hgrad : DifferentiableAt ℝ (gradient h) y) :
    (hessianMatrix h y).PosSemidef := by
  have hev_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    eventually_of_mem (hG.mem_nhds hy) fun z hz ↦
      ((hC11.contDiffOn z hz).differentiableWithinAt one_ne_zero).differentiableAt
        (hG.mem_nhds hz)
  have hherm : (hessianMatrix h y).IsHermitian :=
    isHermitian_hessianMatrix hev_diff hgrad
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient (hG.mem_nhds hy) hev_diff
    hgrad.hasFDerivAt
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw_eq : star v ⬝ᵥ (hessianMatrix h y *ᵥ v) =
      ⟪w, fderiv ℝ (gradient h) y w⟫_ℝ := by
    have hmul : (fderiv ℝ (gradient h) y w).ofLp = hessianMatrix h y *ᵥ v := by
      conv_lhs =>
        rw [← (VariationalAnalysis.euclideanCLMToMatrix d d).symm_apply_apply
          (fderiv ℝ (gradient h) y)]
      rw [← hessianMatrix_def, VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, hmul, dotProduct_comm]
  rw [hw_eq]
  exact hpos.inner_nonneg_right w

/-- Every generalized Hessian matrix of a convex `C^{1,1}_{loc}` function on an open set `G` at
`x ∈ G` is positive semidefinite. -/
theorem posSemidef_of_mem_generalizedHessian_of_convexOn {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) (hconv : ConvexOn ℝ G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    ∀ Q ∈ generalizedHessian h x, Q.PosSemidef := by
  rw [generalizedHessian_eq_convexHull hG hC11 hx]
  have hconv_psd : Convex ℝ {Q : Matrix (Fin d) (Fin d) ℝ | Q.PosSemidef} :=
    fun A hA B hB a b ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
  refine convexHull_min (fun Q₀ hQ₀ ↦ ?_) hconv_psd
  obtain ⟨u, hux, hud, huf⟩ := mem_limitingHessian_iff.mp hQ₀
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_mem_limitingHessian hG hC11 hx hQ₀) fun v ↦ ?_
  have hcont : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    fun_prop
  refine ge_of_tendsto ((hcont.tendsto Q₀).comp huf) ?_
  filter_upwards [hux (hG.mem_nhds hx)] with k hk
  exact (posSemidef_hessianMatrix_of_convexOn hG hC11 hconv hk (hud k)).dotProduct_mulVec_nonneg v

/-- For a convex `C^{1,1}_{loc}` function on an open set `G`, `lowerLoc h x = 0` at every `x ∈ G`.
-/
theorem lowerLoc_eq_zero_of_convexOn {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) (hconv : ConvexOn ℝ G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    lowerLoc h x = 0 := by
  obtain ⟨Q, hQ⟩ := nonempty_generalizedHessian hG hC11 hx
  have hle := lowerLoc_le_of_mem hG hC11 hx hQ
  rw [spectralNonconvexity_eq_zero_of_posSemidef
    (posSemidef_of_mem_generalizedHessian_of_convexOn hG hC11 hconv hx Q hQ)] at hle
  exact le_antisymm hle (nonneg_lowerLoc h x)

/-- For a convex `C^{1,1}_{loc}` function on an open set `G`, `upperLoc h x = 0` at every `x ∈ G`.
-/
theorem upperLoc_eq_zero_of_convexOn {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) (hconv : ConvexOn ℝ G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    upperLoc h x = 0 := by
  refine le_antisymm ?_ (nonneg_upperLoc h x)
  rw [upperLoc_def]
  refine csSup_le ((nonempty_generalizedHessian hG hC11 hx).image spectralNonconvexity) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact (spectralNonconvexity_eq_zero_of_posSemidef
    (posSemidef_of_mem_generalizedHessian_of_convexOn hG hC11 hconv hx Q hQ)).le

/-- For a convex `C^{1,1}_{loc}` function on an open set `G`, `lowerNloc h x = 0` at every `x ∈ G`.
-/
theorem lowerNloc_eq_zero_of_convexOn {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) (hconv : ConvexOn ℝ G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    lowerNloc h x = 0 := by
  by_cases hne : (generalizedHessian h x \ {0}).Nonempty
  · rw [lowerNloc_def, ite_eq_left_of_eq_true _ _ (eq_true hne)]
    obtain ⟨Q, hQ⟩ := hne
    have h0 : spectralNonconvexity Q / Q.traceNorm = 0 := by
      rw [spectralNonconvexity_eq_zero_of_posSemidef
        (posSemidef_of_mem_generalizedHessian_of_convexOn hG hC11 hconv hx Q hQ.1), zero_div]
    refine le_antisymm
      (csInf_le ⟨0, by
        rintro _ ⟨M, -, rfl⟩
        exact div_nonneg (spectralNonconvexity_nonneg M) (Matrix.traceNorm_nonneg M)⟩
        ⟨Q, hQ, h0⟩)
      (Real.sInf_nonneg fun r hr ↦ by
        rcases hr with ⟨M, -, rfl⟩
        exact div_nonneg (spectralNonconvexity_nonneg M) (Matrix.traceNorm_nonneg M))
  · rw [lowerNloc_def, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- For a convex `C^{1,1}_{loc}` function on an open set `G`, `upperNloc h x = 0` at every `x ∈ G`.
-/
theorem upperNloc_eq_zero_of_convexOn {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) (hconv : ConvexOn ℝ G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    upperNloc h x = 0 := by
  by_cases hne : (generalizedHessian h x \ {0}).Nonempty
  · rw [upperNloc_def, ite_eq_left_of_eq_true _ _ (eq_true hne)]
    refine le_antisymm (csSup_le (hne.image _) ?_)
      (Real.sSup_nonneg fun r hr ↦ by
        rcases hr with ⟨M, -, rfl⟩
        exact div_nonneg (spectralNonconvexity_nonneg M) (Matrix.traceNorm_nonneg M))
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    rw [spectralNonconvexity_eq_zero_of_posSemidef
      (posSemidef_of_mem_generalizedHessian_of_convexOn hG hC11 hconv hx Q hQ.1), zero_div]
  · rw [upperNloc_def, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-! ### Subsection 5.3: Orthogonal Invariance -/

private lemma orthConj_eq_zero_iff {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ) = 0 ↔ Q = 0 := by
  let Um : Matrix (Fin d) (Fin d) ℝ := U
  have hU1 : Um * Umᵀ = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  constructor
  · intro h0
    calc Q = (Um * Umᵀ) * Q * (Um * Umᵀ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = Um * (Umᵀ * Q * Um) * Umᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    rw [Matrix.mul_zero, Matrix.zero_mul]

private lemma traceNorm_orthConj {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ)).traceNorm =
      Q.traceNorm := by
  let Um : Matrix (Fin d) (Fin d) ℝ := U
  have hU_star :
      Umᵀ = ((star U : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
    simp [Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  change (Umᵀ * Q * Um).traceNorm = Q.traceNorm
  rw [hU_star, Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul]

private lemma image_spectralNonconvexity_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    spectralNonconvexity '' generalizedHessian (fun w ↦ h (orthMap U w)) z =
      spectralNonconvexity '' generalizedHessian h (orthMap U z) := by
  rw [generalizedHessian_comp_orthMap]
  ext r
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q, hQ, (spectralNonconvexity_orth_conj U
      (isHermitian_of_mem_generalizedHessian hG hC11 hz hQ)).symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q, hQ, spectralNonconvexity_orth_conj U
      (isHermitian_of_mem_generalizedHessian hG hC11 hz hQ)⟩

private lemma image_normalized_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    (fun Q ↦ spectralNonconvexity Q / Q.traceNorm) ''
        (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}) =
      (fun Q ↦ spectralNonconvexity Q / Q.traceNorm) ''
        (generalizedHessian h (orthMap U z) \ {0}) := by
  rw [generalizedHessian_comp_orthMap]
  ext r
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨M, ⟨⟨Q, hQ, rfl⟩, hM0⟩, rfl⟩
    refine ⟨Q, ⟨hQ, fun hQ0 ↦ hM0 ((orthConj_eq_zero_iff U Q).mpr hQ0)⟩, ?_⟩
    rw [spectralNonconvexity_orth_conj U (isHermitian_of_mem_generalizedHessian hG hC11 hz hQ),
      traceNorm_orthConj]
  · rintro ⟨Q, ⟨hQ, hQ0⟩, rfl⟩
    refine ⟨(U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ),
      ⟨⟨Q, hQ, rfl⟩, fun hM0 ↦ hQ0 ((orthConj_eq_zero_iff U Q).mp hM0)⟩, ?_⟩
    rw [spectralNonconvexity_orth_conj U (isHermitian_of_mem_generalizedHessian hG hC11 hz hQ),
      traceNorm_orthConj]

/-- Orthogonal invariance of the lower local nonconvexity index:
`\underline{\LOC}(h \circ U; z) = \underline{\LOC}(h; Uz)`. -/
theorem lowerLoc_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    lowerLoc (fun w ↦ h (orthMap U w)) z = lowerLoc h (orthMap U z) := by
  rw [lowerLoc_def, lowerLoc_def, image_spectralNonconvexity_comp_orthMap hG hC11 U hz]

/-- Orthogonal invariance of the upper local nonconvexity index:
`\overline{\LOC}(h \circ U; z) = \overline{\LOC}(h; Uz)`. -/
theorem upperLoc_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    upperLoc (fun w ↦ h (orthMap U w)) z = upperLoc h (orthMap U z) := by
  rw [upperLoc_def, upperLoc_def, image_spectralNonconvexity_comp_orthMap hG hC11 U hz]

/-- Orthogonal invariance of the normalized lower local nonconvexity index:
`\underline{\NLOC}(h \circ U; z) = \underline{\NLOC}(h; Uz)`. -/
theorem lowerNloc_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    lowerNloc (fun w ↦ h (orthMap U w)) z = lowerNloc h (orthMap U z) := by
  have hne_iff :
      (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}).Nonempty ↔
        (generalizedHessian h (orthMap U z) \ {0}).Nonempty := by
    rw [← Set.image_nonempty (f := fun Q ↦ spectralNonconvexity Q / Q.traceNorm),
      ← Set.image_nonempty (f := fun Q ↦ spectralNonconvexity Q / Q.traceNorm),
      image_normalized_comp_orthMap hG hC11 U hz]
  by_cases h2 : (generalizedHessian h (orthMap U z) \ {0}).Nonempty
  · have h1 : (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}).Nonempty := hne_iff.mpr h2
    rw [lowerNloc_def, lowerNloc_def, ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), image_normalized_comp_orthMap hG hC11 U hz]
  · have h1 : ¬ (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}).Nonempty :=
      fun h ↦ h2 (hne_iff.mp h)
    rw [lowerNloc_def, lowerNloc_def, ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Orthogonal invariance of the normalized upper local nonconvexity index:
`\overline{\NLOC}(h \circ U; z) = \overline{\NLOC}(h; Uz)`. -/
theorem upperNloc_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    upperNloc (fun w ↦ h (orthMap U w)) z = upperNloc h (orthMap U z) := by
  have hne_iff :
      (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}).Nonempty ↔
        (generalizedHessian h (orthMap U z) \ {0}).Nonempty := by
    rw [← Set.image_nonempty (f := fun Q ↦ spectralNonconvexity Q / Q.traceNorm),
      ← Set.image_nonempty (f := fun Q ↦ spectralNonconvexity Q / Q.traceNorm),
      image_normalized_comp_orthMap hG hC11 U hz]
  by_cases h2 : (generalizedHessian h (orthMap U z) \ {0}).Nonempty
  · have h1 : (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}).Nonempty := hne_iff.mpr h2
    rw [upperNloc_def, upperNloc_def, ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), image_normalized_comp_orthMap hG hC11 U hz]
  · have h1 : ¬ (generalizedHessian (fun w ↦ h (orthMap U w)) z \ {0}).Nonempty :=
      fun h ↦ h2 (hne_iff.mp h)
    rw [upperNloc_def, upperNloc_def, ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Orthogonal invariance of the normalized lower local convexity index:
`\underline{\CONV}(h \circ U; z) = \underline{\CONV}(h; Uz)`. -/
theorem lowerConv_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    lowerConv (fun w ↦ h (orthMap U w)) z = lowerConv h (orthMap U z) := by
  rw [lowerConv_def, lowerConv_def, upperNloc_comp_orthMap hG hC11 U hz]

/-- Orthogonal invariance of the normalized upper local convexity index:
`\overline{\CONV}(h \circ U; z) = \overline{\CONV}(h; Uz)`. -/
theorem upperConv_comp_orthMap {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : orthMap U z ∈ G) :
    upperConv (fun w ↦ h (orthMap U w)) z = upperConv h (orthMap U z) := by
  rw [upperConv_def, upperConv_def, lowerNloc_comp_orthMap hG hC11 U hz]

/-! ### Subsection 5.4: Subadditivity Under Sums -/

/-- Subadditivity of `upperLoc` under sums of `C^{1,1}_{loc}` functions on an open set `G`:
`\overline{\LOC}(h_1 + h_2; x) \le \overline{\LOC}(h_1; x) + \overline{\LOC}(h_2; x)`. -/
theorem upperLoc_add_le {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hh₁ : IsC11On G h₁) (hh₂ : IsC11On G h₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    upperLoc (h₁ + h₂) x ≤ upperLoc h₁ x + upperLoc h₂ x := by
  have hh₁₂ : IsC11On G (h₁ + h₂) := hh₁.add hh₂ hG
  rw [upperLoc_def]
  refine csSup_le ((nonempty_generalizedHessian hG hh₁₂ hx).image spectralNonconvexity) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ :=
    Set.mem_add.mp (generalizedHessian_add_subset hG hh₁ hh₂ hx hQ)
  have hle := spectralNonconvexity_add_le
    (isHermitian_of_mem_generalizedHessian hG hh₁ hx hQ₁)
    (isHermitian_of_mem_generalizedHessian hG hh₂ hx hQ₂)
  exact hle.trans (add_le_add
    (le_upperLoc_of_mem hG hh₁ hx hQ₁)
    (le_upperLoc_of_mem hG hh₂ hx hQ₂))

/-! ### Subsection 5.5: Upper Semicontinuity -/

private lemma tendsto_of_mem_ball_inv_add_one {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k : ℕ, u k ∈ Metric.ball x ((k : ℝ) + 1)⁻¹) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) η hη
  refine ⟨N, fun k hk ↦ (Metric.mem_ball.mp (hu k)).trans ?_⟩
  have hN' := hN k hk
  have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  rwa [Real.dist_eq, sub_zero, one_div, abs_of_pos hpos] at hN'

/-- Upper semicontinuity of `upperLoc h` at every point `x ∈ G` when `h` is `C^{1,1}_{loc}` on
an open set `G`. -/
theorem upperSemicontinuousAt_upperLoc {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    UpperSemicontinuousAt (upperLoc h) x := by
  rw [upperSemicontinuousAt_iff_frequently]
  intro y hy_freq
  obtain ⟨K, U, hU, hlip⟩ := hC11.locallyLipschitzOn_gradient hx
  rw [hG.nhdsWithin_eq hx] at hU
  let V := G ∩ interior U
  have hV_open : IsOpen V := hG.inter isOpen_interior
  have hxV : x ∈ V := ⟨hx, mem_interior_iff_mem_nhds.mpr hU⟩
  have hex : ∀ k : ℕ,
      ∃ x' : EuclideanSpace ℝ (Fin d),
        y ≤ upperLoc h x' ∧ x' ∈ V ∩ Metric.ball x ((k : ℝ) + 1)⁻¹ := fun k ↦
    (hy_freq.and_eventually
      ((hV_open.inter Metric.isOpen_ball).mem_nhds
        ⟨hxV, Metric.mem_ball_self (by positivity)⟩)).exists
  choose xSeq hx_ge hx_mem using hex
  have hx_lim : Tendsto xSeq atTop (𝓝 x) :=
    tendsto_of_mem_ball_inv_add_one fun k ↦ (hx_mem k).2
  have hx_G : ∀ k, xSeq k ∈ G := fun k ↦ (hx_mem k).1.1
  have hx_U : ∀ k, U ∈ 𝓝 (xSeq k) :=
    fun k ↦ mem_interior_iff_mem_nhds.mp (hx_mem k).1.2
  choose QSeq hQ_mem hQ_eq using
    fun k ↦ mem_locInterval_iff.mp (upperLoc_mem_locInterval hG hC11 (hx_G k))
  let e := VariationalAnalysis.euclideanCLMToMatrix d d
  have hM_ex : ∀ k, ∃ M ∈ VariationalAnalysis.clarkeJacobian (gradient h) (xSeq k),
      e M = QSeq k := fun k ↦ by
    have hmem := hQ_mem k
    rwa [generalizedHessian_eq_image_clarkeJacobian hG hC11 (hx_G k)] at hmem
  choose MSeq hM_mem hM_eq using hM_ex
  have hM_bd : ∀ k,
      MSeq k ∈ Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (K : ℝ) :=
    fun k ↦ mem_closedBall_zero_iff.mpr
      (VariationalAnalysis.norm_le_of_mem_clarkeJacobian (hx_U k) hlip (hM_mem k))
  obtain ⟨M, -, φ, hφ_mono, hM_lim⟩ :=
    (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (K : ℝ)).tendsto_subseq
      hM_bd
  have hM_clarke : M ∈ VariationalAnalysis.clarkeJacobian (gradient h) x :=
    VariationalAnalysis.mem_clarkeJacobian_of_tendsto hU hlip
      (hx_lim.comp hφ_mono.tendsto_atTop) (fun k ↦ hM_mem (φ k)) hM_lim
  have heM_mem : e M ∈ generalizedHessian h x := by
    rw [generalizedHessian_eq_image_clarkeJacobian hG hC11 hx]
    exact ⟨M, hM_clarke, rfl⟩
  have hQ_lim : Tendsto (fun k ↦ QSeq (φ k)) atTop (𝓝 (e M)) := by
    have hcont : Continuous (e.toContinuousLinearEquiv) :=
      e.toContinuousLinearEquiv.continuous
    exact ((hcont.tendsto M).comp hM_lim).congr fun k ↦ hM_eq (φ k)
  have hQ_herm : ∀ k, (QSeq (φ k)).IsHermitian :=
    fun k ↦ isHermitian_of_mem_generalizedHessian hG hC11 (hx_G (φ k)) (hQ_mem (φ k))
  have heM_herm : (e M).IsHermitian :=
    isHermitian_of_mem_generalizedHessian hG hC11 hx heM_mem
  have hspec_lim :
      Tendsto (fun k ↦ spectralNonconvexity (QSeq (φ k))) atTop
        (𝓝 (spectralNonconvexity (e M))) :=
    (continuousOn_spectralNonconvexity (e M) heM_herm).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hQ_lim, .of_forall hQ_herm⟩)
  have hy_le : y ≤ spectralNonconvexity (e M) :=
    ge_of_tendsto hspec_lim (.of_forall fun k ↦ (hx_ge (φ k)).trans_eq (hQ_eq (φ k)).symm)
  exact hy_le.trans (le_upperLoc_of_mem hG hC11 hx heM_mem)

/-- Upper semicontinuity of `upperLoc h` on an open set `G` when `h` is `C^{1,1}_{loc}` on `G`.
-/
theorem upperSemicontinuousOn_upperLoc {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) :
    UpperSemicontinuousOn (upperLoc h) G :=
  fun _ hx ↦ (upperSemicontinuousAt_upperLoc hG hC11 hx).upperSemicontinuousWithinAt G

end Papers.arxiv_2605_08491
