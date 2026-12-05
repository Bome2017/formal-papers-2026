module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# LC and CC Construction Modules and Discrete Stability Engine

This module formalizes the geometric primitive modules and discrete-time local stability and
instability theory for dynamic circle constructions in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_25169.lineNormalProj`, `Papers.arxiv_2608_25169.lineNormalVec`,
  `Papers.arxiv_2608_25169.linePointDist`, `Papers.arxiv_2608_25169.lineUnitNormal`:
  orthogonal normal vector, point-to-subspace distance, unit normal away from an affine subspace
  via `Submodule.starProjection`, one-dimensional signed-normal formulas, smoothness, and gradient.
* `Papers.arxiv_2608_25169.lcContactError`, `Papers.arxiv_2608_25169.lcCenterStep`,
  `Papers.arxiv_2608_25169.lcRadiusStep`, `Papers.arxiv_2608_25169.lcStep`:
  the Line–Circle (LC) module, bridge to `EuclideanGeometry.Sphere.IsTangent`, single-step error
  contraction `d' = q * d`, forward invariance, closed-form iterates, and asymptotic convergence
  to a tangent circle for `|q| < 1`.
* `Papers.arxiv_2608_25169.ccContactError`, `Papers.arxiv_2608_25169.ccUnitDir`,
  `Papers.arxiv_2608_25169.ccCenterLeftStep`, `Papers.arxiv_2608_25169.ccCenterRightStep`,
  `Papers.arxiv_2608_25169.ccRadiusLeftStep`, `Papers.arxiv_2608_25169.ccRadiusRightStep`,
  `Papers.arxiv_2608_25169.ccStep`:
  the Circle–Circle-circumscribed (CC) module, bridge to `EuclideanGeometry.Sphere.IsExtTangent`,
  single-step error contraction `d' = q * d`, forward invariance, closed-form iterates, and
  asymptotic convergence for `|q| < 1`.
* `Papers.arxiv_2608_25169.HasLocalGeometricConvergence`,
  `Papers.arxiv_2608_25169.IsLocallyAsymptoticallyStableFixedPt`,
  `Papers.arxiv_2608_25169.hasLocalGeometricConvergence_of_contDiffOn_norm_fderiv_lt_one`:
  local geometric convergence and local asymptotic stability for `C¹` contractions.
* `Papers.arxiv_2608_25169.symmMaxEigenvalue`, `Papers.arxiv_2608_25169.symmMinEigenvalue`,
  `Papers.arxiv_2608_25169.norm_id_sub_smul_toEuclideanLin_lt_one`,
  `Papers.arxiv_2608_25169.not_isLocallyAsymptoticallyStableFixedPt_of_symm_eigenvalue_gt_one`:
  Rayleigh quotient bounds, Euclidean operator norm contraction for `I - (1 - q) M`, and
  nonlinear Lyapunov instability when a symmetric linearization has an eigenvalue of modulus
  strictly greater than `1`.

## Source correspondence

* Section 1.4 (`malfatti_2026.tex`, lines 97–134): LC (Line–Circle) module definition, contact
  error contraction `d' = q d`, and geometric convergence `d_n = q^n d_0 → 0` for `|q| < 1`.
* Section 1.5 (`malfatti_2026.tex`, lines 136–182): CC (Circle–Circle-circumscribed) module
  definition, contact error contraction `d' = q d`, and geometric convergence `d_n = q^n d_0 → 0`
  for `|q| < 1`.
* Sections 2.1, 2.2, 3.3, and 3.4.2: gradient-descent linearization `I - (1 - q) M`, Rayleigh
  quotient eigenvalue bounds, `C¹` mean-value contraction, and instability of critical points
  whose linearized update has spectral radius strictly exceeding `1`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_25169

/-! ### Planar affine subspace normal vector, distance, and gradient -/

/-- Continuous linear projection of `EuclideanSpace ℝ (Fin 2)` onto `L.directionᗮ`. -/
noncomputable def lineNormalProj (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  L.directionᗮ.starProjection

theorem lineNormalProj_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    lineNormalProj L = L.directionᗮ.starProjection := by rfl

@[simp]
theorem lineNormalProj_mem_orthogonal (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : lineNormalProj L v ∈ L.directionᗮ := by
  exact Submodule.starProjection_apply_mem _ _

@[simp]
theorem lineNormalProj_eq_self_of_mem_orthogonal
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ L.directionᗮ) : lineNormalProj L v = v := by
  exact Submodule.starProjection_eq_self_iff.mpr hv

@[simp]
theorem lineNormalProj_eq_zero_of_mem_direction
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ L.direction) : lineNormalProj L v = 0 := by
  rw [lineNormalProj_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hv, sub_self]

theorem sub_lineNormalProj_mem_direction (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : v - lineNormalProj L v ∈ L.direction := by
  rw [lineNormalProj_def, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ _

theorem inner_lineNormalProj_left (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : ⟪lineNormalProj L u, v⟫ = ⟪u, lineNormalProj L v⟫ := by
  have hu : u - lineNormalProj L u ∈ L.direction := sub_lineNormalProj_mem_direction L u
  have hv : v - lineNormalProj L v ∈ L.direction := sub_lineNormalProj_mem_direction L v
  have h1 : ⟪lineNormalProj L u, v - lineNormalProj L v⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (lineNormalProj_mem_orthogonal L u) _ hv
  have h2 : ⟪u - lineNormalProj L u, lineNormalProj L v⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp (lineNormalProj_mem_orthogonal L v) _ hu
  calc
    ⟪lineNormalProj L u, v⟫
      = ⟪lineNormalProj L u, (v - lineNormalProj L v) + lineNormalProj L v⟫ := by
        rw [sub_add_cancel]
    _ = ⟪lineNormalProj L u, lineNormalProj L v⟫ := by rw [inner_add_right, h1, zero_add]
    _ = ⟪(u - lineNormalProj L u) + lineNormalProj L u, lineNormalProj L v⟫ := by
        rw [inner_add_left, h2, zero_add]
    _ = ⟪u, lineNormalProj L v⟫ := by rw [sub_add_cancel]

/-- Perpendicular displacement vector from a nonempty planar affine subspace `L` to `P`, equal to
`0` when `L` is empty. -/
noncomputable def lineNormalVec (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  @dite _ (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty (Classical.propDecidable _)
    (fun h ↦ lineNormalProj L (P - h.some)) (fun _ ↦ 0)

theorem lineNormalVec_eq_of_mem {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (P : EuclideanSpace ℝ (Fin 2)) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) :
    lineNormalVec L P = lineNormalProj L (P - q) := by
  unfold lineNormalVec
  split_ifs with h
  · have hmem : q - h.some ∈ L.direction := AffineSubspace.vsub_mem_direction hq h.some_mem
    have hsub : P - h.some = (P - q) + (q - h.some) := by abel
    rw [hsub, map_add, lineNormalProj_eq_zero_of_mem_direction hmem, add_zero]
  · exact absurd ⟨q, hq⟩ h

theorem lineNormalVec_of_not_nonempty {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (P : EuclideanSpace ℝ (Fin 2)) (hL : ¬(L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    lineNormalVec L P = 0 := by
  unfold lineNormalVec; exact dite_eq_right hL

theorem sub_lineNormalVec_mem {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    P - lineNormalVec L P ∈ L := by
  obtain ⟨q, hq⟩ := hL
  rw [lineNormalVec_eq_of_mem P hq]
  have hdir : (P - q) - lineNormalProj L (P - q) ∈ L.direction :=
    sub_lineNormalProj_mem_direction L (P - q)
  have heq : P - lineNormalProj L (P - q) = ((P - q) - lineNormalProj L (P - q)) +ᵥ q := by
    rw [vadd_eq_add]; abel
  rw [heq]
  exact AffineSubspace.vadd_mem_of_mem_direction hdir hq

@[simp]
theorem lineNormalVec_mem_orthogonal (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : lineNormalVec L P ∈ L.directionᗮ := by
  unfold lineNormalVec
  split_ifs with h
  · exact lineNormalProj_mem_orthogonal L _
  · exact Submodule.zero_mem _

theorem lineNormalVec_eq_zero_iff {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    lineNormalVec L P = 0 ↔ P ∈ L := by
  refine ⟨fun h0 ↦ ?_, fun hP ↦ ?_⟩
  · simpa [h0] using sub_lineNormalVec_mem (P := P) hL
  · rw [lineNormalVec_eq_of_mem P hP, sub_self, map_zero]

theorem norm_lineNormalVec_eq_infDist {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (P : EuclideanSpace ℝ (Fin 2)) (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ‖lineNormalVec L P‖ = Metric.infDist P (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  set Q := P - lineNormalVec L P
  have hQ : Q ∈ L := sub_lineNormalVec_mem hL
  have hPQ : dist P Q = ‖lineNormalVec L P‖ := by simp [Q]
  apply le_antisymm
  · refine (Metric.le_infDist hL).mpr fun x hx ↦ ?_
    have hQx : Q - x ∈ L.direction := AffineSubspace.vsub_mem_direction hQ hx
    have horth : ⟪lineNormalVec L P, Q - x⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (lineNormalVec_mem_orthogonal L P) _ hQx
    have hsplit : P - x = lineNormalVec L P + (Q - x) := by dsimp only [Q]; abel
    have hsq : ‖lineNormalVec L P‖ ^ 2 ≤ dist P x ^ 2 := by
      rw [dist_eq_norm, hsplit, norm_add_sq_real, horth]
      nlinarith [sq_nonneg ‖Q - x‖]
    exact le_of_sq_le_sq hsq dist_nonneg
  · rw [← hPQ]
    exact Metric.infDist_le_dist_of_mem hQ

/-- Euclidean distance from `P` to `L`, defined as `‖lineNormalVec L P‖`. -/
noncomputable def linePointDist (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖lineNormalVec L P‖

theorem linePointDist_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : linePointDist L P = ‖lineNormalVec L P‖ := by rfl

@[simp]
theorem linePointDist_nonneg (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : 0 ≤ linePointDist L P := by exact norm_nonneg _

theorem linePointDist_eq_infDist {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (P : EuclideanSpace ℝ (Fin 2)) (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    linePointDist L P = Metric.infDist P (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact norm_lineNormalVec_eq_infDist P hL

theorem linePointDist_eq_zero_iff {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    linePointDist L P = 0 ↔ P ∈ L := by
  rw [linePointDist_def, norm_eq_zero, lineNormalVec_eq_zero_iff hL]

theorem linePointDist_pos_iff {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    0 < linePointDist L P ↔ P ∉ L := by
  rw [linePointDist_def, norm_pos_iff, ne_eq, lineNormalVec_eq_zero_iff hL]

/-- Unit normal vector to `L` pointing from `L` toward `P` (`0` when `P ∈ L` or `L = ∅`). -/
noncomputable def lineUnitNormal (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize (lineNormalVec L P)

theorem lineUnitNormal_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) :
    lineUnitNormal L P = NormedSpace.normalize (lineNormalVec L P) := by rfl

@[simp]
theorem linePointDist_smul_lineUnitNormal (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) :
    linePointDist L P • lineUnitNormal L P = lineNormalVec L P := by
  exact NormedSpace.norm_smul_normalize _

@[simp]
theorem lineUnitNormal_mem_orthogonal (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) : lineUnitNormal L P ∈ L.directionᗮ := by
  exact Submodule.smul_mem _ _ (lineNormalVec_mem_orthogonal L P)

theorem norm_lineUnitNormal {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hP : P ∉ L) : ‖lineUnitNormal L P‖ = 1 := by
  exact NormedSpace.norm_normalize ((lineNormalVec_eq_zero_iff hL).not.mpr hP)

/-- On a 1D line `L` with unit normal `u ∈ L.directionᗮ` and `q ∈ L`,
`lineNormalVec L P = ⟪u, P - q⟫ • u`. -/
theorem lineNormalVec_eq_inner_smul {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) (hu_norm : ‖u‖ = 1)
    (hu_orth : u ∈ L.directionᗮ) (hdim : Module.finrank ℝ L.direction = 1) :
    lineNormalVec L P = ⟪u, P - q⟫ • u := by
  have htot := Submodule.finrank_add_finrank_orthogonal L.direction
  rw [finrank_euclideanSpace_fin, hdim] at htot
  have horth_dim : Module.finrank ℝ L.directionᗮ = 1 := by omega
  have hu_ne : (⟨u, hu_orth⟩ : L.directionᗮ) ≠ 0 := by
    intro h0
    have : ‖u‖ = 0 := by
      simpa using congrArg (fun x : L.directionᗮ ↦ ‖(x : EuclideanSpace ℝ (Fin 2))‖) h0
    linarith
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' ⟨u, hu_orth⟩ hu_ne).mp horth_dim
      ⟨lineNormalVec L P, lineNormalVec_mem_orthogonal L P⟩
  have hvec : lineNormalVec L P = c • u := (congrArg Subtype.val hc).symm
  have hdir : (P - lineNormalVec L P) - q ∈ L.direction :=
    AffineSubspace.vsub_mem_direction (sub_lineNormalVec_mem ⟨q, hq⟩) hq
  have horth_Pq : ⟪u, (P - lineNormalVec L P) - q⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hu_orth _ hdir
  have hsplit : P - q = ((P - lineNormalVec L P) - q) + lineNormalVec L P := by abel
  have hinner : ⟪u, P - q⟫ = c := by
    rw [hsplit, inner_add_right, horth_Pq, zero_add, hvec, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm]
    ring
  rw [hinner, hvec]

/-- On a 1D line `L` with unit normal `u ∈ L.directionᗮ` and `q ∈ L`,
`linePointDist L P = |⟪u, P - q⟫|`. -/
theorem linePointDist_eq_abs_inner {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) (hu_norm : ‖u‖ = 1)
    (hu_orth : u ∈ L.directionᗮ) (hdim : Module.finrank ℝ L.direction = 1) :
    linePointDist L P = |⟪u, P - q⟫| := by
  rw [linePointDist_def, lineNormalVec_eq_inner_smul hq hu_norm hu_orth hdim,
    norm_smul, Real.norm_eq_abs, hu_norm, mul_one]

theorem linePointDist_eq_inner_of_pos {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) (hu_norm : ‖u‖ = 1)
    (hu_orth : u ∈ L.directionᗮ) (hdim : Module.finrank ℝ L.direction = 1)
    (hpos : 0 < ⟪u, P - q⟫) : linePointDist L P = ⟪u, P - q⟫ := by
  rw [linePointDist_eq_abs_inner hq hu_norm hu_orth hdim, abs_of_pos hpos]

theorem lineUnitNormal_eq_of_inner_pos {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) (hu_norm : ‖u‖ = 1)
    (hu_orth : u ∈ L.directionᗮ) (hdim : Module.finrank ℝ L.direction = 1)
    (hpos : 0 < ⟪u, P - q⟫) : lineUnitNormal L P = u := by
  rw [lineUnitNormal_def, lineNormalVec_eq_inner_smul hq hu_norm hu_orth hdim,
    NormedSpace.normalize_smul_of_pos hpos, NormedSpace.normalize_eq_self_of_norm_eq_one hu_norm]

theorem linePointDist_eq_neg_inner_of_neg {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) (hu_norm : ‖u‖ = 1)
    (hu_orth : u ∈ L.directionᗮ) (hdim : Module.finrank ℝ L.direction = 1)
    (hneg : ⟪u, P - q⟫ < 0) : linePointDist L P = -⟪u, P - q⟫ := by
  rw [linePointDist_eq_abs_inner hq hu_norm hu_orth hdim, abs_of_neg hneg]

theorem lineUnitNormal_eq_neg_of_inner_neg {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L) (hu_norm : ‖u‖ = 1)
    (hu_orth : u ∈ L.directionᗮ) (hdim : Module.finrank ℝ L.direction = 1)
    (hneg : ⟪u, P - q⟫ < 0) : lineUnitNormal L P = -u := by
  rw [lineUnitNormal_def, lineNormalVec_eq_inner_smul hq hu_norm hu_orth hdim,
    NormedSpace.normalize_smul_of_neg hneg, NormedSpace.normalize_eq_self_of_norm_eq_one hu_norm]

private theorem hasGradientAt_norm_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ ‖y‖) (NormedSpace.normalize x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hcomp : HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg x)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    NormedSpace.normalize, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnx]

theorem contDiff_lineNormalVec {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ContDiff ℝ (⊤ : ℕ∞) (lineNormalVec L) := by
  obtain ⟨q, hq⟩ := hL
  have heq : lineNormalVec L = fun x ↦ lineNormalProj L (x - q) :=
    funext fun x ↦ lineNormalVec_eq_of_mem x hq
  rw [heq]
  exact (lineNormalProj L).contDiff.comp (contDiff_id.sub contDiff_const)

theorem hasFDerivAt_lineNormalVec {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (P : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (lineNormalVec L) (lineNormalProj L) P := by
  obtain ⟨q, hq⟩ := hL
  have heq : lineNormalVec L = fun x ↦ lineNormalProj L (x - q) :=
    funext fun x ↦ lineNormalVec_eq_of_mem x hq
  rw [heq]
  have hcomp := (lineNormalProj L).hasFDerivAt.comp P ((hasFDerivAt_id P).sub_const q)
  exact hcomp.congr_fderiv (by ext v; simp)

/-- Away from `L`, `linePointDist L` is smooth (`C^∞`). -/
theorem contDiffAt_linePointDist {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hP : P ∉ L) : ContDiffAt ℝ (⊤ : ℕ∞) (linePointDist L) P := by
  exact (contDiff_lineNormalVec hL).contDiffAt.norm ℝ ((lineNormalVec_eq_zero_iff hL).not.mpr hP)

/-- Away from `L`, `lineUnitNormal L` is smooth (`C^∞`). -/
theorem contDiffAt_lineUnitNormal {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hP : P ∉ L) : ContDiffAt ℝ (⊤ : ℕ∞) (lineUnitNormal L) P := by
  have heq : lineUnitNormal L = fun x ↦ (linePointDist L x)⁻¹ • lineNormalVec L x := by
    ext x; rfl
  rw [heq]
  exact ((contDiffAt_linePointDist hL hP).inv
    ((linePointDist_eq_zero_iff hL).not.mpr hP)).smul (contDiff_lineNormalVec hL).contDiffAt

/-- Away from `L`, the Euclidean gradient of `linePointDist L` at `P` is `lineUnitNormal L P`. -/
theorem hasGradientAt_linePointDist {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hP : P ∉ L) : HasGradientAt (linePointDist L) (lineUnitNormal L P) P := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hne : lineNormalVec L P ≠ 0 := (lineNormalVec_eq_zero_iff hL).not.mpr hP
  have hcomp := (hasGradientAt_norm_of_ne_zero hne).hasFDerivAt.comp P
    (hasFDerivAt_lineNormalVec hL P)
  change HasFDerivAt ((fun y ↦ ‖y‖) ∘ lineNormalVec L) _ P
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    lineUnitNormal_def]
  rw [← lineUnitNormal_def, ← inner_lineNormalProj_left,
    lineNormalProj_eq_self_of_mem_orthogonal (lineUnitNormal_mem_orthogonal L P)]

/-! ### Line–Circle (LC) module -/

/-- Signed contact error `r - linePointDist L P` between `L` and a circle `(P, r)`. -/
noncomputable def lcContactError (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  r - linePointDist L P

theorem lcContactError_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    lcContactError L P r = r - linePointDist L P := by rfl

/-- `Sphere.mk P r` is tangent to `L` iff `0 ≤ r` and `lcContactError L P r = 0`. -/
theorem sphere_isTangent_iff_lcContactError_eq_zero
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {P : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    (EuclideanGeometry.Sphere.mk P r).IsTangent L ↔ 0 ≤ r ∧ lcContactError L P r = 0 := by
  have : Nonempty L := Set.Nonempty.to_subtype hL
  rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent]
  simp only [lcContactError_def, linePointDist_eq_infDist P hL]
  refine ⟨fun h ↦ ⟨?_, by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩
  rw [← h]
  exact Metric.infDist_nonneg

/-- Single-step center update of the LC module with contraction parameter `q`. -/
noncomputable def lcCenterStep (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  P + ((1 - q) * lcContactError L P r / 2) • lineUnitNormal L P

theorem lcCenterStep_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    lcCenterStep L q P r = P + ((1 - q) * lcContactError L P r / 2) • lineUnitNormal L P := by
  rfl

/-- Single-step radius update of the LC module with contraction parameter `q`. -/
noncomputable def lcRadiusStep (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  r - (1 - q) * lcContactError L P r / 2

theorem lcRadiusStep_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    lcRadiusStep L q P r = r - (1 - q) * lcContactError L P r / 2 := by rfl

/-- Bundled LC module update map on `(center, radius)` pairs. -/
noncomputable def lcStep (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (c : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (lcCenterStep L q c.1 c.2, lcRadiusStep L q c.1 c.2)

theorem lcStep_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (c : EuclideanSpace ℝ (Fin 2) × ℝ) :
    lcStep L q c = (lcCenterStep L q c.1 c.2, lcRadiusStep L q c.1 c.2) := by rfl

@[simp]
theorem lcStep_fst (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (c : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (lcStep L q c).1 = lcCenterStep L q c.1 c.2 := by rfl

@[simp]
theorem lcStep_snd (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) (c : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (lcStep L q c).2 = lcRadiusStep L q c.1 c.2 := by rfl

theorem lineNormalVec_lcCenterStep {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (q : ℝ) (P : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    lineNormalVec L (lcCenterStep L q P r) =
      ((1 + q) / 2 * linePointDist L P + (1 - q) / 2 * r) • lineUnitNormal L P := by
  obtain ⟨x₀, hx₀⟩ := hL
  rw [lcCenterStep_def, lineNormalVec_eq_of_mem _ hx₀]
  have hsplit : P + ((1 - q) * lcContactError L P r / 2) • lineUnitNormal L P - x₀ =
      (P - x₀) + ((1 - q) * lcContactError L P r / 2) • lineUnitNormal L P := by abel
  rw [hsplit, map_add, map_smul, ← lineNormalVec_eq_of_mem P hx₀,
    lineNormalProj_eq_self_of_mem_orthogonal (lineUnitNormal_mem_orthogonal L P),
    ← linePointDist_smul_lineUnitNormal L P, ← add_smul, lcContactError_def]
  congr 1; ring

theorem linePointDist_lcCenterStep {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (hP : P ∉ L)
    (hpos : 0 ≤ (1 + q) / 2 * linePointDist L P + (1 - q) / 2 * r) :
    linePointDist L (lcCenterStep L q P r) =
      (1 + q) / 2 * linePointDist L P + (1 - q) / 2 * r := by
  rw [linePointDist_def, lineNormalVec_lcCenterStep hL q P r, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hpos, norm_lineUnitNormal hL hP, mul_one]

/-- One application of the LC module multiplies the signed contact error by `q`. -/
theorem lcContactError_lcStep {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (hP : P ∉ L)
    (hpos : 0 ≤ (1 + q) / 2 * linePointDist L P + (1 - q) / 2 * r) :
    lcContactError L (lcCenterStep L q P r) (lcRadiusStep L q P r) =
      q * lcContactError L P r := by
  rw [lcContactError_def, linePointDist_lcCenterStep hL hP hpos, lcRadiusStep_def,
    lcContactError_def]
  ring

private theorem lcStep_forward_invariant_step {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) :
    lcCenterStep L q P r ∉ L ∧ 0 < lcRadiusStep L q P r ∧
      lineUnitNormal L (lcCenterStep L q P r) = lineUnitNormal L P := by
  have hq_bounds := abs_lt.mp hq
  have hdist_pos : 0 < linePointDist L P := (linePointDist_pos_iff hL).mpr hP
  have h1 : 0 < (1 + q) / 2 := by linarith [hq_bounds.1]
  have h2 : 0 < (1 - q) / 2 := by linarith [hq_bounds.2]
  have hc_pos : 0 < (1 + q) / 2 * linePointDist L P + (1 - q) / 2 * r :=
    add_pos_of_pos_of_nonneg (mul_pos h1 hdist_pos) (mul_nonneg h2.le hr)
  have hr'_pos : 0 < lcRadiusStep L q P r := by
    rw [lcRadiusStep_def, lcContactError_def]
    have hrew : r - (1 - q) * (r - linePointDist L P) / 2 =
        (1 + q) / 2 * r + (1 - q) / 2 * linePointDist L P := by ring
    rw [hrew]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le hr) (mul_pos h2 hdist_pos)
  refine ⟨?_, hr'_pos, ?_⟩
  · rw [← linePointDist_pos_iff hL, linePointDist_lcCenterStep hL hP hc_pos.le]; exact hc_pos
  · rw [lineUnitNormal_def, lineNormalVec_lcCenterStep hL q P r,
      NormedSpace.normalize_smul_of_pos hc_pos, lineUnitNormal_def,
      NormedSpace.normalize_normalize]

/-- Forward invariance, unit-normal constancy, `n`-step error contraction `d_n = q ^ n * d_0`,
and closed-form iterates for the LC module when `|q| < 1`. -/
theorem lcStep_iterate_invariant_and_closed_form
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) (n : ℕ) :
    ((lcStep L q)^[n] (P, r)).1 ∉ L ∧ 0 ≤ ((lcStep L q)^[n] (P, r)).2 ∧
      lineUnitNormal L ((lcStep L q)^[n] (P, r)).1 = lineUnitNormal L P ∧
      lcContactError L ((lcStep L q)^[n] (P, r)).1 ((lcStep L q)^[n] (P, r)).2 =
        q ^ n * lcContactError L P r ∧
      (lcStep L q)^[n] (P, r) =
        (P + ((1 - q ^ n) * lcContactError L P r / 2) • lineUnitNormal L P,
          r - (1 - q ^ n) * lcContactError L P r / 2) := by
  induction n with
  | zero => simp [hP, hr]
  | succ n ih =>
    rcases ih with ⟨hPn, hrn, hun, hdn, hform⟩
    rw [Function.iterate_succ_apply']
    have hstep := lcStep_forward_invariant_step hL hq hPn hrn
    have hq_bounds := abs_lt.mp hq
    have hdist_pos : 0 < linePointDist L ((lcStep L q)^[n] (P, r)).1 :=
      (linePointDist_pos_iff hL).mpr hPn
    have hc_nonneg : 0 ≤ (1 + q) / 2 * linePointDist L ((lcStep L q)^[n] (P, r)).1 +
        (1 - q) / 2 * ((lcStep L q)^[n] (P, r)).2 :=
      add_nonneg (mul_nonneg (by linarith [hq_bounds.1]) hdist_pos.le)
        (mul_nonneg (by linarith [hq_bounds.2]) hrn)
    refine ⟨hstep.1, hstep.2.1.le, hstep.2.2.trans hun, ?_, ?_⟩
    · simp only [lcStep_fst, lcStep_snd]
      rw [lcContactError_lcStep hL hPn hc_nonneg, hdn, pow_succ', mul_assoc]
    · apply Prod.ext
      · simp only [lcStep_fst, lcCenterStep_def, hun, hdn]
        rw [congrArg Prod.fst hform, add_assoc, ← add_smul]
        congr 2; ring
      · simp only [lcStep_snd, lcRadiusStep_def, hdn]
        rw [congrArg Prod.snd hform]; ring

theorem lcStep_iterate_notMem {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) (n : ℕ) :
    ((lcStep L q)^[n] (P, r)).1 ∉ L :=
  (lcStep_iterate_invariant_and_closed_form hL hq hP hr n).1

theorem lcStep_iterate_radius_nonneg {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ ((lcStep L q)^[n] (P, r)).2 :=
  (lcStep_iterate_invariant_and_closed_form hL hq hP hr n).2.1

theorem lineUnitNormal_lcStep_iterate {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) (n : ℕ) :
    lineUnitNormal L ((lcStep L q)^[n] (P, r)).1 = lineUnitNormal L P :=
  (lcStep_iterate_invariant_and_closed_form hL hq hP hr n).2.2.1

theorem lcContactError_lcStep_iterate {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) (n : ℕ) :
    lcContactError L ((lcStep L q)^[n] (P, r)).1 ((lcStep L q)^[n] (P, r)).2 =
      q ^ n * lcContactError L P r :=
  (lcStep_iterate_invariant_and_closed_form hL hq hP hr n).2.2.2.1

/-- For `|q| < 1`, the contact error along LC iterates converges to `0`. -/
theorem tendsto_lcContactError_iterate {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) :
    Filter.Tendsto
      (fun n ↦ lcContactError L ((lcStep L q)^[n] (P, r)).1 ((lcStep L q)^[n] (P, r)).2)
      Filter.atTop (nhds 0) := by
  have heq : (fun n ↦ lcContactError L ((lcStep L q)^[n] (P, r)).1 ((lcStep L q)^[n] (P, r)).2) =
      fun n ↦ q ^ n * lcContactError L P r :=
    funext fun n ↦ lcContactError_lcStep_iterate hL hq hP hr n
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const (lcContactError L P r)

/-- For `|q| < 1`, `(lcStep L q)^[n] (P, r)` converges to a circle tangent to `L`. -/
theorem tendsto_lcStep_iterate {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} {q r : ℝ}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hq : |q| < 1) (hP : P ∉ L) (hr : 0 ≤ r) :
    Filter.Tendsto (fun n ↦ (lcStep L q)^[n] (P, r)) Filter.atTop
      (nhds (P + (lcContactError L P r / 2) • lineUnitNormal L P,
        (r + linePointDist L P) / 2)) ∧
    (EuclideanGeometry.Sphere.mk
      (P + (lcContactError L P r / 2) • lineUnitNormal L P)
      ((r + linePointDist L P) / 2)).IsTangent L := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have hcoef : Filter.Tendsto (fun n : ℕ ↦ (1 - q ^ n) * lcContactError L P r / 2)
      Filter.atTop (nhds (lcContactError L P r / 2)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const
      (lcContactError L P r)).div_const 2
    simpa using h1
  refine ⟨?_, ?_⟩
  · have hform : (fun n ↦ (lcStep L q)^[n] (P, r)) =
        fun n ↦ (P + ((1 - q ^ n) * lcContactError L P r / 2) • lineUnitNormal L P,
          r - (1 - q ^ n) * lcContactError L P r / 2) :=
      funext fun n ↦ (lcStep_iterate_invariant_and_closed_form hL hq hP hr n).2.2.2.2
    rw [hform]
    refine Filter.Tendsto.prodMk_nhds
      (tendsto_const_nhds.add (hcoef.smul_const (lineUnitNormal L P))) ?_
    have hrad : r - lcContactError L P r / 2 = (r + linePointDist L P) / 2 := by
      rw [lcContactError_def]; ring
    rw [← hrad]
    exact tendsto_const_nhds.sub hcoef
  · rw [sphere_isTangent_iff_lcContactError_eq_zero hL]
    have hdist_pos : 0 < linePointDist L P := (linePointDist_pos_iff hL).mpr hP
    refine ⟨by linarith, ?_⟩
    have hP0 : P + (lcContactError L P r / 2) • lineUnitNormal L P = lcCenterStep L 0 P r := by
      simp [lcCenterStep_def]
    have hr0 : (r + linePointDist L P) / 2 = lcRadiusStep L 0 P r := by
      rw [lcRadiusStep_def, lcContactError_def]; ring
    rw [hP0, hr0, lcContactError_lcStep hL hP (by linarith), zero_mul]

/-! ### Circle–Circle-circumscribed (CC) module -/

/-- Signed external-tangency contact error `‖P₂ - P₁‖ - r₁ - r₂` between two circles. -/
noncomputable def ccContactError (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : ℝ :=
  ‖P₂ - P₁‖ - r₁ - r₂

theorem ccContactError_def (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccContactError P₁ r₁ P₂ r₂ = ‖P₂ - P₁‖ - r₁ - r₂ := by rfl

theorem ccContactError_comm (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccContactError P₂ r₂ P₁ r₁ = ccContactError P₁ r₁ P₂ r₂ := by
  rw [ccContactError_def, ccContactError_def, norm_sub_rev P₁ P₂]; ring

/-- `Sphere.mk P₁ r₁` and `Sphere.mk P₂ r₂` are externally tangent iff `0 ≤ r₁`, `0 ≤ r₂`, and
`ccContactError P₁ r₁ P₂ r₂ = 0`. -/
theorem sphere_isExtTangent_iff_ccContactError_eq_zero
    (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    (EuclideanGeometry.Sphere.mk P₁ r₁).IsExtTangent (EuclideanGeometry.Sphere.mk P₂ r₂) ↔
      0 ≤ r₁ ∧ 0 ≤ r₂ ∧ ccContactError P₁ r₁ P₂ r₂ = 0 := by
  rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
  simp only [ccContactError_def, dist_eq_norm, norm_sub_rev P₁ P₂]
  exact ⟨fun ⟨hd, hr₁, hr₂⟩ ↦ ⟨hr₁, hr₂, by linarith⟩,
    fun ⟨hr₁, hr₂, hd⟩ ↦ ⟨by linarith, hr₁, hr₂⟩⟩

/-- Unit direction vector pointing from `P₁` toward `P₂` (`0` when `P₁ = P₂`). -/
noncomputable def ccUnitDir (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize (P₂ - P₁)

theorem ccUnitDir_def (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    ccUnitDir P₁ P₂ = NormedSpace.normalize (P₂ - P₁) := by rfl

theorem ccUnitDir_swap (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    ccUnitDir P₂ P₁ = -ccUnitDir P₁ P₂ := by
  rw [ccUnitDir_def, ccUnitDir_def, ← NormedSpace.normalize_neg, neg_sub]

@[simp]
theorem norm_sub_smul_ccUnitDir (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖P₂ - P₁‖ • ccUnitDir P₁ P₂ = P₂ - P₁ := by exact NormedSpace.norm_smul_normalize _

theorem norm_ccUnitDir {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hP : P₁ ≠ P₂) :
    ‖ccUnitDir P₁ P₂‖ = 1 := by exact NormedSpace.norm_normalize (sub_ne_zero.mpr hP.symm)

theorem contDiffAt_norm_sub {P Q : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ ‖x - Q‖) P :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hPQ)

theorem contDiffAt_ccUnitDir
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ccUnitDir x.1 x.2) p := by
  have hsub : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ x.2 - x.1) p :=
    contDiffAt_snd.sub contDiffAt_fst
  have hne : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr hp.symm
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ccUnitDir x.1 x.2) =
      fun x ↦ (‖x.2 - x.1‖)⁻¹ • (x.2 - x.1) := by ext x; rfl
  rw [heq]
  exact ((hsub.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hsub

theorem hasGradientAt_norm_sub {P Q : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) :
    HasGradientAt (fun x ↦ ‖x - Q‖) (NormedSpace.normalize (P - Q)) P := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - Q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) P := (hasFDerivAt_id P).sub_const Q
  exact ((hasGradientAt_norm_of_ne_zero (sub_ne_zero.mpr hPQ)).hasFDerivAt.comp P
    hsub).congr_fderiv (by ext v; simp)

/-- Single-step update of the first circle center `P₁` in the CC module. -/
noncomputable def ccCenterLeftStep (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  P₁ + ((1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂

theorem ccCenterLeftStep_def (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccCenterLeftStep q P₁ r₁ P₂ r₂ =
      P₁ + ((1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂ := by rfl

/-- Single-step update of the second circle center `P₂` in the CC module. -/
noncomputable def ccCenterRightStep (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  P₂ - ((1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂

theorem ccCenterRightStep_def (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccCenterRightStep q P₁ r₁ P₂ r₂ =
      P₂ - ((1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂ := by rfl

/-- Single-step update of the first circle radius `r₁` in the CC module. -/
noncomputable def ccRadiusLeftStep (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : ℝ :=
  r₁ + (1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂

theorem ccRadiusLeftStep_def (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccRadiusLeftStep q P₁ r₁ P₂ r₂ = r₁ + (1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂ := by rfl

/-- Single-step update of the second circle radius `r₂` in the CC module. -/
noncomputable def ccRadiusRightStep (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : ℝ :=
  r₂ + (1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂

theorem ccRadiusRightStep_def (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccRadiusRightStep q P₁ r₁ P₂ r₂ = r₂ + (1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂ := by rfl

/-- Bundled CC module update map on pairs of `(center, radius)` circle states. -/
noncomputable def ccStep (q : ℝ)
    (s : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ((ccCenterLeftStep q s.1.1 s.1.2 s.2.1 s.2.2, ccRadiusLeftStep q s.1.1 s.1.2 s.2.1 s.2.2),
   (ccCenterRightStep q s.1.1 s.1.2 s.2.1 s.2.2, ccRadiusRightStep q s.1.1 s.1.2 s.2.1 s.2.2))

theorem ccStep_def (q : ℝ)
    (s : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ccStep q s =
      ((ccCenterLeftStep q s.1.1 s.1.2 s.2.1 s.2.2, ccRadiusLeftStep q s.1.1 s.1.2 s.2.1 s.2.2),
       (ccCenterRightStep q s.1.1 s.1.2 s.2.1 s.2.2,
        ccRadiusRightStep q s.1.1 s.1.2 s.2.1 s.2.2)) := by rfl

@[simp]
theorem ccStep_fst_fst (q : ℝ)
    (s : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (ccStep q s).1.1 = ccCenterLeftStep q s.1.1 s.1.2 s.2.1 s.2.2 := by rfl

@[simp]
theorem ccStep_fst_snd (q : ℝ)
    (s : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (ccStep q s).1.2 = ccRadiusLeftStep q s.1.1 s.1.2 s.2.1 s.2.2 := by rfl

@[simp]
theorem ccStep_snd_fst (q : ℝ)
    (s : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (ccStep q s).2.1 = ccCenterRightStep q s.1.1 s.1.2 s.2.1 s.2.2 := by rfl

@[simp]
theorem ccStep_snd_snd (q : ℝ)
    (s : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (ccStep q s).2.2 = ccRadiusRightStep q s.1.1 s.1.2 s.2.1 s.2.2 := by rfl

theorem sub_ccCenterStep (q : ℝ) (P₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (P₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    ccCenterRightStep q P₁ r₁ P₂ r₂ - ccCenterLeftStep q P₁ r₁ P₂ r₂ =
      ((1 + q) / 2 * ‖P₂ - P₁‖ + (1 - q) / 2 * (r₁ + r₂)) • ccUnitDir P₁ P₂ := by
  rw [ccCenterRightStep_def, ccCenterLeftStep_def]
  set α := (1 - q) / 4 * ccContactError P₁ r₁ P₂ r₂
  calc
    (P₂ - α • ccUnitDir P₁ P₂) - (P₁ + α • ccUnitDir P₁ P₂)
      = (P₂ - P₁) - α • ccUnitDir P₁ P₂ - α • ccUnitDir P₁ P₂ := by abel
    _ = ‖P₂ - P₁‖ • ccUnitDir P₁ P₂ - α • ccUnitDir P₁ P₂ - α • ccUnitDir P₁ P₂ := by
        rw [norm_sub_smul_ccUnitDir]
    _ = (‖P₂ - P₁‖ - α - α) • ccUnitDir P₁ P₂ := by rw [← sub_smul, ← sub_smul]
    _ = ((1 + q) / 2 * ‖P₂ - P₁‖ + (1 - q) / 2 * (r₁ + r₂)) • ccUnitDir P₁ P₂ := by
        dsimp only [α]; rw [ccContactError_def]; congr 1; ring

/-- One application of the CC module multiplies the signed contact error by `q`. -/
theorem ccContactError_ccStep {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {q r₁ r₂ : ℝ}
    (hP : P₁ ≠ P₂) (hpos : 0 ≤ (1 + q) / 2 * ‖P₂ - P₁‖ + (1 - q) / 2 * (r₁ + r₂)) :
    ccContactError
      (ccCenterLeftStep q P₁ r₁ P₂ r₂) (ccRadiusLeftStep q P₁ r₁ P₂ r₂)
      (ccCenterRightStep q P₁ r₁ P₂ r₂) (ccRadiusRightStep q P₁ r₁ P₂ r₂) =
      q * ccContactError P₁ r₁ P₂ r₂ := by
  rw [ccContactError_def, sub_ccCenterStep, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos,
    norm_ccUnitDir hP, mul_one, ccRadiusLeftStep_def, ccRadiusRightStep_def, ccContactError_def]
  ring

private theorem ccStep_forward_invariant_step {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {q r₁ r₂ : ℝ}
    (hq : |q| < 1) (hP : P₁ ≠ P₂) (hr : 0 ≤ r₁ + r₂) :
    ccCenterLeftStep q P₁ r₁ P₂ r₂ ≠ ccCenterRightStep q P₁ r₁ P₂ r₂ ∧
      0 < ccRadiusLeftStep q P₁ r₁ P₂ r₂ + ccRadiusRightStep q P₁ r₁ P₂ r₂ ∧
      ccUnitDir (ccCenterLeftStep q P₁ r₁ P₂ r₂) (ccCenterRightStep q P₁ r₁ P₂ r₂) =
        ccUnitDir P₁ P₂ := by
  have hq_bounds := abs_lt.mp hq
  have hR_pos : 0 < ‖P₂ - P₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP.symm)
  have h1 : 0 < (1 + q) / 2 := by linarith [hq_bounds.1]
  have h2 : 0 < (1 - q) / 2 := by linarith [hq_bounds.2]
  have hc_pos : 0 < (1 + q) / 2 * ‖P₂ - P₁‖ + (1 - q) / 2 * (r₁ + r₂) :=
    add_pos_of_pos_of_nonneg (mul_pos h1 hR_pos) (mul_nonneg h2.le hr)
  refine ⟨fun heq ↦ ?_, ?_, ?_⟩
  · have h0 : ‖ccCenterRightStep q P₁ r₁ P₂ r₂ - ccCenterLeftStep q P₁ r₁ P₂ r₂‖ = 0 := by
      simp [heq]
    rw [sub_ccCenterStep, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_ccUnitDir hP,
      mul_one] at h0
    linarith
  · rw [ccRadiusLeftStep_def, ccRadiusRightStep_def, ccContactError_def]
    have hrew : (r₁ + (1 - q) / 4 * (‖P₂ - P₁‖ - r₁ - r₂)) +
        (r₂ + (1 - q) / 4 * (‖P₂ - P₁‖ - r₁ - r₂)) =
        (1 + q) / 2 * (r₁ + r₂) + (1 - q) / 2 * ‖P₂ - P₁‖ := by ring
    rw [hrew]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le hr) (mul_pos h2 hR_pos)
  · rw [ccUnitDir_def, sub_ccCenterStep, NormedSpace.normalize_smul_of_pos hc_pos,
      ccUnitDir_def, NormedSpace.normalize_normalize]

/-- Forward invariance, unit-direction constancy, `n`-step error contraction `d_n = q ^ n * d_0`,
and closed-form iterates for the CC module when `|q| < 1`. -/
theorem ccStep_iterate_invariant_and_closed_form
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {q r₁ r₂ : ℝ}
    (hq : |q| < 1) (hP : P₁ ≠ P₂) (hr : 0 ≤ r₁ + r₂) (n : ℕ) :
    let s := (ccStep q)^[n] ((P₁, r₁), (P₂, r₂))
    s.1.1 ≠ s.2.1 ∧ 0 ≤ s.1.2 + s.2.2 ∧ (1 ≤ n → 0 < s.1.2 + s.2.2) ∧
      ccUnitDir s.1.1 s.2.1 = ccUnitDir P₁ P₂ ∧
      ccContactError s.1.1 s.1.2 s.2.1 s.2.2 = q ^ n * ccContactError P₁ r₁ P₂ r₂ ∧
      s = ((P₁ + ((1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂,
            r₁ + (1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂),
           (P₂ - ((1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂,
            r₂ + (1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂)) := by
  dsimp only
  induction n with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    exact ⟨hP, hr, by omega, rfl, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨hPn, hrn, _, hdirn, hdn, hform⟩
    rw [Function.iterate_succ_apply']
    have hstep := ccStep_forward_invariant_step hq hPn hrn
    have hq_bounds := abs_lt.mp hq
    have hR_pos : 0 < ‖((ccStep q)^[n] ((P₁, r₁), (P₂, r₂))).2.1 -
        ((ccStep q)^[n] ((P₁, r₁), (P₂, r₂))).1.1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hPn.symm)
    have hc_nonneg : 0 ≤ (1 + q) / 2 *
          ‖((ccStep q)^[n] ((P₁, r₁), (P₂, r₂))).2.1 -
            ((ccStep q)^[n] ((P₁, r₁), (P₂, r₂))).1.1‖ +
        (1 - q) / 2 * (((ccStep q)^[n] ((P₁, r₁), (P₂, r₂))).1.2 +
          ((ccStep q)^[n] ((P₁, r₁), (P₂, r₂))).2.2) :=
      add_nonneg (mul_nonneg (by linarith [hq_bounds.1]) hR_pos.le)
        (mul_nonneg (by linarith [hq_bounds.2]) hrn)
    simp only [ccStep_fst_fst, ccStep_fst_snd, ccStep_snd_fst, ccStep_snd_snd]
    refine ⟨hstep.1, hstep.2.1.le, fun _ ↦ hstep.2.1, hstep.2.2.trans hdirn, ?_, ?_⟩
    · rw [ccContactError_ccStep hPn hc_nonneg, hdn, pow_succ', mul_assoc]
    · apply Prod.ext <;> apply Prod.ext
      · simp only [ccStep_fst_fst, ccCenterLeftStep_def, hdirn, hdn]
        rw [congrArg (fun x ↦ x.1.1) hform, add_assoc, ← add_smul]; congr 2; ring
      · simp only [ccStep_fst_snd, ccRadiusLeftStep_def, hdn]
        rw [congrArg (fun x ↦ x.1.2) hform]; ring
      · simp only [ccStep_snd_fst, ccCenterRightStep_def, hdirn, hdn]
        rw [congrArg (fun x ↦ x.2.1) hform, sub_sub, ← add_smul]; congr 2; ring
      · simp only [ccStep_snd_snd, ccRadiusRightStep_def, hdn]
        rw [congrArg (fun x ↦ x.2.2) hform]; ring

theorem ccContactError_ccStep_iterate
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {q r₁ r₂ : ℝ}
    (hq : |q| < 1) (hP : P₁ ≠ P₂) (hr : 0 ≤ r₁ + r₂) (n : ℕ) :
    let s := (ccStep q)^[n] ((P₁, r₁), (P₂, r₂))
    ccContactError s.1.1 s.1.2 s.2.1 s.2.2 = q ^ n * ccContactError P₁ r₁ P₂ r₂ :=
  (ccStep_iterate_invariant_and_closed_form hq hP hr n).2.2.2.2.1

theorem tendsto_ccContactError_iterate
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {q r₁ r₂ : ℝ}
    (hq : |q| < 1) (hP : P₁ ≠ P₂) (hr : 0 ≤ r₁ + r₂) :
    Filter.Tendsto
      (fun n ↦
        let s := (ccStep q)^[n] ((P₁, r₁), (P₂, r₂))
        ccContactError s.1.1 s.1.2 s.2.1 s.2.2)
      Filter.atTop (nhds 0) := by
  have heq :
      (fun n ↦
        let s := (ccStep q)^[n] ((P₁, r₁), (P₂, r₂))
        ccContactError s.1.1 s.1.2 s.2.1 s.2.2) =
      fun n ↦ q ^ n * ccContactError P₁ r₁ P₂ r₂ :=
    funext fun n ↦ ccContactError_ccStep_iterate hq hP hr n
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const (ccContactError P₁ r₁ P₂ r₂)

theorem tendsto_ccStep_iterate
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {q r₁ r₂ : ℝ}
    (hq : |q| < 1) (hP : P₁ ≠ P₂) (hr : 0 ≤ r₁ + r₂) :
    Filter.Tendsto (fun n ↦ (ccStep q)^[n] ((P₁, r₁), (P₂, r₂)))
      Filter.atTop (nhds (ccStep 0 ((P₁, r₁), (P₂, r₂)))) ∧
    ccContactError
      (ccStep 0 ((P₁, r₁), (P₂, r₂))).1.1 (ccStep 0 ((P₁, r₁), (P₂, r₂))).1.2
      (ccStep 0 ((P₁, r₁), (P₂, r₂))).2.1 (ccStep 0 ((P₁, r₁), (P₂, r₂))).2.2 = 0 := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have hcoef : Filter.Tendsto (fun n : ℕ ↦ (1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂)
      Filter.atTop (nhds ((1 - 0) / 4 * ccContactError P₁ r₁ P₂ r₂)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const 4).mul_const
      (ccContactError P₁ r₁ P₂ r₂)
  refine ⟨?_, ?_⟩
  · have hform : (fun n ↦ (ccStep q)^[n] ((P₁, r₁), (P₂, r₂))) =
        fun n ↦ ((P₁ + ((1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂,
                  r₁ + (1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂),
                 (P₂ - ((1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂) • ccUnitDir P₁ P₂,
                  r₂ + (1 - q ^ n) / 4 * ccContactError P₁ r₁ P₂ r₂)) :=
      funext fun n ↦ (ccStep_iterate_invariant_and_closed_form hq hP hr n).2.2.2.2.2
    rw [hform]
    exact Filter.Tendsto.prodMk_nhds
      (Filter.Tendsto.prodMk_nhds (tendsto_const_nhds.add (hcoef.smul_const _))
        (tendsto_const_nhds.add hcoef))
      (Filter.Tendsto.prodMk_nhds (tendsto_const_nhds.sub (hcoef.smul_const _))
        (tendsto_const_nhds.add hcoef))
  · have hR_pos : 0 < ‖P₂ - P₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP.symm)
    simp only [ccStep_fst_fst, ccStep_fst_snd, ccStep_snd_fst, ccStep_snd_snd]
    rw [ccContactError_ccStep hP (by linarith), zero_mul]

/-! ### Discrete local stability, symmetric matrix spectra, contraction, and instability -/

/-- Local geometric convergence of discrete-time iterates `f^[n] x₀` toward `xstar`. -/
def HasLocalGeometricConvergence {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (xstar : E) : Prop :=
  Function.IsFixedPt f xstar ∧
    ∃ U : Set E, IsOpen U ∧ xstar ∈ U ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
      ∀ x₀ ∈ U, (∀ n : ℕ, f^[n] x₀ ∈ U ∧ ‖f^[n] x₀ - xstar‖ ≤ q₀ ^ n * ‖x₀ - xstar‖) ∧
        Filter.Tendsto (fun n ↦ f^[n] x₀) Filter.atTop (nhds xstar)

theorem HasLocalGeometricConvergence_def {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (xstar : E) :
    HasLocalGeometricConvergence f xstar ↔
      Function.IsFixedPt f xstar ∧
        ∃ U : Set E, IsOpen U ∧ xstar ∈ U ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
          ∀ x₀ ∈ U, (∀ n : ℕ, f^[n] x₀ ∈ U ∧ ‖f^[n] x₀ - xstar‖ ≤ q₀ ^ n * ‖x₀ - xstar‖) ∧
            Filter.Tendsto (fun n ↦ f^[n] x₀) Filter.atTop (nhds xstar) := by rfl

/-- Local asymptotic stability (Lyapunov stability plus local attraction) of a fixed point. -/
def IsLocallyAsymptoticallyStableFixedPt {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (xstar : E) : Prop :=
  Function.IsFixedPt f xstar ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε) ∧
    (∃ U ∈ nhds xstar, ∀ x ∈ U, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds xstar))

theorem IsLocallyAsymptoticallyStableFixedPt_def {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (xstar : E) :
    IsLocallyAsymptoticallyStableFixedPt f xstar ↔
      Function.IsFixedPt f xstar ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε) ∧
        (∃ U ∈ nhds xstar,
          ∀ x ∈ U, Filter.Tendsto (fun n ↦ f^[n] x) Filter.atTop (nhds xstar)) := by rfl

theorem HasLocalGeometricConvergence.isLocallyAsymptoticallyStableFixedPt
    {E : Type*} [NormedAddCommGroup E] {f : E → E} {xstar : E}
    (h : HasLocalGeometricConvergence f xstar) :
    IsLocallyAsymptoticallyStableFixedPt f xstar := by
  rcases h with ⟨hfix, U, hU_open, hxU, q₀, hq₀_pos, hq₀_lt, hconv⟩
  refine ⟨hfix, ?_, ⟨U, hU_open.mem_nhds hxU, fun x hx ↦ (hconv x hx).2⟩⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open xstar hxU
  intro ε hε
  refine ⟨min r ε, lt_min hr_pos hε, fun x hx n ↦ ?_⟩
  have hx_r : ‖x - xstar‖ < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_ε : ‖x - xstar‖ < ε := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_mem : x ∈ U := hr_sub (by rwa [Metric.mem_ball, dist_eq_norm])
  calc
    ‖f^[n] x - xstar‖ ≤ q₀ ^ n * ‖x - xstar‖ := ((hconv x hx_mem).1 n).2
    _ ≤ 1 * ‖x - xstar‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀_pos.le hq₀_lt.le) (norm_nonneg _)
    _ < ε := by simpa using hx_ε

/-- A `C¹` map `f` on an open neighborhood `W` of a fixed point `xstar` satisfying
`‖fderiv ℝ f xstar‖ < 1` has local geometric convergence and an isolated fixed point at `xstar`. -/
theorem hasLocalGeometricConvergence_of_contDiffOn_norm_fderiv_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {xstar : E} {W : Set E}
    (hfix : Function.IsFixedPt f xstar) (hW : IsOpen W) (hxW : xstar ∈ W)
    (hf : ContDiffOn ℝ 1 f W) (hnorm : ‖fderiv ℝ f xstar‖ < 1) :
    HasLocalGeometricConvergence f xstar ∧
      ∃ U : Set E, IsOpen U ∧ xstar ∈ U ∧ ∀ x ∈ U, Function.IsFixedPt f x → x = xstar := by
  set q₀ : ℝ := (‖fderiv ℝ f xstar‖ + 1) / 2
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₀_lt : q₀ < 1 := by change (‖fderiv ℝ f xstar‖ + 1) / 2 < 1; linarith
  have hlt_q₀ : ‖fderiv ℝ f xstar‖ < q₀ := by
    change ‖fderiv ℝ f xstar‖ < (‖fderiv ℝ f xstar‖ + 1) / 2; linarith
  have hcontAt : ContinuousAt (fun x ↦ ‖fderiv ℝ f x‖) xstar :=
    (continuous_norm.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hW le_rfl)).continuousAt (hW.mem_nhds hxW)
  have hev : ∀ᶠ x in nhds xstar, x ∈ W ∧ ‖fderiv ℝ f x‖ < q₀ :=
    Filter.inter_mem (hW.mem_nhds hxW) (hcontAt.eventually (gt_mem_nhds hlt_q₀))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  set U := Metric.ball xstar δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hxU : xstar ∈ U := Metric.mem_ball_self hδ_pos
  have hdiffU : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.contDiffAt (hW.mem_nhds (hδ hx).1)).differentiableAt one_ne_zero
  have hstep : ∀ x ∈ U, ‖f x - xstar‖ ≤ q₀ * ‖x - xstar‖ := fun x hx ↦ by
    simpa [hfix.eq] using
      (convex_ball xstar δ).norm_image_sub_le_of_norm_fderiv_le hdiffU
        (fun y hy ↦ (hδ hy).2.le) hxU hx
  refine ⟨⟨hfix, U, hU_open, hxU, q₀, hq₀_pos, hq₀_lt, fun x₀ hx₀ ↦ ?_⟩,
    ⟨U, hU_open, hxU, fun x hx hfx ↦ ?_⟩⟩
  · have hind : ∀ n : ℕ, f^[n] x₀ ∈ U ∧ ‖f^[n] x₀ - xstar‖ ≤ q₀ ^ n * ‖x₀ - xstar‖ := by
      intro n
      induction n with
      | zero => simp [hx₀]
      | succ n ih =>
        rcases ih with ⟨hmem, hle⟩
        rw [Function.iterate_succ_apply']
        have h2 : ‖f (f^[n] x₀) - xstar‖ ≤ q₀ ^ (n + 1) * ‖x₀ - xstar‖ := by
          rw [pow_succ', mul_assoc]
          exact (hstep _ hmem).trans (mul_le_mul_of_nonneg_left hle hq₀_pos.le)
        refine ⟨?_, h2⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hx₀_lt : ‖x₀ - xstar‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx₀
        calc
          ‖f (f^[n] x₀) - xstar‖ ≤ q₀ ^ (n + 1) * ‖x₀ - xstar‖ := h2
          _ ≤ 1 * ‖x₀ - xstar‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀_pos.le hq₀_lt.le) (norm_nonneg _)
          _ < δ := by simpa using hx₀_lt
    refine ⟨hind, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hind n).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_pos.le hq₀_lt).mul_const ‖x₀ - xstar‖
  · have hle : ‖x - xstar‖ ≤ q₀ * ‖x - xstar‖ := by simpa [hfx.eq] using hstep x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - xstar)]))

/-- Largest eigenvalue of a real symmetric `d × d` matrix (`d ≠ 0`). -/
noncomputable def symmMaxEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues

theorem symmMaxEigenvalue_def {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    symmMaxEigenvalue M hM = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := by rfl

/-- Smallest eigenvalue of a real symmetric `d × d` matrix (`d ≠ 0`). -/
noncomputable def symmMinEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues

theorem symmMinEigenvalue_def {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    symmMinEigenvalue M hM = Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues := by rfl

theorem eigenvalues_le_symmMaxEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (i : Fin d) :
    hM.eigenvalues i ≤ symmMaxEigenvalue M hM := by
  exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)

theorem symmMinEigenvalue_le_eigenvalues {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (i : Fin d) :
    symmMinEigenvalue M hM ≤ hM.eigenvalues i := by
  exact Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)

theorem exists_eigenvalues_eq_symmMaxEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    ∃ i : Fin d, hM.eigenvalues i = symmMaxEigenvalue M hM := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.eigenvalues
  exact ⟨i, hi.symm⟩

theorem exists_eigenvalues_eq_symmMinEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    ∃ i : Fin d, hM.eigenvalues i = symmMinEigenvalue M hM := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
  exact ⟨i, hi.symm⟩

theorem symmMinEigenvalue_le_symmMaxEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    symmMinEigenvalue M hM ≤ symmMaxEigenvalue M hM :=
  (symmMinEigenvalue_le_eigenvalues M hM 0).trans (eigenvalues_le_symmMaxEigenvalue M hM 0)

theorem toEuclideanLin_eigenvectorBasis {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (i : Fin d) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
  ext j; exact congrFun (hM.mulVec_eigenvectorBasis i) j

theorem eigenvectorBasis_repr_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hM.eigenvectorBasis.repr (M.toEuclideanLin v) i =
      hM.eigenvalues i * hM.eigenvectorBasis.repr v i := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  conv_lhs => rw [← hM.eigenvectorBasis.sum_repr' v]
  rw [map_sum, inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, toEuclideanLin_eigenvectorBasis, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i]; ring
  · intro j _ hji
    rw [map_smul, toEuclideanLin_eigenvectorBasis, real_inner_smul_right, real_inner_smul_right,
      hM.eigenvectorBasis.orthonormal.2 hji.symm, mul_zero, mul_zero]
  · simp

private theorem norm_sq_eq_sum_eigenvectorBasis_repr {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (hM.eigenvectorBasis.repr v i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_toEuclideanLin_eq_sum_eigenvalues {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, M.toEuclideanLin v⟫ =
      ∑ i : Fin d, hM.eigenvalues i * (hM.eigenvectorBasis.repr v i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.inner_map_map v (M.toEuclideanLin v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, eigenvectorBasis_repr_toEuclideanLin]; ring

private theorem norm_sq_toEuclideanLin_eq_sum_eigenvalues {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin v‖ ^ 2 =
      ∑ i : Fin d, (hM.eigenvalues i) ^ 2 * (hM.eigenvectorBasis.repr v i) ^ 2 := by
  rw [norm_sq_eq_sum_eigenvectorBasis_repr M hM (M.toEuclideanLin v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eigenvectorBasis_repr_toEuclideanLin]; ring

theorem inner_toEuclideanLin_le_symmMaxEigenvalue {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, M.toEuclideanLin v⟫ ≤ symmMaxEigenvalue M hM * ‖v‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues M hM v,
    norm_sq_eq_sum_eigenvectorBasis_repr M hM v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_symmMaxEigenvalue M hM i) (sq_nonneg _)

theorem symmMinEigenvalue_le_inner_toEuclideanLin {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    symmMinEigenvalue M hM * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues M hM v,
    norm_sq_eq_sum_eigenvectorBasis_repr M hM v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (symmMinEigenvalue_le_eigenvalues M hM i) (sq_nonneg _)

theorem symmMaxEigenvalue_le_iff {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (C : ℝ) :
    symmMaxEigenvalue M hM ≤ C ↔
      ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, M.toEuclideanLin v⟫ ≤ C * ‖v‖ ^ 2 := by
  refine ⟨fun hC v ↦ (inner_toEuclideanLin_le_symmMaxEigenvalue M hM v).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)), fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_symmMaxEigenvalue M hM
  have hv := h (hM.eigenvectorBasis i)
  rw [toEuclideanLin_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hM.eigenvectorBasis.orthonormal.1 i, hi] at hv
  linarith

theorem le_symmMaxEigenvalue_of_rayleigh {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {C : ℝ}
    (h : C * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫) : C ≤ symmMaxEigenvalue M hM :=
  le_of_mul_le_mul_right (h.trans (inner_toEuclideanLin_le_symmMaxEigenvalue M hM v))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))

theorem symmMinEigenvalue_neg_of_inner_neg {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    {v : EuclideanSpace ℝ (Fin d)} (h : ⟪v, M.toEuclideanLin v⟫ < 0) :
    symmMinEigenvalue M hM < 0 := by
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle := (symmMinEigenvalue_le_inner_toEuclideanLin M hM v).trans_lt h
  nlinarith

theorem symmMinEigenvalue_pos_of_posDef {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (hP : M.PosDef) :
    0 < symmMinEigenvalue M hM := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_symmMinEigenvalue M hM
  exact hi ▸ hP.eigenvalues_pos i

theorem symmMaxEigenvalue_pos_of_posDef {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (hP : M.PosDef) :
    0 < symmMaxEigenvalue M hM :=
  (symmMinEigenvalue_pos_of_posDef M hM hP).trans_le (symmMinEigenvalue_le_symmMaxEigenvalue M hM)

theorem norm_toEuclideanLin_le_of_abs_eigenvalues_le {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i : Fin d, |hM.eigenvalues i| ≤ C) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [norm_sq_toEuclideanLin_eq_sum_eigenvalues M hM v, mul_pow,
      norm_sq_eq_sum_eigenvectorBasis_repr M hM v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (hM.eigenvalues i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa using le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg v))

theorem toContinuousLinearMap_toEuclideanLin_one_sub_smul {d : ℕ}
    (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ((1 - c • M).toEuclideanLin).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        c • M.toEuclideanLin.toContinuousLinearMap := by ext v i; simp

private theorem isHermitian_one_sub_smul {d : ℕ}
    (c : ℝ) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    (1 - c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- For positive definite symmetric `M` (`d ≠ 0`), `I - (1 - q) • M` is a strict Euclidean
contraction whenever `1 - 2 / symmMaxEigenvalue M hM < q` and `q < 1`. -/
theorem norm_id_sub_smul_toEuclideanLin_lt_one {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (hP : M.PosDef)
    {q : ℝ} (hq_low : 1 - 2 / symmMaxEigenvalue M hM < q) (hq_high : q < 1) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (1 - q) • M.toEuclideanLin.toContinuousLinearMap‖ < 1 := by
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      (1 - q) • M.toEuclideanLin.toContinuousLinearMap
  have hmin_pos : 0 < symmMinEigenvalue M hM := symmMinEigenvalue_pos_of_posDef M hM hP
  have hmax_pos : 0 < symmMaxEigenvalue M hM := symmMaxEigenvalue_pos_of_posDef M hM hP
  have h1q_pos : 0 < 1 - q := by linarith
  have hprod_lt_two : (1 - q) * symmMaxEigenvalue M hM < 2 :=
    (lt_div_iff₀ hmax_pos).mp (by linarith)
  set C : ℝ := max |1 - (1 - q) * symmMinEigenvalue M hM| |1 - (1 - q) * symmMaxEigenvalue M hM|
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  have hC_lt_one : C < 1 := by
    refine max_lt (abs_lt.mpr ⟨?_, ?_⟩) (abs_lt.mpr ⟨by linarith, ?_⟩)
    · have := mul_le_mul_of_nonneg_left (symmMinEigenvalue_le_symmMaxEigenvalue M hM) h1q_pos.le
      linarith
    · have := mul_pos h1q_pos hmin_pos; linarith
    · have := mul_pos h1q_pos hmax_pos; linarith
  refine (ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun v ↦ ?_).trans_lt hC_lt_one
  have hrepr : ∀ i : Fin d, hM.eigenvectorBasis.repr (T v) i =
      (1 - (1 - q) * hM.eigenvalues i) * hM.eigenvectorBasis.repr v i := fun i ↦ by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, eigenvectorBasis_repr_toEuclideanLin]; ring
  have hsq : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_sum_eigenvectorBasis_repr M hM (T v), mul_pow,
      norm_sq_eq_sum_eigenvectorBasis_repr M hM v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hrepr i, mul_pow]
    have hlo := mul_le_mul_of_nonneg_left (symmMinEigenvalue_le_eigenvalues M hM i) h1q_pos.le
    have hhi := mul_le_mul_of_nonneg_left (eigenvalues_le_symmMaxEigenvalue M hM i) h1q_pos.le
    have habs : |1 - (1 - q) * hM.eigenvalues i| ≤ C := by
      rw [le_max_iff]
      by_cases hsign : 0 ≤ 1 - (1 - q) * hM.eigenvalues i
      · left; rw [abs_of_nonneg hsign]
        exact (by linarith : 1 - (1 - q) * hM.eigenvalues i ≤
          1 - (1 - q) * symmMinEigenvalue M hM).trans (le_abs_self _)
      · right; rw [abs_of_neg (lt_of_not_ge hsign)]
        exact (by linarith : -(1 - (1 - q) * hM.eigenvalues i) ≤
          -(1 - (1 - q) * symmMaxEigenvalue M hM)).trans (neg_le_abs _)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (1 - (1 - q) * hM.eigenvalues i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa using le_of_sq_le_sq hsq (mul_nonneg hC_nonneg (norm_nonneg v))

private theorem exists_spectral_gap_interval {d : ℕ} {μ : Fin d → ℝ} {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ b ≤ ρ ∧ ∀ i : Fin d, μ i ≤ a ∨ b ≤ μ i := by
  set m : ℝ := (1 + ρ) / 2
  have hm1 : 1 < m := by change 1 < (1 + ρ) / 2; linarith
  have hmρ : m < ρ := by change (1 + ρ) / 2 < ρ; linarith
  set step : ℝ := (ρ - m) / (d + 1 : ℝ)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hmρ) hd1_pos
  have hex : ∃ k : Fin (d + 1),
      ∀ i : Fin d, ¬ (m + (k : ℕ) * step < μ i ∧ μ i < m + ((k : ℕ) + 1 : ℝ) * step) := by
    by_contra! hall; choose g hg using hall
    have hinj : Function.Injective g := fun k₁ k₂ heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℕ) + 1 : ℝ) ≤ (k₂ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have h1 := (hg k₁).2; have h2 := (hg k₂).1; rw [← heq] at h2; nlinarith
      · have : ((k₂ : ℕ) + 1 : ℝ) ≤ (k₁ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have h1 := (hg k₂).2; have h2 := (hg k₁).1; rw [heq] at h2; nlinarith
    have hcard := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at hcard; omega
  obtain ⟨k, hk⟩ := hex
  refine ⟨m + (k : ℕ) * step, m + ((k : ℕ) + 1 : ℝ) * step, ?_, by linarith, ?_, fun i ↦ ?_⟩
  · have := mul_nonneg (Nat.cast_nonneg k.1) hstep_pos.le; linarith
  · have hkle : ((k : ℕ) + 1 : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast k.isLt
    calc m + ((k : ℕ) + 1 : ℝ) * step ≤ m + (d + 1 : ℝ) * ((ρ - m) / (d + 1 : ℝ)) := by nlinarith
      _ = ρ := by field_simp [hd1_pos.ne']; ring
  · by_cases hle : μ i ≤ m + (k : ℕ) * step
    · exact Or.inl hle
    · exact Or.inr (le_of_not_gt fun hlt ↦ hk i ⟨lt_of_not_ge hle, hlt⟩)

/-- Symmetric nonlinear Lyapunov instability: if `xstar` is a fixed point of `f`, `f` has Fréchet
derivative `S.toEuclideanLin` at `xstar` for a real symmetric matrix `S`, and `S` has an
eigenvalue with `1 < |λ_i|`, then trajectories starting arbitrarily close to `xstar` escape a
fixed positive radius `ε > 0`. -/
theorem exists_unstable_orbit_of_symm_eigenvalue_gt_one {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xstar : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) (hfix : Function.IsFixedPt f xstar)
    (hfderiv : HasFDerivAt f S.toEuclideanLin.toContinuousLinearMap xstar)
    (heig : ∃ i : Fin d, 1 < |hS.eigenvalues i|) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : EuclideanSpace ℝ (Fin d),
      ‖x - xstar‖ < δ ∧ ∃ n : ℕ, ε ≤ ‖f^[n] x - xstar‖ := by
  classical
  let μ : Fin d → ℝ := fun i ↦ |hS.eigenvalues i|
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  obtain ⟨i_max, -, hi_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
  obtain ⟨i₀, hi₀⟩ := heig
  obtain ⟨a, b, ha1, hab, hbρ, hgap⟩ :=
    exists_spectral_gap_interval (μ := μ) (hi₀.trans_le (Finset.le_sup' μ (Finset.mem_univ i₀)))
  let e := hS.eigenvectorBasis
  let I_pos : Finset (Fin d) := Finset.univ.filter (fun i ↦ b ≤ μ i)
  let I_neg : Finset (Fin d) := Finset.univ.filter (fun i ↦ ¬ (b ≤ μ i))
  let φ : Finset (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s v ↦ WithLp.toLp 2 (fun i ↦ if i ∈ s then e.repr v i else 0)
  have hφ_add : ∀ s u v, φ s (u + v) = φ s u + φ s v := fun s u v ↦ by
    ext i; simp only [φ, map_add, PiLp.add_apply]; split_ifs <;> simp
  have hφ_norm_sq : ∀ s v, ‖φ s v‖ ^ 2 = ∑ i ∈ s, (e.repr v i) ^ 2 := fun s v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp only [φ, Real.norm_eq_abs, sq_abs]
    have hite : ∀ x : Fin d, (if x ∈ s then (e.repr v).ofLp x else 0) ^ 2 =
        if x ∈ s then (e.repr v).ofLp x ^ 2 else 0 := fun x ↦ by split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  have hpyth : ∀ v, ‖φ I_pos v‖ ^ 2 + ‖φ I_neg v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [hφ_norm_sq, hφ_norm_sq, norm_sq_eq_sum_eigenvectorBasis_repr S hS v]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ b ≤ μ i) _
  have hφ_le_norm : ∀ v, ‖φ I_pos v‖ ≤ ‖v‖ ∧ ‖φ I_neg v‖ ≤ ‖v‖ := fun v ↦ by
    have hp := hpyth v
    exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖φ I_neg v‖]) (norm_nonneg v),
      le_of_sq_le_sq (by nlinarith [sq_nonneg ‖φ I_pos v‖]) (norm_nonneg v)⟩
  have hb_pos : 0 < b := by linarith
  have ha_pos : 0 < a := by linarith
  have hS_pos : ∀ v, b * ‖φ I_pos v‖ ≤ ‖φ I_pos (S.toEuclideanLin v)‖ := fun v ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, hφ_norm_sq, hφ_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [eigenvectorBasis_repr_toEuclideanLin, mul_pow, ← sq_abs (hS.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hb_pos.le (Finset.mem_filter.mp hi).2 2) (sq_nonneg _)
  have hS_neg : ∀ v, ‖φ I_neg (S.toEuclideanLin v)‖ ≤ a * ‖φ I_neg v‖ := fun v ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha_pos.le (norm_nonneg _))
    rw [mul_pow, hφ_norm_sq, hφ_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [eigenvectorBasis_repr_toEuclideanLin, mul_pow, ← sq_abs (hS.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ((hgap i).resolve_right (Finset.mem_filter.mp hi).2) 2)
      (sq_nonneg _)
  set η : ℝ := (b - a) / 8
  have hη_pos : 0 < η := by change 0 < (b - a) / 8; linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hfderiv.isLittleO.bound hη_pos)
  set ε : ℝ := δ₀ / 2
  have hε_pos : 0 < ε := half_pos hδ₀_pos
  refine ⟨ε, hε_pos, fun δ hδ_pos ↦ ?_⟩
  set t : ℝ := min δ ε / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ_pos hε_pos)
  set x₀ : EuclideanSpace ℝ (Fin d) := xstar + t • e i_max
  have hx₀_norm : ‖x₀ - xstar‖ = t := by
    simp [x₀, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, e.orthonormal.1 i_max]
  refine ⟨x₀, hx₀_norm.trans_lt ((half_lt_self (lt_min hδ_pos hε_pos)).trans_le (min_le_left _ _)),
    ?_⟩
  by_contra! hstay
  have himax_pos : i_max ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max_eq.symm ▸ hbρ⟩
  have hv₀_pos : ‖φ I_pos (x₀ - xstar)‖ = t := by
    refine (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp ?_
    rw [hφ_norm_sq, show x₀ - xstar = t • e i_max from add_sub_cancel_left _ _,
      Finset.sum_eq_single i_max]
    · rw [OrthonormalBasis.repr_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i_max]; ring
    · intro j _ hji
      rw [OrthonormalBasis.repr_apply_apply, real_inner_smul_right, e.orthonormal.2 hji,
        mul_zero, sq_eq_zero_iff]
    · intro hnot; exact absurd himax_pos hnot
  have hv₀_neg : ‖φ I_neg (x₀ - xstar)‖ = 0 := by
    have hp := hpyth (x₀ - xstar)
    rw [hv₀_pos, hx₀_norm] at hp; exact sq_eq_zero_iff.mp (by linarith)
  set γ : ℝ := b - 2 * η
  have hγ_gt_one : 1 < γ := by change 1 < b - 2 * ((b - a) / 8); linarith
  have haγ : a + 2 * η ≤ γ := by change a + 2 * ((b - a) / 8) ≤ b - 2 * ((b - a) / 8); linarith
  have hind : ∀ n : ℕ, ‖φ I_neg (f^[n] x₀ - xstar)‖ ≤ ‖φ I_pos (f^[n] x₀ - xstar)‖ ∧
      γ ^ n * t ≤ ‖φ I_pos (f^[n] x₀ - xstar)‖ := fun n ↦ by
    induction n with
    | zero => simp [hv₀_neg, hv₀_pos, ht_pos.le]
    | succ n ih =>
      rcases ih with ⟨hcone, hgrow⟩
      set v := f^[n] x₀ - xstar
      have hv_lt_δ₀ : dist (xstar + v) xstar < δ₀ := by
        rw [dist_eq_norm, add_sub_cancel_left]; exact (hstay n).trans (half_lt_self hδ₀_pos)
      have hv_cone_norm : ‖v‖ ≤ 2 * ‖φ I_pos v‖ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (norm_nonneg _))
        have hp := hpyth v; have hcsq := pow_le_pow_left₀ (norm_nonneg _) hcone 2
        nlinarith [sq_nonneg ‖φ I_pos v‖]
      set r := f (xstar + v) - xstar - S.toEuclideanLin v
      have hr_bound : ‖r‖ ≤ 2 * η * ‖φ I_pos v‖ := by
        have h1 := hδ₀ hv_lt_δ₀
        simp only [add_sub_cancel_left, hfix.eq, LinearMap.coe_toContinuousLinearMap'] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_left hv_cone_norm hη_pos.le)).trans_eq (by ring)
      have hnext_eq : f^[n + 1] x₀ - xstar = S.toEuclideanLin v + r := by
        rw [Function.iterate_succ_apply', ← add_sub_cancel xstar (f^[n] x₀)]
        change f (xstar + v) - xstar = _; simp [r]
      have hpos_next : γ * ‖φ I_pos v‖ ≤ ‖φ I_pos (f^[n + 1] x₀ - xstar)‖ := by
        rw [hnext_eq, hφ_add]
        have htri := norm_sub_le (φ I_pos (S.toEuclideanLin v) + φ I_pos r) (φ I_pos r)
        rw [add_sub_cancel_right] at htri
        have := (hφ_le_norm r).1; have := hS_pos v; linarith
      have hneg_next : ‖φ I_neg (f^[n + 1] x₀ - xstar)‖ ≤ (a + 2 * η) * ‖φ I_pos v‖ := by
        rw [hnext_eq, hφ_add]
        have htri := norm_add_le (φ I_neg (S.toEuclideanLin v)) (φ I_neg r)
        have := (hφ_le_norm r).2
        have := (hS_neg v).trans (mul_le_mul_of_nonneg_left hcone ha_pos.le); linarith
      refine ⟨hneg_next.trans ((mul_le_mul_of_nonneg_right haγ (norm_nonneg _)).trans hpos_next),
        ?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hgrow (by linarith)).trans hpos_next
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt_one).atTop_mul_const ht_pos) ε).exists
  have hle_norm := (hind n).2.trans (hφ_le_norm (f^[n] x₀ - xstar)).1
  linarith [hstay n]

/-- If the symmetric linearization `S` at a fixed point `xstar` has an eigenvalue of modulus
strictly exceeding `1`, then `xstar` is not locally asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStableFixedPt_of_symm_eigenvalue_gt_one {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xstar : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) (hfix : Function.IsFixedPt f xstar)
    (hfderiv : HasFDerivAt f S.toEuclideanLin.toContinuousLinearMap xstar)
    (heig : ∃ i : Fin d, 1 < |hS.eigenvalues i|) :
    ¬ IsLocallyAsymptoticallyStableFixedPt f xstar := by
  intro hstab
  obtain ⟨ε, hε_pos, horb⟩ := exists_unstable_orbit_of_symm_eigenvalue_gt_one hS hfix hfderiv heig
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab.2.1 ε hε_pos
  obtain ⟨x, hx, n, hn⟩ := horb δ hδ_pos
  exact not_lt_of_ge hn (hδ x hx n)

private theorem exists_eigenvalue_abs_gt_one_of_norm_gt_one {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.IsHermitian)
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1) (hu_gt : 1 < ‖S.toEuclideanLin u‖) :
    ∃ j : Fin d, 1 < |hS.eigenvalues j| := by
  by_contra! hle
  have hop := norm_toEuclideanLin_le_of_abs_eigenvalues_le S hS zero_le_one hle
  have hbound : ‖S.toEuclideanLin u‖ ≤ 1 * ‖u‖ :=
    (S.toEuclideanLin.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
  rw [hu_norm, mul_one] at hbound; linarith

/-- Instability of gradient-descent critical points: if `f` has fixed point `xstar` and
linearization `I - (1 - q) • H` with symmetric `H`, `q < 1`, and `∃ v, ⟪v, H v⟫ < 0`, then `xstar`
is not locally asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStableFixedPt_of_hessian_inner_neg {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xstar : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {q : ℝ} (hq : q < 1)
    (hfix : Function.IsFixedPt f xstar)
    (hfderiv : HasFDerivAt f
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (1 - q) • H.toEuclideanLin.toContinuousLinearMap) xstar)
    (hneg : ∃ v : EuclideanSpace ℝ (Fin d), ⟪v, H.toEuclideanLin v⟫ < 0) :
    ¬ IsLocallyAsymptoticallyStableFixedPt f xstar := by
  obtain ⟨v, hv⟩ := hneg
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_symmMinEigenvalue H hH
  have hi_neg : hH.eigenvalues i < 0 := hi ▸ symmMinEigenvalue_neg_of_inner_neg H hH hv
  set S : Matrix (Fin d) (Fin d) ℝ := 1 - (1 - q) • H
  have hS : S.IsHermitian := isHermitian_one_sub_smul (1 - q) hH
  have hfderivS : HasFDerivAt f S.toEuclideanLin.toContinuousLinearMap xstar := by
    rwa [toContinuousLinearMap_toEuclideanLin_one_sub_smul]
  have hu_norm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hSu : S.toEuclideanLin (hH.eigenvectorBasis i) =
      (1 - (1 - q) * hH.eigenvalues i) • hH.eigenvectorBasis i := by
    have h1 := DFunLike.congr_fun (toContinuousLinearMap_toEuclideanLin_one_sub_smul (1 - q) H)
      (hH.eigenvectorBasis i)
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap'] at h1
    rw [h1, toEuclideanLin_eigenvectorBasis, smul_smul, sub_smul, one_smul]
  have hgt : 1 < ‖S.toEuclideanLin (hH.eigenvectorBasis i)‖ := by
    rw [hSu, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    have hprod : (1 - q) * hH.eigenvalues i < 0 := mul_neg_of_pos_of_neg (by linarith) hi_neg
    exact (by linarith : 1 < 1 - (1 - q) * hH.eigenvalues i).trans_le (le_abs_self _)
  exact not_isLocallyAsymptoticallyStableFixedPt_of_symm_eigenvalue_gt_one hS hfix hfderivS
    (exists_eigenvalue_abs_gt_one_of_norm_gt_one S hS hu_norm hgt)

/-- Sharpness of the contraction parameter threshold: if `f` has fixed point `xstar` and
linearization `I - (1 - q) • M` with symmetric positive definite `M` and
`q < 1 - 2 / symmMaxEigenvalue M hM`, then `xstar` is not locally asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStableFixedPt_of_lt_threshold {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xstar : EuclideanSpace ℝ (Fin d)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hP : M.PosDef)
    {q : ℝ} (hq : q < 1 - 2 / symmMaxEigenvalue M hM) (hfix : Function.IsFixedPt f xstar)
    (hfderiv : HasFDerivAt f
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (1 - q) • M.toEuclideanLin.toContinuousLinearMap) xstar) :
    ¬ IsLocallyAsymptoticallyStableFixedPt f xstar := by
  have hmax_pos : 0 < symmMaxEigenvalue M hM := symmMaxEigenvalue_pos_of_posDef M hM hP
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_symmMaxEigenvalue M hM
  set S : Matrix (Fin d) (Fin d) ℝ := 1 - (1 - q) • M
  have hS : S.IsHermitian := isHermitian_one_sub_smul (1 - q) hM
  have hfderivS : HasFDerivAt f S.toEuclideanLin.toContinuousLinearMap xstar := by
    rwa [toContinuousLinearMap_toEuclideanLin_one_sub_smul]
  have hu_norm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hSu : S.toEuclideanLin (hM.eigenvectorBasis i) =
      (1 - (1 - q) * hM.eigenvalues i) • hM.eigenvectorBasis i := by
    have h1 := DFunLike.congr_fun (toContinuousLinearMap_toEuclideanLin_one_sub_smul (1 - q) M)
      (hM.eigenvectorBasis i)
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap'] at h1
    rw [h1, toEuclideanLin_eigenvectorBasis, smul_smul, sub_smul, one_smul]
  have hgt : 1 < ‖S.toEuclideanLin (hM.eigenvectorBasis i)‖ := by
    rw [hSu, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, hi]
    have hprod : 2 < (1 - q) * symmMaxEigenvalue M hM := (div_lt_iff₀ hmax_pos).mp (by linarith)
    exact (by linarith : 1 < -(1 - (1 - q) * symmMaxEigenvalue M hM)).trans_le (neg_le_abs _)
  exact not_isLocallyAsymptoticallyStableFixedPt_of_symm_eigenvalue_gt_one hS hfix hfderivS
    (exists_eigenvalue_abs_gt_one_of_norm_gt_one S hS hu_norm hgt)

end Papers.arxiv_2608_25169
