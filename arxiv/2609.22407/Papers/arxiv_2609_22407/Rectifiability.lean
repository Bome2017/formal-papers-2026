module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Abbas, A. Azzouz, "Rectifiability of the
   straight visible boundary and the limits of segment-based Hardy criteria", arXiv:2609.22407,
   https://arxiv.org/abs/2609.22407. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2609_22407.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric

/-!
# Cone Extraction and Countable Rectifiability of Straight Visible Boundaries

Under standard Lean axioms, this module formalizes Section 3 of Abbas
and Azzouz (`arXiv:2609.22407`):

1. **Truncated cones and cone slope (`truncatedCone`, `coneSlope`)**: the open truncated cone
   $K(\xi, v, \kappa, h) := \{\xi + r u : 0 < r < h,\; \|u\| = 1,\; \|u - v\| < \kappa\}$ and slope
   $L(\kappa) := (1 - \kappa^2 / 2) / \sqrt{1 - (1 - \kappa^2 / 2)^2}$ for $\kappa \in (0, 1]$.
2. **Cone property (`ball_of_straightVisible`, `cone_of_straightVisible`, Lemma 3.1)**:
   for $\Omega \subsetneq \mathbb{R}^n$, $x \in \Omega$, and
   $\xi \in \partial^{\mathrm{str}}_{x,\alpha}\Omega$, $\Omega$ contains
   $B(\xi + s \rho v, \alpha s \rho)$ for $s \in (0, 1/2]$ (`\eqref{eq:ball-in-omega}`) and
   $K(\xi, v, \alpha / 2, \rho / 2)$.
3. **Cone avoidance implies a Lipschitz graph (`lipschitzGraph_of_cone_disjoint`, Lemma 3.2)**:
   for $\|v\| = 1$ (forcing $n \ge 1$), $\kappa \in (0, 1]$, $h > 0$, and $S \subseteq \mathbb{R}^n$
   of pairwise distances $< h$ avoiding $K(\xi, v, \kappa, h)$, $S$ is an $L(\kappa)$-Lipschitz
   graph over $v^\perp$, countably $(n - 1)$-rectifiable, with explicit $\mu HE[n - 1]$ bound and
   vanishing $\mu H[s]$ and Hausdorff contents for $s > n - 1$.
4. **Rectifiability (`rectifiable_straightVisibleBoundary`, Theorem 3.3)**:
   $S_x := \partial^{\mathrm{str}}_{x,\alpha}\Omega \cap B(x, C_0 d_\Omega(x))$ is covered by at
   most $N(n, \alpha, C_0)$ Lipschitz graphs of slope $L(\alpha / 4)$, is countably
   $(n - 1)$-rectifiable, has $(n - 1)$-measure/content $\le C(n, \alpha, C_0) d_\Omega(x)^{n-1}$,
   and has zero $s$-content and $s$-measure for all $s > n - 1$.

## Main declarations

* `Papers.arxiv_2609_22407.truncatedCone`, `Papers.arxiv_2609_22407.coneSlope`.
* `Papers.arxiv_2609_22407.ball_of_straightVisible`,
  `Papers.arxiv_2609_22407.cone_of_straightVisible`,
  `Papers.arxiv_2609_22407.disjoint_cone_frontier_of_straightVisible`,
  `Papers.arxiv_2609_22407.disjoint_cone_straightVisibleBoundary`.
* `Papers.arxiv_2609_22407.lipschitzGraph_of_cone_disjoint`,
  `Papers.arxiv_2609_22407.lipschitzGraph_of_diam_lt_and_cone_disjoint`.
* `Papers.arxiv_2609_22407.rectifiable_straightVisibleBoundary`,
  `Papers.arxiv_2609_22407.countablyRectifiable_straightVisibleBoundary`,
  `Papers.arxiv_2609_22407.euclideanHausdorffMeasure_straightVisibleBoundary_le`,
  `Papers.arxiv_2609_22407.hausdorffContent_straightVisibleBoundary_eq_zero_of_lt`,
  `Papers.arxiv_2609_22407.straightVisible_ballHausdorffContent_eq_zero`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:intro}` and `\label{sec:rectifiable}`
  (`\eqref{eq:ball-in-omega}`, `\eqref{eq:cone-uniform}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_22407

/-! ### 1. Open Truncated Cones and Cone Slope Constant -/

section ConeDefs

/-- The open truncated cone $K(\xi, v, \kappa, h) := \{\xi + r u : 0 < r < h,\; \|u\| = 1,\;
\|u - v\| < \kappa\}$ in $\mathbb{R}^n$. -/
def truncatedCone {n : ℕ} (ξ v : EuclideanSpace ℝ (Fin n)) (κ h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ (r : ℝ) (u : EuclideanSpace ℝ (Fin n)),
    0 < r ∧ r < h ∧ ‖u‖ = 1 ∧ dist u v < κ ∧ y = ξ + r • u}

/-- Definitional unfolding of `truncatedCone`. -/
theorem truncatedCone_def {n : ℕ} (ξ v : EuclideanSpace ℝ (Fin n)) (κ h : ℝ) :
    truncatedCone ξ v κ h = {y | ∃ (r : ℝ) (u : EuclideanSpace ℝ (Fin n)),
      0 < r ∧ r < h ∧ ‖u‖ = 1 ∧ dist u v < κ ∧ y = ξ + r • u} := by unfold truncatedCone; rfl

/-- Membership characterization for `truncatedCone`. -/
@[simp]
theorem mem_truncatedCone_iff {n : ℕ} {ξ v y : EuclideanSpace ℝ (Fin n)} {κ h : ℝ} :
    y ∈ truncatedCone ξ v κ h ↔ ∃ (r : ℝ) (u : EuclideanSpace ℝ (Fin n)),
      0 < r ∧ r < h ∧ ‖u‖ = 1 ∧ dist u v < κ ∧ y = ξ + r • u := by unfold truncatedCone; rfl

/-- Monotonicity of `truncatedCone` in aperture $\kappa_1 \le \kappa_2$ and height $h_1 \le h_2$. -/
theorem truncatedCone_mono {n : ℕ} (ξ v : EuclideanSpace ℝ (Fin n))
    {κ₁ κ₂ h₁ h₂ : ℝ} (hκ : κ₁ ≤ κ₂) (hh : h₁ ≤ h₂) :
    truncatedCone ξ v κ₁ h₁ ⊆ truncatedCone ξ v κ₂ h₂ := fun _ hy ↦ by
  rcases mem_truncatedCone_iff.mp hy with ⟨r, u, hr0, hrh, hu, huv, rfl⟩
  exact mem_truncatedCone_iff.mpr ⟨r, u, hr0, hrh.trans_le hh, hu, huv.trans_le hκ, rfl⟩

/-- The Lipschitz slope constant $L(\kappa) := (1 - \kappa^2 / 2) / \sqrt{1 - (1 - \kappa^2 / 2)^2}$
associated with cone aperture $\kappa \in (0, 1]$. -/
noncomputable def coneSlope (κ : ℝ) : ℝ :=
  (1 - κ ^ 2 / 2) / Real.sqrt (1 - (1 - κ ^ 2 / 2) ^ 2)

/-- Definitional unfolding of `coneSlope`. -/
theorem coneSlope_def (κ : ℝ) :
    coneSlope κ = (1 - κ ^ 2 / 2) / Real.sqrt (1 - (1 - κ ^ 2 / 2) ^ 2) := by unfold coneSlope; rfl

/-- Nonnegativity of `coneSlope κ` for $\kappa \in [0, 1]$. -/
theorem coneSlope_nonneg {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) : 0 ≤ coneSlope κ := by
  rw [coneSlope_def]
  exact div_nonneg (by nlinarith) (Real.sqrt_nonneg _)

/-- Strict positivity of `coneSlope κ` for $\kappa \in (0, 1]$. -/
theorem coneSlope_pos {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) : 0 < coneSlope κ := by
  rw [coneSlope_def]
  have hden_sq : 0 < 1 - (1 - κ ^ 2 / 2) ^ 2 := by
    rw [show 1 - (1 - κ ^ 2 / 2) ^ 2 = κ ^ 2 * (1 - κ ^ 2 / 4) by ring]
    exact mul_pos (sq_pos_of_pos hκ₀) (by nlinarith)
  exact div_pos (by nlinarith) (Real.sqrt_pos.mpr hden_sq)

end ConeDefs

/-! ### 2. Interior Balls and Truncated Cones from Straight Visibility (Lemma 3.1) -/

section InteriorCone

/-- Interior open balls along a quantitatively straight visible segment
(`\eqref{eq:ball-in-omega}`): for any domain $\Omega \subsetneq \mathbb{R}^n$, $x \in \Omega$,
$\xi \in \partial^{\mathrm{str}}_{x,\alpha}\Omega$, and $s \in (0, 1/2]$, with $\rho := \|x - \xi\|$
and $v := \rho^{-1}(x - \xi)$, we have $B(\xi + s \rho v, \alpha s \rho) \subseteq \Omega$. -/
theorem ball_of_straightVisible {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {α : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ straightVisibleBoundary Ω x α)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Metric.ball (ξ + (s * dist x ξ) • ((dist x ξ)⁻¹ • (x - ξ))) (α * s * dist x ξ) ⊆ Ω := by
  rw [mem_straightVisibleBoundary_iff, mem_directVisibleBoundary_iff] at hξ
  rcases hξ with ⟨⟨hξ_fr, hξ_seg⟩, hξ_thick⟩
  have hd_pos : 0 < dist x ξ :=
    dist_pos.mpr fun h ↦ hΩ.mem_compl_of_mem_frontier hξ_fr (h ▸ hx)
  rcases hs with ⟨hs0, hs_half⟩
  let t : ℝ := 1 - s
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have hcenter :
      ξ + (s * dist x ξ) • ((dist x ξ)⁻¹ • (x - ξ)) = (1 - t) • x + t • ξ := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
    dsimp [t]; module
  have hzΩ : ξ + (s * dist x ξ) • ((dist x ξ)⁻¹ • (x - ξ)) ∈ Ω :=
    hcenter ▸ hξ_seg t ht0.le ht1
  have hmin : min t (1 - t) = s :=
    (min_eq_right (by dsimp [t]; linarith)).trans (sub_sub_cancel 1 s)
  have hfr :
      α * s * dist x ξ ≤
        frontierDist Ω (ξ + (s * dist x ξ) • ((dist x ξ)⁻¹ • (x - ξ))) := by
    rw [hcenter]; simpa [hmin] using hξ_thick t ht0 ht1
  exact hΩ.ball_subset hzΩ hfr

/-- **Cone Property (Lemma 3.1)**: for any domain
$\Omega \subsetneq \mathbb{R}^n$, $x \in \Omega$, $\alpha \in \mathbb{R}$, and
$\xi \in \partial^{\mathrm{str}}_{x,\alpha}\Omega$, with $\rho := \|x - \xi\|$ and
$v := \rho^{-1}(x - \xi)$, the open truncated cone $K(\xi, v, \alpha / 2, \rho / 2)$ lies inside
$\Omega$. -/
theorem cone_of_straightVisible {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {α : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ straightVisibleBoundary Ω x α) :
    truncatedCone ξ ((dist x ξ)⁻¹ • (x - ξ)) (α / 2) (dist x ξ / 2) ⊆ Ω := by
  intro y hy
  rcases mem_truncatedCone_iff.mp hy with ⟨r, u, hr0, hrh, _, huv, rfl⟩
  have hd_pos : 0 < dist x ξ := by linarith
  have hα_pos : 0 < α := by linarith [dist_nonneg (x := u) (y := (dist x ξ)⁻¹ • (x - ξ))]
  let s : ℝ := r / dist x ξ
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hr0 hd_pos, ((div_lt_iff₀ hd_pos).mpr (by linarith)).le⟩
  refine ball_of_straightVisible hΩ hx hξ hs_mem ?_
  have hs_mul : s * dist x ξ = r := div_mul_cancel₀ r hd_pos.ne'
  rw [Metric.mem_ball, mul_assoc α s (dist x ξ), hs_mul, dist_eq_norm]
  have hsub : (ξ + r • u) - (ξ + r • ((dist x ξ)⁻¹ • (x - ξ))) =
      r • (u - (dist x ξ)⁻¹ • (x - ξ)) := by module
  rw [hsub, norm_smul, Real.norm_of_nonneg hr0.le, ← dist_eq_norm]
  exact (mul_lt_mul_of_pos_left huv hr0).trans (by nlinarith [mul_pos hr0 hα_pos])

/-- The interior cone of $\xi \in \partial^{\mathrm{str}}_{x,\alpha}\Omega$ is disjoint from
$\partial\Omega$. -/
theorem disjoint_cone_frontier_of_straightVisible {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {α : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ straightVisibleBoundary Ω x α) :
    Disjoint (truncatedCone ξ ((dist x ξ)⁻¹ • (x - ξ)) (α / 2) (dist x ξ / 2)) (frontier Ω) :=
  Set.disjoint_left.mpr fun _ hy hfr ↦
    hΩ.mem_compl_of_mem_frontier hfr (cone_of_straightVisible hΩ hx hξ hy)

/-- The interior cone of $\xi \in \partial^{\mathrm{str}}_{x,\alpha}\Omega$ is disjoint from
$\partial^{\mathrm{str}}_{x,\alpha}\Omega$. -/
theorem disjoint_cone_straightVisibleBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {α : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ straightVisibleBoundary Ω x α) :
    Disjoint (truncatedCone ξ ((dist x ξ)⁻¹ • (x - ξ)) (α / 2) (dist x ξ / 2))
      (straightVisibleBoundary Ω x α) :=
  (disjoint_cone_frontier_of_straightVisible hΩ hx hξ).mono_right
    (straightVisibleBoundary_subset_frontier Ω x α)

end InteriorCone

/-! ### 3. Cone Avoidance Implies a Lipschitz Graph (Lemma 3.2) -/

section ConeToGraph

private theorem dim_pos_of_norm_eq_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    1 ≤ n := by
  by_contra h0
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos h0
  simp [Subsingleton.elim v 0] at hv

private theorem orthogonal_decomp_unit {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (w : EuclideanSpace ℝ (Fin n)) :
    w = ⟪v, w⟫_ℝ • v + ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto w : EuclideanSpace ℝ (Fin n)) ∧
    ‖w‖ ^ 2 = ⟪v, w⟫_ℝ ^ 2 + ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto w‖ ^ 2 := by
  have hsum := (ℝ ∙ v).starProjection_add_starProjection_orthogonal w
  have hunit := Submodule.starProjection_unit_singleton ℝ hv w
  refine ⟨?_, ?_⟩
  · calc w = (ℝ ∙ v).starProjection w + (ℝ ∙ v)ᗮ.starProjection w := hsum.symm
      _ = ⟪v, w⟫_ℝ • v + ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto w : EuclideanSpace ℝ (Fin n)) := by
          rw [hunit]; rfl
  · have hpyth := (ℝ ∙ v).norm_sq_eq_add_norm_sq_starProjection w
    rw [hunit, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs] at hpyth
    exact hpyth

private theorem abs_inner_le_coneSlope_mul_norm_orthogonalProjection {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {κ h : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hdiam : ∀ y ∈ S, ∀ z ∈ S, dist y z < h)
    (hcone : ∀ ξ ∈ S, Disjoint (truncatedCone ξ v κ h) S)
    {ξ ξ' : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ S) (hξ' : ξ' ∈ S) :
    |⟪v, ξ' - ξ⟫_ℝ| ≤ coneSlope κ * ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto (ξ' - ξ)‖ := by
  by_cases h_eq : ξ = ξ'
  · subst h_eq; simp
  have hr_pos : 0 < dist ξ ξ' := dist_pos.mpr h_eq
  let r : ℝ := dist ξ ξ'
  have hr_lt : r < h := hdiam ξ hξ ξ' hξ'
  let u : EuclideanSpace ℝ (Fin n) := r⁻¹ • (ξ' - ξ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← dist_eq_norm,
      dist_comm ξ' ξ, inv_mul_cancel₀ hr_pos.ne']
  have hξ'_eq : ξ' = ξ + r • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  have hξ_eq : ξ = ξ' + r • (-u) := by
    dsimp [u]; rw [smul_neg, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel
  have huv1 : κ ≤ dist u v := by
    by_contra hlt
    have hmem : ξ' ∈ truncatedCone ξ v κ h :=
      mem_truncatedCone_iff.mpr ⟨r, u, hr_pos, hr_lt, hu_norm, not_le.mp hlt, hξ'_eq⟩
    exact (Set.disjoint_right.mp (hcone ξ hξ) hξ') hmem
  have huv2 : κ ≤ dist (-u) v := by
    by_contra hlt
    have hmem : ξ ∈ truncatedCone ξ' v κ h :=
      mem_truncatedCone_iff.mpr ⟨r, -u, hr_pos, hr_lt, by simp [hu_norm], not_le.mp hlt, hξ_eq⟩
    exact (Set.disjoint_right.mp (hcone ξ' hξ') hξ) hmem
  have hsq1 : κ ^ 2 ≤ 2 - 2 * ⟪u, v⟫_ℝ := by
    have hle : κ ^ 2 ≤ dist u v ^ 2 := by nlinarith [hκ₀.le]
    rw [dist_eq_norm, norm_sub_sq_real, hu_norm, hv] at hle; linarith
  have hsq2 : κ ^ 2 ≤ 2 + 2 * ⟪u, v⟫_ℝ := by
    have hle : κ ^ 2 ≤ dist (-u) v ^ 2 := by nlinarith [hκ₀.le]
    rw [dist_eq_norm, norm_sub_sq_real, norm_neg, hu_norm, hv, inner_neg_left] at hle; linarith
  let c : ℝ := 1 - κ ^ 2 / 2
  have hc_pos : 0 < c := by dsimp [c]; nlinarith
  have habs_uv : |⟪v, u⟫_ℝ| ≤ c := by
    rw [real_inner_comm, abs_le]; dsimp [c]; constructor <;> linarith
  have hpyth := (orthogonal_decomp_unit hv u).2
  rw [hu_norm, one_pow] at hpyth
  have huv_sq : ⟪v, u⟫_ℝ ^ 2 ≤ c ^ 2 := by
    nlinarith [sq_abs ⟪v, u⟫_ℝ, abs_nonneg ⟪v, u⟫_ℝ]
  have hP_sq : 1 - c ^ 2 ≤ ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto u‖ ^ 2 := by linarith
  have hden_pos : 0 < 1 - c ^ 2 := by
    have hid : 1 - c ^ 2 = κ ^ 2 * (1 - κ ^ 2 / 4) := by dsimp [c]; ring
    rw [hid]; exact mul_pos (sq_pos_of_pos hκ₀) (by nlinarith)
  let s₀ : ℝ := Real.sqrt (1 - c ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hden_pos
  have hs₀_le : s₀ ≤ ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto u‖ :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt hden_pos.le]; exact hP_sq) (norm_nonneg _)
  have hu_ineq : |⟪v, u⟫_ℝ| ≤ coneSlope κ * ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto u‖ := by
    rw [coneSlope_def]
    change |⟪v, u⟫_ℝ| ≤ (c / s₀) * ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto u‖
    have h1 : c = (c / s₀) * s₀ := (div_mul_cancel₀ c hs₀_pos.ne').symm
    have h2 : (c / s₀) * s₀ ≤ (c / s₀) * ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto u‖ :=
      mul_le_mul_of_nonneg_left hs₀_le (div_nonneg hc_pos.le hs₀_pos.le)
    linarith
  have hdiff : ξ' - ξ = r • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  rw [hdiff, inner_smul_right, abs_mul, abs_of_pos hr_pos, map_smul, norm_smul,
    Real.norm_of_nonneg hr_pos.le]
  nlinarith

/-- **Cone Avoidance Implies a Lipschitz Graph (Lemma 3.2)**:
for any unit vector $v \in S^{n - 1}$, $\kappa \in (0, 1]$, $h \in \mathbb{R}$, and
$S \subseteq \mathbb{R}^n$ satisfying $\mathrm{dist}(y, z) < h$ for all $y, z \in S$ and
$K(\xi, v, \kappa, h) \cap S = \emptyset$ for all $\xi \in S$, the set $S$ is the graph over its
orthogonal projection onto $v^\perp$ of a `coneSlope κ`-Lipschitz function, is countably
$(n - 1)$-rectifiable, satisfies $\mu HE[n - 1](S) \le (1 + L(\kappa)^2)^{(n - 1)/2} \omega_{n - 1}
(\mathrm{diam}\, S)^{n - 1}$, and has zero $\mu H[s]$ and Hausdorff contents for $s > n - 1$. -/
theorem lipschitzGraph_of_cone_disjoint {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {κ h : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hdiam : ∀ y ∈ S, ∀ z ∈ S, dist y z < h)
    (hdisj : ∀ ξ ∈ S, Disjoint (truncatedCone ξ v κ h) S) :
    (∃ (e : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)))
       (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
       LipschitzWith (Real.toNNReal (coneSlope κ)) f ∧
       (∀ ξ ∈ S, ξ = f (e ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ξ)) • v +
         ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ξ : EuclideanSpace ℝ (Fin n))) ∧
       S = (fun w : (ℝ ∙ v)ᗮ ↦ (w : EuclideanSpace ℝ (Fin n)) + f (e w) • v) ''
         ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto '' S)) ∧
    TauCeti.CountablyRectifiable (n - 1) S ∧
    μHE[n - 1] S ≤
      ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        Metric.ediam S ^ (n - 1) ∧
    ∀ s : ℝ, (n : ℝ) - 1 < s →
      μH[s] S = 0 ∧ ballHausdorffContent s S = 0 ∧ MeasureTheory.hausdorffContent s S = 0 := by
  classical
  have hn : 1 ≤ n := dim_pos_of_norm_eq_one hv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by simp [Nat.sub_add_cancel hn]⟩
  let P := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto
  let e : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (n - 1)
      (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))).repr
  let π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) := fun z ↦ e (P z)
  have hπ_lip : LipschitzWith 1 π := by
    have hcomp := e.lipschitzWith.comp (ℝ ∙ v)ᗮ.lipschitzWith_orthogonalProjectionOnto
    rw [mul_one] at hcomp; exact hcomp
  have hπ_norm : ∀ w : EuclideanSpace ℝ (Fin n), ‖π w‖ = ‖P w‖ := fun w ↦ e.norm_map (P w)
  have hπ_sub : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n), π z₁ - π z₂ = π (z₁ - z₂) :=
    fun _ _ ↦ by simp [π]
  have hslope : ∀ ξ ∈ S, ∀ ξ' ∈ S, |⟪v, ξ' - ξ⟫_ℝ| ≤ coneSlope κ * ‖P (ξ' - ξ)‖ :=
    fun ξ hξ ξ' hξ' ↦
      abs_inner_le_coneSlope_mul_norm_orthogonalProjection hv hκ₀ hκ₁ hdiam hdisj hξ hξ'
  have hπ_inj : Set.InjOn π S := by
    intro ξ hξ ξ' hξ' h_eq
    have hP0 : P (ξ' - ξ) = 0 := by
      rw [← norm_eq_zero, ← hπ_norm, ← hπ_sub, h_eq, sub_self, norm_zero]
    have hinner0 : ⟪v, ξ' - ξ⟫_ℝ = 0 := by
      have hle := hslope ξ hξ ξ' hξ'
      rwa [hP0, norm_zero, mul_zero, abs_nonpos_iff] at hle
    have hdecomp := (orthogonal_decomp_unit hv (ξ' - ξ)).1
    rw [hinner0, hP0, zero_smul, Submodule.coe_zero, add_zero, sub_eq_zero] at hdecomp
    exact hdecomp.symm
  let f₀ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun y ↦ if hy : y ∈ π '' S then ⟪v, hy.choose⟫_ℝ else 0
  have hf₀_apply : ∀ ξ ∈ S, f₀ (π ξ) = ⟪v, ξ⟫_ℝ := fun ξ hξ ↦ by
    have hy : π ξ ∈ π '' S := ⟨ξ, hξ, rfl⟩
    have heq : hy.choose = ξ := hπ_inj hy.choose_spec.1 hξ hy.choose_spec.2
    dsimp only [f₀]; split_ifs; rw [heq]
  have hf₀_lip : LipschitzOnWith (Real.toNNReal (coneSlope κ)) f₀ (π '' S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro y₁ ⟨ξ₁, hξ₁, rfl⟩ y₂ ⟨ξ₂, hξ₂, rfl⟩
    rw [hf₀_apply ξ₁ hξ₁, hf₀_apply ξ₂ hξ₂, Real.dist_eq, ← inner_sub_right,
      Real.coe_toNNReal _ (coneSlope_nonneg hκ₀.le hκ₁), dist_eq_norm, hπ_sub, hπ_norm]
    exact hslope ξ₂ hξ₂ ξ₁ hξ₁
  obtain ⟨f, hf_lip, hf_ext⟩ := hf₀_lip.extend_real
  have hf_apply : ∀ ξ ∈ S, f (π ξ) = ⟪v, ξ⟫_ℝ := fun ξ hξ ↦
    (hf_ext ⟨ξ, hξ, rfl⟩).symm.trans (hf₀_apply ξ hξ)
  have hgraph : ∀ ξ ∈ S, ξ = f (e (P ξ)) • v + (P ξ : EuclideanSpace ℝ (Fin n)) := fun ξ hξ ↦ by
    have hdecomp := (orthogonal_decomp_unit hv ξ).1
    rwa [← hf_apply ξ hξ] at hdecomp
  have hgraph_eq :
      S = (fun w : (ℝ ∙ v)ᗮ ↦ (w : EuclideanSpace ℝ (Fin n)) + f (e w) • v) '' (P '' S) := by
    ext ξ; refine ⟨fun hξ ↦ ⟨P ξ, ⟨ξ, hξ, rfl⟩, ?_⟩, ?_⟩
    · dsimp only; rw [add_comm]; exact (hgraph ξ hξ).symm
    · rintro ⟨_, ⟨ξ₀, hξ₀, rfl⟩, rfl⟩; dsimp only; rw [add_comm, ← hgraph ξ₀ hξ₀]; exact hξ₀
  let g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ f y • v + (e.symm y : EuclideanSpace ℝ (Fin n))
  have hg_img : S ⊆ g '' (π '' S) := fun ξ hξ ↦
    ⟨π ξ, ⟨ξ, hξ, rfl⟩, by dsimp [g, π]; rw [e.symm_apply_apply]; exact (hgraph ξ hξ).symm⟩
  let Lg : ℝ≥0 := Real.toNNReal (Real.sqrt (1 + coneSlope κ ^ 2))
  have hg_lip : LipschitzWith Lg g := by
    rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
    have horth :
        ⟪(f y₁ - f y₂) • v, ((e.symm (y₁ - y₂) : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
      rw [inner_smul_left, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Subtype.coe_prop _), mul_zero]
    have hsub : g y₁ - g y₂ =
        (f y₁ - f y₂) • v + ((e.symm (y₁ - y₂) : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin n)) := by
      dsimp [g]; rw [map_sub, Submodule.coe_sub]; module
    have hnorm_sq : ‖g y₁ - g y₂‖ ^ 2 = (f y₁ - f y₂) ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
      rw [hsub, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      simp only [← sq, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, Submodule.norm_coe,
        e.symm.norm_map]
    have hf_dist : |f y₁ - f y₂| ≤ coneSlope κ * ‖y₁ - y₂‖ := by
      have h1 := hf_lip.dist_le_mul y₁ y₂
      rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (coneSlope_nonneg hκ₀.le hκ₁)] at h1
    have hle_sq : ‖g y₁ - g y₂‖ ^ 2 ≤ (Real.sqrt (1 + coneSlope κ ^ 2) * ‖y₁ - y₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_abs (f y₁ - f y₂), abs_nonneg (f y₁ - f y₂),
        coneSlope_nonneg hκ₀.le hκ₁, norm_nonneg (y₁ - y₂)]
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact le_of_sq_le_sq hle_sq (by positivity)
  have hrect : TauCeti.CountablyRectifiable (n - 1) S :=
    (TauCeti.CountablyRectifiable.of_lipschitzOnWith hg_lip.lipschitzOnWith).mono hg_img
  have hmeas : μHE[n - 1] S ≤
      ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        Metric.ediam S ^ (n - 1) := by
    have h1 : μHE[n - 1] S ≤ μHE[n - 1] (g '' (π '' S)) := measure_mono hg_img
    have h2 : μHE[n - 1] (g '' (π '' S)) ≤ (Lg : ℝ≥0∞) ^ (n - 1) * μHE[n - 1] (π '' S) :=
      hg_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)
    have hLg_eq : (Lg : ℝ≥0∞) ^ (n - 1) =
        ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
        mul_comm, ← div_eq_mul_inv, Nat.cast_sub hn, Nat.cast_one]
    have hvol : μHE[n - 1] (π '' S) ≤
        Metric.ediam S ^ (n - 1) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume (n - 1)]
      have hiso := Measure.addHaar_le_ediam_div_two_pow_mul_addHaar_ball volume (π '' S)
      rw [finrank_euclideanSpace_fin] at hiso
      have hed_half : Metric.ediam (π '' S) / 2 ≤ Metric.ediam S :=
        ENNReal.half_le_self.trans ((hπ_lip.ediam_image_le S).trans_eq (one_mul _))
      exact hiso.trans (by gcongr)
    calc μHE[n - 1] S
        ≤ (Lg : ℝ≥0∞) ^ (n - 1) * μHE[n - 1] (π '' S) := h1.trans h2
      _ ≤ ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) *
            (Metric.ediam S ^ (n - 1) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) := by
          rw [hLg_eq]; gcongr
      _ = ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
            Metric.ediam S ^ (n - 1) := by ring
  refine ⟨⟨e, f, hf_lip, hgraph, hgraph_eq⟩, hrect, hmeas, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
  have hediam_le : Metric.ediam S ≤ ENNReal.ofReal h :=
    Metric.ediam_le fun y hy z hz ↦
      edist_dist y z ▸ ENNReal.ofReal_le_ofReal (hdiam y hy z hz).le
  have hS_ne_top : Metric.ediam S ≠ ⊤ := (hediam_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hrhs_lt_top :
      ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        Metric.ediam S ^ (n - 1) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hS_ne_top))
  have hμH_ne_top : μH[((n - 1 : ℕ) : ℝ)] S ≠ ∞ :=
    (Measure.euclideanHausdorffMeasure_lt_top_iff.mp (hmeas.trans_lt hrhs_lt_top)).ne
  have hlt : ((n - 1 : ℕ) : ℝ) < s := by rw [Nat.cast_sub hn, Nat.cast_one]; exact hs
  have hμHs : μH[s] S = 0 := (Measure.hausdorffMeasure_zero_or_top hlt S).resolve_right hμH_ne_top
  have hball : ballHausdorffContent s S = 0 :=
    (ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero hs_pos.le S).mpr hμHs
  exact ⟨hμHs, hball,
    (ballHausdorffContent_eq_zero_iff_hausdorffContent_eq_zero hs_pos.le S).mp hball⟩

/-- Bounded `Metric.diam` specialization of Lemma 3.2, stating the
$(n - 1)$-measure bound via `Metric.diam S` (`0 ≤ Metric.diam S < h` forces $h > 0$). -/
theorem lipschitzGraph_of_diam_lt_and_cone_disjoint {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {κ h : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_bdd : Bornology.IsBounded S)
    (hS_diam : Metric.diam S < h)
    (hdisj : ∀ ξ ∈ S, Disjoint (truncatedCone ξ v κ h) S) :
    (∃ (e : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)))
       (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
       LipschitzWith (Real.toNNReal (coneSlope κ)) f ∧
       S = (fun w : (ℝ ∙ v)ᗮ ↦ (w : EuclideanSpace ℝ (Fin n)) + f (e w) • v) ''
         ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto '' S)) ∧
    TauCeti.CountablyRectifiable (n - 1) S ∧
    μHE[n - 1] S ≤ ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2) *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)).toReal *
      Metric.diam S ^ (n - 1)) ∧
    ∀ s : ℝ, (n : ℝ) - 1 < s →
      μH[s] S = 0 ∧ ballHausdorffContent s S = 0 ∧ MeasureTheory.hausdorffContent s S = 0 := by
  have hdist : ∀ y ∈ S, ∀ z ∈ S, dist y z < h := fun _ hy _ hz ↦
    (Metric.dist_le_diam_of_mem hS_bdd hy hz).trans_lt hS_diam
  obtain ⟨⟨e, f, hf, _, hgraph_eq⟩, hrect, hmeas, hnull⟩ :=
    lipschitzGraph_of_cone_disjoint hv hκ₀ hκ₁ hdist hdisj
  refine ⟨⟨e, f, hf, hgraph_eq⟩, hrect, ?_, hnull⟩
  let ballVol : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)).toReal
  have hvol_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) =
      ENNReal.ofReal ballVol := (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hediam_eq : Metric.ediam S = ENNReal.ofReal (Metric.diam S) :=
    (ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hS_bdd)).symm
  have hmeas' : μHE[n - 1] S ≤ ENNReal.ofReal ((1 + coneSlope κ ^ 2) ^ (((n : ℝ) - 1) / 2)) *
      ENNReal.ofReal ballVol * ENNReal.ofReal (Metric.diam S) ^ (n - 1) := by
    simpa only [← hvol_eq, ← hediam_eq] using hmeas
  exact hmeas'.trans_eq (by
    rw [← ENNReal.ofReal_pow Metric.diam_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)])

end ConeToGraph

/-! ### 4. Rectifiability of the Quantitatively Straight Visible Boundary (Theorem 3.3) -/

section Rectifiability

/-- **Rectifiability of the Straight Visible Boundary (Theorem 3.3)**:
for every dimension $n$, thickness $\alpha \in (0, 1]$, and radius factor $C_0 \ge 1$, there exist
$N \in \mathbb{N}_{>0}$ and $C > 0$ depending only on $(n, \alpha, C_0)$ such that for every domain
$\Omega \subsetneq \mathbb{R}^n$ and $x \in \Omega$, the localized straight visible boundary
$S_x := \partial^{\mathrm{str}}_{x,\alpha}\Omega \cap B(x, C_0 d_\Omega(x))$ is covered by at most
$N$ Lipschitz graphs of slope `coneSlope (α / 4)` over hyperplanes, is countably
$(n - 1)$-rectifiable, satisfies $(n - 1)$-dimensional measure and content bounds
$\le C d_\Omega(x)^{n - 1}$, and has vanishing $s$-dimensional Hausdorff content and measure for
every $s > n - 1$. -/
theorem rectifiable_straightVisibleBoundary (n : ℕ)
    {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 1 ≤ C₀) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsDomain Ω →
        ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ Ω →
        let Sx := straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)
        (∃ (m : ℕ) (_ : m ≤ N)
           (v : Fin m → EuclideanSpace ℝ (Fin n))
           (e : ∀ i, (ℝ ∙ v i)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)))
           (f : Fin m → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
           (∀ i, ‖v i‖ = 1) ∧
           (∀ i, LipschitzWith (Real.toNNReal (coneSlope (α / 4))) (f i)) ∧
           Sx ⊆ ⋃ i : Fin m,
             {ξ | ξ = f i (e i ((ℝ ∙ v i)ᗮ.orthogonalProjectionOnto ξ)) • v i +
               ((ℝ ∙ v i)ᗮ.orthogonalProjectionOnto ξ : EuclideanSpace ℝ (Fin n))}) ∧
        TauCeti.CountablyRectifiable (n - 1) Sx ∧
        (μHE[n - 1] Sx ≤ ENNReal.ofReal (C * frontierDist Ω x ^ (n - 1)) ∧
          μH[(n : ℝ) - 1] Sx ≤ ENNReal.ofReal (C * frontierDist Ω x ^ (n - 1)) ∧
          ballHausdorffContent ((n : ℝ) - 1) Sx ≤
            ENNReal.ofReal (C * frontierDist Ω x ^ (n - 1))) ∧
        ∀ s : ℝ, (n : ℝ) - 1 < s →
          ballHausdorffContent s Sx = 0 ∧
          MeasureTheory.hausdorffContent s Sx = 0 ∧
          μH[s] Sx = 0 := by
  classical
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  obtain ⟨V₀, hV₀_sub, hV₀_fin, hV₀_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (by positivity : 0 < α / 8)
  obtain ⟨Z₀, _, hZ₀_fin, hZ₀_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) C₀)
      (by positivity : (0 : ℝ) < 1 / 8)
  let V : Finset (EuclideanSpace ℝ (Fin n)) := hV₀_fin.toFinset
  let Z : Finset (EuclideanSpace ℝ (Fin n)) := hZ₀_fin.toFinset
  have hV_norm : ∀ v ∈ V, ‖v‖ = 1 := fun v hv ↦ by
    simpa using hV₀_sub (hV₀_fin.mem_toFinset.mp hv)
  have hV_cov : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ⋃ v ∈ V, Metric.ball v (α / 8) :=
    by simpa [V, hV₀_fin.mem_toFinset] using hV₀_cov
  have hZ_cov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) C₀ ⊆
      ⋃ z ∈ Z, Metric.ball z (1 / 8) := by
    simpa [Z, hZ₀_fin.mem_toFinset] using hZ₀_cov
  let N : ℕ := V.card * Z.card + 1
  let A : ℝ :=
    (1 + coneSlope (α / 4) ^ 2) ^ (((n : ℝ) - 1) / 2) *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)).toReal *
      (1 / 4 : ℝ) ^ (n - 1)
  have hA_nonneg : 0 ≤ A := by positivity
  let C_HE : ℝ := (N : ℝ) * A + 1
  let κ_norm : ℝ≥0∞ :=
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) / 2 ^ (n - 1)
  let C : ℝ := max C_HE (κ_norm⁻¹.toReal * C_HE)
  have hCHE_pos : 0 < C_HE := by positivity
  refine ⟨N, C, Nat.succ_pos _, hCHE_pos.trans_le (le_max_left _ _), fun {Ω} hΩ {x} hx ↦ ?_⟩
  dsimp only
  set Sx : Set (EuclideanSpace ℝ (Fin n)) :=
    straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)
  have hn : 1 ≤ n := hΩ.dim_pos
  let d : ℝ := frontierDist Ω x
  have hd_pos : 0 < d := hΩ.frontierDist_pos hx
  let P := V ×ˢ Z
  let m : ℕ := P.card
  have hm_le : m ≤ N := by dsimp [m, P, N]; rw [Finset.card_product]; exact Nat.le_succ _
  let idx : Fin m ≃ P := P.equivFin.symm
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (idx i).1.1
  let z : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (idx i).1.2
  have hv_norm : ∀ i : Fin m, ‖v i‖ = 1 :=
    fun i ↦ hV_norm (v i) (Finset.mem_product.mp (idx i).2).1
  let S : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    {ξ ∈ Sx | dist ((dist x ξ)⁻¹ • (x - ξ)) (v i) < α / 8 ∧ dist ξ (x + d • z i) < d / 8}
  have hSx_cov : Sx ⊆ ⋃ i : Fin m, S i := by
    intro ξ hξ
    have hd_le_dist : d ≤ dist x ξ :=
      frontierDist_le_dist_of_mem_frontier (straightVisibleBoundary_subset_frontier Ω x α hξ.1)
    have hdist_pos : 0 < dist x ξ := hd_pos.trans_le hd_le_dist
    let w : EuclideanSpace ℝ (Fin n) := d⁻¹ • (ξ - x)
    have hw_mem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) C₀ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        ← dist_eq_norm]
      nlinarith [Metric.mem_ball.mp hξ.2, inv_pos.mpr hd_pos, mul_inv_cancel₀ hd_pos.ne', hC₀_pos]
    obtain ⟨z₀, hz₀_mem, hz₀_ball⟩ := mem_iUnion₂.mp (hZ_cov hw_mem)
    let u : EuclideanSpace ℝ (Fin n) := (dist x ξ)⁻¹ • (x - ξ)
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdist_pos.le),
        ← dist_eq_norm, inv_mul_cancel₀ hdist_pos.ne']
    obtain ⟨v₀, hv₀_mem, hv₀_ball⟩ := mem_iUnion₂.mp (hV_cov hu_mem)
    let p : P := ⟨(v₀, z₀), Finset.mem_product.mpr ⟨hv₀_mem, hz₀_mem⟩⟩
    let i : Fin m := P.equivFin p
    have hvi : v i = v₀ := by dsimp [v, idx, i, p]; rw [Equiv.symm_apply_apply]
    have hzi : z i = z₀ := by dsimp [z, idx, i, p]; rw [Equiv.symm_apply_apply]
    refine mem_iUnion.mpr ⟨i, hξ, hvi ▸ Metric.mem_ball.mp hv₀_ball, ?_⟩
    rw [hzi, dist_eq_norm]
    have hsub : ξ - (x + d • z₀) = d • (w - z₀) := by
      dsimp [w]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hd_pos.le, ← dist_eq_norm]
    linarith [mul_lt_mul_of_pos_left (Metric.mem_ball.mp hz₀_ball) hd_pos]
  have hS_dist : ∀ i : Fin m, ∀ y ∈ S i, ∀ w ∈ S i, dist y w < d / 4 := by
    intro i y hy w hw
    have h2 : dist (x + d • z i) w < d / 8 := by rw [dist_comm]; exact hw.2.2
    linarith [hy.2.2, dist_triangle y (x + d • z i) w]
  have hS_diam_le : ∀ i : Fin m, Metric.ediam (S i) ≤ ENNReal.ofReal (d / 4) :=
    fun i ↦ Metric.ediam_le fun y hy w hw ↦
      edist_dist y w ▸ ENNReal.ofReal_le_ofReal (hS_dist i y hy w hw).le
  have hS_cone : ∀ i : Fin m, ∀ ξ ∈ S i,
      Disjoint (truncatedCone ξ (v i) (α / 4) (d / 2)) (S i) := by
    intro i ξ hξ
    rw [Set.disjoint_left]
    intro y hy hyS
    have hyΩ : y ∈ Ω := by
      rcases mem_truncatedCone_iff.mp hy with ⟨r, u, hr0, hrd, hu_norm, huv, rfl⟩
      have hd_le_dist : d ≤ dist x ξ := frontierDist_le_dist_of_mem_frontier
        (straightVisibleBoundary_subset_frontier Ω x α hξ.1.1)
      have huv' : dist u ((dist x ξ)⁻¹ • (x - ξ)) < α / 2 := by
        have hvξ : dist (v i) ((dist x ξ)⁻¹ • (x - ξ)) < α / 8 := by rw [dist_comm]; exact hξ.2.1
        linarith [dist_triangle u (v i) ((dist x ξ)⁻¹ • (x - ξ))]
      exact cone_of_straightVisible hΩ hx hξ.1.1
        (mem_truncatedCone_iff.mpr ⟨r, u, hr0, hrd.trans_le (by linarith), hu_norm, huv', rfl⟩)
    exact hΩ.mem_compl_of_mem_frontier
      (straightVisibleBoundary_subset_frontier Ω x α hyS.1.1) hyΩ
  have hpiece := fun i : Fin m ↦
    lipschitzGraph_of_cone_disjoint (hv_norm i) (by positivity) (by linarith)
      (fun y hy w hw ↦ (hS_dist i y hy w hw).trans (by linarith)) (hS_cone i)
  choose graph_i hrect hmeas hnull using hpiece
  choose e f hf hgraph _ using graph_i
  refine ⟨⟨m, hm_le, v, e, f, hv_norm, hf, ?_⟩,
    (TauCeti.CountablyRectifiable.iUnion hrect).mono hSx_cov, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨i, hξi⟩ := mem_iUnion.mp (hSx_cov hξ)
    exact mem_iUnion.mpr ⟨i, hgraph i ξ hξi⟩
  · have hmeas_piece : ∀ i : Fin m, μHE[n - 1] (S i) ≤ ENNReal.ofReal (A * d ^ (n - 1)) := by
      intro i
      let ballVol : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)).toReal
      have hvol_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) =
          ENNReal.ofReal ballVol := (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
      have hmeas' : μHE[n - 1] (S i) ≤
          ENNReal.ofReal ((1 + coneSlope (α / 4) ^ 2) ^ (((n : ℝ) - 1) / 2)) *
            ENNReal.ofReal ballVol * Metric.ediam (S i) ^ (n - 1) := by
        simpa only [← hvol_eq] using hmeas i
      calc μHE[n - 1] (S i)
          ≤ ENNReal.ofReal ((1 + coneSlope (α / 4) ^ 2) ^ (((n : ℝ) - 1) / 2)) *
              ENNReal.ofReal ballVol * ENNReal.ofReal (d / 4) ^ (n - 1) :=
            hmeas'.trans (by gcongr; exact hS_diam_le i)
        _ = ENNReal.ofReal ((1 + coneSlope (α / 4) ^ 2) ^ (((n : ℝ) - 1) / 2)) *
              ENNReal.ofReal ballVol *
              (ENNReal.ofReal ((1 / 4 : ℝ) ^ (n - 1)) * ENNReal.ofReal (d ^ (n - 1))) := by
            have hd4 : ENNReal.ofReal (d / 4) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal d := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            rw [hd4, mul_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hd_pos.le]
        _ = ENNReal.ofReal (A * d ^ (n - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [A]; ring
    have hsum : μHE[n - 1] Sx ≤ ∑ _ : Fin m, ENNReal.ofReal (A * d ^ (n - 1)) :=
      (measure_mono hSx_cov).trans
        ((measure_iUnion_fintype_le μHE[n - 1] S).trans (Finset.sum_le_sum fun i _ ↦ hmeas_piece i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hm_le_real : (m : ℝ≥0∞) ≤ ENNReal.ofReal (N : ℝ) := by
      rw [ENNReal.ofReal_natCast]; exact Nat.cast_le.mpr hm_le
    have hd_pow_nn : 0 ≤ d ^ (n - 1) := pow_nonneg hd_pos.le (n - 1)
    have hμHE_CHE : μHE[n - 1] Sx ≤ ENNReal.ofReal (C_HE * d ^ (n - 1)) := by
      calc μHE[n - 1] Sx
          ≤ ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (A * d ^ (n - 1)) :=
            hsum.trans (by gcongr)
        _ = ENNReal.ofReal ((N : ℝ) * (A * d ^ (n - 1))) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg N)).symm
        _ ≤ ENNReal.ofReal (C_HE * d ^ (n - 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hNC : (N : ℝ) * A ≤ C_HE := by dsimp [C_HE]; linarith
            exact (by ring : (N : ℝ) * (A * d ^ (n - 1)) = ((N : ℝ) * A) * d ^ (n - 1)).trans_le
              (mul_le_mul_of_nonneg_right hNC hd_pow_nn)
    have hμHE_C : μHE[n - 1] Sx ≤ ENNReal.ofReal (C * d ^ (n - 1)) :=
      hμHE_CHE.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_pow_nn))
    have hκ0 : κ_norm ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero (n - 1)
    have hκtop : κ_norm ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top (n - 1)
    have hdim_eq : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hμH_eq : μH[(n : ℝ) - 1] Sx = κ_norm⁻¹ * μHE[n - 1] Sx := by
      rw [hdim_eq, TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (n - 1),
        _root_.smul_apply, smul_eq_mul]
      change μH[((n - 1 : ℕ) : ℝ)] Sx = κ_norm⁻¹ * (κ_norm * μH[((n - 1 : ℕ) : ℝ)] Sx)
      rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκtop, one_mul]
    have hκinv_eq : κ_norm⁻¹ = ENNReal.ofReal κ_norm⁻¹.toReal :=
      (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hκ0)).symm
    have hμH_C : μH[(n : ℝ) - 1] Sx ≤ ENNReal.ofReal (C * d ^ (n - 1)) := by
      rw [hμH_eq, hκinv_eq]
      calc ENNReal.ofReal κ_norm⁻¹.toReal * μHE[n - 1] Sx
          ≤ ENNReal.ofReal κ_norm⁻¹.toReal * ENNReal.ofReal (C_HE * d ^ (n - 1)) := by gcongr
        _ = ENNReal.ofReal (κ_norm⁻¹.toReal * C_HE * d ^ (n - 1)) := by
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc]
        _ ≤ ENNReal.ofReal (C * d ^ (n - 1)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hd_pow_nn)
    have hdim_nonneg : 0 ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
    have hball_le_μH : ballHausdorffContent ((n : ℝ) - 1) Sx ≤ μH[(n : ℝ) - 1] Sx := by
      refine (ballHausdorffContent_le_hausdorffContent Sx ?_).trans
        (hausdorffContent_le_hausdorffMeasure _ Sx)
      rcases eq_or_lt_of_le hdim_nonneg with h0 | hpos
      · exact Or.inr ⟨h0.symm, Metric.isBounded_ball.subset Set.inter_subset_right⟩
      · exact Or.inl hpos
    exact ⟨hμHE_C, hμH_C, hball_le_μH.trans hμH_C⟩
  · intro s hs
    have hs_pos : 0 < s := by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
    have hμH_zero : μH[s] Sx = 0 := by
      have hle : μH[s] Sx ≤ ∑ i : Fin m, μH[s] (S i) :=
        (measure_mono hSx_cov).trans (measure_iUnion_fintype_le μH[s] S)
      exact nonpos_iff_eq_zero.mp
        (hle.trans_eq (Finset.sum_eq_zero fun i _ ↦ (hnull i s hs).1))
    have hball_zero : ballHausdorffContent s Sx = 0 :=
      (ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero hs_pos.le Sx).mpr hμH_zero
    exact ⟨hball_zero,
      (ballHausdorffContent_eq_zero_iff_hausdorffContent_eq_zero hs_pos.le Sx).mp hball_zero,
      hμH_zero⟩

/-- Standalone $(n - 1)$-rectifiability projection of Theorem 3.3. -/
theorem countablyRectifiable_straightVisibleBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 1 ≤ C₀) :
    TauCeti.CountablyRectifiable (n - 1)
      (straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)) :=
  let ⟨_, _, _, _, hcov⟩ := rectifiable_straightVisibleBoundary n hα₀ hα₁ hC₀
  (hcov hΩ hx).2.1

/-- Standalone $(n - 1)$-dimensional measure and open-ball content upper bound of Theorem 3.3. -/
theorem euclideanHausdorffMeasure_straightVisibleBoundary_le (n : ℕ)
    {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsDomain Ω →
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ Ω →
        let Sx := straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)
        μHE[n - 1] Sx ≤ ENNReal.ofReal (C * frontierDist Ω x ^ (n - 1)) ∧
        μH[(n : ℝ) - 1] Sx ≤ ENNReal.ofReal (C * frontierDist Ω x ^ (n - 1)) ∧
        ballHausdorffContent ((n : ℝ) - 1) Sx ≤ ENNReal.ofReal (C * frontierDist Ω x ^ (n - 1)) :=
  let ⟨_, C, _, hC, hcov⟩ := rectifiable_straightVisibleBoundary n hα₀ hα₁ hC₀
  ⟨C, hC, fun {_} hΩ {_} hx ↦ (hcov hΩ hx).2.2.1⟩

/-- Standalone supercritical nullity projection of Theorem 3.3. -/
theorem hausdorffContent_straightVisibleBoundary_eq_zero_of_lt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 1 ≤ C₀)
    {s : ℝ} (hs : (n : ℝ) - 1 < s) :
    let Sx := straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)
    ballHausdorffContent s Sx = 0 ∧ MeasureTheory.hausdorffContent s Sx = 0 ∧ μH[s] Sx = 0 :=
  let ⟨_, _, _, _, hcov⟩ := rectifiable_straightVisibleBoundary n hα₀ hα₁ hC₀
  (hcov hΩ hx).2.2.2 s hs

/-- Open-ball Hausdorff content of $\partial^{\mathrm{str}}_{x,\alpha}\Omega \cap
B(x, C_0 d_\Omega(x))$ vanishes for every supercritical exponent $s > n - 1$. -/
theorem straightVisible_ballHausdorffContent_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 1 ≤ C₀)
    {s : ℝ} (hs : (n : ℝ) - 1 < s) :
    ballHausdorffContent s
      (straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)) = 0 :=
  (hausdorffContent_straightVisibleBoundary_eq_zero_of_lt hΩ hx hα₀ hα₁ hC₀ hs).1

end Rectifiability

end Papers.arxiv_2609_22407
