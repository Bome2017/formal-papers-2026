module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.Defs
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Spherical Metric, Admissibility, and Lemma 1 (`maxCircumradius`)

Geodesic triangle inequality on $S^d$, covering-radius bounds and attainment on compact $S^d$,
equivalence of admissibility ($0 \in \mathrm{int}(\mathrm{conv}(X))$) with
$\mathrm{cov\,rad}(X) < \pi / 2$, circumcenter/circumradius uniqueness for spherical Delaunay
facets, and Lemma 1:
$\mathrm{max\,circ}(\mathrm{Del}(X)) = \mathrm{cov\,rad}(X)$ for `arXiv:2606.25854v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.sphereDist_triangle`,
  `Papers.arxiv_2606_25854.sphericalCoveringRadius_nonneg`,
  `Papers.arxiv_2606_25854.sphericalCoveringRadius_le_pi`,
  `Papers.arxiv_2606_25854.sphericalCoveringRadius_anti`,
  `Papers.arxiv_2606_25854.sphericalCoveringRadius_le_iff`,
  `Papers.arxiv_2606_25854.exists_forall_le_sphereDist_sphericalCoveringRadius`,
  `Papers.arxiv_2606_25854.isAdmissible_iff_coveringRadius_lt_pi_div_two`:
  geodesic triangle inequality on $S^d$, covering-radius bounds and attainment, and equivalence of
  admissibility with $\mathrm{cov\,rad}(X) < \pi / 2$.
- `Papers.arxiv_2606_25854.sphericalCircumradius_eq_of_isSphericalDelaunayFacet`,
  `Papers.arxiv_2606_25854.sphericalCircumradius_le_coveringRadius_of_facet`,
  `Papers.arxiv_2606_25854.exists_mem_affineSpan_norm_sub_eq_sin_sphericalCircumradius`,
  `Papers.arxiv_2606_25854.exists_delaunayFacet_sphericalCircumradius_eq_coveringRadius`,
  `Papers.arxiv_2606_25854.maxCircumradius_eq_sphericalCoveringRadius`:
  Delaunay facet circumradius uniqueness, circumsphere equation, and Lemma 1.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 2):
  `sphereDist_triangle`, `isAdmissible_iff_coveringRadius_lt_pi_div_two`, and
  `\label{lem:equality_covering_circumradius}` (`maxCircumradius_eq_sphericalCoveringRadius`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace

/-! ### 1. Geodesic metric, covering radius, and admissibility on `SpherePt d` -/

/-- Standard first-coordinate basis vector $e_0 \in S^d \subset \mathbb{R}^{d+1}$. -/
noncomputable def northPole (d : ℕ) : SpherePt d :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem norm_coe_spherePt {d : ℕ} (x : SpherePt d) :
    ‖(x : EucSpace (d + 1))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

theorem inner_coe_spherePt_self {d : ℕ} (x : SpherePt d) :
    ⟪(x : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_spherePt, one_pow]

/-- Geodesic triangle inequality on the unit sphere $S^d$. -/
theorem sphereDist_triangle {d : ℕ} (x y z : SpherePt d) :
    TauCeti.sphereDist x z ≤ TauCeti.sphereDist x y + TauCeti.sphereDist y z := by
  let α := TauCeti.sphereDist x y
  let β := TauCeti.sphereDist y z
  have hα0 : 0 ≤ α := TauCeti.sphereDist_nonneg x y
  have hαpi : α ≤ Real.pi := TauCeti.sphereDist_le_pi x y
  have hβ0 : 0 ≤ β := TauCeti.sphereDist_nonneg y z
  have hβpi : β ≤ Real.pi := TauCeti.sphereDist_le_pi y z
  rcases le_or_gt Real.pi (α + β) with hge | hlt
  · exact (TauCeti.sphereDist_le_pi x z).trans hge
  · let u : EucSpace (d + 1) := (x : EucSpace (d + 1)) - Real.cos α • (y : EucSpace (d + 1))
    let w : EucSpace (d + 1) := (z : EucSpace (d + 1)) - Real.cos β • (y : EucSpace (d + 1))
    have hxy : ⟪(x : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ = Real.cos α :=
      (TauCeti.cos_sphereDist x y).symm
    have hzy : ⟪(z : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ = Real.cos β := by
      rw [real_inner_comm, ← TauCeti.cos_sphereDist y z]
    have huy : ⟪u, (y : EucSpace (d + 1))⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hxy, inner_coe_spherePt_self,
        mul_one, sub_self]
    have hwy : ⟪w, (y : EucSpace (d + 1))⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hzy, inner_coe_spherePt_self,
        mul_one, sub_self]
    have hu_norm : ‖u‖ = Real.sin α := by
      have hsq : ‖u‖ ^ 2 = Real.sin α ^ 2 := by
        rw [norm_sub_sq_real, norm_coe_spherePt, norm_smul, Real.norm_eq_abs, norm_coe_spherePt,
          mul_one, sq_abs, inner_smul_right, hxy]
        linarith [Real.sin_sq_add_cos_sq α]
      exact (sq_eq_sq₀ (norm_nonneg u) (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi)).mp hsq
    have hw_norm : ‖w‖ = Real.sin β := by
      have hsq : ‖w‖ ^ 2 = Real.sin β ^ 2 := by
        rw [norm_sub_sq_real, norm_coe_spherePt, norm_smul, Real.norm_eq_abs, norm_coe_spherePt,
          mul_one, sq_abs, inner_smul_right, hzy]
        linarith [Real.sin_sq_add_cos_sq β]
      exact (sq_eq_sq₀ (norm_nonneg w) (Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβpi)).mp hsq
    have hxz : ⟪(x : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ =
        Real.cos α * Real.cos β + ⟪u, w⟫ := by
      have hx_eq : (x : EucSpace (d + 1)) = Real.cos α • (y : EucSpace (d + 1)) + u := by simp [u]
      have hz_eq : (z : EucSpace (d + 1)) = Real.cos β • (y : EucSpace (d + 1)) + w := by simp [w]
      have hyw : ⟪(y : EucSpace (d + 1)), w⟫ = 0 := by rw [real_inner_comm, hwy]
      rw [hx_eq, hz_eq, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, inner_coe_spherePt_self, huy, hyw]
      simp
    have hcs : -(Real.sin α * Real.sin β) ≤ ⟪u, w⟫ := by
      rw [← hu_norm, ← hw_norm]
      linarith [abs_le.mp (abs_real_inner_le_norm u w)]
    have hcos_le : Real.cos (α + β) ≤ ⟪(x : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ := by
      rw [Real.cos_add, hxz]
      linarith
    rw [TauCeti.sphereDist_def, ← Real.arccos_cos (add_nonneg hα0 hβ0) hlt.le]
    exact Real.arccos_le_arccos hcos_le

@[simp]
theorem sphericalCoveringRadius_empty (d : ℕ) :
    sphericalCoveringRadius (∅ : Finset (SpherePt d)) = Real.pi := by
  rw [sphericalCoveringRadius_def]
  simp

private theorem sInf_sphereDist_image_eq_inf' {d : ℕ} {X : Finset (SpherePt d)} (hX : X.Nonempty)
    (y : SpherePt d) :
    sInf ((fun x : SpherePt d ↦ TauCeti.sphereDist x y) '' (X : Set (SpherePt d))) =
      X.inf' hX (fun x ↦ TauCeti.sphereDist x y) :=
  (Finset.inf'_eq_csInf_image X hX (fun x ↦ TauCeti.sphereDist x y)).symm

private theorem exists_mem_eq_sInf_sphereDist {d : ℕ} {X : Finset (SpherePt d)} (hX : X.Nonempty)
    (y : SpherePt d) :
    ∃ x ∈ X, TauCeti.sphereDist x y =
      sInf ((fun x : SpherePt d ↦ TauCeti.sphereDist x y) '' (X : Set (SpherePt d))) := by
  rw [sInf_sphereDist_image_eq_inf' hX y]
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hX (fun x ↦ TauCeti.sphereDist x y)
  exact ⟨x, hx, heq.symm⟩

private theorem continuous_inf'_sphereDist {d : ℕ} {X : Finset (SpherePt d)} (hX : X.Nonempty) :
    Continuous (fun y : SpherePt d ↦ X.inf' hX (fun x ↦ TauCeti.sphereDist x y)) := by
  have heq : (fun y : SpherePt d ↦ X.inf' hX (fun x ↦ TauCeti.sphereDist x y)) =
      X.inf' hX (fun x y ↦ TauCeti.sphereDist x y) := by
    ext y
    simp
  rw [heq]
  exact Continuous.finset_inf' hX fun x _ ↦
    TauCeti.continuous_sphereDist.comp (continuous_const.prodMk continuous_id)

/-- Attainment of the spherical covering radius on compact $S^d$ for nonempty $X$. -/
theorem exists_forall_le_sphereDist_sphericalCoveringRadius {d : ℕ} {X : Finset (SpherePt d)}
    (hX : X.Nonempty) :
    ∃ y : SpherePt d, (∀ x ∈ X, sphericalCoveringRadius X ≤ TauCeti.sphereDist x y) ∧
      ∃ x₀ ∈ X, TauCeti.sphereDist x₀ y = sphericalCoveringRadius X := by
  let f : SpherePt d → ℝ := fun y ↦ X.inf' hX (fun x ↦ TauCeti.sphereDist x y)
  have hcomp : IsCompact (Set.univ : Set (SpherePt d)) := isCompact_univ
  have hne : (Set.univ : Set (SpherePt d)).Nonempty := ⟨northPole d, mem_univ _⟩
  obtain ⟨y₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_inf'_sphereDist hX).continuousOn
  have hcov_eq : sphericalCoveringRadius X = f y₀ := by
    rw [sphericalCoveringRadius_of_nonempty hX]
    have hrng : (Set.range fun y : SpherePt d ↦
        sInf ((fun x ↦ TauCeti.sphereDist x y) '' (X : Set (SpherePt d)))) = Set.range f := by
      ext r
      simp only [Set.mem_range, f, sInf_sphereDist_image_eq_inf' hX]
    rw [hrng]
    refine le_antisymm (csSup_le ⟨f y₀, y₀, rfl⟩ ?_) ?_
    · rintro _ ⟨y, rfl⟩
      exact hmax (mem_univ y)
    · refine le_csSup ⟨f y₀, ?_⟩ ⟨y₀, rfl⟩
      rintro _ ⟨y, rfl⟩
      exact hmax (mem_univ y)
  refine ⟨y₀, fun x hx ↦ ?_, ?_⟩
  · rw [hcov_eq]
    exact Finset.inf'_le (fun z ↦ TauCeti.sphereDist z y₀) hx
  · obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_inf' hX (fun z ↦ TauCeti.sphereDist z y₀)
    exact ⟨x₀, hx₀, heq.symm.trans hcov_eq.symm⟩

/-- For nonempty $X \subset S^d$ and every $y \in S^d$, some $x \in X$ lies within geodesic
distance $\mathrm{cov\,rad}(X)$ of $y$. -/
theorem exists_mem_sphereDist_le_sphericalCoveringRadius {d : ℕ} {X : Finset (SpherePt d)}
    (hX : X.Nonempty) (y : SpherePt d) :
    ∃ x ∈ X, TauCeti.sphereDist x y ≤ sphericalCoveringRadius X := by
  have hbdd : BddAbove (Set.range fun z : SpherePt d ↦
      sInf ((fun x ↦ TauCeti.sphereDist x z) '' (X : Set (SpherePt d)))) := by
    refine ⟨Real.pi, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, _, heq⟩ := exists_mem_eq_sInf_sphereDist hX z
    dsimp only
    rw [← heq]
    exact TauCeti.sphereDist_le_pi x z
  obtain ⟨x, hx, heq⟩ := exists_mem_eq_sInf_sphereDist hX y
  refine ⟨x, hx, ?_⟩
  rw [sphericalCoveringRadius_of_nonempty hX, heq]
  exact le_csSup hbdd ⟨y, rfl⟩

/-- Nonnegativity of `sphericalCoveringRadius`. -/
theorem sphericalCoveringRadius_nonneg {d : ℕ} (X : Finset (SpherePt d)) :
    0 ≤ sphericalCoveringRadius X := by
  by_cases hX : X.Nonempty
  · obtain ⟨_, _, x₀, _, hcov⟩ := exists_forall_le_sphereDist_sphericalCoveringRadius hX
    exact hcov ▸ TauCeti.sphereDist_nonneg x₀ _
  · rw [sphericalCoveringRadius_def]
    simp [hX, Real.pi_pos.le]

/-- Upper bound $\mathrm{cov\,rad}(X) \le \pi$ for every finite $X \subset S^d$. -/
theorem sphericalCoveringRadius_le_pi {d : ℕ} (X : Finset (SpherePt d)) :
    sphericalCoveringRadius X ≤ Real.pi := by
  by_cases hX : X.Nonempty
  · obtain ⟨y₀, _, x₀, _, hcov⟩ := exists_forall_le_sphereDist_sphericalCoveringRadius hX
    exact hcov ▸ TauCeti.sphereDist_le_pi x₀ y₀
  · rw [sphericalCoveringRadius_def]
    simp [hX]

/-- Upper-bound characterization of `sphericalCoveringRadius` for nonempty $X \subset S^d$. -/
theorem sphericalCoveringRadius_le_iff {d : ℕ} {X : Finset (SpherePt d)} (hX : X.Nonempty)
    {r : ℝ} :
    sphericalCoveringRadius X ≤ r ↔
      ∀ y : SpherePt d, ∃ x ∈ X, TauCeti.sphereDist x y ≤ r := by
  refine ⟨fun hle y ↦ ?_, fun hcov ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hX y
    exact ⟨x, hx, hxy.trans hle⟩
  · obtain ⟨y₀, hy₀, _⟩ := exists_forall_le_sphereDist_sphericalCoveringRadius hX
    obtain ⟨x, hx, hxy₀⟩ := hcov y₀
    exact (hy₀ x hx).trans hxy₀

/-- Antitonicity of `sphericalCoveringRadius` under inclusion $X \subseteq Y$. -/
theorem sphericalCoveringRadius_anti {d : ℕ} {X Y : Finset (SpherePt d)} (hXY : X ⊆ Y) :
    sphericalCoveringRadius Y ≤ sphericalCoveringRadius X := by
  by_cases hX : X.Nonempty
  · rw [sphericalCoveringRadius_le_iff (hX.mono hXY)]
    intro y
    obtain ⟨x, hx, hxy⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hX y
    exact ⟨x, hXY hx, hxy⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, sphericalCoveringRadius_empty]
    exact sphericalCoveringRadius_le_pi Y

/-- Quantitative ball inclusion: if $\mathrm{cov\,rad}(X) < \pi / 2$, the closed Euclidean ball of
radius $\cos(\mathrm{cov\,rad}(X)) > 0$ about $0$ is contained in $\mathrm{conv}(X)$. -/
theorem closedBall_cos_coveringRadius_subset_convexHull {d : ℕ} {X : Finset (SpherePt d)}
    (hcov : sphericalCoveringRadius X < Real.pi / 2) :
    Metric.closedBall (0 : EucSpace (d + 1)) (Real.cos (sphericalCoveringRadius X)) ⊆
      convexHull ℝ (Subtype.val '' (X : Set (SpherePt d))) := by
  have hX : X.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, sphericalCoveringRadius_empty] at hcov
    linarith [Real.pi_pos]
  let K : Set (EucSpace (d + 1)) := convexHull ℝ (Subtype.val '' (X : Set (SpherePt d)))
  have hK_closed : IsClosed K :=
    ((X.finite_toSet.image Subtype.val).isCompact.convexHull).isClosed
  let c : ℝ := Real.cos (sphericalCoveringRadius X)
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [sphericalCoveringRadius_nonneg X, Real.pi_pos], hcov⟩
  have hball : Metric.ball (0 : EucSpace (d + 1)) c ⊆ K := by
    intro z hz
    by_contra hzK
    obtain ⟨f, u_val, hfu_K, hfu_z⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK_closed hzK
    let v : EucSpace (d + 1) := (InnerProductSpace.toDual ℝ (EucSpace (d + 1))).symm f
    have hf_eq (p : EucSpace (d + 1)) : f p = ⟪v, p⟫ := by simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨x₀, hx₀⟩ := hX
      have hx₀_lt := hfu_K (x₀ : EucSpace (d + 1)) (subset_convexHull ℝ _ ⟨x₀, hx₀, rfl⟩)
      simp [hf_eq, hv0] at hx₀_lt hfu_z
      linarith
    let y : SpherePt d := radialProjSphere v hv_ne
    obtain ⟨x, hx, hxy⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hX y
    have hcos_ge : c ≤ ⟪(y : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ := by
      rw [real_inner_comm, ← TauCeti.cos_sphereDist x y]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨TauCeti.sphereDist_nonneg x y, TauCeti.sphereDist_le_pi x y⟩
        ⟨sphericalCoveringRadius_nonneg X, sphericalCoveringRadius_le_pi X⟩ hxy
    have hvx_lt : ⟪v, (x : EucSpace (d + 1))⟫ < ⟪v, z⟫ :=
      (hf_eq _ ▸ hfu_K _ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)).trans (hf_eq z ▸ hfu_z)
    have hv_decomp : v = ‖v‖ • (y : EucSpace (d + 1)) := by
      simp [y, radialProj_apply, smul_smul, norm_ne_zero_iff.mpr hv_ne]
    rw [hv_decomp, inner_smul_left, inner_smul_left, RCLike.conj_to_real] at hvx_lt
    have hyx_lt : ⟪(y : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ <
        ⟪(y : EucSpace (d + 1)), z⟫ :=
      lt_of_mul_lt_mul_left hvx_lt (norm_nonneg v)
    have hyz_le : ⟪(y : EucSpace (d + 1)), z⟫ ≤ ‖z‖ := by
      simpa [norm_coe_spherePt y] using real_inner_le_norm (y : EucSpace (d + 1)) z
    have hz_lt : ‖z‖ < c := by simpa [Metric.mem_ball] using hz
    linarith
  rw [← closure_ball (0 : EucSpace (d + 1)) hc_pos.ne']
  exact hK_closed.closure_subset_iff.mpr hball

/-- Equivalence of admissibility ($0 \in \mathrm{int}(\mathrm{conv}(X))$) and covering radius
strictly less than $\pi / 2$. -/
theorem isAdmissible_iff_coveringRadius_lt_pi_div_two {d : ℕ} {X : Finset (SpherePt d)} :
    IsAdmissible X ↔ sphericalCoveringRadius X < Real.pi / 2 := by
  rw [isAdmissible_iff]
  let K : Set (EucSpace (d + 1)) := convexHull ℝ (Subtype.val '' (X : Set (SpherePt d)))
  refine ⟨fun h0 ↦ ?_, fun hcov ↦ ?_⟩
  · have hX : X.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne] at h0
      simp at h0
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    obtain ⟨y₀, hy₀, _⟩ := exists_forall_le_sphereDist_sphericalCoveringRadius hX
    let p : EucSpace (d + 1) := (ε / 2) • (y₀ : EucSpace (d + 1))
    have hpK : p ∈ K := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_coe_spherePt, mul_one]
      linarith
    have hex_pos : ∃ x ∈ X, 0 < ⟪(x : EucSpace (d + 1)), (y₀ : EucSpace (d + 1))⟫ := by
      by_contra! hle
      have hsub : K ⊆ {z : EucSpace (d + 1) | ⟪z, (y₀ : EucSpace (d + 1))⟫ ≤ 0} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          exact hle x hx
        · intro a ha b hb t₁ t₂ ht₁ ht₂ _
          dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real]
          nlinarith
      have hp_le : ⟪p, (y₀ : EucSpace (d + 1))⟫ ≤ 0 := hsub hpK
      simp only [p, inner_smul_left, RCLike.conj_to_real, inner_coe_spherePt_self, mul_one] at hp_le
      linarith
    obtain ⟨x, hx, hx_pos⟩ := hex_pos
    have hlt_pi2 : TauCeti.sphereDist x y₀ < Real.pi / 2 := by
      rw [TauCeti.sphereDist_def, ← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by linarith) hx_pos
        (by simpa [norm_coe_spherePt] using
          real_inner_le_norm (x : EucSpace (d + 1)) (y₀ : EucSpace (d + 1)))
    exact (hy₀ x hx).trans_lt hlt_pi2
  · have hc_pos : 0 < Real.cos (sphericalCoveringRadius X) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [sphericalCoveringRadius_nonneg X, Real.pi_pos], hcov⟩
    exact interior_maximal
      (Metric.ball_subset_closedBall.trans (closedBall_cos_coveringRadius_subset_convexHull hcov))
      Metric.isOpen_ball (Metric.mem_ball_self hc_pos)

theorem IsAdmissible.nonempty {d : ℕ} {X : Finset (SpherePt d)} (hX : IsAdmissible X) :
    X.Nonempty := by
  have hlt := isAdmissible_iff_coveringRadius_lt_pi_div_two.mp hX
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty.mp hne, sphericalCoveringRadius_empty] at hlt
  linarith [Real.pi_pos]

/-! ### 2. Hyperplane tilting, Lemma 1 (`maxCircumradius`), and radial facet coverage -/

theorem linearIndependent_iff_affineIndependent_of_inner_eq {d : ℕ} {ι : Type*}
    {f : ι → EucSpace (d + 1)} {u : EucSpace (d + 1)} {c : ℝ} (hc : c ≠ 0)
    (hf : ∀ i, ⟪u, f i⟫ = c) :
    LinearIndependent ℝ f ↔ AffineIndependent ℝ f := by
  refine ⟨fun h ↦ h.affineIndependent, fun haff ↦ ?_⟩
  rw [linearIndependent_iff']
  intro s g hsum
  have hsum_c : (∑ i ∈ s, g i) * c = 0 := by
    calc
      (∑ i ∈ s, g i) * c = ∑ i ∈ s, g i * ⟪u, f i⟫ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i]
      _ = ⟪u, ∑ i ∈ s, g i • f i⟫ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (inner_smul_right u (f i) (g i)).symm
      _ = 0 := by rw [hsum, inner_zero_right]
  exact affineIndependent_iff.mp haff s g (mul_eq_zero.mp hsum_c |>.resolve_right hc) hsum

private theorem span_eq_top_of_linearIndependent_card_eq {d : ℕ} {σ : Finset (SpherePt d)}
    (hcard : σ.card = d + 1)
    (hlin : LinearIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1)))) :
    Submodule.span ℝ (Subtype.val '' (σ : Set (SpherePt d))) = ⊤ := by
  have hrng : Set.range (fun v : σ ↦ (v.1 : EucSpace (d + 1))) =
      Subtype.val '' (σ : Set (SpherePt d)) := by ext z; simp
  rw [← hrng]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hlin, Fintype.card_coe, hcard, finrank_euclideanSpace_fin]

/-- Any witness $(u, r)$ of `IsSphericalDelaunayFacet X σ` on an admissible set $X$ satisfies
$r \le \mathrm{cov\,rad}(X) < \pi / 2$ and $r = \mathrm{sphericalCircumradius}\,\sigma$, and
uniquely determines the circumcenter $u$. -/
theorem sphericalCircumradius_eq_of_isSphericalDelaunayFacet {d : ℕ} {X σ : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hσ : IsSphericalDelaunayFacet X σ) {u : SpherePt d} {r : ℝ}
    (hr0 : 0 ≤ r) (hdist : ∀ v ∈ σ, TauCeti.sphereDist u v = r)
    (hdisj : Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u r)) :
    sphericalCircumradius σ = r ∧ r ≤ sphericalCoveringRadius X ∧
      r < Real.pi / 2 ∧
      ∀ (u' : SpherePt d) (r' : ℝ), 0 ≤ r' → r' < Real.pi / 2 →
        (∀ v ∈ σ, TauCeti.sphereDist u' v = r') → u' = u ∧ r' = r := by
  obtain ⟨_, hcard, haff, _⟩ := isSphericalDelaunayFacet_iff.mp hσ
  have hcov_lt : sphericalCoveringRadius X < Real.pi / 2 :=
    isAdmissible_iff_coveringRadius_lt_pi_div_two.mp hX
  obtain ⟨x₀, hx₀, hx₀u⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hX.nonempty u
  have hr_le_x₀ : r ≤ TauCeti.sphereDist x₀ u := by
    have hnot : x₀ ∉ TauCeti.sphereBallVolume u r := Set.disjoint_left.mp hdisj hx₀
    simpa [TauCeti.mem_sphereBall] using hnot
  have hr_le : r ≤ sphericalCoveringRadius X := hr_le_x₀.trans hx₀u
  have hr_lt : r < Real.pi / 2 := hr_le.trans_lt hcov_lt
  have hcos_pos : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩
  have hinner_v : ∀ v : σ, ⟪(u : EucSpace (d + 1)), (v.1 : EucSpace (d + 1))⟫ = Real.cos r := by
    intro v
    rw [← TauCeti.cos_sphereDist u v.1, hdist v.1 v.2]
  have hlin : LinearIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) :=
    (linearIndependent_iff_affineIndependent_of_inner_eq hcos_pos.ne' hinner_v).mpr haff
  have hspan : Submodule.span ℝ (Subtype.val '' (σ : Set (SpherePt d))) = ⊤ :=
    span_eq_top_of_linearIndependent_card_eq hcard hlin
  have huniq : ∀ (u' : SpherePt d) (r' : ℝ), 0 ≤ r' →
      (∀ v ∈ σ, TauCeti.sphereDist u' v = r') →
      ((u' = u ∧ r' = r) ∨ (u' = -u ∧ r' = Real.pi - r)) := by
    intro u' r' hr'0 hdist'
    have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hσ_ne
    have hr'pi : r' ≤ Real.pi := hdist' v₀ hv₀ ▸ TauCeti.sphereDist_le_pi u' v₀
    let α : ℝ := Real.cos r' / Real.cos r
    have horth : (u' : EucSpace (d + 1)) - α • (u : EucSpace (d + 1)) ∈
        (Submodule.span ℝ (Subtype.val '' (σ : Set (SpherePt d))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨v, hv, rfl⟩
        have hv1 : ⟪(v : EucSpace (d + 1)), (u' : EucSpace (d + 1))⟫ = Real.cos r' := by
          rw [real_inner_comm, ← TauCeti.cos_sphereDist u' v, hdist' v hv]
        have hv2 : ⟪(v : EucSpace (d + 1)), (u : EucSpace (d + 1))⟫ = Real.cos r := by
          rw [real_inner_comm, ← TauCeti.cos_sphereDist u v, hdist v hv]
        rw [inner_sub_right, inner_smul_right, hv1, hv2]
        dsimp [α]
        field_simp [hcos_pos.ne']
        ring
      · simp
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha
        rw [inner_smul_left, ha, mul_zero]
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at horth
    have hnorm_α : |α| = 1 := by
      have hn := congr_arg norm horth
      simpa [norm_smul, norm_coe_spherePt] using hn.symm
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm_α with hα1 | hα_neg1
    · left
      have hcos_eq : Real.cos r' = Real.cos r :=
        (div_eq_one_iff_eq hcos_pos.ne').mp hα1
      have hr'_eq : r' = r :=
        Real.strictAntiOn_cos.injOn ⟨hr'0, hr'pi⟩ ⟨hr0, by linarith [Real.pi_pos]⟩ hcos_eq
      refine ⟨Subtype.ext ?_, hr'_eq⟩
      simpa [hα1] using horth
    · right
      have hcos_eq : Real.cos r' = Real.cos (Real.pi - r) := by
        rw [Real.cos_pi_sub]
        dsimp [α] at hα_neg1
        exact (div_eq_iff hcos_pos.ne').mp hα_neg1 |>.trans (by ring)
      have hr'_eq : r' = Real.pi - r :=
        Real.strictAntiOn_cos.injOn ⟨hr'0, hr'pi⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ hcos_eq
      refine ⟨Subtype.ext ?_, hr'_eq⟩
      simpa [hα_neg1] using horth
  have hcirc : sphericalCircumradius σ = r := by
    rw [sphericalCircumradius_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr0, u, hdist⟩
    · refine le_csInf ⟨r, hr0, u, hdist⟩ ?_
      rintro r' ⟨hr'0, u', hdist'⟩
      rcases huniq u' r' hr'0 hdist' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact le_rfl
      · linarith
  refine ⟨hcirc, hr_le, hr_lt, fun u' r' hr'0 hr'lt hdist' ↦ ?_⟩
  rcases huniq u' r' hr'0 hdist' with h1 | ⟨_, hr'_eq⟩
  · exact h1
  · linarith

/-- Every spherical Delaunay facet of an admissible set $X$ has spherical circumradius at most
$\mathrm{cov\,rad}(X) < \pi / 2$. -/
theorem sphericalCircumradius_le_coveringRadius_of_facet {d : ℕ} {X σ : Finset (SpherePt d)}
    (hX : IsAdmissible X) (hσ : IsSphericalDelaunayFacet X σ) :
    sphericalCircumradius σ ≤ sphericalCoveringRadius X ∧
      sphericalCircumradius σ < Real.pi / 2 := by
  obtain ⟨_, _, _, u, r, hr0, hdist, hdisj⟩ := isSphericalDelaunayFacet_iff.mp hσ
  obtain ⟨hcirc, hr_le, hr_lt, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ hr0 hdist hdisj
  exact ⟨hcirc ▸ hr_le, hcirc ▸ hr_lt⟩

/-- Euclidean circumball of a spherical Delaunay facet: the vertices of $\sigma$ lie on the sphere
in $\mathrm{aff}(\sigma)$ of radius $\sin(\mathrm{sphericalCircumradius}\,\sigma)$ centered at
$\cos(\mathrm{sphericalCircumradius}\,\sigma) u \in \mathrm{aff}(\sigma)$. -/
theorem exists_mem_affineSpan_norm_sub_eq_sin_sphericalCircumradius {d : ℕ}
    {X σ : Finset (SpherePt d)} (hX : IsAdmissible X) (hσ : IsSphericalDelaunayFacet X σ) :
    ∃ c ∈ affineSpan ℝ (Subtype.val '' (σ : Set (SpherePt d))),
      ∀ v ∈ σ, ‖(v : EucSpace (d + 1)) - c‖ = Real.sin (sphericalCircumradius σ) := by
  obtain ⟨_, hcard, haff, u, r, hr0, hdist, hdisj⟩ := isSphericalDelaunayFacet_iff.mp hσ
  obtain ⟨hcirc, _, hr_lt, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ hr0 hdist hdisj
  rw [hcirc]
  let c : EucSpace (d + 1) := Real.cos r • (u : EucSpace (d + 1))
  have hcos_pos : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩
  have hinner_v : ∀ v : σ, ⟪(u : EucSpace (d + 1)), (v.1 : EucSpace (d + 1))⟫ = Real.cos r := by
    intro v
    rw [← TauCeti.cos_sphereDist u v.1, hdist v.1 v.2]
  have hlin : LinearIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) :=
    (linearIndependent_iff_affineIndependent_of_inner_eq hcos_pos.ne' hinner_v).mpr haff
  have hspan : Submodule.span ℝ (Subtype.val '' (σ : Set (SpherePt d))) = ⊤ :=
    span_eq_top_of_linearIndependent_card_eq hcard hlin
  let b := Module.Basis.mk hlin (by
    have hrng : Set.range (fun v : σ ↦ (v.1 : EucSpace (d + 1))) =
        Subtype.val '' (σ : Set (SpherePt d)) := by ext z; simp
    rw [hrng, hspan])
  have hc_eq : c = ∑ v : σ, (b.repr c v) • (v.1 : EucSpace (d + 1)) := by
    simpa [b] using (b.sum_repr c).symm
  have hsum_one : ∑ v : σ, b.repr c v = 1 := by
    have h1 : ⟪(u : EucSpace (d + 1)), c⟫ = 1 * Real.cos r := by
      rw [one_mul, inner_smul_right, inner_coe_spherePt_self, mul_one]
    have h2 : ⟪(u : EucSpace (d + 1)), c⟫ = (∑ v : σ, b.repr c v) * Real.cos r := by
      conv_lhs => rw [hc_eq]
      rw [inner_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [inner_smul_right, hinner_v v]
    exact mul_right_cancel₀ hcos_pos.ne' (h2.symm.trans h1)
  have hc_aff : c ∈ affineSpan ℝ (Subtype.val '' (σ : Set (SpherePt d))) := by
    have hmem : (Finset.univ : Finset σ).affineCombination ℝ
        (fun v : σ ↦ (v.1 : EucSpace (d + 1))) (fun v ↦ b.repr c v) ∈
        affineSpan ℝ (Set.range fun v : σ ↦ (v.1 : EucSpace (d + 1))) :=
      affineCombination_mem_affineSpan hsum_one (fun v : σ ↦ (v.1 : EucSpace (d + 1)))
    have hrng : Set.range (fun v : σ ↦ (v.1 : EucSpace (d + 1))) =
        Subtype.val '' (σ : Set (SpherePt d)) := by ext z; simp
    rw [hrng, Finset.affineCombination_eq_linear_combination _ _ _ hsum_one, ← hc_eq] at hmem
    exact hmem
  refine ⟨c, hc_aff, fun v hv ↦ ?_⟩
  have hsq : ‖(v : EucSpace (d + 1)) - c‖ ^ 2 = Real.sin r ^ 2 := by
    have hvu : ⟪(v : EucSpace (d + 1)), (u : EucSpace (d + 1))⟫ = Real.cos r := by
      rw [real_inner_comm, ← TauCeti.cos_sphereDist u v, hdist v hv]
    rw [norm_sub_sq_real, norm_coe_spherePt, norm_smul, Real.norm_eq_abs, norm_coe_spherePt,
      mul_one, sq_abs, inner_smul_right, hvu]
    linarith [Real.sin_sq_add_cos_sq r]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [Real.pi_pos]))).mp hsq

theorem exists_linearIndependent_superset_card_eq {d : ℕ} {S τ₀ : Finset (SpherePt d)}
    (hτS : τ₀ ⊆ S)
    (hlin : LinearIndependent ℝ (fun v : τ₀ ↦ (v.1 : EucSpace (d + 1))))
    (hspan : Submodule.span ℝ (Subtype.val '' (S : Set (SpherePt d))) = ⊤) :
    ∃ σ : Finset (SpherePt d), τ₀ ⊆ σ ∧ σ ⊆ S ∧ σ.card = d + 1 ∧
      LinearIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) := by
  classical
  have hle : τ₀.card ≤ d + 1 := by
    have hcard := hlin.fintype_card_le_finrank
    rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at hcard
  suffices h : ∀ (k : ℕ) (τ : Finset (SpherePt d)), τ ⊆ S →
      LinearIndependent ℝ (fun v : τ ↦ (v.1 : EucSpace (d + 1))) →
      d + 1 - τ.card = k →
      ∃ σ : Finset (SpherePt d), τ ⊆ σ ∧ σ ⊆ S ∧ σ.card = d + 1 ∧
        LinearIndependent ℝ (fun v : σ ↦ (v.1 : EucSpace (d + 1))) from
    h (d + 1 - τ₀.card) τ₀ hτS hlin rfl
  intro k
  induction k with
  | zero =>
    intro τ hτS' hlin' hk
    have hle' : τ.card ≤ d + 1 := by
      have hcard := hlin'.fintype_card_le_finrank
      rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at hcard
    exact ⟨τ, Finset.Subset.rfl, hτS', by omega, hlin'⟩
  | succ m ih =>
    intro τ hτS' hlin' hk
    have hlt : τ.card < d + 1 := by omega
    have hspan_ne : Submodule.span ℝ (Subtype.val '' (τ : Set (SpherePt d))) ≠ ⊤ := by
      intro htop
      have hrng : Set.range (fun v : τ ↦ (v.1 : EucSpace (d + 1))) =
          Subtype.val '' (τ : Set (SpherePt d)) := by ext z; simp
      have hfr := finrank_span_eq_card hlin'
      rw [hrng, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe] at hfr
      omega
    have hex : ∃ w ∈ S, (w : EucSpace (d + 1)) ∉
        Submodule.span ℝ (Subtype.val '' (τ : Set (SpherePt d))) := by
      by_contra! hall
      have htop : Submodule.span ℝ (Subtype.val '' (S : Set (SpherePt d))) ≤
          Submodule.span ℝ (Subtype.val '' (τ : Set (SpherePt d))) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hall w hw
      rw [hspan, top_le_iff] at htop
      exact hspan_ne htop
    obtain ⟨w, hwS, hwnot⟩ := hex
    have hw_not_τ : w ∉ τ := fun hwτ ↦ hwnot (Submodule.subset_span ⟨w, hwτ, rfl⟩)
    let τ₁ : Finset (SpherePt d) := insert w τ
    have hτ₁_card : τ₁.card = τ.card + 1 := Finset.card_insert_of_notMem hw_not_τ
    have hτ₁_lin : LinearIndependent ℝ (fun v : τ₁ ↦ (v.1 : EucSpace (d + 1))) := by
      change LinearIndepOn ℝ (Subtype.val : SpherePt d → EucSpace (d + 1)) (τ₁ : Set (SpherePt d))
      rw [linearIndepOn_finset_iff]
      intro f hsum
      rw [Finset.sum_insert hw_not_τ] at hsum
      have hfw0 : f w = 0 := by
        by_contra hfw
        have hmem : (w : EucSpace (d + 1)) ∈
            Submodule.span ℝ (Subtype.val '' (τ : Set (SpherePt d))) := by
          have hw_eq : (w : EucSpace (d + 1)) =
              ∑ i ∈ τ, (-(f w)⁻¹ * f i) • (i : EucSpace (d + 1)) := by
            have h1 : f w • (w : EucSpace (d + 1)) = -∑ i ∈ τ, f i • (i : EucSpace (d + 1)) :=
              eq_neg_of_add_eq_zero_left hsum
            have h2 := congr_arg ((f w)⁻¹ • ·) h1
            rw [inv_smul_smul₀ hfw, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
            refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [← neg_smul, smul_smul, neg_mul]
          rw [hw_eq]
          exact sum_mem fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        exact hwnot hmem
      have hsum₀ : ∑ i ∈ τ, f i • (i : EucSpace (d + 1)) = 0 := by simpa [hfw0] using hsum
      have hon₀ : LinearIndepOn ℝ (Subtype.val : SpherePt d → EucSpace (d + 1))
          (τ : Set (SpherePt d)) := hlin'
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiτ
      · exact hfw0
      · exact (linearIndepOn_finset_iff.mp hon₀) f hsum₀ i hiτ
    have hτ₁S : τ₁ ⊆ S := Finset.insert_subset hwS hτS'
    obtain ⟨σ, hτ₁σ, hσS, hσcard, hσlin⟩ := ih τ₁ hτ₁S hτ₁_lin (by omega)
    exact ⟨σ, (Finset.subset_insert w τ).trans hτ₁σ, hσS, hσcard, hσlin⟩

/-- Existence of a spherical Delaunay facet attaining $\mathrm{cov\,rad}(X)$ on any admissible
point set $X \subset S^d$. -/
theorem exists_delaunayFacet_sphericalCircumradius_eq_coveringRadius {d : ℕ}
    {X : Finset (SpherePt d)} (hX : IsAdmissible X) :
    ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧
      sphericalCircumradius σ = sphericalCoveringRadius X := by
  classical
  have hXne : X.Nonempty := hX.nonempty
  let R := sphericalCoveringRadius X
  have hR0 : 0 ≤ R := sphericalCoveringRadius_nonneg X
  have hRlt : R < Real.pi / 2 := isAdmissible_iff_coveringRadius_lt_pi_div_two.mp hX
  let c₀ := Real.cos R
  have hc₀_pos : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRlt⟩
  obtain ⟨u₀, hu₀_ge, _⟩ := exists_forall_le_sphereDist_sphericalCoveringRadius hXne
  have hu₀_le : ∀ x ∈ X, ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ ≤ c₀ := by
    intro x hx
    rw [real_inner_comm, ← TauCeti.cos_sphereDist x u₀]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hR0, by linarith [Real.pi_pos]⟩
      ⟨TauCeti.sphereDist_nonneg x u₀, TauCeti.sphereDist_le_pi x u₀⟩ (hu₀_ge x hx)
  let X₀ : Finset (SpherePt d) :=
    X.filter fun x ↦ ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ = c₀
  have hspan : Submodule.span ℝ (Subtype.val '' (X₀ : Set (SpherePt d))) = ⊤ := by
    by_contra hne_top
    let W := Submodule.span ℝ (Subtype.val '' (X₀ : Set (SpherePt d)))
    have hW_orth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ hne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
    let w : EucSpace (d + 1) :=
      if 0 ≤ ⟪(u₀ : EucSpace (d + 1)), w₀⟫ then w₀ else -w₀
    have hwW : w ∈ Wᗮ := by
      dsimp [w]
      split_ifs
      · exact hw₀W
      · exact Submodule.neg_mem _ hw₀W
    have hw_ne : w ≠ 0 := by
      dsimp [w]
      split_ifs
      · exact hw₀_ne
      · exact neg_ne_zero.mpr hw₀_ne
    have huw : 0 ≤ ⟪(u₀ : EucSpace (d + 1)), w⟫ := by
      dsimp [w]
      split_ifs with h
      · exact h
      · rw [inner_neg_right]; linarith
    let X_compl := X.filter fun x ↦ x ∉ X₀
    have hstrict : ∀ x ∈ X_compl, ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ < c₀ := by
      intro x hx
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hxnot : x ∉ X₀ := (Finset.mem_filter.mp hx).2
      exact lt_of_le_of_ne (hu₀_le x hxX) fun heq ↦ hxnot (Finset.mem_filter.mpr ⟨hxX, heq⟩)
    obtain ⟨t, ht_pos, ht_bound⟩ : ∃ t : ℝ, 0 < t ∧
        ∀ x ∈ X_compl, t * ‖w‖ < c₀ - ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ := by
      by_cases hcompl : X_compl.Nonempty
      · let gap := X_compl.inf' hcompl
          (fun x ↦ c₀ - ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫)
        have hgap_pos : 0 < gap :=
          (Finset.lt_inf'_iff hcompl).mpr fun x hx ↦ sub_pos.mpr (hstrict x hx)
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        refine ⟨gap / (2 * ‖w‖), div_pos hgap_pos (by positivity), fun x hx ↦ ?_⟩
        have hle_x : gap ≤ c₀ - ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ :=
          Finset.inf'_le _ hx
        calc
          (gap / (2 * ‖w‖)) * ‖w‖ = gap / 2 := by field_simp [hw_pos.ne']
          _ < gap := half_lt_self hgap_pos
          _ ≤ c₀ - ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ := hle_x
      · exact ⟨1, zero_lt_one, fun x hx ↦ (hcompl ⟨x, hx⟩).elim⟩
    let v_t : EucSpace (d + 1) := (u₀ : EucSpace (d + 1)) + t • w
    have hv_norm_gt : 1 < ‖v_t‖ := by
      have hsq : 1 < ‖v_t‖ ^ 2 := by
        rw [norm_add_sq_real, norm_coe_spherePt, one_pow, norm_smul, Real.norm_of_nonneg ht_pos.le,
          inner_smul_right]
        have hw2 : 0 < (t * ‖w‖) ^ 2 := sq_pos_of_pos (mul_pos ht_pos (norm_pos_iff.mpr hw_ne))
        nlinarith
      nlinarith [norm_nonneg v_t]
    have hv_ne : v_t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv_norm_gt)
    let u_t : SpherePt d := radialProjSphere v_t hv_ne
    obtain ⟨x_min, hx_min, hdist_min⟩ := exists_mem_sphereDist_le_sphericalCoveringRadius hXne u_t
    have hcos_ge : c₀ ≤ ⟪(u_t : EucSpace (d + 1)), (x_min : EucSpace (d + 1))⟫ := by
      rw [real_inner_comm, ← TauCeti.cos_sphereDist x_min u_t]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨TauCeti.sphereDist_nonneg x_min u_t, TauCeti.sphereDist_le_pi x_min u_t⟩
        ⟨hR0, by linarith [Real.pi_pos]⟩ hdist_min
    have hvt_le : ⟪v_t, (x_min : EucSpace (d + 1))⟫ ≤ c₀ := by
      by_cases hx0 : x_min ∈ X₀
      · have horth_x : ⟪w, (x_min : EucSpace (d + 1))⟫ = 0 := by
          rw [real_inner_comm]
          exact hwW _ (Submodule.subset_span ⟨x_min, hx0, rfl⟩)
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, horth_x, mul_zero, add_zero,
          (Finset.mem_filter.mp hx0).2]
      · have hxc : x_min ∈ X_compl := Finset.mem_filter.mpr ⟨hx_min, hx0⟩
        have hwx : ⟪w, (x_min : EucSpace (d + 1))⟫ ≤ ‖w‖ := by
          simpa [norm_coe_spherePt] using real_inner_le_norm w (x_min : EucSpace (d + 1))
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        nlinarith [ht_bound x_min hxc]
    have hut_lt : ⟪(u_t : EucSpace (d + 1)), (x_min : EucSpace (d + 1))⟫ < c₀ := by
      simp only [u_t, coe_radialProjSphere, radialProj_apply, inner_smul_left,
        RCLike.conj_to_real]
      have hpos_v : 0 < ‖v_t‖ := zero_lt_one.trans hv_norm_gt
      rw [inv_mul_eq_div, div_lt_iff₀ hpos_v]
      nlinarith
    linarith
  have hlin_empty : LinearIndependent ℝ
      (fun v : (∅ : Finset (SpherePt d)) ↦ (v.1 : EucSpace (d + 1))) :=
    linearIndependent_empty_type
  obtain ⟨σ, _, hσX₀, hσcard, hσlin⟩ :=
    exists_linearIndependent_superset_card_eq (Finset.empty_subset X₀) hlin_empty hspan
  have hσX : σ ⊆ X := hσX₀.trans (Finset.filter_subset _ X)
  have hdist : ∀ v ∈ σ, TauCeti.sphereDist u₀ v = R := by
    intro v hv
    have heq : ⟪(u₀ : EucSpace (d + 1)), (v : EucSpace (d + 1))⟫ = Real.cos R :=
      (Finset.mem_filter.mp (hσX₀ hv)).2
    rw [TauCeti.sphereDist_def, heq, Real.arccos_cos hR0 (by linarith [Real.pi_pos])]
  have hdisj : Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u₀ R) := by
    rw [Set.disjoint_left]
    intro x hx hball
    rw [TauCeti.mem_sphereBall] at hball
    have hgt : c₀ < ⟪(u₀ : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ := by
      rw [real_inner_comm, ← TauCeti.cos_sphereDist x u₀]
      exact Real.strictAntiOn_cos
        ⟨TauCeti.sphereDist_nonneg x u₀, TauCeti.sphereDist_le_pi x u₀⟩
        ⟨hR0, by linarith [Real.pi_pos]⟩ hball
    linarith [hu₀_le x hx]
  have hfacet : IsSphericalDelaunayFacet X σ :=
    isSphericalDelaunayFacet_iff.mpr
      ⟨hσX, hσcard, hσlin.affineIndependent, u₀, R, hR0, hdist, hdisj⟩
  obtain ⟨hcirc, _, _, _⟩ :=
    sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hfacet hR0 hdist hdisj
  exact ⟨σ, hfacet, hcirc⟩

/-- **Lemma 1**: for every admissible subset
$X \subset S^d$, $\mathrm{max\,circ}(\mathrm{Del}(X)) = \mathrm{cov\,rad}(X)$. -/
theorem maxCircumradius_eq_sphericalCoveringRadius {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) :
    maxCircumradius X = sphericalCoveringRadius X := by
  rw [maxCircumradius_def]
  obtain ⟨σ₀, hσ₀, hcirc₀⟩ := exists_delaunayFacet_sphericalCircumradius_eq_coveringRadius hX
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨sphericalCircumradius σ₀, σ₀, hσ₀, rfl⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (sphericalCircumradius_le_coveringRadius_of_facet hX hσ).1
  · rw [← hcirc₀]
    refine le_csSup ⟨sphericalCoveringRadius X, ?_⟩ ⟨σ₀, hσ₀, rfl⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact (sphericalCircumradius_le_coveringRadius_of_facet hX hσ).1


end Papers.arxiv_2606_25854
