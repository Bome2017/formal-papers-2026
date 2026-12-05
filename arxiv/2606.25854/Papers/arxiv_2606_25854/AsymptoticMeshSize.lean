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

public import PaperLib.Geometry.Euclidean.ReachEstimates
public import Papers.arxiv_2606_25854.AsymptoticCovering
public import Papers.arxiv_2606_25854.SphericalGeneralPosition
public import Papers.arxiv_2606_25854.SphericalTriangulation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Asymptotic Circumradius and Diameter of Spherical Triangulations (Lemma 10)

Non-vacuity and circumradius/diameter bounds for embedded `SphericalTriangulation d`s,
covering-radius comparison $\mathrm{cov\,rad}(V(K)) \le \mathrm{max\,circ}(K)$, spherical Jung
inequality $\mathrm{cov\,rad}(V(K)) \le \arcsin(2 J_d \sin(\mathrm{max\,diam}(K)/2))$, and Lemma
10: $\overline{C}_d = \overline{R}_d$ and
$\overline{R}_d / J_d \le \overline{D}_d \le 2\,\overline{R}_d$ for `arXiv:2606.25854v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.coveringRadius_le_triangulationMaxCircumradius`:
  $\mathrm{cov\,rad}(V(K)) \le \mathrm{max\,circ}(K)$ for every embedded spherical triangulation
  $K$.
- `Papers.arxiv_2606_25854.coveringRadius_le_jung_of_triangulationMaxDiameter_le`:
  spherical Jung bound $\mathrm{cov\,rad}(V(K)) \le (\sqrt{1 - \delta^2})^{-1} J_d \,
  \mathrm{max\,diam}(K)$ when $\mathrm{max\,diam}(K) \le \delta < 1$.
- `Papers.arxiv_2606_25854.asymptoticMaxCircumradius_eq`:
  Lemma 10, part 1:
  $\overline{C}_d = \overline{R}_d$ for $d \ge 1$.
- `Papers.arxiv_2606_25854.asymptoticMaxDiameter_bounds`:
  Lemma 10, part 2:
  $J_d^{-1} \overline{R}_d \le \overline{D}_d \le 2\,\overline{R}_d$ for $d \ge 1$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 5.1 &
  Appendix B.2): `\label{lem:circumradius_diameter_density}` (`asymptoticMaxCircumradius_eq`,
  `asymptoticMaxDiameter_bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Metric Topology
open scoped RealInnerProductSpace

/-! ### 1. Basic structural bounds on embedded `SphericalTriangulation`s -/

private noncomputable def liftFacet {d : ℕ} (T : SphericalTriangulation d)
    (τ : Finset (EucSpace (d + 1))) : Finset (SpherePt d) := by
  classical
  exact T.vertexFinset.filter fun p : SpherePt d ↦ (p : EucSpace (d + 1)) ∈ τ

private theorem mem_liftFacet_iff {d : ℕ} {T : SphericalTriangulation d}
    {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) (p : SpherePt d) :
    p ∈ liftFacet T τ ↔ (p : EucSpace (d + 1)) ∈ τ := by
  classical
  simp only [liftFacet, Finset.mem_filter, SphericalTriangulation.mem_vertexFinset_iff,
    Geometry.SimplicialComplex.mem_vertices, and_iff_right_iff_imp]
  intro hp
  exact (T.complex.isRelLowerSet_faces hτ).2 (Finset.singleton_subset_iff.mpr hp)
    (Finset.singleton_nonempty _)

private noncomputable def liftPt {d : ℕ} {T : SphericalTriangulation d}
    {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) {v : EucSpace (d + 1)}
    (hv : v ∈ τ) : SpherePt d :=
  ⟨v, T.vertices_subset_sphere (T.complex.mem_vertices.mpr
    ((T.complex.isRelLowerSet_faces hτ).2
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)))⟩

private theorem liftFacet_card {d : ℕ} {T : SphericalTriangulation d}
    {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) :
    (liftFacet T τ).card = τ.card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (p : EucSpace (d + 1)))
    (fun p hp ↦ (mem_liftFacet_iff hτ p).mp hp)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
  exact ⟨liftPt hτ hv, (mem_liftFacet_iff hτ _).mpr hv, rfl⟩

private theorem liftFacet_nonempty {d : ℕ} {T : SphericalTriangulation d}
    {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) :
    (liftFacet T τ).Nonempty := by
  obtain ⟨v, hv⟩ := (T.complex.isRelLowerSet_faces hτ).1
  exact ⟨liftPt hτ hv, (mem_liftFacet_iff hτ _).mpr hv⟩

private theorem liftFacet_subset_vertexFinset {d : ℕ} {T : SphericalTriangulation d}
    (τ : Finset (EucSpace (d + 1))) :
    liftFacet T τ ⊆ T.vertexFinset := by
  classical
  exact Finset.filter_subset _ T.vertexFinset

private theorem nonempty_facets {d : ℕ} (T : SphericalTriangulation d) :
    T.complex.facets.Nonempty := by
  obtain ⟨p, hp, _⟩ := T.bijOn_radialProj.surjOn (northPole d).2
  rw [Geometry.SimplicialComplex.mem_space_iff] at hp
  obtain ⟨τ, hτ, _⟩ := hp
  obtain ⟨σ, hσ, _⟩ := T.pure_facets τ hτ
  exact ⟨σ, hσ⟩

private theorem nonempty_vertexFinset {d : ℕ} (T : SphericalTriangulation d) :
    T.vertexFinset.Nonempty := by
  obtain ⟨σ₀, hσ₀⟩ := nonempty_facets T
  obtain ⟨v, hv⟩ := liftFacet_nonempty (T.complex.facets_subset hσ₀)
  exact ⟨v, liftFacet_subset_vertexFinset σ₀ hv⟩

private noncomputable def facetCircumradius {d : ℕ} (σ : Finset (EucSpace (d + 1))) : ℝ :=
  sInf {θ : ℝ | 0 ≤ θ ∧ ∃ u : SpherePt d, ∀ v ∈ σ, Real.arccos ⟪(u : EucSpace (d + 1)), v⟫ = θ}

private theorem facetCircumradius_eq_lift {d : ℕ} {T : SphericalTriangulation d}
    {σ : Finset (EucSpace (d + 1))} (hσ : σ ∈ T.complex.faces) :
    facetCircumradius σ = sphericalCircumradius (liftFacet T σ) := by
  rw [facetCircumradius, sphericalCircumradius_def]
  congr 1
  ext θ
  refine ⟨fun ⟨hθ, u, hu⟩ ↦ ⟨hθ, u, fun v hv ↦ ?_⟩,
    fun ⟨hθ, u, hu⟩ ↦ ⟨hθ, u, fun v hv ↦ ?_⟩⟩
  · rw [TauCeti.sphereDist_def]; exact hu v.1 ((mem_liftFacet_iff hσ v).mp hv)
  · exact TauCeti.sphereDist_def u (liftPt hσ hv) ▸ hu _ ((mem_liftFacet_iff hσ _).mpr hv)

private theorem exists_facetCircumradius_witness {d : ℕ} (T : SphericalTriangulation d)
    {σ : Finset (EucSpace (d + 1))} (hσf : σ ∈ T.complex.facets) :
    0 ≤ facetCircumradius σ ∧ facetCircumradius σ ≤ Real.pi / 2 ∧
      ∃ u : SpherePt d, ∀ v ∈ σ, ⟪(u : EucSpace (d + 1)), v⟫ = Real.cos (facetCircumradius σ) := by
  have hσ := T.complex.facets_subset hσf
  obtain ⟨σ', _, hσσ', hσ'card⟩ := T.pure_facets σ hσ
  have hcard : (liftFacet T σ).card ≤ d + 1 := by
    rw [liftFacet_card hσ]
    exact (Finset.card_le_card hσσ').trans hσ'card.le
  obtain ⟨h0, hle, u, hu⟩ := exists_sphereDist_eq_sphericalCircumradius_of_card_le hcard
  rw [← facetCircumradius_eq_lift hσ] at h0 hle hu
  refine ⟨h0, hle, u, fun v hv ↦ ?_⟩
  rw [← hu (liftPt hσ hv) ((mem_liftFacet_iff hσ _).mpr hv)]
  exact (TauCeti.cos_sphereDist u (liftPt hσ hv)).symm

private theorem facetCircumradius_le_triangulationMaxCircumradius {d : ℕ}
    (T : SphericalTriangulation d) {σ : Finset (EucSpace (d + 1))} (hσ : σ ∈ T.complex.facets) :
    facetCircumradius σ ≤ triangulationMaxCircumradius T := by
  rw [triangulationMaxCircumradius_def]
  have hbdd : BddAbove {r : ℝ | ∃ σ' ∈ T.complex.facets, r = facetCircumradius σ'} :=
    ⟨Real.pi / 2, by rintro _ ⟨σ', hσ', rfl⟩; exact (exists_facetCircumradius_witness T hσ').2.1⟩
  exact le_csSup hbdd ⟨σ, hσ, rfl⟩

private theorem triangulationMaxCircumradius_bounds {d : ℕ} (T : SphericalTriangulation d) :
    0 ≤ triangulationMaxCircumradius T ∧ triangulationMaxCircumradius T ≤ Real.pi / 2 := by
  obtain ⟨σ₀, hσ₀⟩ := nonempty_facets T
  have h0 := (exists_facetCircumradius_witness T hσ₀).1
  refine ⟨h0.trans (facetCircumradius_le_triangulationMaxCircumradius T hσ₀), ?_⟩
  rw [triangulationMaxCircumradius_def]
  refine csSup_le ⟨facetCircumradius σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact (exists_facetCircumradius_witness T hσ).2.1

private noncomputable def faceSphericalDiam {d : ℕ} (τ : Finset (EucSpace (d + 1))) : ℝ :=
  sSup ((fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦ Real.arccos ⟪p.1, p.2⟫) ''
    ((τ : Set (EucSpace (d + 1))) ×ˢ (τ : Set (EucSpace (d + 1)))))

private theorem faceSphericalDiam_eq_lift {d : ℕ} {T : SphericalTriangulation d}
    {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) :
    faceSphericalDiam τ = sphericalSetDiam (liftFacet T τ) := by
  have hl_ne : (liftFacet T τ).Nonempty := liftFacet_nonempty hτ
  rw [faceSphericalDiam, sphericalSetDiam_of_nonempty hl_ne]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨(liftPt hτ ha, liftPt hτ hb),
      ⟨(mem_liftFacet_iff hτ _).mpr ha, (mem_liftFacet_iff hτ _).mpr hb⟩, ?_⟩
    dsimp only; rw [TauCeti.sphereDist_def]; rfl
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨(a.1, b.1), ⟨(mem_liftFacet_iff hτ a).mp ha, (mem_liftFacet_iff hτ b).mp hb⟩, ?_⟩
    dsimp only; rw [TauCeti.sphereDist_def]

private theorem faceSphericalDiam_bounds {d : ℕ} {T : SphericalTriangulation d}
    {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) :
    0 ≤ faceSphericalDiam τ ∧ faceSphericalDiam τ ≤ Real.pi := by
  rw [faceSphericalDiam_eq_lift hτ]
  have hτ_ne : (liftFacet T τ).Nonempty := liftFacet_nonempty hτ
  rw [sphericalSetDiam_of_nonempty hτ_ne]
  obtain ⟨v₀, hv₀⟩ := hτ_ne
  refine ⟨?_, ?_⟩
  · have hbdd : BddAbove ((fun p : SpherePt d × SpherePt d ↦ TauCeti.sphereDist p.1 p.2) ''
        (((liftFacet T τ : Finset (SpherePt d)) : Set (SpherePt d)) ×ˢ
          ((liftFacet T τ : Finset (SpherePt d)) : Set (SpherePt d)))) :=
      ⟨Real.pi, by rintro _ ⟨p, _, rfl⟩; exact TauCeti.sphereDist_le_pi p.1 p.2⟩
    exact (TauCeti.sphereDist_self v₀).symm.trans_le
      (le_csSup hbdd ⟨(v₀, v₀), ⟨hv₀, hv₀⟩, rfl⟩)
  · refine csSup_le ⟨TauCeti.sphereDist v₀ v₀, (v₀, v₀), ⟨hv₀, hv₀⟩, rfl⟩ ?_
    rintro _ ⟨p, _, rfl⟩
    exact TauCeti.sphereDist_le_pi p.1 p.2

private theorem faceSphericalDiam_le_triangulationMaxDiameter {d : ℕ}
    (T : SphericalTriangulation d) {τ : Finset (EucSpace (d + 1))} (hτ : τ ∈ T.complex.faces) :
    faceSphericalDiam τ ≤ triangulationMaxDiameter T := by
  rw [triangulationMaxDiameter_def]
  have hbdd : BddAbove {r : ℝ | ∃ τ' ∈ T.complex.faces, r = faceSphericalDiam τ'} :=
    ⟨Real.pi, by rintro _ ⟨τ', hτ', rfl⟩; exact (faceSphericalDiam_bounds hτ').2⟩
  exact le_csSup hbdd ⟨τ, hτ, rfl⟩

private theorem triangulationMaxDiameter_bounds {d : ℕ} (T : SphericalTriangulation d) :
    0 ≤ triangulationMaxDiameter T ∧ triangulationMaxDiameter T ≤ Real.pi := by
  obtain ⟨σ₀, hσ₀⟩ := nonempty_facets T
  have hσ₀f := T.complex.facets_subset hσ₀
  have h0 := (faceSphericalDiam_bounds hσ₀f).1
  refine ⟨h0.trans (faceSphericalDiam_le_triangulationMaxDiameter T hσ₀f), ?_⟩
  rw [triangulationMaxDiameter_def]
  refine csSup_le ⟨faceSphericalDiam σ₀, σ₀, hσ₀f, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact (faceSphericalDiam_bounds hτ).2

private theorem normalizedMaxCircumradius_nonneg {d : ℕ} (T : SphericalTriangulation d) :
    0 ≤ normalizedMaxCircumradius T := by
  rw [normalizedMaxCircumradius_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (triangulationMaxCircumradius_bounds T).1

private theorem normalizedMaxDiameter_nonneg {d : ℕ} (T : SphericalTriangulation d) :
    0 ≤ normalizedMaxDiameter T := by
  rw [normalizedMaxDiameter_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (triangulationMaxDiameter_bounds T).1

/-! ### 2. Covering radius vs. maximal circumradius and Jung diameter bound -/

/-- For every point $y \in S^d$ and any facet $\sigma$ whose convex hull meets the positive ray
$\mathbb{R}_{>0} y$, any spherical circle $(w, \theta)$ containing $\sigma$ with $\theta \le \pi/2$
places some vertex of $\sigma$ within geodesic distance $\theta$ of $y$. -/
private theorem exists_vertex_sphereDist_le_of_facet {d : ℕ} (T : SphericalTriangulation d)
    {σ : Finset (EucSpace (d + 1))} (hσ : σ ∈ T.complex.faces) {p : EucSpace (d + 1)}
    (hp_ne : p ≠ 0) (hpσ : p ∈ convexHull ℝ (σ : Set (EucSpace (d + 1))))
    {w : SpherePt d} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hw : ∀ v ∈ σ, Real.cos θ ≤ ⟪(w : EucSpace (d + 1)), v⟫) :
    ∃ v ∈ liftFacet T σ,
      TauCeti.sphereDist v (radialProjSphere p hp_ne) ≤ θ := by
  let y := radialProjSphere p hp_ne
  have hy_eq : p = ‖p‖ • (y : EucSpace (d + 1)) := by
    simp [y, coe_radialProjSphere, radialProj_apply, smul_smul, norm_ne_zero_iff.mpr hp_ne]
  obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image σ
    (fun v ↦ ⟪(y : EucSpace (d + 1)), v⟫) (T.complex.isRelLowerSet_faces hσ).1
  have hconv_y : convexHull ℝ (σ : Set (EucSpace (d + 1))) ⊆
      {z : EucSpace (d + 1) | ⟪(y : EucSpace (d + 1)), z⟫ ≤
        ⟪(y : EucSpace (d + 1)), v₀⟫} := by
    refine convexHull_min hv₀_max fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : t₁ * ⟪(y : EucSpace (d + 1)), v₀⟫ + t₂ * ⟪(y : EucSpace (d + 1)), v₀⟫ =
        ⟪(y : EucSpace (d + 1)), v₀⟫ := by
      linear_combination ⟪(y : EucSpace (d + 1)), v₀⟫ * ht12
    nlinarith
  have hp_le_v₀ : ‖p‖ ≤ ⟪(y : EucSpace (d + 1)), v₀⟫ := by
    have h1 := hconv_y hpσ
    dsimp only [Set.mem_ofPred_eq] at h1
    rwa [hy_eq, inner_smul_right, inner_coe_spherePt_self, mul_one] at h1
  have hconv_w : convexHull ℝ (σ : Set (EucSpace (d + 1))) ⊆
      {z : EucSpace (d + 1) | Real.cos θ ≤ ⟪(w : EucSpace (d + 1)), z⟫} := by
    refine convexHull_min hw fun a ha b hb t₁ t₂ ht₁ ht₂ ht12 ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : t₁ * Real.cos θ + t₂ * Real.cos θ = Real.cos θ := by
      linear_combination Real.cos θ * ht12
    nlinarith
  have hcos_le_norm : Real.cos θ ≤ ‖p‖ := by
    have h1 := hconv_w hpσ
    dsimp only [Set.mem_ofPred_eq] at h1
    rw [hy_eq, inner_smul_right] at h1
    have hwy : ⟪(w : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ ≤ 1 := by
      simpa [norm_coe_spherePt] using
        real_inner_le_norm (w : EucSpace (d + 1)) (y : EucSpace (d + 1))
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg p) hwy)
  refine ⟨liftPt hσ hv₀, (mem_liftFacet_iff hσ _).mpr hv₀, ?_⟩
  have hcos_le : Real.cos θ ≤
      ⟪(liftPt hσ hv₀ : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ := by
    rw [real_inner_comm]
    exact hcos_le_norm.trans hp_le_v₀
  rw [TauCeti.sphereDist_def, ← Real.arccos_cos hθ0 hθpi]
  exact Real.arccos_le_arccos hcos_le

private theorem exists_facet_radialProj_eq {d : ℕ} (T : SphericalTriangulation d) (y : SpherePt d) :
    ∃ σ ∈ T.complex.facets, ∃ p ∈ convexHull ℝ (σ : Set (EucSpace (d + 1))),
      ∃ hp : p ≠ 0, radialProjSphere p hp = y := by
  obtain ⟨p, hp_space, hpy⟩ := T.bijOn_radialProj.surjOn y.2
  have hp_ne : p ≠ 0 := fun h0 ↦ T.zero_notMem_space (h0 ▸ hp_space)
  rw [Geometry.SimplicialComplex.mem_space_iff] at hp_space
  obtain ⟨τ, hτ, hpτ⟩ := hp_space
  obtain ⟨σ, hσ, hτσ, _⟩ := T.pure_facets τ hτ
  refine ⟨σ, hσ, p, convexHull_mono (Finset.coe_subset.mpr hτσ) hpτ, hp_ne, Subtype.ext ?_⟩
  simpa [coe_radialProjSphere] using hpy

/-- Covering radius of the vertex set $V(K)$ is at most the maximal circumradius of $K$
(`eq:circumradius_diameter_density_proof`). -/
theorem coveringRadius_le_triangulationMaxCircumradius {d : ℕ} (T : SphericalTriangulation d) :
    sphericalCoveringRadius T.vertexFinset ≤ triangulationMaxCircumradius T := by
  rw [sphericalCoveringRadius_le_iff (nonempty_vertexFinset T)]
  intro y
  obtain ⟨σ, hσ, p, hpσ, hp_ne, hproj⟩ := exists_facet_radialProj_eq T y
  obtain ⟨hθ0, _, w, hw⟩ := exists_facetCircumradius_witness T hσ
  obtain ⟨v, hvσ, hvy⟩ := exists_vertex_sphereDist_le_of_facet T (T.complex.facets_subset hσ)
    hp_ne hpσ hθ0 (by linarith [Real.pi_pos]) fun u hu ↦ (hw u hu).symm.le
  refine ⟨v, liftFacet_subset_vertexFinset σ hvσ, ?_⟩
  rw [← hproj]
  exact hvy.trans (facetCircumradius_le_triangulationMaxCircumradius T hσ)

/-- Spherical Jung inequality for a single facet $\sigma$ with spherical diameter
$\le \Delta \le \pi / 2$: its vertices lie in a geodesic ball of radius at most
$\arcsin(2 J_d \sin(\Delta / 2))$. -/
private theorem exists_sphereDist_le_arcsin_jung_of_facet {d : ℕ} (T : SphericalTriangulation d)
    {σ : Finset (EucSpace (d + 1))} (hσf : σ ∈ T.complex.facets) {Δ : ℝ}
    (hΔ_le : faceSphericalDiam σ ≤ Δ) (hΔ_pi2 : Δ ≤ Real.pi / 2) :
    ∃ w : SpherePt d, ∀ v ∈ σ,
      Real.cos (Real.arcsin (2 * Metric.jungConst d * Real.sin (Δ / 2))) ≤
        ⟪(w : EucSpace (d + 1)), v⟫ := by
  have hσ := T.complex.facets_subset hσf
  let A : Set (EucSpace (d + 1)) := (σ : Set (EucSpace (d + 1)))
  have hA_ne : A.Nonempty := (T.complex.isRelLowerSet_faces hσ).1
  have hA_sph : A ⊆ Metric.sphere (0 : EucSpace (d + 1)) 1 :=
    fun v hv ↦ (liftPt hσ hv).2
  have hA_bdd : Bornology.IsBounded A := Metric.isBounded_sphere.subset hA_sph
  have hΔ0 : 0 ≤ Δ := (faceSphericalDiam_bounds hσ).1.trans hΔ_le
  have hdiam_le : Metric.diam A ≤ 2 * Real.sin (Δ / 2) := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))) ?_
    intro a ha b hb
    let ap : SpherePt d := liftPt hσ ha
    let bp : SpherePt d := liftPt hσ hb
    have hnorm : dist a b = 2 * Real.sin (TauCeti.sphereDist ap bp / 2) := by
      rw [dist_eq_norm]
      exact TauCeti.norm_sub_eq_two_mul_sin ap bp
    have hsd_le : TauCeti.sphereDist ap bp ≤ Δ := by
      have hmem : TauCeti.sphereDist ap bp ∈
          (fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦ Real.arccos ⟪p.1, p.2⟫) ''
            (A ×ˢ A) := by
        refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
        dsimp only; rw [TauCeti.sphereDist_def]; rfl
      have hbdd : BddAbove ((fun p : EucSpace (d + 1) × EucSpace (d + 1) ↦
          Real.arccos ⟪p.1, p.2⟫) '' (A ×ˢ A)) :=
        ⟨Real.pi, by rintro _ ⟨⟨x, y⟩, _, rfl⟩; exact Real.arccos_le_pi _⟩
      exact (le_csSup hbdd hmem).trans hΔ_le
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [TauCeti.sphereDist_nonneg ap bp, Real.pi_pos])
      (by linarith) (by linarith)
  have h2sin_le : 2 * Real.sin (Δ / 2) ≤ Real.sqrt 2 := by
    have h1 : Real.sin (Δ / 2) ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith)
    rw [Real.sin_pi_div_four] at h1
    calc 2 * Real.sin (Δ / 2) ≤ 2 * (Real.sqrt 2 / 2) := mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = Real.sqrt 2 := by ring
  let c : EucSpace (d + 1) := Metric.circumcenter hA_ne hA_bdd
  let θ : ℝ := Metric.circumradius A c
  have hθ_jung : θ ≤ Metric.jungConst d * (2 * Real.sin (Δ / 2)) := by
    have h1 := Metric.circumradius_le_jungConst_sub_one_of_subset_sphere
      hA_ne hA_sph (hdiam_le.trans h2sin_le)
    have hjung_eq : Metric.jungConst (Module.finrank ℝ (EucSpace (d + 1)) - 1) =
        Metric.jungConst d := by
      rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    rw [hjung_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdiam_le (Metric.jungConst_nonneg d))
  have hθ0 : 0 ≤ θ := Metric.circumradius_nonneg A c
  have harg_lt : 2 * Metric.jungConst d * Real.sin (Δ / 2) < 1 := by
    calc 2 * Metric.jungConst d * Real.sin (Δ / 2)
        = Metric.jungConst d * (2 * Real.sin (Δ / 2)) := by ring
      _ ≤ Metric.jungConst d * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left h2sin_le (Metric.jungConst_nonneg d)
      _ < (1 / Real.sqrt 2) * Real.sqrt 2 :=
          mul_lt_mul_of_pos_right (Metric.jungConst_lt_inv_sqrt_two d)
            (Real.sqrt_pos.mpr zero_lt_two)
      _ = 1 := by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hθ_lt1 : θ < 1 := hθ_jung.trans_lt (by linarith)
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have ha₀1 : dist c a₀ = 1 := by rw [hc0, dist_comm]; exact Metric.mem_sphere.mp (hA_sph ha₀)
    linarith [Metric.dist_le_circumradius hA_bdd ha₀ c]
  let w : SpherePt d := radialProjSphere c hc_ne
  refine ⟨w, fun v hv ↦ ?_⟩
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hA_sph hv)
  have hvc_sq : ‖v - c‖ ^ 2 ≤ θ ^ 2 := by
    have h1 : dist c v ≤ θ := Metric.dist_le_circumradius hA_bdd hv c
    rw [dist_comm, dist_eq_norm] at h1
    nlinarith [norm_nonneg (v - c)]
  have hinner_vc : (1 - θ ^ 2) + ‖c‖ ^ 2 ≤ 2 * ⟪c, v⟫ := by
    have hsq : ‖v - c‖ ^ 2 = 1 - 2 * ⟪c, v⟫ + ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real, hv_norm, one_pow, real_inner_comm]
    linarith
  have hsqrt_le : 2 * Real.sqrt (1 - θ ^ 2) * ‖c‖ ≤ (1 - θ ^ 2) + ‖c‖ ^ 2 := by
    have hsq0 : 0 ≤ (Real.sqrt (1 - θ ^ 2) - ‖c‖) ^ 2 := sq_nonneg _
    have hsq_eq : Real.sqrt (1 - θ ^ 2) ^ 2 = 1 - θ ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hsqrt_c : Real.sqrt (1 - θ ^ 2) * ‖c‖ ≤ ⟪c, v⟫ := by linarith
  have hw_inner : Real.sqrt (1 - θ ^ 2) ≤ ⟪(w : EucSpace (d + 1)), v⟫ := by
    simp only [w, coe_radialProjSphere, radialProj_apply, inner_smul_left, RCLike.conj_to_real]
    rw [inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr hc_ne)]
    exact hsqrt_c
  have harg0 : 0 ≤ 2 * Metric.jungConst d * Real.sin (Δ / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (Metric.jungConst_nonneg d))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  have hsqrt_mono : Real.sqrt (1 - (2 * Metric.jungConst d * Real.sin (Δ / 2)) ^ 2) ≤
      Real.sqrt (1 - θ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hsq : θ ^ 2 ≤ (2 * Metric.jungConst d * Real.sin (Δ / 2)) ^ 2 := by nlinarith
    linarith
  rw [Real.cos_arcsin _]
  exact hsqrt_mono.trans hw_inner

/-- Spherical Jung covering-radius bound for fine triangulations: if $\mathrm{max\,diam}(K) \le
\delta < 1$ with $\delta > 0$, then $\mathrm{cov\,rad}(V(K)) \le
(\sqrt{1 - \delta^2})^{-1}\, J_d \, \mathrm{max\,diam}(K)$. -/
theorem coveringRadius_le_jung_of_triangulationMaxDiameter_le {d : ℕ}
    (T : SphericalTriangulation d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hΔ_le : triangulationMaxDiameter T ≤ δ) :
    sphericalCoveringRadius T.vertexFinset ≤
      (Real.sqrt (1 - δ ^ 2))⁻¹ * Metric.jungConst d * triangulationMaxDiameter T := by
  let Δ := triangulationMaxDiameter T
  have hΔ0 : 0 ≤ Δ := (triangulationMaxDiameter_bounds T).1
  have hΔ_pi2 : Δ ≤ Real.pi / 2 := hΔ_le.trans (hδ1.le.trans (by linarith [Real.two_le_pi]))
  have hJ_nn := Metric.jungConst_nonneg d
  let t : ℝ := 2 * Metric.jungConst d * Real.sin (Δ / 2)
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg zero_le_two hJ_nn)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  have ht_le_JΔ : t ≤ Metric.jungConst d * Δ := by
    have hsin : Real.sin (Δ / 2) ≤ Δ / 2 := Real.sin_le (by linarith)
    calc t = 2 * Metric.jungConst d * Real.sin (Δ / 2) := rfl
      _ ≤ 2 * Metric.jungConst d * (Δ / 2) := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = Metric.jungConst d * Δ := by ring
  have hJ_le1 : Metric.jungConst d ≤ 1 := by
    have hsq2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    exact (Metric.jungConst_lt_inv_sqrt_two d).le.trans
      (div_le_one (Real.sqrt_pos.mpr zero_lt_two) |>.mpr hsq2)
  have ht_le_δ : t ≤ δ := ht_le_JΔ.trans (by nlinarith)
  have harcsin_le : Real.arcsin t ≤ (Real.sqrt (1 - δ ^ 2))⁻¹ * Metric.jungConst d * Δ := by
    rcases ht0.eq_or_lt with ht_eq | ht_pos
    · rw [← ht_eq, Real.arcsin_zero]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hJ_nn) hΔ0
    · have hderiv : ∀ x ∈ Set.Ioo 0 t,
          HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := fun x hx ↦
        Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2, ht_le_δ])
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.arcsin
        (fun x ↦ 1 / Real.sqrt (1 - x ^ 2)) ht_pos Real.continuous_arcsin.continuousOn hderiv
      rw [Real.arcsin_zero, sub_zero, sub_zero] at hc_eq
      have hc_le_δ : c ≤ δ := hc.2.le.trans ht_le_δ
      have h1δ_pos : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have h1c_ge : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (1 - c ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hsq : c ^ 2 ≤ δ ^ 2 := by nlinarith [hc.1]
        linarith
      have hslope_le : Real.arcsin t / t ≤ (Real.sqrt (1 - δ ^ 2))⁻¹ := by
        rw [← hc_eq, one_div]
        exact inv_anti₀ h1δ_pos h1c_ge
      have harcsin_t : Real.arcsin t ≤ (Real.sqrt (1 - δ ^ 2))⁻¹ * t :=
        (div_le_iff₀ ht_pos).mp hslope_le
      exact harcsin_t.trans (by
        calc (Real.sqrt (1 - δ ^ 2))⁻¹ * t
            ≤ (Real.sqrt (1 - δ ^ 2))⁻¹ * (Metric.jungConst d * Δ) :=
              mul_le_mul_of_nonneg_left ht_le_JΔ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = (Real.sqrt (1 - δ ^ 2))⁻¹ * Metric.jungConst d * Δ := by ring)
  rw [sphericalCoveringRadius_le_iff (nonempty_vertexFinset T)]
  intro y
  obtain ⟨σ, hσ, p, hpσ, hp_ne, hproj⟩ := exists_facet_radialProj_eq T y
  obtain ⟨w, hw⟩ := exists_sphereDist_le_arcsin_jung_of_facet T hσ
    (faceSphericalDiam_le_triangulationMaxDiameter T (T.complex.facets_subset hσ)) hΔ_pi2
  obtain ⟨v, hvσ, hvy⟩ := exists_vertex_sphereDist_le_of_facet T (T.complex.facets_subset hσ)
    hp_ne hpσ (Real.arcsin_nonneg.mpr ht0)
    ((Real.arcsin_le_pi_div_two t).trans (by linarith [Real.pi_pos])) hw
  refine ⟨v, liftFacet_subset_vertexFinset σ hvσ, ?_⟩
  rw [← hproj]
  exact hvy.trans harcsin_le

/-! ### 3. Asymptotic Delaunay upper bounds and `Filter.liminf` machinery -/

private noncomputable def infNormCovRad (d n : ℕ) : ℝ :=
  sInf (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n})

private noncomputable def infNormMaxCirc (d n : ℕ) : ℝ :=
  sInf (normalizedMaxCircumradius '' {T : SphericalTriangulation d | T.vertexFinset.card = n})

private noncomputable def infNormMaxDiam (d n : ℕ) : ℝ :=
  sInf (normalizedMaxDiameter '' {T : SphericalTriangulation d | T.vertexFinset.card = n})

private theorem exists_spherePt_finset_card {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ X : Finset (SpherePt d), X.card = n := by
  have _ : Infinite (SpherePt d) := infinite_spherePt hd
  induction n with
  | zero => exact ⟨∅, rfl⟩
  | succ k ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
    exact ⟨insert x S, by rw [Finset.card_insert_of_notMem hx, hS]⟩

private theorem normalizedCoveringRadius_nonneg {d : ℕ} (X : Finset (SpherePt d)) :
    0 ≤ normalizedCoveringRadius X := by
  rw [normalizedCoveringRadius_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sphericalCoveringRadius_nonneg X)

private theorem infNormCovRad_bddBelow (d n : ℕ) :
    BddBelow (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n}) :=
  ⟨0, by rintro _ ⟨X, _, rfl⟩; exact normalizedCoveringRadius_nonneg X⟩

private theorem infNormCovRad_nonneg (d n : ℕ) : 0 ≤ infNormCovRad d n := by
  dsimp only [infNormCovRad]
  by_cases hn : ({X : Finset (SpherePt d) | X.card = n}).Nonempty
  · exact le_csInf (hn.image normalizedCoveringRadius)
      fun _ ⟨X, _, hX⟩ ↦ hX ▸ normalizedCoveringRadius_nonneg X
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, Real.sInf_empty]

private theorem tendsto_infNormCovRad {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (infNormCovRad d) atTop (nhds (asymptoticCoveringRadius d)) := by
  have hL := tendsto_inf_normalizedCoveringRadius hd
  rw [← asymptoticCoveringRadius_eq hd] at hL
  exact hL

private theorem asymptoticCoveringRadius_nonneg {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ asymptoticCoveringRadius d := by
  rw [asymptoticCoveringRadius_eq hd]
  exact Real.rpow_nonneg (mul_nonneg (div_nonneg (TauCeti.roundSphereVolume_pos d).le
    (EuclideanSpace.volume_real_closedBall_unit_pos d).le)
    (EuclideanSpace.ballCoveringDensity_pos d).le) _

private theorem eventually_delaunay_witness {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    (hb : asymptoticCoveringRadius d < b) :
    ∀ᶠ n : ℕ in atTop, ∃ T : SphericalTriangulation d,
      T.vertexFinset.card = n ∧ normalizedMaxCircumradius T < b ∧
        normalizedMaxDiameter T < 2 * b := by
  obtain ⟨b', hb'₁, hb'₂⟩ := exists_between hb
  have hev_lt : ∀ᶠ n : ℕ in atTop, infNormCovRad d n < b' :=
    (tendsto_infNormCovRad hd).eventually (gt_mem_nhds hb'₁)
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / d)).comp tendsto_natCast_atTop_atTop
  have hb'_pos : 0 < b' := (asymptoticCoveringRadius_nonneg hd).trans_lt hb'₁
  have hev_pi : ∀ᶠ n : ℕ in atTop, b' / (Real.pi / 4) < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    hrpow.eventually_gt_atTop _
  filter_upwards [Filter.eventually_ge_atTop 1, hev_lt, hev_pi] with n hn1 hlt hnpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hset_ne : (normalizedCoveringRadius '' {X : Finset (SpherePt d) | X.card = n}).Nonempty := by
    obtain ⟨X, hX⟩ := exists_spherePt_finset_card hd n
    exact ⟨normalizedCoveringRadius X, X, hX, rfl⟩
  obtain ⟨_, ⟨X₀, hX₀_card, rfl⟩, hX₀_lt⟩ := exists_lt_of_csInf_lt hset_ne hlt
  change X₀.card = n at hX₀_card
  have hcov0 : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X₀ < b' := by
    rw [← hX₀_card, ← normalizedCoveringRadius_def]
    exact hX₀_lt
  have hcov_X₀ : sphericalCoveringRadius X₀ < Real.pi / 4 := by
    have hdiv := (lt_div_iff₀' hnpow_pos).mpr hcov0
    have hpi4 : b' / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < Real.pi / 4 := by
      rw [div_lt_iff₀ hnpow_pos]
      exact ((div_lt_iff₀ (by positivity : 0 < Real.pi / 4)).mp hnpow).trans_eq (mul_comm _ _)
    exact hdiv.trans hpi4
  let ε : ℝ := min ((b - b') / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (Real.pi / 8)
  have hε_pos : 0 < ε := lt_min (div_pos (sub_pos.mpr hb'₂) hnpow_pos) (by positivity)
  obtain ⟨X', hX'card, hgp', _, hcov'⟩ := exists_inSphericalGeneralPosition_approx hd X₀ hε_pos
  have hX'ne : X₀.Nonempty := Finset.card_pos.mp (hX₀_card ▸ hn1)
  have hcov_X' : sphericalCoveringRadius X' < Real.pi / 2 := by
    have hε_le_pi : ε ≤ Real.pi / 8 := min_le_right _ _
    linarith [hcov' hX'ne]
  have hadm' : IsAdmissible X' := isAdmissible_iff_coveringRadius_lt_pi_div_two.mpr hcov_X'
  let T := delaunayTriangulation hadm' hgp'
  have hTcard : T.vertexFinset.card = n := by
    rw [delaunayTriangulation_vertexFinset, hX'card, hX₀_card]
  have hε_le : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * ε ≤ b - b' := by
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_left ((b - b') / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (Real.pi / 8)) hnpow_pos.le
    rwa [mul_div_cancel₀ _ hnpow_pos.ne'] at h1
  have hcov'b : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X' < b := by
    calc (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X'
        ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (sphericalCoveringRadius X₀ + ε) :=
          mul_le_mul_of_nonneg_left (hcov' hX'ne) hnpow_pos.le
      _ = (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X₀ +
            (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * ε := by ring
      _ < b' + (b - b') := add_lt_add_of_lt_of_le hcov0 hε_le
      _ = b := by ring
  refine ⟨T, hTcard, ?_, ?_⟩
  · rw [normalizedMaxCircumradius_def, hTcard, triangulationMaxCircumradius_delaunayTriangulation]
    exact hcov'b
  · rw [normalizedMaxDiameter_def, hTcard]
    have hd_le := triangulationMaxDiameter_delaunayTriangulation_le hadm' hgp'
    calc (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * triangulationMaxDiameter T
        ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (2 * sphericalCoveringRadius X') :=
          mul_le_mul_of_nonneg_left hd_le hnpow_pos.le
      _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * sphericalCoveringRadius X') := by ring
      _ < 2 * b := by linarith

private theorem eventually_nonempty_triangulations {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      ({T : SphericalTriangulation d | T.vertexFinset.card = n}).Nonempty :=
  (eventually_delaunay_witness hd (lt_add_one _)).mono fun _ ⟨T, hT, _⟩ ↦ ⟨T, hT⟩

private theorem infNormMaxCirc_eventually_nonneg {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ infNormMaxCirc d n := by
  filter_upwards [eventually_nonempty_triangulations hd] with n ⟨T, hT⟩
  exact le_csInf ⟨normalizedMaxCircumradius T, T, hT, rfl⟩
    fun _ ⟨T', _, h⟩ ↦ h ▸ normalizedMaxCircumradius_nonneg T'

private theorem infNormMaxDiam_eventually_nonneg {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ infNormMaxDiam d n := by
  filter_upwards [eventually_nonempty_triangulations hd] with n ⟨T, hT⟩
  exact le_csInf ⟨normalizedMaxDiameter T, T, hT, rfl⟩
    fun _ ⟨T', _, h⟩ ↦ h ▸ normalizedMaxDiameter_nonneg T'

private theorem eventually_delaunay_bounds {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    (hb : asymptoticCoveringRadius d < b) :
    ∀ᶠ n : ℕ in atTop, infNormMaxCirc d n < b ∧ infNormMaxDiam d n < 2 * b := by
  filter_upwards [eventually_delaunay_witness hd hb] with n ⟨T, hT, hcirc, hdiam⟩
  have hbdd_circ : BddBelow (normalizedMaxCircumradius ''
      {T : SphericalTriangulation d | T.vertexFinset.card = n}) :=
    ⟨0, by rintro _ ⟨T', _, rfl⟩; exact normalizedMaxCircumradius_nonneg T'⟩
  have hbdd_diam : BddBelow (normalizedMaxDiameter ''
      {T : SphericalTriangulation d | T.vertexFinset.card = n}) :=
    ⟨0, by rintro _ ⟨T', _, rfl⟩; exact normalizedMaxDiameter_nonneg T'⟩
  exact ⟨(csInf_le hbdd_circ ⟨T, hT, rfl⟩).trans_lt hcirc,
    (csInf_le hbdd_diam ⟨T, hT, rfl⟩).trans_lt hdiam⟩

private theorem infNormMaxCirc_isBoundedUnder_le {d : ℕ} (hd : 1 ≤ d) :
    atTop.IsBoundedUnder (· ≤ ·) (infNormMaxCirc d) :=
  ⟨asymptoticCoveringRadius d + 1,
    (eventually_delaunay_bounds hd (lt_add_one _)).mono fun _ h ↦ h.1.le⟩

private theorem infNormMaxDiam_isBoundedUnder_le {d : ℕ} (hd : 1 ≤ d) :
    atTop.IsBoundedUnder (· ≤ ·) (infNormMaxDiam d) :=
  ⟨2 * (asymptoticCoveringRadius d + 1),
    (eventually_delaunay_bounds hd (lt_add_one _)).mono fun _ h ↦ h.2.le⟩

private theorem infNormCovRad_le_infNormMaxCirc {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, infNormCovRad d n ≤ infNormMaxCirc d n := by
  filter_upwards [eventually_nonempty_triangulations hd] with n ⟨T₀, hT₀⟩
  refine le_csInf ⟨normalizedMaxCircumradius T₀, T₀, hT₀, rfl⟩ ?_
  rintro _ ⟨T, hT, rfl⟩
  have hcov_le : normalizedCoveringRadius T.vertexFinset ≤ normalizedMaxCircumradius T := by
    rw [normalizedCoveringRadius_def, normalizedMaxCircumradius_def]
    exact mul_le_mul_of_nonneg_left (coveringRadius_le_triangulationMaxCircumradius T)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (csInf_le (infNormCovRad_bddBelow d n) ⟨T.vertexFinset, hT, rfl⟩).trans hcov_le

/-! ### 4. Main Lemma 10 theorems (`asymptoticMaxCircumradius_eq` & `asymptoticMaxDiameter_bounds`)
-/

/-- **Lemma 10, part 1**: for every $d \ge 1$,
$\overline{C}_d = \overline{R}_d$. -/
theorem asymptoticMaxCircumradius_eq {d : ℕ} (hd : 1 ≤ d) :
    asymptoticMaxCircumradius d = asymptoticCoveringRadius d := by
  have hR_liminf : Filter.liminf (infNormCovRad d) atTop = asymptoticCoveringRadius d :=
    (tendsto_infNormCovRad hd).liminf_eq
  rw [asymptoticMaxCircumradius_def]
  change Filter.liminf (infNormMaxCirc d) atTop = asymptoticCoveringRadius d
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop, infNormMaxCirc d n ≤ asymptoticCoveringRadius d + ε :=
      (eventually_delaunay_bounds hd (lt_add_of_pos_right _ hε)).mono fun _ h ↦ h.1.le
    have hge := Filter.isBoundedUnder_of_eventually_ge (infNormMaxCirc_eventually_nonneg hd)
    exact (Filter.liminf_le_limsup (infNormMaxCirc_isBoundedUnder_le hd) hge).trans
      (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (infNormMaxCirc_eventually_nonneg hd)) hev)
  · rw [← hR_liminf]
    exact Filter.liminf_le_liminf (infNormCovRad_le_infNormMaxCirc hd)
      (Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall (infNormCovRad_nonneg d)))
      (infNormMaxCirc_isBoundedUnder_le hd).isCoboundedUnder_ge

/-- **Lemma 10, part 2**: for every $d \ge 1$,
$J_d^{-1}\,\overline{R}_d \le \overline{D}_d \le 2\,\overline{R}_d$, where
$J_d = \sqrt{\frac{d}{2(d + 1)}}$. -/
theorem asymptoticMaxDiameter_bounds {d : ℕ} (hd : 1 ≤ d) :
    (1 / Metric.jungConst d) * asymptoticCoveringRadius d ≤ asymptoticMaxDiameter d ∧
      asymptoticMaxDiameter d ≤ 2 * asymptoticCoveringRadius d := by
  have hJ_pos := Metric.jungConst_pos hd
  have hL := tendsto_infNormCovRad hd
  rw [asymptoticMaxDiameter_def]
  change (1 / Metric.jungConst d) * asymptoticCoveringRadius d ≤
      Filter.liminf (infNormMaxDiam d) atTop ∧
    Filter.liminf (infNormMaxDiam d) atTop ≤ 2 * asymptoticCoveringRadius d
  refine ⟨?_, ?_⟩
  · have h_eps : ∀ ε : ℝ, 0 < ε →
        asymptoticCoveringRadius d / ((1 + ε) * Metric.jungConst d) ≤
          Filter.liminf (infNormMaxDiam d) atTop := by
      intro ε hε
      let δ : ℝ := Real.sqrt (1 - (1 + ε)⁻¹ ^ 2)
      have hinv_lt1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hε)
      have hinv_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
      have hδ_lt1 : δ < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos hinv_pos])
      have hsqrt_inv : (Real.sqrt (1 - δ ^ 2))⁻¹ = 1 + ε := by
        have h1 : 1 - δ ^ 2 = (1 + ε)⁻¹ ^ 2 := by
          dsimp [δ]; rw [Real.sq_sqrt (by nlinarith)]; ring
        rw [h1, Real.sqrt_sq hinv_pos.le, inv_inv]
      let M : ℝ := max (2 * asymptoticCoveringRadius d + 1)
        (asymptoticCoveringRadius d / ((1 + ε) * Metric.jungConst d) + 1)
      have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) atTop atTop :=
        (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / d)).comp
          tendsto_natCast_atTop_atTop
      have hev_M : ∀ᶠ n : ℕ in atTop, M / δ < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        hrpow.eventually_gt_atTop _
      have hlim_div : Tendsto (fun n : ℕ ↦ infNormCovRad d n / ((1 + ε) * Metric.jungConst d))
          atTop (nhds (asymptoticCoveringRadius d / ((1 + ε) * Metric.jungConst d))) :=
        hL.div_const _
      have hev_R : ∀ᶠ n : ℕ in atTop,
          infNormCovRad d n / ((1 + ε) * Metric.jungConst d) ≤ M := by
        have hlt_M : asymptoticCoveringRadius d / ((1 + ε) * Metric.jungConst d) < M :=
          lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        exact (hlim_div.eventually (gt_mem_nhds hlt_M)).mono fun _ h ↦ h.le
      have hev_lb : ∀ᶠ n : ℕ in atTop,
          infNormCovRad d n / ((1 + ε) * Metric.jungConst d) ≤ infNormMaxDiam d n := by
        filter_upwards [Filter.eventually_ge_atTop 1, eventually_nonempty_triangulations hd,
          hev_M, hev_R] with n hn1 ⟨T₀, hT₀⟩ hnpow hR_le_M
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hnpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        refine le_csInf ⟨normalizedMaxDiameter T₀, T₀, hT₀, rfl⟩ ?_
        rintro _ ⟨T, hT, rfl⟩
        rcases le_or_gt (normalizedMaxDiameter T) M with hTM | hTM
        · have hΔ_le : triangulationMaxDiameter T ≤ δ := by
            rw [normalizedMaxDiameter_def, hT] at hTM
            have hdiv := (le_div_iff₀' hnpow_pos).mpr hTM
            have hMδ : M / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < δ := by
              rw [div_lt_iff₀ hnpow_pos]
              exact ((div_lt_iff₀ hδ_pos).mp hnpow).trans_eq (mul_comm _ _)
            exact hdiv.trans hMδ.le
          have hjung := coveringRadius_le_jung_of_triangulationMaxDiameter_le T hδ_pos hδ_lt1 hΔ_le
          rw [hsqrt_inv] at hjung
          have hinf_le : infNormCovRad d n ≤ normalizedCoveringRadius T.vertexFinset :=
            csInf_le (infNormCovRad_bddBelow d n) ⟨T.vertexFinset, hT, rfl⟩
          have hcov_le : normalizedCoveringRadius T.vertexFinset ≤
              (1 + ε) * Metric.jungConst d * normalizedMaxDiameter T := by
            rw [normalizedCoveringRadius_def, normalizedMaxDiameter_def]
            calc (T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
                    sphericalCoveringRadius T.vertexFinset
                ≤ (T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
                    ((1 + ε) * Metric.jungConst d * triangulationMaxDiameter T) :=
                  mul_le_mul_of_nonneg_left hjung (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              _ = (1 + ε) * Metric.jungConst d *
                    ((T.vertexFinset.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
                      triangulationMaxDiameter T) := by ring
          have h1εJ : 0 < (1 + ε) * Metric.jungConst d := mul_pos (by linarith) hJ_pos
          exact (div_le_iff₀' h1εJ).mpr (hinf_le.trans hcov_le)
        · exact hR_le_M.trans hTM.le
      rw [← hlim_div.liminf_eq]
      exact Filter.liminf_le_liminf hev_lb
        (Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦
          div_nonneg (infNormCovRad_nonneg d n) (mul_nonneg (by linarith) hJ_pos.le)))
        (infNormMaxDiam_isBoundedUnder_le hd).isCoboundedUnder_ge
    have htend_eps : Tendsto
        (fun k : ℕ ↦
          asymptoticCoveringRadius d / ((1 + (1 / ((k : ℝ) + 1))) * Metric.jungConst d))
        atTop (nhds ((1 / Metric.jungConst d) * asymptoticCoveringRadius d)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) * Metric.jungConst d)
          atTop (nhds ((1 + 0) * Metric.jungConst d)) :=
        (tendsto_const_nhds.add h1).mul tendsto_const_nhds
      rw [add_zero, one_mul] at h2
      have h3 := (tendsto_const_nhds (x := asymptoticCoveringRadius d)).div h2 hJ_pos.ne'
      rwa [show asymptoticCoveringRadius d / Metric.jungConst d =
        (1 / Metric.jungConst d) * asymptoticCoveringRadius d by ring] at h3
    exact le_of_tendsto htend_eps (Eventually.of_forall fun k : ℕ ↦
      h_eps (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k)))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop, infNormMaxDiam d n ≤ 2 * asymptoticCoveringRadius d + ε :=
      (eventually_delaunay_bounds hd (by linarith : asymptoticCoveringRadius d <
        asymptoticCoveringRadius d + ε / 2)).mono fun _ h ↦ by linarith [h.2]
    have hge := Filter.isBoundedUnder_of_eventually_ge (infNormMaxDiam_eventually_nonneg hd)
    exact (Filter.liminf_le_limsup (infNormMaxDiam_isBoundedUnder_le hd) hge).trans
      (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (infNormMaxDiam_eventually_nonneg hd)) hev)

end Papers.arxiv_2606_25854
