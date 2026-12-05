module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.Gider

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Smooth Coordinate Charts, Bi-Lipschitz Bounds, and Normal-Neighborhood Assumptions

This module formalizes the smooth coordinate charts, compact bi-Lipschitz distance equivalence,
and local normal-neighborhood hypothesis (Assumption 5.1, `\label{assump:normal}`) used in
Section 5 (`\label{sec:accuracy}`) of Shingyu Leung, *"Geodesic Interpolation on the Grassmann
Manifold: GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».SmoothCoordChart`,
  `Papers.«arxiv-2606.16463».SmoothCoordChart.ofChartAt`,
  `Papers.«arxiv-2606.16463».SmoothCoordChart.ofNormalDomain`: smooth local coordinate charts on
  $\mathrm{Gr}(r, m)$ into $\mathbb{R}^{r(m-r)}$.
* `Papers.«arxiv-2606.16463».dist_le_lipschitz_norm_sub_of_compact_subset`: bi-Lipschitz upper bound
  $d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) \le C_K \|\phi(\mathcal{X}) - \phi(\mathcal{Y})\|$
  on a compact subset $K \Subset U$ of a smooth chart domain.
* `Papers.«arxiv-2606.16463».IsNormalNeighborhood`,
  `Papers.«arxiv-2606.16463».GiderNormalAssumption`,
  `Papers.«arxiv-2606.16463».exists_giderNormalAssumption_of_continuous`: Assumption 5.1
  (`\label{assump:normal}`) and its satisfiability along continuous curves.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 5 (`\label{sec:accuracy}`): Assumption 5.1 (`\label{assump:normal}`), normal
    coordinate chart choice, and compact bi-Lipschitz equivalence in Theorem 5.4.

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Smooth Coordinate Charts and Bi-Lipschitz Bounds on Compact Subsets -/

/-- A $C^\infty$ local coordinate chart $\phi : U \to \mathbb{R}^{r(m - r)}$ on an open subset
$U \subseteq \mathrm{Gr}(r, m)$. -/
structure SmoothCoordChart (r m : ℕ) (U : Set (Grassmannian r m)) where
  /-- Underlying `OpenPartialHomeomorph` from `U` into `GrassmannModelSpace r m`. -/
  toOpenPartialHomeomorph : OpenPartialHomeomorph (Grassmannian r m) (GrassmannModelSpace r m)
  source_eq : toOpenPartialHomeomorph.source = U
  contMDiffOn_toFun :
    ContMDiffOn (GrassmannModel r m) 𝓘(ℝ, GrassmannModelSpace r m) ∞
      toOpenPartialHomeomorph U
  contMDiffOn_symm :
    ContMDiffOn 𝓘(ℝ, GrassmannModelSpace r m) (GrassmannModel r m) ∞
      toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target

instance (r m : ℕ) (U : Set (Grassmannian r m)) :
    CoeFun (SmoothCoordChart r m U) (fun _ ↦ Grassmannian r m → GrassmannModelSpace r m) where
  coe φ := φ.toOpenPartialHomeomorph

namespace SmoothCoordChart

theorem isOpen_source {r m : ℕ} {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U) :
    IsOpen U := by
  rw [← φ.source_eq]
  exact φ.toOpenPartialHomeomorph.open_source

theorem isOpen_target {r m : ℕ} {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U) :
    IsOpen φ.toOpenPartialHomeomorph.target :=
  φ.toOpenPartialHomeomorph.open_target

theorem mapsTo {r m : ℕ} {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U) :
    Set.MapsTo φ U φ.toOpenPartialHomeomorph.target := by
  intro x hx
  rw [← φ.source_eq] at hx
  exact φ.toOpenPartialHomeomorph.map_source hx

theorem symm_mapsTo {r m : ℕ} {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U) :
    Set.MapsTo φ.toOpenPartialHomeomorph.symm φ.toOpenPartialHomeomorph.target U := by
  intro u hu
  have hu' : φ.toOpenPartialHomeomorph.symm u ∈ φ.toOpenPartialHomeomorph.source :=
    φ.toOpenPartialHomeomorph.map_target hu
  rwa [φ.source_eq] at hu'

theorem left_inv {r m : ℕ} {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U)
    {x : Grassmannian r m} (hx : x ∈ U) :
    φ.toOpenPartialHomeomorph.symm (φ x) = x := by
  rw [← φ.source_eq] at hx
  exact φ.toOpenPartialHomeomorph.left_inv hx

theorem right_inv {r m : ℕ} {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U)
    {u : GrassmannModelSpace r m} (hu : u ∈ φ.toOpenPartialHomeomorph.target) :
    φ (φ.toOpenPartialHomeomorph.symm u) = u :=
  φ.toOpenPartialHomeomorph.right_inv hu

/-- Canonical smooth manifold chart centered at `p₀`. -/
def ofChartAt {r m : ℕ} (p₀ : Grassmannian r m) :
    SmoothCoordChart r m (chartAt (GrassmannModelSpace r m) p₀).source where
  toOpenPartialHomeomorph := chartAt (GrassmannModelSpace r m) p₀
  source_eq := rfl
  contMDiffOn_toFun := contMDiffOn_chart (I := GrassmannModel r m) (x := p₀)
  contMDiffOn_symm := contMDiffOn_chart_symm (I := GrassmannModel r m) (x := p₀)

/-- Smooth normal coordinate chart induced on `riemannianExp q '' V` by an `IsNormalDomain`
`V ⊆ TangentSpace (GrassmannModel r m) q`. -/
def ofNormalDomain {r m : ℕ} {q : Grassmannian r m}
    {V : Set (TangentSpace (GrassmannModel r m) q)}
    (hV : TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m) q V) :
    SmoothCoordChart r m
      (TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) q '' V) := by
  let M := Grassmannian r m
  let I_gr := GrassmannModel r m
  let E := GrassmannModelSpace r m
  let triv := trivializationAt E (TangentSpace I_gr) q
  have htriv : q ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I_gr) q
  let L : TangentSpace I_gr q ≃L[ℝ] E := triv.continuousLinearEquivAt ℝ q htriv
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I_gr x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
  let logMap := TauCeti.Manifold.riemannianLog I_gr M q V
  let expMap := TauCeti.Manifold.riemannianExp I_gr M q
  have hsymm_cont : ContMDiffOn 𝓘(ℝ, E) I_gr ∞ (fun u ↦ expMap (L.symm u)) (L.symm ⁻¹' V) := by
    have hexp_md : ContMDiffOn 𝓘(ℝ, TangentSpace I_gr q) I_gr ∞ expMap V :=
      (TauCeti.Manifold.contMDiffOn_riemannianExp (I := I_gr) (M := M) q).mono hV.subset_expDomain
    exact hexp_md.comp (L.symm : E →L[ℝ] TangentSpace I_gr q).contMDiff.contMDiffOn (fun _ h ↦ h)
  refine
    { toOpenPartialHomeomorph :=
        { toFun := fun x ↦ L (logMap x)
          invFun := fun u ↦ expMap (L.symm u)
          source := expMap '' V
          target := L.symm ⁻¹' V
          map_source' := fun x hx ↦ by
            simpa only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
              TauCeti.Manifold.riemannianLog_mem hx
          map_target' := fun u hu ↦ ⟨L.symm u, hu, rfl⟩
          left_inv' := fun x hx ↦ by
            simp only [ContinuousLinearEquiv.symm_apply_apply]
            exact TauCeti.Manifold.riemannianExp_riemannianLog hx
          right_inv' := fun u hu ↦ by
            simp only [logMap, expMap]
            rw [hV.riemannianLog_riemannianExp hu, L.apply_symm_apply]
          open_source := hV.isOpen_image
          open_target := hV.isOpen.preimage L.symm.continuous
          continuousOn_toFun := L.continuous.comp_continuousOn hV.continuousOn_riemannianLog
          continuousOn_invFun := hsymm_cont.continuousOn }
      source_eq := rfl
      contMDiffOn_toFun :=
        (L : TangentSpace I_gr q →L[ℝ] E).contMDiff.comp_contMDiffOn hV.contMDiffOn_riemannianLog
      contMDiffOn_symm := hsymm_cont }

/-- Definitional projection equality for `SmoothCoordChart.ofChartAt`. -/
theorem ofChartAt_toOpenPartialHomeomorph {r m : ℕ} (p₀ : Grassmannian r m) :
    (ofChartAt p₀).toOpenPartialHomeomorph = chartAt (GrassmannModelSpace r m) p₀ := by
  rfl

/-- Definitional forward evaluation of `SmoothCoordChart.ofNormalDomain`. -/
theorem ofNormalDomain_apply {r m : ℕ} {q : Grassmannian r m}
    {V : Set (TangentSpace (GrassmannModel r m) q)}
    (hV : TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m) q V)
    (x : Grassmannian r m) :
    (ofNormalDomain hV) x =
      (trivializationAt (GrassmannModelSpace r m)
        (TangentSpace (GrassmannModel r m)) q).continuousLinearEquivAt ℝ q
          (mem_baseSet_trivializationAt (GrassmannModelSpace r m)
            (TangentSpace (GrassmannModel r m)) q)
          (TauCeti.Manifold.riemannianLog (GrassmannModel r m) (Grassmannian r m) q V x) := by
  rfl

/-- Definitional inverse evaluation of `SmoothCoordChart.ofNormalDomain`. -/
theorem ofNormalDomain_symm_apply {r m : ℕ} {q : Grassmannian r m}
    {V : Set (TangentSpace (GrassmannModel r m) q)}
    (hV : TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m) q V)
    (u : GrassmannModelSpace r m) :
    (ofNormalDomain hV).toOpenPartialHomeomorph.symm u =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) q
        (((trivializationAt (GrassmannModelSpace r m)
          (TangentSpace (GrassmannModel r m)) q).continuousLinearEquivAt ℝ q
            (mem_baseSet_trivializationAt (GrassmannModelSpace r m)
              (TangentSpace (GrassmannModel r m)) q)).symm u) := by
  rfl

end SmoothCoordChart

/-- Local Lipschitz equivalence on a compact subset $K \Subset U$ of a smooth chart domain:
$d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) \le C_K \|\phi(\mathcal{X}) - \phi(\mathcal{Y})\|$
for all $\mathcal{X}, \mathcal{Y} \in K$. -/
theorem dist_le_lipschitz_norm_sub_of_compact_subset {r m : ℕ}
    {U K : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ C_K * ‖φ x - φ y‖ := by
  by_cases hKne : K.Nonempty
  · let E := GrassmannModelSpace r m
    let M := Grassmannian r m
    let I_gr := GrassmannModel r m
    have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I_gr x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
    let V_E : Set E := φ.toOpenPartialHomeomorph.target
    have hVE_open : IsOpen V_E := φ.isOpen_target
    have hK_E_compact : IsCompact (φ '' K) :=
      hK.image_of_continuousOn (φ.contMDiffOn_toFun.continuousOn.mono hKU)
    have hK_E_sub : φ '' K ⊆ V_E := by
      rintro _ ⟨x, hx, rfl⟩
      exact φ.mapsTo (hKU hx)
    have hball_ex : ∀ u : (φ '' K), ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall u.1 ρ ⊆ V_E := fun u ↦ by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hVE_open u.1 (hK_E_sub u.2)
      exact ⟨δ / 2, half_pos hδ, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
    choose ρ hρ_pos hρ_sub using hball_ex
    let cover : (φ '' K) → Set E := fun u ↦ Metric.ball u.1 (ρ u)
    have hcov_open : ∀ u : (φ '' K), IsOpen (cover u) := fun _ ↦ Metric.isOpen_ball
    have hcov_sub : φ '' K ⊆ ⋃ u : (φ '' K), cover u := fun u hu ↦
      Set.mem_iUnion.2 ⟨⟨u, hu⟩, Metric.mem_ball_self (hρ_pos ⟨u, hu⟩)⟩
    obtain ⟨s, hs⟩ := hK_E_compact.elim_finite_subcover cover hcov_open hcov_sub
    have hs_cov : φ '' K ⊆ ⋃ u : s, cover u.1 := fun x hx ↦ by
      obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hs hx)
      obtain ⟨hus, hxu⟩ := Set.mem_iUnion.1 hu
      exact Set.mem_iUnion.2 ⟨⟨u, hus⟩, hxu⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hK_E_compact
      (fun u : s ↦ hcov_open u.1) hs_cov
    let K'_E : Set E := (φ '' K) ∪ ⋃ u ∈ s, Metric.closedBall u.1 (ρ u)
    have hK'_compact : IsCompact K'_E :=
      hK_E_compact.union (s.isCompact_biUnion fun u _ ↦ isCompact_closedBall _ _)
    have hK'_sub : K'_E ⊆ V_E := by
      intro v hv
      rcases hv with hv | hv
      · exact hK_E_sub hv
      · simp only [Set.mem_iUnion, exists_prop] at hv
        obtain ⟨u, _, hvu⟩ := hv
        exact hρ_sub u hvu
    have hK'_ne : K'_E.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      exact ⟨φ x₀, Or.inl ⟨x₀, hx₀, rfl⟩⟩
    let E_B : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    have hsymm_md1 : ContMDiffOn 𝓘(ℝ, E) I_gr 1 φ.toOpenPartialHomeomorph.symm V_E :=
      φ.contMDiffOn_symm.of_le (by simp)
    have hbasis_bnd : ∀ i : Fin (Module.finrank ℝ E), ∃ B_i : ℝ, 0 ≤ B_i ∧
        ∀ z ∈ K'_E, ‖mfderiv 𝓘(ℝ, E) I_gr φ.toOpenPartialHomeomorph.symm z (E_B i)‖ ≤ B_i :=
      fun i ↦ by
        have hcont : ContinuousOn
            (fun z : E ↦ ‖mfderiv 𝓘(ℝ, E) I_gr φ.toOpenPartialHomeomorph.symm z (E_B i)‖)
            K'_E :=
          (hsymm_md1.continuousOn_norm_mfderiv (by simp) hVE_open (E_B i)).mono hK'_sub
        obtain ⟨zᵢ, _, hzᵢ⟩ := hK'_compact.exists_isMaxOn hK'_ne hcont
        exact ⟨max ‖mfderiv 𝓘(ℝ, E) I_gr φ.toOpenPartialHomeomorph.symm zᵢ (E_B i)‖ 0,
          le_max_right _ _, fun z hz ↦ (hzᵢ hz).trans (le_max_left _ _)⟩
    choose B hB_nn hB_le using hbasis_bnd
    let L_K : ℝ := ∑ i : Fin (Module.finrank ℝ E), B i
    have hL_nn : 0 ≤ L_K := Finset.sum_nonneg fun i _ ↦ hB_nn i
    have hmf_le : ∀ z ∈ K'_E, ∀ w : E,
        ‖mfderiv 𝓘(ℝ, E) I_gr φ.toOpenPartialHomeomorph.symm z w‖ ≤ L_K * ‖w‖ := by
      intro z hz w
      have hw : w = ∑ i, (E_B.repr w i) • E_B i := (E_B.sum_repr w).symm
      have hcoeff : ∀ i, |E_B.repr w i| ≤ ‖w‖ := fun i ↦ by
        calc |E_B.repr w i| = ‖E_B.repr w i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖E_B.repr w‖ := PiLp.norm_apply_le _ i
          _ = ‖w‖ := E_B.repr.norm_map w
      let D : E →L[ℝ] TangentSpace I_gr (φ.toOpenPartialHomeomorph.symm z) :=
        mfderiv 𝓘(ℝ, E) I_gr φ.toOpenPartialHomeomorph.symm z
      have hDw : D w = ∑ i, (E_B.repr w i) • D (E_B i) := by
        conv_lhs => rw [hw, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ D.map_smul _ _
      calc ‖D w‖ = ‖∑ i, (E_B.repr w i) • D (E_B i)‖ := by rw [hDw]
        _ ≤ ∑ i, ‖(E_B.repr w i) • D (E_B i)‖ := norm_sum_le _ _
        _ = ∑ i, |E_B.repr w i| * ‖D (E_B i)‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i, ‖w‖ * B i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hcoeff i) (hB_le i z hz) (norm_nonneg _) (norm_nonneg w)
        _ = L_K * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]
    have hKK_compact : IsCompact (K ×ˢ K) := hK.prod hK
    have hKK_ne : (K ×ˢ K).Nonempty := hKne.prod hKne
    obtain ⟨⟨x₀, y₀⟩, _, hmax⟩ := hKK_compact.exists_isMaxOn hKK_ne
      (continuous_dist : Continuous fun p : M × M ↦ dist p.1 p.2).continuousOn
    let D_K : ℝ := max (dist x₀ y₀) 0
    have hD_nn : 0 ≤ D_K := le_max_right _ _
    let C_K : ℝ := max L_K (D_K / δ)
    refine ⟨C_K, le_max_of_le_left hL_nn, fun x hx y hy ↦ ?_⟩
    by_cases hnear : ‖φ x - φ y‖ < δ
    · obtain ⟨⟨u, hus⟩, hball⟩ := hδ (φ x) ⟨x, hx, rfl⟩
      have hconv : Convex ℝ (cover u) := convex_ball _ _
      have hφx_cov : φ x ∈ cover u := hball (Metric.mem_ball_self hδ_pos)
      have hφy_cov : φ y ∈ cover u := hball (by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact hnear)
      have hcov_K' : cover u ⊆ K'_E := fun z hz ↦
        Or.inr (Set.mem_biUnion hus (Metric.ball_subset_closedBall hz))
      have hseg : ∀ z ∈ segment ℝ (φ x) (φ y), z ∈ K'_E := fun z hz ↦
        hcov_K' (hconv.segment_subset hφx_cov hφy_cov hz)
      have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I_gr)
        (f := φ.toOpenPartialHomeomorph.symm) (a := φ x) (b := φ y) (C := L_K * ‖φ y - φ x‖)
        (fun z hz ↦ (φ.contMDiffOn_symm.contMDiffAt
          (hVE_open.mem_nhds (hK'_sub (hseg z hz)))).of_le (by simp))
        fun z hz ↦ hmf_le z (hseg z hz) (φ y - φ x)
      rw [φ.left_inv (hKU hx), φ.left_inv (hKU hy), edist_dist] at hed
      have hdist := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL_nn (norm_nonneg _))).1 hed
      rw [norm_sub_rev] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hge : δ ≤ ‖φ x - φ y‖ := le_of_not_gt hnear
      have hdx : dist x y ≤ D_K := (hmax (Set.mk_mem_prod hx hy)).trans (le_max_left _ _)
      have hdiv : dist x y ≤ (D_K / δ) * ‖φ x - φ y‖ := by
        calc dist x y ≤ D_K := hdx
          _ = (D_K / δ) * δ := by field_simp [hδ_pos.ne']
          _ ≤ (D_K / δ) * ‖φ x - φ y‖ := mul_le_mul_of_nonneg_left hge (div_nonneg hD_nn hδ_pos.le)
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · refine ⟨0, le_rfl, fun x hx ↦ False.elim (hKne ⟨x, hx⟩)⟩

/-! ### 2. Normal Neighborhoods and Assumption 5.1 (`\label{assump:normal}`) -/

/-- A subset $U \subseteq \mathrm{Gr}(r, m)$ is a normal neighborhood of $q$ if it is the image of
an open star-convex normal domain $V \subseteq T_q\mathrm{Gr}(r, m)$ under the Riemannian
exponential map $\mathrm{Exp}_q$. -/
structure IsNormalNeighborhood {r m : ℕ} (q : Grassmannian r m)
    (U : Set (Grassmannian r m)) : Prop where
  normalDom : ∃ V : Set (TangentSpace (GrassmannModel r m) q),
    TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m) q V ∧
    U = TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) q '' V

/-- Every `IsNormalNeighborhood q U` admits a canonical `SmoothCoordChart r m U`. -/
theorem IsNormalNeighborhood.exists_smoothCoordChart {r m : ℕ} {q : Grassmannian r m}
    {U : Set (Grassmannian r m)} (hU : IsNormalNeighborhood q U) :
    Nonempty (SmoothCoordChart r m U) := by
  obtain ⟨V, hV, rfl⟩ := hU.normalDom
  exact ⟨SmoothCoordChart.ofNormalDomain hV⟩

/-- Uniform bridge identifying `giderIter` on extended `Fin (n + 1)` nodes with `giderIter` on the
unextended infinite sequences whenever `j + k ≤ n`. -/
theorem giderIter_extendSeq_eq {r m n : ℕ} (Y : Fin (n + 1) → Grassmannian r m)
    (tNodes : Fin (n + 1) → ℝ) (Y₀ : ℕ → Grassmannian r m) (t₀ : ℕ → ℝ)
    (hY : ∀ i : Fin (n + 1), Y i = Y₀ i) (ht : ∀ i : Fin (n + 1), tNodes i = t₀ i)
    (k j : ℕ) (hjk : j + k ≤ n) (t : ℝ) :
    giderIter (extendSeq Y) (extendSeq tNodes) k j t = giderIter Y₀ t₀ k j t := by
  induction k generalizing j with
  | zero =>
      have hj_lt : j < n + 1 := Nat.lt_succ_of_le (by omega)
      simp [extendSeq_of_lt Y hj_lt, hY ⟨j, hj_lt⟩]
  | succ k ih =>
      have hj_lt : j < n + 1 := Nat.lt_succ_of_le (by omega)
      have hjk_lt : j + (k + 1) < n + 1 := Nat.lt_succ_of_le (by omega)
      rw [giderIter_succ, giderIter_succ, ih j (by omega), ih (j + 1) (by omega)]
      congr 1
      rw [nevilleWeight_def]
      simp only [extendSeq_of_lt tNodes hj_lt, extendSeq_of_lt tNodes hjk_lt,
        ht ⟨j, hj_lt⟩, ht ⟨j + (k + 1), hjk_lt⟩]

/-- **Normal-neighborhood admissibility assumption** (`GiderNormalAssumption`): the exact curve
$\gamma$ on $[a, b]$ and all intermediate $\mathrm{GIDER}_n$ evaluations for uniform step size
$0 < h \le h_0$ lie in a compact subset $K$ of a common normal neighborhood $U$, with all
intermediate pairwise principal angles strictly below $\pi / 2$. -/
structure GiderNormalAssumption {r m : ℕ} (γ : ℝ → Grassmannian r m)
    (K U : Set (Grassmannian r m)) (a b : ℝ) (n : ℕ) (h₀ : ℝ) : Prop where
  hab : a < b
  compact_K : IsCompact K
  subset_U : K ⊆ U
  normal_nhd : ∃ q : Grassmannian r m, IsNormalNeighborhood q U
  h₀_pos : 0 < h₀
  curve_mem_K : ∀ t ∈ Set.Icc a b, γ t ∈ K
  giderIter_mem_K : ∀ (t₀ h : ℝ), 0 < h → h ≤ h₀ →
    Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
    ∀ k ≤ n, ∀ j, j + k ≤ n → ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      giderIter (fun i ↦ γ (t₀ + (i : ℝ) * h)) (fun i ↦ t₀ + (i : ℝ) * h) k j t ∈ K
  giderIter_acute : ∀ (t₀ h : ℝ), 0 < h → h ≤ h₀ →
    Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
    ∀ k, 1 ≤ k → k ≤ n → ∀ j, j + k ≤ n → ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
      ∀ i : Fin r, principalAnglesVec
        (giderIter (fun i ↦ γ (t₀ + (i : ℝ) * h)) (fun i ↦ t₀ + (i : ℝ) * h) (k - 1) j t)
        (giderIter (fun i ↦ γ (t₀ + (i : ℝ) * h)) (fun i ↦ t₀ + (i : ℝ) * h) (k - 1) (j + 1) t)
        i < Real.pi / 2

/-- **Satisfiability / non-vacuity of `GiderNormalAssumption`**: around any point
$t_\ast \in \mathbb{R}$ where a curve $\gamma : \mathbb{R} \to \mathrm{Gr}(r, m)$ is continuous,
there exist $a < t_\ast < b$, a compact set $K$ inside a normal neighborhood $U$ of
$q = \gamma(t_\ast)$, and $h_0 > 0$ satisfying `GiderNormalAssumption`. -/
theorem exists_giderNormalAssumption_of_continuous {r m : ℕ} (γ : ℝ → Grassmannian r m)
    (t_star : ℝ) (hγ_cont : ContinuousAt γ t_star) (n : ℕ) :
    ∃ (K U : Set (Grassmannian r m)) (a b h₀ : ℝ),
      t_star ∈ Set.Ioo a b ∧ GiderNormalAssumption γ K U a b n h₀ := by
  let I_gr := GrassmannModel r m
  let M := Grassmannian r m
  let q := γ t_star
  obtain ⟨r₀, R₀, hr₀, hr₀R, hdom, _, hK₀⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball_with_isCompact_riemannianExp_image_closedBall
      (I := I_gr) (M := M) q
  let r_in := min r₀ (Real.pi / 8)
  have hr_in_pos : 0 < r_in := lt_min hr₀ (by positivity)
  have hr_in_le_r0 : r_in ≤ r₀ := min_le_left _ _
  have hr_in_lt_pi : 2 * r_in < Real.pi / 2 := by
    have : r_in ≤ Real.pi / 8 := min_le_right _ _
    linarith [Real.pi_pos]
  let U : Set M := TauCeti.Manifold.riemannianExp I_gr M q '' Metric.ball 0 R₀
  let K : Set M := TauCeti.Manifold.riemannianExp I_gr M q '' Metric.closedBall 0 r_in
  have hK_sub_K₀ : Metric.closedBall (0 : TangentSpace I_gr q) r_in ⊆ Metric.closedBall 0 r₀ :=
    Metric.closedBall_subset_closedBall hr_in_le_r0
  have hK_compact : IsCompact K := by
    refine hK₀.of_isClosed_subset ?_ (Set.image_mono hK_sub_K₀)
    have hcont : ContinuousOn (TauCeti.Manifold.riemannianExp I_gr M q)
        (Metric.closedBall 0 r₀) :=
      (TauCeti.Manifold.contMDiffOn_riemannianExp (I := I_gr) (M := M) q).continuousOn.mono
        ((Metric.closedBall_subset_ball hr₀R).trans hdom.subset_expDomain)
    have hcomp_in : IsCompact (TauCeti.Manifold.riemannianExp I_gr M q ''
        Metric.closedBall 0 r_in) :=
      isCompact_closedBall (0 : TangentSpace I_gr q) r_in |>.image_of_continuousOn
        (hcont.mono hK_sub_K₀)
    exact hcomp_in.isClosed
  have hKU : K ⊆ U := Set.image_mono (hK_sub_K₀.trans (Metric.closedBall_subset_ball hr₀R))
  let C_growth : ℝ := admissibilityCoeff 1 (n : ℝ) n
  have hCg_pos : 0 < C_growth := by
    have h1 : ∀ k : ℕ, 0 < admissibilityCoeff 1 (n : ℝ) k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [admissibilityCoeff_succ]
          exact mul_pos (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) ih
    exact h1 n
  let η : ℝ := r_in / C_growth
  have hη_pos : 0 < η := div_pos hr_in_pos hCg_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hγ_cont η hη_pos
  let a : ℝ := t_star - δ / 2
  let b : ℝ := t_star + δ / 2
  have hab : a < b := by dsimp only [a, b]; linarith
  have ht_mem : t_star ∈ Set.Ioo a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hcurve_dist : ∀ t ∈ Set.Icc a b, dist q (γ t) ≤ η := fun t ht ↦ by
    dsimp only [a, b] at ht
    have hdt : dist t t_star < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    rw [dist_comm]
    exact (hδ hdt).le
  have hball_sub_K : ∀ x : M, dist q x ≤ r_in → x ∈ K := fun x hx ↦ by
    have hxR : dist q x < R₀ := hx.trans_lt (hr_in_le_r0.trans_lt hr₀R)
    have hx_mem : x ∈ TauCeti.Manifold.riemannianExp I_gr M q '' Metric.ball 0 R₀ := by
      rw [hdom.image_riemannianExp_ball (Metric.ball_subset_ball le_rfl), Metric.mem_eball,
        edist_dist, dist_comm]
      exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hxR) |>.2 hxR
    let v := TauCeti.Manifold.riemannianLog I_gr M q (Metric.ball 0 R₀) x
    have hv_norm : ‖v‖ ≤ r_in := by
      have hexp_v : TauCeti.Manifold.riemannianExp I_gr M q v = x :=
        TauCeti.Manifold.riemannianExp_riemannianLog hx_mem
      have hv_ball : v ∈ Metric.ball 0 R₀ := TauCeti.Manifold.riemannianLog_mem hx_mem
      rwa [← hexp_v, hdom.dist_riemannianExp_eq_of_mem_ball (Metric.ball_subset_ball le_rfl)
        hv_ball] at hx
    exact ⟨v, mem_closedBall_zero_iff.2 hv_norm,
      TauCeti.Manifold.riemannianExp_riemannianLog hx_mem⟩
  have hcurve_K : ∀ t ∈ Set.Icc a b, γ t ∈ K := fun t ht ↦ by
    have hη_le : η ≤ r_in := by
      have h1 : (1 : ℝ) ≤ C_growth := by
        have hmono := admissibilityCoeff_mono (A := 1) (Λ := (n : ℝ)) zero_le_one
          (Nat.cast_nonneg n) (Nat.zero_le n)
        simpa using hmono
      exact div_le_self hr_in_pos.le h1
    exact hball_sub_K (γ t) ((hcurve_dist t ht).trans hη_le)
  have hadm_step : ∀ (Λ' : ℝ) (m : ℕ),
      admissibilityCoeff η Λ' m = η * admissibilityCoeff 1 Λ' m := fun Λ' m ↦ by
    induction m with
    | zero => simp
    | succ m ihm => simp only [admissibilityCoeff_succ, ihm]; ring
  have hadm_mono_Λ : ∀ (Λ' : ℝ), 0 ≤ Λ' → Λ' ≤ n → ∀ m : ℕ,
      admissibilityCoeff 1 Λ' m ≤ admissibilityCoeff 1 (n : ℝ) m := fun Λ' hΛ0 hΛn m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
        simp only [admissibilityCoeff_succ]
        exact mul_le_mul (by linarith) ihm (admissibilityCoeff_nonneg zero_le_one hΛ0 m)
          (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  refine ⟨K, U, a, b, 1, ht_mem, ⟨hab, hK_compact, hKU, ⟨q, ⟨Metric.ball 0 R₀, hdom, rfl⟩⟩,
    zero_lt_one, hcurve_K, ?_, ?_⟩⟩
  · intro t₀ h hh _ hsub k hk j hj t ht
    let Y : Fin (n + 1) → M := fun i ↦ γ (t₀ + (i : ℝ) * h)
    let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
    have hΛ : lambdaBound n tNodes ≤ (n : ℝ) := lambdaBound_uniform_le n hh (fun _ ↦ rfl)
    have ht_mem_Icc : t ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n)) := by
      simpa [tNodes] using ht
    have hY_dist : ∀ i : Fin (n + 1), dist q (Y i) ≤ η * 1 := fun i ↦ by
      rw [mul_one]
      refine hcurve_dist (t₀ + (i : ℝ) * h) (hsub ⟨?_, ?_⟩)
      · nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i.1, hh.le]
      · have hin : (i.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        nlinarith [hh.le]
    have hcut : 2 * admissibilityCoeff η (lambdaBound n tNodes) (n - 1) * 1 < Real.pi / 2 := by
      have hscaled : admissibilityCoeff η (lambdaBound n tNodes) (n - 1) ≤ η * C_growth := by
        rw [hadm_step (lambdaBound n tNodes) (n - 1)]
        exact mul_le_mul_of_nonneg_left
          ((hadm_mono_Λ _ (lambdaBound_nonneg n tNodes) hΛ (n - 1)).trans
            (admissibilityCoeff_mono zero_le_one (Nat.cast_nonneg n) (Nat.sub_le n 1)))
          hη_pos.le
      have : η * C_growth = r_in := div_mul_cancel₀ r_in hCg_pos.ne'
      linarith [hr_in_lt_pi]
    have hqa := (quantitative_admissibility q Y tNodes zero_le_one hY_dist hcut t ht_mem_Icc).1
      k hk j hj
    rw [giderIter_extendSeq_eq Y tNodes (fun i ↦ γ (t₀ + (i : ℝ) * h))
      (fun i ↦ t₀ + (i : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) k j hj t] at hqa
    have hle_rin : admissibilityCoeff η (lambdaBound n tNodes) k * 1 ≤ r_in := by
      rw [mul_one, hadm_step (lambdaBound n tNodes) k]
      have hleC := mul_le_mul_of_nonneg_left
        ((hadm_mono_Λ _ (lambdaBound_nonneg n tNodes) hΛ k).trans
          (admissibilityCoeff_mono zero_le_one (Nat.cast_nonneg n) hk)) hη_pos.le
      have : η * C_growth = r_in := div_mul_cancel₀ r_in hCg_pos.ne'
      linarith
    exact hball_sub_K _ (hqa.trans hle_rin)
  · intro t₀ h hh _ hsub k hk1 hkn j hj t ht i
    let Y : Fin (n + 1) → M := fun a ↦ γ (t₀ + (a : ℝ) * h)
    let tNodes : Fin (n + 1) → ℝ := fun a ↦ t₀ + (a : ℝ) * h
    have hΛ : lambdaBound n tNodes ≤ (n : ℝ) := lambdaBound_uniform_le n hh (fun _ ↦ rfl)
    have ht_mem_Icc : t ∈ Set.Icc (tNodes 0) (tNodes (Fin.last n)) := by
      simpa [tNodes] using ht
    have hY_dist : ∀ a : Fin (n + 1), dist q (Y a) ≤ η * 1 := fun a ↦ by
      rw [mul_one]
      refine hcurve_dist (t₀ + (a : ℝ) * h) (hsub ⟨?_, ?_⟩)
      · nlinarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg a.1, hh.le]
      · have han : (a.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ a.isLt
        nlinarith [hh.le]
    have hcut : 2 * admissibilityCoeff η (lambdaBound n tNodes) (n - 1) * 1 < Real.pi / 2 := by
      have hscaled : admissibilityCoeff η (lambdaBound n tNodes) (n - 1) ≤ η * C_growth := by
        rw [hadm_step (lambdaBound n tNodes) (n - 1)]
        exact mul_le_mul_of_nonneg_left
          ((hadm_mono_Λ _ (lambdaBound_nonneg n tNodes) hΛ (n - 1)).trans
            (admissibilityCoeff_mono zero_le_one (Nat.cast_nonneg n) (Nat.sub_le n 1)))
          hη_pos.le
      have : η * C_growth = r_in := div_mul_cancel₀ r_in hCg_pos.ne'
      linarith [hr_in_lt_pi]
    have hqa := (quantitative_admissibility q Y tNodes zero_le_one hY_dist hcut t ht_mem_Icc).2
      k hk1 hkn j hj |>.2.2.2 i
    have hl := giderIter_extendSeq_eq Y tNodes (fun a ↦ γ (t₀ + (a : ℝ) * h))
      (fun a ↦ t₀ + (a : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) (k - 1) j (by omega) t
    have hr := giderIter_extendSeq_eq Y tNodes (fun a ↦ γ (t₀ + (a : ℝ) * h))
      (fun a ↦ t₀ + (a : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) (k - 1) (j + 1) (by omega) t
    rwa [← hl, ← hr]

end Papers.arxiv_2606_16463
