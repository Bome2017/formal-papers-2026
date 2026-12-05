module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Della Pia, Lucia Russo, Ioannis
   Kevrekidis, Constantinos Siettos, "Autoencoders vs. Numerical Analysis--Informed Manifold
   Learning for Navier--Stokes Flows", arXiv:2609.24332 (v1), https://arxiv.org/abs/2609.24332v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24332.PreimageConsistency
public import TauCeti.Geometry.Manifold.LinearSlice

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Ambient Slice-Chart Bridge and Paraboloid Sharpness Witness for $K$-NN Pre-Image Consistency

Companion module to `Papers.arxiv_2609_24332.PreimageConsistency`, proved under standard Lean
axioms:

1. **Ambient slice-chart bridge**: connects `Manifold.IsEmbeddedSubmanifold` and
   `TauCeti.IsSliceChart` to the intrinsic `ChartedSpace` / `IsManifold` /
   `Manifold.IsSmoothEmbedding` hypotheses of `knn_preimage_consistency`, yielding the direct
   ambient slice-chart corollary `knn_preimage_consistency_of_isSliceChart`.
2. **Curved elliptic-paraboloid witness ($d = 2$, $N = 3$, $K = 4$)**: instantiates every
   hypothesis of `knn_preimage_consistency` jointly on the curved two-dimensional elliptic
   paraboloid $\{x \in \mathbb{R}^3 \mid x_2 = x_0^2 + x_1^2\}$ with a symmetric four-neighbor
   cross stencil around the origin, proving exact $\Theta(h_m^2)$ ambient curvature error and
   strict positivity at every finite resolution.

## Main declarations

* **Bridge from `Manifold.IsEmbeddedSubmanifold` and ambient slice-chart corollary**:
  `Papers.arxiv_2609_24332.exists_euclideanManifold_of_isEmbeddedSubmanifold`,
  `Papers.arxiv_2609_24332.subtypeChart_mem_maximalAtlas`,
  `Papers.arxiv_2609_24332.chartInverseParam_subtypeChart`,
  `Papers.arxiv_2609_24332.linearSliceChart_mem_maximalAtlas`,
  `Papers.arxiv_2609_24332.knn_preimage_consistency_of_isSliceChart`.
* **Curved elliptic-paraboloid witness in $\mathbb{R}^3$ with $K = 4$ stencil**:
  `Papers.arxiv_2609_24332.paraboloidManifold`,
  `Papers.arxiv_2609_24332.isEmbeddedSubmanifold_paraboloidManifold`,
  `Papers.arxiv_2609_24332.isSmoothEmbedding_paraboloidManifold`,
  `Papers.arxiv_2609_24332.paraboloidChart`,
  `Papers.arxiv_2609_24332.paraboloidChart_mem_maximalAtlas`,
  `Papers.arxiv_2609_24332.paraboloidUniformWeights`,
  `Papers.arxiv_2609_24332.paraboloidLatentNbr`,
  `Papers.arxiv_2609_24332.paraboloidSnapNbr`,
  `Papers.arxiv_2609_24332.knnLatentResidual_paraboloidLatentNbr`,
  `Papers.arxiv_2609_24332.knnLatentMeshSize_paraboloidLatentNbr`,
  `Papers.arxiv_2609_24332.norm_knnConvexPreimage_paraboloidSnapNbr_eq`,
  `Papers.arxiv_2609_24332.norm_knnConvexPreimage_paraboloidSnapNbr_pos`,
  `Papers.arxiv_2609_24332.knn_preimage_consistency_paraboloidWitness`.

## Source correspondence

* `paper.tex` (`arXiv:2609.24332`):
  - `\label{prop:knn_preimage_consistency}` (Proposition 2.1, ambient coordinate-chart formulation
    and second-order curvature-term sharpness):
    `Papers.arxiv_2609_24332.exists_euclideanManifold_of_isEmbeddedSubmanifold`,
    `Papers.arxiv_2609_24332.knn_preimage_consistency_of_isSliceChart`,
    `Papers.arxiv_2609_24332.norm_knnConvexPreimage_paraboloidSnapNbr_eq`,
    `Papers.arxiv_2609_24332.knn_preimage_consistency_paraboloidWitness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_24332

/-! ### 1. Bridge from `Manifold.IsEmbeddedSubmanifold` and ambient slice-chart corollary -/

section SliceChartBridge

/-- Every `d`-dimensional `C^r` embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin N)` canonically
induces a `ChartedSpace (EuclideanSpace ℝ (Fin d)) M` and `IsManifold (𝓡 d) r M` structure for
which `Subtype.val : M → EuclideanSpace ℝ (Fin N)` is a `C^r` smooth embedding. -/
theorem exists_euclideanManifold_of_isEmbeddedSubmanifold {N d : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin N))}
    (hM : Manifold.IsEmbeddedSubmanifold (𝓡 N) r d M) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin d)) M,
      let _ := C
      IsManifold (𝓡 d) r M ∧
      Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) r (Subtype.val : M → EuclideanSpace ℝ (Fin N)) := by
  classical
  have hd_le : d ≤ N := by
    have h1 := ((Manifold.isEmbeddedSubmanifold_def (𝓡 N) r d M).mp hM).1
    rwa [finrank_euclideanSpace_fin] at h1
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) +
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - d))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  have hcharts := (Manifold.isEmbeddedSubmanifold_iff_of_finrank
    (F := EuclideanSpace ℝ (Fin d)) (G := EuclideanSpace ℝ (Fin (N - d))) hd hdim).mp hM
  choose e hcover hslice hs hi using fun x : M ↦ hcharts x x.2
  have hdim_prod :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (N - d))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [Module.finrank_prod, hdim]
  let A : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (N - d))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N) :=
    (LinearEquiv.ofFinrankEq _ _ hdim_prod).toContinuousLinearEquiv
  refine ⟨TauCeti.linearSliceChartedSpace e hslice hcover,
    TauCeti.isManifold_linearSliceChartedSpace e hslice
      (fun x z hz ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover,
    TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e hslice (fun _ ↦ A) hs hi
      hcover⟩

/-- Any ambient `C^r` zero-slice chart flattening a smoothly embedded manifold `M ⊆ ℝ^N` onto
`Set.univ ×ˢ {0}` restricts via `TauCeti.IsSliceChart.subtypeChart` to a chart in the `C^r` maximal
atlas of `M`. -/
theorem subtypeChart_mem_maximalAtlas {N d : ℕ} {r : ℕ∞ω}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (EuclideanSpace ℝ (Fin N))} [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) r M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) r (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d) × G)}
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContDiffOn ℝ r e e.source) (hesymm : ContDiffOn ℝ r e.symm e.target) :
    hslice.subtypeChart ∈ IsManifold.maximalAtlas (𝓡 d) r M := by
  refine hslice.subtypeChart.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · have hfun : (⇑hslice.subtypeChart : M → EuclideanSpace ℝ (Fin d)) =
        Prod.fst ∘ e ∘ Subtype.val :=
      funext fun x ↦ TauCeti.IsSliceChart.subtypeChart_apply hslice x
    rw [hfun, TauCeti.IsSliceChart.subtypeChart_source]
    exact contDiff_fst.contMDiff.comp_contMDiffOn
      (he.contMDiffOn.comp hM.contMDiff.contMDiffOn fun _ hx ↦ hx)
  · intro z hz
    refine ContMDiffWithinAt.mono ?_ (subset_univ _)
    rw [contMDiffWithinAt_univ]
    have hopen : hslice.subtypeChart.target ∈ 𝓝 z :=
      hslice.subtypeChart.open_target.mem_nhds hz
    rw [ContMDiffAt.iff_comp_isImmersionAt
      (hM.isImmersion.isImmersionAt (hslice.subtypeChart.symm z))]
    refine ⟨hslice.subtypeChart.continuousOn_symm.continuousAt hopen, ?_⟩
    have hcomp_eq : Subtype.val ∘ hslice.subtypeChart.symm =ᶠ[𝓝 z]
        fun w : EuclideanSpace ℝ (Fin d) ↦ e.symm (w, 0) := by
      filter_upwards [hopen] with w hw
      rw [TauCeti.IsSliceChart.subtypeChart_target] at hw
      exact TauCeti.IsSliceChart.coe_subtypeChart_symm_apply hslice hw
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hcomp_eq
    rw [TauCeti.IsSliceChart.subtypeChart_target] at hz
    have hzero : ContDiff ℝ r (fun w : EuclideanSpace ℝ (Fin d) ↦ (w, (0 : G))) :=
      contDiff_id.prodMk contDiff_const
    exact contMDiffAt_iff_contDiffAt.mpr
      ((hesymm.contDiffAt (e.open_target.mem_nhds hz)).comp z hzero.contDiffAt)

/-- On the zero-slice target of an ambient slice chart `e`, `chartInverseParam hslice.subtypeChart`
coincides with `z ↦ e.symm (z, 0)`. -/
theorem chartInverseParam_subtypeChart {N d : ℕ} {G : Type*} [TopologicalSpace G] [Zero G]
    {M : Set (EuclideanSpace ℝ (Fin N))} [Nonempty M]
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d) × G)}
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    {z : EuclideanSpace ℝ (Fin d)} (hz : (z, (0 : G)) ∈ e.target) :
    chartInverseParam hslice.subtypeChart z = e.symm (z, 0) := by
  rw [chartInverseParam_def]
  exact TauCeti.IsSliceChart.coe_subtypeChart_symm_apply hslice hz

/-- Every chart `TauCeti.linearSliceChart e hslice x` from a covering family of `C^r` ambient
zero-slice charts belongs to the `C^r` maximal atlas of a smoothly embedded `M ⊆ ℝ^N`. -/
theorem linearSliceChart_mem_maximalAtlas {N d : ℕ} {r : ℕ∞ω}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) r M]
    (hM : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 N) r (Subtype.val : M → EuclideanSpace ℝ (Fin N)))
    (e : M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin d) × G))
    (hslice : ∀ x, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ∀ x, ContDiffOn ℝ r (e x) (e x).source)
    (hesymm : ∀ x, ContDiffOn ℝ r (e x).symm (e x).target) (x : M) :
    TauCeti.linearSliceChart e hslice x ∈ IsManifold.maximalAtlas (𝓡 d) r M := by
  let φ := TauCeti.linearSliceChart e hslice x
  refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · have hfun : (⇑φ : M → EuclideanSpace ℝ (Fin d)) = Prod.fst ∘ (e x) ∘ Subtype.val :=
      funext fun y ↦ TauCeti.linearSliceChart_apply e hslice x y
    rw [hfun, TauCeti.linearSliceChart_source]
    exact contDiff_fst.contMDiff.comp_contMDiffOn
      ((he x).contMDiffOn.comp hM.contMDiff.contMDiffOn fun _ hy ↦ hy)
  · intro z hz
    refine ContMDiffWithinAt.mono ?_ (subset_univ _)
    rw [contMDiffWithinAt_univ]
    have hopen : φ.target ∈ 𝓝 z := φ.open_target.mem_nhds hz
    rw [ContMDiffAt.iff_comp_isImmersionAt (hM.isImmersion.isImmersionAt (φ.symm z))]
    refine ⟨φ.continuousOn_symm.continuousAt hopen, ?_⟩
    have hcomp_eq : Subtype.val ∘ φ.symm =ᶠ[𝓝 z]
        fun w : EuclideanSpace ℝ (Fin d) ↦ (e x).symm (w, 0) := by
      filter_upwards [hopen] with w hw
      rw [TauCeti.linearSliceChart_target] at hw
      exact TauCeti.coe_linearSliceChart_symm_apply e hslice x hw
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hcomp_eq
    rw [TauCeti.linearSliceChart_target] at hz
    have hzero : ContDiff ℝ r (fun w : EuclideanSpace ℝ (Fin d) ↦ (w, (0 : G))) :=
      contDiff_id.prodMk contDiff_const
    exact contMDiffAt_iff_contDiffAt.mpr
      (((hesymm x).contDiffAt ((e x).open_target.mem_nhds hz)).comp z hzero.contDiffAt)

/-- Direct ambient slice-chart corollary of convex $K$-NN pre-image consistency for any
`d`-dimensional `C^2` embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin N)` and any ambient `C^2`
slice chart `e` flattening `M` onto `Set.univ ×ˢ {0}`. -/
theorem knn_preimage_consistency_of_isSliceChart {N d K : ℕ} [NeZero K]
    {M : Set (EuclideanSpace ℝ (Fin N))}
    (hM : Manifold.IsEmbeddedSubmanifold (𝓡 N) 2 d M)
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (N - d)))}
    (hslice :
      TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin (N - d))))) M)
    (he : ContDiffOn ℝ 2 e e.source) (hesymm : ContDiffOn ℝ 2 e.symm e.target)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : (y, (0 : EuclideanSpace ℝ (Fin (N - d)))) ∈ e.target)
    {xNbr : ℕ → Fin K → M} (hx : ∀ m j, (xNbr m j : EuclideanSpace ℝ (Fin N)) ∈ e.source)
    {yNbr : ℕ → Fin K → EuclideanSpace ℝ (Fin d)}
    (hyNbr : ∀ m j, yNbr m j = (e (xNbr m j : EuclideanSpace ℝ (Fin N))).1)
    {b : ℕ → Fin K → ℝ} (hb : ∀ m, IsSimplexWeights (b m))
    (hh : Tendsto (fun m ↦ knnLatentMeshSize y (yNbr m)) atTop (𝓝 0)) :
    (∃ C > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
          e.symm (y, 0)‖ ≤
        C * (knnLatentResidual y (b m) (yNbr m) + knnLatentMeshSize y (yNbr m) ^ 2)) ∧
    Tendsto (fun m ↦ knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))))
      atTop (𝓝 (e.symm (y, 0))) ∧
    (((fun m ↦ knnLatentResidual y (b m) (yNbr m)) =O[atTop]
        (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2)) →
      (fun m ↦ ‖knnConvexPreimage (b m) (fun j ↦ (xNbr m j : EuclideanSpace ℝ (Fin N))) -
          e.symm (y, 0)‖) =O[atTop]
        (fun m ↦ knnLatentMeshSize y (yNbr m) ^ 2)) := by
  let _ : Nonempty M := ⟨⟨e.symm (y, 0), hslice.symm_mk_zero_mem hy⟩⟩
  obtain ⟨C_chart, hMan, hEmb⟩ := exists_euclideanManifold_of_isEmbeddedSubmanifold hM
  let _ := C_chart
  have hΦ : hslice.subtypeChart ∈ IsManifold.maximalAtlas (𝓡 d) 2 M :=
    subtypeChart_mem_maximalAtlas hEmb hslice he hesymm
  have hy_tgt : y ∈ hslice.subtypeChart.target := by
    rwa [TauCeti.IsSliceChart.subtypeChart_target]
  have hx_src : ∀ m j, xNbr m j ∈ hslice.subtypeChart.source := fun m j ↦ by
    rw [TauCeti.IsSliceChart.subtypeChart_source]
    exact hx m j
  have hyNbr' : ∀ m j, yNbr m j = hslice.subtypeChart (xNbr m j) := fun m j ↦ by
    rw [hyNbr m j, TauCeti.IsSliceChart.subtypeChart_apply]
  have hparam : chartInverseParam hslice.subtypeChart y = e.symm (y, 0) :=
    chartInverseParam_subtypeChart hslice hy
  simpa only [hparam] using knn_preimage_consistency hEmb hΦ hy_tgt hx_src hyNbr' hb hh

end SliceChartBridge

/-! ### 2. Curved elliptic-paraboloid witness in `ℝ³` with a `K = 4` cross stencil -/

section ParaboloidWitness

/-- The curved two-dimensional elliptic paraboloid `{x ∈ ℝ³ | x₂ = x₀² + x₁²}`. -/
def paraboloidManifold : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = (x 0) ^ 2 + (x 1) ^ 2}

@[simp, grind =]
theorem mem_paraboloidManifold_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ paraboloidManifold ↔ x 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [paraboloidManifold, Set.mem_ofPred_eq]

/-- The origin `0 ∈ ℝ³` viewed as a point of `paraboloidManifold`. -/
def paraboloidOrigin : paraboloidManifold :=
  ⟨0, by simp [paraboloidManifold]⟩

/-- Canonical `Inhabited` instance on `paraboloidManifold` witnessed by `paraboloidOrigin`. -/
scoped instance instInhabitedParaboloidManifold : Inhabited paraboloidManifold :=
  ⟨paraboloidOrigin⟩

private lemma contDiff_paraboloidToFun {r : ℕ∞ω} :
    ContDiff ℝ r
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (WithLp.toLp 2 (fun i : Fin 2 ↦ x i.castSucc),
         WithLp.toLp 2 (fun _ : Fin 1 ↦ x 2 - ((x 0) ^ 2 + (x 1) ^ 2)))) := by
  refine ContDiff.prodMk ?_ ?_
  · rw [contDiff_piLp]
    intro i
    change ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i.castSucc)
    fun_prop
  · rw [contDiff_piLp]
    intro _
    change ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 - ((x 0) ^ 2 + (x 1) ^ 2))
    fun_prop

private lemma contDiff_paraboloidInvFun {r : ℕ∞ω} :
    ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0 + ((p.1 0) ^ 2 + (p.1 1) ^ 2)]) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · change ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0)
    fun_prop
  · change ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ p.1 1)
    fun_prop
  · change ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        p.2 0 + ((p.1 0) ^ 2 + (p.1 1) ^ 2))
    fun_prop

/-- Global ambient homeomorphism straightening `paraboloidManifold` onto `ℝ² × {0}`. -/
def paraboloidSliceHomeomorph :
    EuclideanSpace ℝ (Fin 3) ≃ₜ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) where
  toFun x :=
    (WithLp.toLp 2 (fun i : Fin 2 ↦ x i.castSucc),
     WithLp.toLp 2 (fun _ : Fin 1 ↦ x 2 - ((x 0) ^ 2 + (x 1) ^ 2)))
  invFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0 + ((p.1 0) ^ 2 + (p.1 1) ^ 2)]
  left_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change x 2 - ((x 0) ^ 2 + (x 1) ^ 2) + ((x 0) ^ 2 + (x 1) ^ 2) = x 2
      ring
  right_inv := fun ⟨u, v⟩ ↦ by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> rfl
    · ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change v 0 + ((u 0) ^ 2 + (u 1) ^ 2) - ((u 0) ^ 2 + (u 1) ^ 2) = v 0
      ring
  continuous_toFun := (contDiff_paraboloidToFun (r := 2)).continuous
  continuous_invFun := (contDiff_paraboloidInvFun (r := 2)).continuous

/-- Global ambient slice chart on `ℝ³` flattening `paraboloidManifold` onto `Set.univ ×ˢ {0}`. -/
def paraboloidSliceChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
  paraboloidSliceHomeomorph.toOpenPartialHomeomorph

@[simp, grind =]
theorem paraboloidSliceChart_source : paraboloidSliceChart.source = Set.univ := by
  rw [paraboloidSliceChart]; rfl

@[simp, grind =]
theorem paraboloidSliceChart_target : paraboloidSliceChart.target = Set.univ := by
  rw [paraboloidSliceChart]; rfl

/-- `paraboloidSliceChart` is smooth (`C^r` for every `r`). -/
theorem contDiff_paraboloidSliceChart (r : ℕ∞ω) :
    ContDiff ℝ r paraboloidSliceChart :=
  contDiff_paraboloidToFun

/-- The inverse of `paraboloidSliceChart` is smooth (`C^r` for every `r`). -/
theorem contDiff_paraboloidSliceChart_symm (r : ℕ∞ω) :
    ContDiff ℝ r paraboloidSliceChart.symm :=
  contDiff_paraboloidInvFun

/-- `paraboloidSliceChart` flattens `paraboloidManifold` onto the standard zero slice
`Set.univ ×ˢ {0}`. -/
theorem isSliceChart_paraboloidSliceChart :
    TauCeti.IsSliceChart paraboloidSliceChart
      (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 1)))) paraboloidManifold := by
  refine TauCeti.isSliceChart_iff.2 fun x _ ↦ ?_
  rw [mem_paraboloidManifold_iff, mem_prod, Set.mem_singleton_iff]
  simp only [mem_univ, true_and]
  constructor
  · intro hx
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change x 2 - ((x 0) ^ 2 + (x 1) ^ 2) = 0
    linarith
  · intro hx
    have hx0 : (paraboloidSliceChart x).2 0 = 0 := by rw [hx]; rfl
    change x 2 - ((x 0) ^ 2 + (x 1) ^ 2) = 0 at hx0
    linarith

/-- The elliptic paraboloid `{x ∈ ℝ³ | x₂ = x₀² + x₁²}` is a `2`-dimensional `C^2` embedded
submanifold of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isEmbeddedSubmanifold_paraboloidManifold :
    Manifold.IsEmbeddedSubmanifold (𝓡 3) 2 2 paraboloidManifold := by
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts
    (F := EuclideanSpace ℝ (Fin 2)) (G := EuclideanSpace ℝ (Fin 1))
    finrank_euclideanSpace_fin (by simp) fun y _ ↦ ?_
  exact ⟨paraboloidSliceChart, by simp, isSliceChart_paraboloidSliceChart,
    (contDiff_paraboloidSliceChart 2).contMDiff.contMDiffOn,
    (contDiff_paraboloidSliceChart_symm 2).contMDiff.contMDiffOn⟩

/-- Every point of `paraboloidManifold` lies in `paraboloidSliceChart.source`. -/
theorem mem_paraboloidSliceChart_source (x : paraboloidManifold) :
    (x : EuclideanSpace ℝ (Fin 3)) ∈ paraboloidSliceChart.source := by
  simp

/-- Canonical `ChartedSpace (EuclideanSpace ℝ (Fin 2))` instance on `paraboloidManifold` induced by
`paraboloidSliceChart`. -/
scoped instance instChartedSpaceParaboloidManifold :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) paraboloidManifold :=
  TauCeti.linearSliceChartedSpace (fun _ ↦ paraboloidSliceChart)
    (fun _ ↦ isSliceChart_paraboloidSliceChart) mem_paraboloidSliceChart_source

/-- Canonical `C^2` manifold structure on `paraboloidManifold`. -/
scoped instance instIsManifoldParaboloidManifold :
    IsManifold (𝓡 2) 2 paraboloidManifold := by
  rw [instChartedSpaceParaboloidManifold]
  exact TauCeti.isManifold_linearSliceChartedSpace (fun _ ↦ paraboloidSliceChart)
    (fun _ ↦ isSliceChart_paraboloidSliceChart)
    (fun _ _ _ ↦ (contDiff_paraboloidSliceChart 2).contMDiff.contMDiffAt)
    (fun _ _ _ ↦ (contDiff_paraboloidSliceChart_symm 2).contMDiff.contMDiffAt)
    mem_paraboloidSliceChart_source

/-- The subtype inclusion `paraboloidManifold → EuclideanSpace ℝ (Fin 3)` is a `C^2` smooth
embedding. -/
theorem isSmoothEmbedding_paraboloidManifold :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) 2
      (Subtype.val : paraboloidManifold → EuclideanSpace ℝ (Fin 3)) := by
  rw [instChartedSpaceParaboloidManifold]
  let A : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace
    (fun _ ↦ paraboloidSliceChart) (fun _ ↦ isSliceChart_paraboloidSliceChart) (fun _ ↦ A)
    (fun _ ↦ (contDiff_paraboloidSliceChart 2).contMDiff.contMDiffOn)
    (fun _ ↦ (contDiff_paraboloidSliceChart_symm 2).contMDiff.contMDiffOn)
    mem_paraboloidSliceChart_source

/-- Global coordinate chart `(x₀, x₁, x₀² + x₁²) ↦ (x₀, x₁)` on `paraboloidManifold`. -/
def paraboloidChart : OpenPartialHomeomorph paraboloidManifold (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.linearSliceChart (fun _ ↦ paraboloidSliceChart)
    (fun _ ↦ isSliceChart_paraboloidSliceChart) paraboloidOrigin

/-- `paraboloidChart` belongs to the `C^2` maximal atlas of `paraboloidManifold`. -/
theorem paraboloidChart_mem_maximalAtlas :
    paraboloidChart ∈ IsManifold.maximalAtlas (𝓡 2) 2 paraboloidManifold :=
  linearSliceChart_mem_maximalAtlas isSmoothEmbedding_paraboloidManifold
    (fun _ ↦ paraboloidSliceChart) (fun _ ↦ isSliceChart_paraboloidSliceChart)
    (fun _ ↦ (contDiff_paraboloidSliceChart 2).contDiffOn)
    (fun _ ↦ (contDiff_paraboloidSliceChart_symm 2).contDiffOn) paraboloidOrigin

@[simp, grind =]
theorem paraboloidChart_source :
    paraboloidChart.source = Set.univ := by
  rw [paraboloidChart, TauCeti.linearSliceChart_source, paraboloidSliceChart_source, preimage_univ]

@[simp, grind =]
theorem paraboloidChart_target :
    paraboloidChart.target = Set.univ := by
  rw [paraboloidChart, TauCeti.linearSliceChart_target, paraboloidSliceChart_target, preimage_univ]

/-- Explicit parabolic lifting formula for `chartInverseParam paraboloidChart`:
`z ↦ (z 0, z 1, (z 0) ^ 2 + (z 1) ^ 2)`. -/
theorem chartInverseParam_paraboloidChart (z : EuclideanSpace ℝ (Fin 2)) :
    chartInverseParam paraboloidChart z =
      WithLp.toLp 2 ![z 0, z 1, (z 0) ^ 2 + (z 1) ^ 2] := by
  rw [chartInverseParam_def, paraboloidChart,
    TauCeti.coe_linearSliceChart_symm_apply _ _ paraboloidOrigin (by simp)]
  rw [paraboloidSliceChart]
  ext i
  fin_cases i
  · rfl
  · rfl
  · change (0 : EuclideanSpace ℝ (Fin 1)) 0 + ((z 0) ^ 2 + (z 1) ^ 2) = (z 0) ^ 2 + (z 1) ^ 2
    simp

/-- Uniform `4`-neighbor simplex weights `b_j = 1 / 4`. -/
def paraboloidUniformWeights : Fin 4 → ℝ :=
  fun _ ↦ 1 / 4

/-- `paraboloidUniformWeights` satisfies `IsSimplexWeights`. -/
theorem isSimplexWeights_paraboloidUniformWeights :
    IsSimplexWeights paraboloidUniformWeights := by
  rw [isSimplexWeights_iff]
  refine ⟨fun _ ↦ by rw [paraboloidUniformWeights]; positivity, ?_⟩
  simp [paraboloidUniformWeights]

/-- Symmetric `K = 4` cross stencil around `0 ∈ ℝ²` at mesh scale `(m + 1)⁻¹`. -/
def paraboloidLatentNbr (m : ℕ) (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match j with
  | ⟨0, _⟩ => WithLp.toLp 2 ![(m + 1 : ℝ)⁻¹, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-(m + 1 : ℝ)⁻¹, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, (m + 1 : ℝ)⁻¹]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, -(m + 1 : ℝ)⁻¹]

/-- Corresponding `K = 4` lifted snapshots on `paraboloidManifold`. -/
def paraboloidSnapNbr (m : ℕ) (j : Fin 4) : paraboloidManifold :=
  paraboloidChart.symm (paraboloidLatentNbr m j)

/-- Every snapshot `paraboloidSnapNbr m j` belongs to `paraboloidChart.source`. -/
theorem paraboloidSnapNbr_mem_source (m : ℕ) (j : Fin 4) :
    paraboloidSnapNbr m j ∈ paraboloidChart.source := by
  rw [paraboloidChart_source]
  exact mem_univ _

/-- `paraboloidLatentNbr m j` is the `paraboloidChart`-image of `paraboloidSnapNbr m j`. -/
theorem paraboloidLatentNbr_eq_chart (m : ℕ) (j : Fin 4) :
    paraboloidLatentNbr m j = paraboloidChart (paraboloidSnapNbr m j) :=
  (paraboloidChart.right_inv (by rw [paraboloidChart_target]; exact mem_univ _)).symm

/-- By symmetry of the `K = 4` cross stencil, the latent reconstruction residual at `y = 0` vanishes
identically (`q_m(0) = 0`). -/
@[simp, grind =]
theorem knnLatentResidual_paraboloidLatentNbr (m : ℕ) :
    knnLatentResidual 0 paraboloidUniformWeights (paraboloidLatentNbr m) = 0 := by
  rw [knnLatentResidual_eq_zero_iff, ← knnConvexPreimage_def]
  ext i
  rw [knnConvexPreimage_apply, Fin.sum_univ_four]
  fin_cases i
  · change (1 / 4 : ℝ) * (m + 1 : ℝ)⁻¹ + (1 / 4 : ℝ) * -(m + 1 : ℝ)⁻¹ +
        (1 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 0 = 0
    ring
  · change (1 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 0 +
        (1 / 4 : ℝ) * (m + 1 : ℝ)⁻¹ + (1 / 4 : ℝ) * -(m + 1 : ℝ)⁻¹ = 0
    ring

private lemma norm_paraboloidLatentNbr (m : ℕ) (j : Fin 4) :
    ‖paraboloidLatentNbr m j‖ = (m + 1 : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ (m + 1 : ℝ)⁻¹ := by positivity
  have hsq : ‖paraboloidLatentNbr m j‖ ^ 2 = ((m + 1 : ℝ)⁻¹) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases j
    · change ((m + 1 : ℝ)⁻¹) ^ 2 + (0 : ℝ) ^ 2 = ((m + 1 : ℝ)⁻¹) ^ 2; ring
    · change (-(m + 1 : ℝ)⁻¹) ^ 2 + (0 : ℝ) ^ 2 = ((m + 1 : ℝ)⁻¹) ^ 2; ring
    · change (0 : ℝ) ^ 2 + ((m + 1 : ℝ)⁻¹) ^ 2 = ((m + 1 : ℝ)⁻¹) ^ 2; ring
    · change (0 : ℝ) ^ 2 + (-(m + 1 : ℝ)⁻¹) ^ 2 = ((m + 1 : ℝ)⁻¹) ^ 2; ring
  nlinarith [norm_nonneg (paraboloidLatentNbr m j)]

/-- The latent neighbor mesh size of the `K = 4` cross stencil at `y = 0` equals `(m + 1)⁻¹`. -/
@[simp, grind =]
theorem knnLatentMeshSize_paraboloidLatentNbr (m : ℕ) :
    knnLatentMeshSize 0 (paraboloidLatentNbr m) = (m + 1 : ℝ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · rw [knnLatentMeshSize_le_iff]
    intro j
    rw [sub_zero, norm_paraboloidLatentNbr]
  · have h0 := norm_sub_le_knnLatentMeshSize 0 (paraboloidLatentNbr m) 0
    rwa [sub_zero, norm_paraboloidLatentNbr] at h0

/-- The latent mesh size of `paraboloidLatentNbr` converges to `0` as `m → ∞`. -/
theorem tendsto_knnLatentMeshSize_paraboloidLatentNbr :
    Tendsto (fun m ↦ knnLatentMeshSize 0 (paraboloidLatentNbr m)) atTop (𝓝 0) := by
  simp_rw [knnLatentMeshSize_paraboloidLatentNbr]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The vanishing latent residual `q_m(0) = 0` satisfies the second-order condition
`q_m(0) = O(h_m(0) ^ 2)`. -/
theorem isBigO_knnLatentResidual_paraboloidLatentNbr :
    (fun m ↦ knnLatentResidual 0 paraboloidUniformWeights (paraboloidLatentNbr m)) =O[atTop]
      (fun m ↦ knnLatentMeshSize 0 (paraboloidLatentNbr m) ^ 2) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards with m
  simp [knnLatentResidual_paraboloidLatentNbr]

/-- Because `paraboloidManifold` has strictly positive normal curvature at `0`, the ambient convex
`K = 4` pre-image reconstruction error equals `(m + 1)⁻¹ ^ 2 = h_m(0) ^ 2` identically, confirming
sharpness of the `O(h_m ^ 2)` bound. -/
theorem norm_knnConvexPreimage_paraboloidSnapNbr_eq (m : ℕ) :
    ‖knnConvexPreimage paraboloidUniformWeights
        (fun j ↦ (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3))) -
      chartInverseParam paraboloidChart 0‖ =
      knnLatentMeshSize 0 (paraboloidLatentNbr m) ^ 2 := by
  let δ : ℝ := (m + 1 : ℝ)⁻¹
  have hδ_sq_nonneg : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hsnap : ∀ j : Fin 4,
      (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3)) =
        chartInverseParam paraboloidChart (paraboloidLatentNbr m j) :=
    fun _ ↦ (chartInverseParam_def _ _).symm
  have h0 : chartInverseParam paraboloidChart 0 = 0 := by
    rw [chartInverseParam_paraboloidChart]
    ext i
    fin_cases i
    · rfl
    · rfl
    · change ((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 0
      simp
  have hvec : knnConvexPreimage paraboloidUniformWeights
      (fun j ↦ (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3))) =
        WithLp.toLp 2 ![0, 0, δ ^ 2] := by
    ext i
    rw [knnConvexPreimage_apply, Fin.sum_univ_four]
    simp_rw [paraboloidUniformWeights, hsnap, chartInverseParam_paraboloidChart]
    fin_cases i
    · change (1 / 4 : ℝ) * δ + (1 / 4 : ℝ) * (-δ) +
          (1 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 0 = 0
      ring
    · change (1 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 0 +
          (1 / 4 : ℝ) * δ + (1 / 4 : ℝ) * (-δ) = 0
      ring
    · change (1 / 4 : ℝ) * (δ ^ 2 + 0 ^ 2) + (1 / 4 : ℝ) * ((-δ) ^ 2 + 0 ^ 2) +
          (1 / 4 : ℝ) * (0 ^ 2 + δ ^ 2) + (1 / 4 : ℝ) * (0 ^ 2 + (-δ) ^ 2) = δ ^ 2
      ring
  rw [hvec, h0, sub_zero, knnLatentMeshSize_paraboloidLatentNbr]
  have hsq : ‖(WithLp.toLp 2 ![0, 0, δ ^ 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (δ ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + (δ ^ 2) ^ 2 = (δ ^ 2) ^ 2
    ring
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, δ ^ 2] : EuclideanSpace ℝ (Fin 3))]

/-- The ambient convex `K = 4` pre-image reconstruction error on `paraboloidManifold` is strictly
positive at every finite resolution `m : ℕ`. -/
theorem norm_knnConvexPreimage_paraboloidSnapNbr_pos (m : ℕ) :
    0 < ‖knnConvexPreimage paraboloidUniformWeights
        (fun j ↦ (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3))) -
      chartInverseParam paraboloidChart 0‖ := by
  rw [norm_knnConvexPreimage_paraboloidSnapNbr_eq, knnLatentMeshSize_paraboloidLatentNbr]
  positivity

/-- Joint intended-domain instantiation of `knn_preimage_consistency` on the curved two-dimensional
elliptic paraboloid in `ℝ³` with `K = 4` neighbors, confirming that all manifold, chart, simplex,
mesh-convergence, and second-order residual hypotheses hold simultaneously while exhibiting strictly
positive `Θ(h_m ^ 2)` curvature error. -/
theorem knn_preimage_consistency_paraboloidWitness :
    (∃ C > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ‖knnConvexPreimage paraboloidUniformWeights
          (fun j ↦ (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3))) -
        chartInverseParam paraboloidChart 0‖ ≤
      C * (knnLatentResidual 0 paraboloidUniformWeights (paraboloidLatentNbr m) +
        knnLatentMeshSize 0 (paraboloidLatentNbr m) ^ 2)) ∧
    Tendsto
      (fun m ↦ knnConvexPreimage paraboloidUniformWeights
        (fun j ↦ (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3))))
      atTop (𝓝 (chartInverseParam paraboloidChart 0)) ∧
    ((fun m ↦ ‖knnConvexPreimage paraboloidUniformWeights
        (fun j ↦ (paraboloidSnapNbr m j : EuclideanSpace ℝ (Fin 3))) -
      chartInverseParam paraboloidChart 0‖) =O[atTop]
      (fun m ↦ knnLatentMeshSize 0 (paraboloidLatentNbr m) ^ 2)) := by
  obtain ⟨hbound, htendsto, hrate⟩ :=
    knn_preimage_consistency isSmoothEmbedding_paraboloidManifold paraboloidChart_mem_maximalAtlas
      (by rw [paraboloidChart_target]; exact mem_univ 0)
      paraboloidSnapNbr_mem_source paraboloidLatentNbr_eq_chart
      (fun _ ↦ isSimplexWeights_paraboloidUniformWeights)
      tendsto_knnLatentMeshSize_paraboloidLatentNbr
  exact ⟨hbound, htendsto, hrate isBigO_knnLatentResidual_paraboloidLatentNbr⟩

end ParaboloidWitness

end Papers.arxiv_2609_24332
