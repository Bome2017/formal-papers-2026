module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2604_26764.Defs

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chart, Submanifold, Normal-Cone, Regular-Level-Set, and Graph APIs for $C^1$-Hypersurfaces

This module develops the differential-geometric, topological, normal-cone, and coordinate-graph
infrastructure for `IsLocalC1Hypersurface`,
`IsC1Hypersurface`, `HasC1Boundary`, and
`hypersurfaceGraph` in `Papers/arxiv-2604.26764/Defs.lean`:

- **Surjective $\mathbb{R}^n$-codomain charts**:
  `isLocalC1Hypersurface_iff_surjective_diffeomorph` and
  `isC1Hypersurface_iff_surjective_diffeomorph` prove that chart targets can
  always be taken equal to `Set.univ` by composing with `(OpenPartialHomeomorph.univBall _ _).symm`.
- **Embedded submanifolds and invariance of domain**:
  `isLocalC1Hypersurface_iff_isEmbeddedSubmanifold`,
  `isC1Hypersurface_iff_nonempty_and_isEmbeddedSubmanifold`, and
  `IsLocalC1Hypersurface.isOpen_range_of_continuous_injective` identify local
  $C^1$-hypersurfaces in $\mathbb{R}^n$ ($1 \le n$) with $(n - 1)$-dimensional $C^1$ embedded
  submanifolds and deduce open-range invariance of domain for continuous injective maps between
  open subsets of local $C^1$-hypersurfaces.
- **Regular level sets**:
  `isLocalC1Hypersurface_inter_levelSet_of_contDiffOn_gradient_ne_zero` and
  `isC1Hypersurface_inter_levelSet_of_contDiffOn_norm_gradient_eq_one` establish
  that regular level sets of $C^1$ functions on open sets are $C^1$-hypersurfaces.
- **Continuous unit-normal fields and 1D Federer normal cones**:
  `IsLocalC1Hypersurface.exists_continuousOn_unitNormal` and
  `IsLocalC1Hypersurface.exists_unit_federerNormalCone` construct local
  continuous unit-normal fields $\nu$ on $V \cap M$ such that $\mathrm{Tan}^+(M, x) =
  (\mathbb{R}\nu(x))^\perp$ and $N(M, x) = \mathbb{R}\nu(x)$.
- **Graphs, strict epigraphs, and strict hypographs**:
  `isC1Hypersurface_hypersurfaceGraph`,
  `frontier_strictEpigraph_eq_hypersurfaceGraph`,
  `frontier_strictHypograph_eq_hypersurfaceGraph`,
  `hasC1Boundary_strictEpigraph`, and
  `hasC1Boundary_strictHypograph` verify that $C^1$ graphs are
  $C^1$-hypersurfaces and bound open $C^1$-boundary domains.
- **Sharpness witnesses for Definition 2.1 conventions**:
  `exists_not_isLocalC1Hypersurface_satisfying_unpointed_slice_fin_two`,
  `parallelSet_closedBall_compl_eq_empty_fin_two`, and
  `isLocalC1Hypersurface_and_not_isC1Hypersurface_parallelSet_closedBall_fin_two`
  show why the basepoint containment $a \in U$ and nonemptiness are essential.

## Main declarations

- `isLocalC1Hypersurface_iff_surjective_diffeomorph`,
  `isC1Hypersurface_iff_surjective_diffeomorph`: equivalence with surjective
  $C^1$-diffeomorphisms onto $\mathbb{R}^n$.
- `isLocalC1Hypersurface_iff_isEmbeddedSubmanifold`,
  `isC1Hypersurface_iff_nonempty_and_isEmbeddedSubmanifold`: equivalence with
  `Manifold.IsEmbeddedSubmanifold` in codimension $1$.
- `IsLocalC1Hypersurface.isOpen_range_of_continuous_injective`: invariance of
  domain for continuous injective maps between local $C^1$-hypersurfaces.
- `isLocalC1Hypersurface_inter_levelSet_of_contDiffOn_gradient_ne_zero`,
  `isC1Hypersurface_inter_levelSet_of_contDiffOn_norm_gradient_eq_one`: regular
  level sets of $C^1$ functions with nonvanishing / unit gradient.
- `IsLocalC1Hypersurface.exists_continuousOn_unitNormal`,
  `IsLocalC1Hypersurface.exists_unit_federerNormalCone`: local continuous
  unit-normal fields, bilateral tangent hyperplanes, and 1D Federer normal cones.
- `isC1Hypersurface_hypersurfaceGraph`,
  `frontier_strictEpigraph_eq_hypersurfaceGraph`,
  `frontier_strictHypograph_eq_hypersurfaceGraph`,
  `hasC1Boundary_strictEpigraph`,
  `hasC1Boundary_strictHypograph`: $C^1$-hypersurface and $C^1$-boundary
  properties of graphs, epigraphs, and hypographs.
- `exists_not_isLocalC1Hypersurface_satisfying_unpointed_slice_fin_two`,
  `parallelSet_closedBall_compl_eq_empty_fin_two`,
  `isLocalC1Hypersurface_and_not_isC1Hypersurface_parallelSet_closedBall_fin_two`:
  $\mathbb{R}^2$ sharpness counterexamples for the basepoint-neighborhood and nonemptiness
  conventions.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 2, Definition 2.1 (`\label{submanifolds}`):
    `isLocalC1Hypersurface_iff_surjective_diffeomorph`,
    `isC1Hypersurface_iff_surjective_diffeomorph`,
    `isLocalC1Hypersurface_iff_isEmbeddedSubmanifold`,
    `isC1Hypersurface_iff_nonempty_and_isEmbeddedSubmanifold`,
    `exists_not_isLocalC1Hypersurface_satisfying_unpointed_slice_fin_two`,
    `parallelSet_closedBall_compl_eq_empty_fin_two`.
  - Section 2, Theorem 2.6 (`\label{main th}`):
    `isLocalC1Hypersurface_inter_levelSet_of_contDiffOn_gradient_ne_zero`,
    `isC1Hypersurface_inter_levelSet_of_contDiffOn_norm_gradient_eq_one`,
    `IsLocalC1Hypersurface.exists_continuousOn_unitNormal`,
    `IsLocalC1Hypersurface.exists_unit_federerNormalCone`,
    `IsLocalC1Hypersurface.isOpen_range_of_continuous_injective`.
  - Section 2, Corollary 2.7 (`\label{cor 1}`):
    `isC1Hypersurface_hypersurfaceGraph`,
    `frontier_strictEpigraph_eq_hypersurfaceGraph`,
    `frontier_strictHypograph_eq_hypersurfaceGraph`,
    `hasC1Boundary_strictEpigraph`,
    `hasC1Boundary_strictHypograph`.

## Formalization notes

Notes on tacit conventions in `arXiv:2604.26764v1`:
- Definition 2.1 (`\label{submanifolds}`, lines 95–101 of `arXiv:2604.26764v1`) omits both the
  explicit requirement $a \in U$ and nonemptiness of $M$. The planar counterexamples
  `exists_not_isLocalC1Hypersurface_satisfying_unpointed_slice_fin_two` and
  `parallelSet_closedBall_compl_eq_empty_fin_two` show both hypotheses are
  strictly needed for `IsC1Hypersurface`.
-/

public section

namespace Papers.arxiv_2604_26764

open Filter Set
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

/-! ### Equivalence with surjective $\mathbb{R}^n$-codomain diffeomorphisms -/

section SurjectiveDiffeomorph

private lemma univBall_mem_submodule_iff {n : ℕ}
    {Z : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ Z) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    OpenPartialHomeomorph.univBall c ε x ∈ Z ↔ x ∈ Z := by
  have hformula : OpenPartialHomeomorph.univBall c ε x =
      (ε * (√(1 + ‖x‖ ^ 2))⁻¹) • x + c := by
    rw [OpenPartialHomeomorph.univBall, dite_eq_left hε]
    change OpenPartialHomeomorph.unitBallBall c ε hε (OpenPartialHomeomorph.univUnitBall x) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply, vadd_eq_add, smul_smul]
  have hcoeff_ne : ε * (√(1 + ‖x‖ ^ 2))⁻¹ ≠ 0 :=
    mul_ne_zero hε.ne' (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
  rw [hformula, Z.add_mem_iff_left hc]
  exact ⟨fun h ↦ by
    have := Z.smul_mem (ε * (√(1 + ‖x‖ ^ 2))⁻¹)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at this,
    fun hx ↦ Z.smul_mem _ hx⟩

private lemma univBall_symm_mem_submodule_iff {n : ℕ}
    {Z : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ Z) {ε : ℝ} (hε : 0 < ε) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball c ε) :
    (OpenPartialHomeomorph.univBall c ε).symm y ∈ Z ↔ y ∈ Z := by
  have hytgt : y ∈ (OpenPartialHomeomorph.univBall c ε).target := by
    rwa [OpenPartialHomeomorph.univBall_target c hε]
  have hrt := (OpenPartialHomeomorph.univBall c ε).right_inv hytgt
  conv_rhs => rw [← hrt]
  exact (univBall_mem_submodule_iff hc hε _).symm

/-- `IsLocalC1Hypersurface M` is equivalent to requiring, around every $a \in M$,
a $C^1$-diffeomorphism $\sigma \colon U \to \mathbb{R}^n$ onto all of $\mathbb{R}^n$ mapping
$U \cap M$ onto an $(n - 1)$-dimensional linear subspace $Z \le \mathbb{R}^n$. -/
theorem isLocalC1Hypersurface_iff_surjective_diffeomorph {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsLocalC1Hypersurface M ↔
      ∀ a ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ σ.target = Set.univ ∧
          Module.finrank ℝ Z + 1 = n ∧ ContDiffOn ℝ 1 σ U ∧ ContDiff ℝ 1 σ.symm ∧
          σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro hM a haM
    obtain ⟨U, Z, σ, hU, haU, hsrc, hdim, hσ, hσsymm, himg⟩ :=
      isLocalC1Hypersurface_iff.mp hM a haM
    have hca : σ a ∈ (Z : Set (EuclideanSpace ℝ (Fin n))) ∩ (σ '' U) :=
      himg ▸ mem_image_of_mem σ ⟨haU, haM⟩
    have hcZ : σ a ∈ Z := hca.1
    have hctgt : σ a ∈ σ.target := by
      rw [← σ.image_source_eq_target, hsrc]
      exact hca.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp σ.open_target (σ a) hctgt
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (σ a) ε
    let V : Set (EuclideanSpace ℝ (Fin n)) := U ∩ σ ⁻¹' B
    have hV_src : IsOpen (σ.source ∩ σ ⁻¹' B) :=
      σ.continuousOn.isOpen_inter_preimage σ.open_source Metric.isOpen_ball
    have hV : IsOpen V := by
      rwa [hsrc] at hV_src
    have haB : σ a ∈ B := Metric.mem_ball_self hε
    have haV : a ∈ V := ⟨haU, haB⟩
    let σ₁ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      σ.restrOpen V hV
    have hσ₁_src : σ₁.source = V := by
      rw [OpenPartialHomeomorph.restrOpen_source, hsrc]
      exact inter_eq_right.mpr inter_subset_left
    have hσ₁_tgt : σ₁.target = B := by
      ext y
      change y ∈ (σ.restrOpen V hV).toPartialEquiv.target ↔ y ∈ B
      rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
      constructor
      · rintro ⟨hy_tgt, hyV⟩
        have hy_eq : σ (σ.symm y) = y := σ.right_inv hy_tgt
        simpa [V, mem_preimage, hy_eq] using hyV.2
      · intro hyB
        have hy_tgt : y ∈ σ.target := hball hyB
        have hyU : σ.symm y ∈ U := hsrc ▸ σ.map_target hy_tgt
        have hy_eq : σ (σ.symm y) = y := σ.right_inv hy_tgt
        exact ⟨hy_tgt, ⟨hyU, by simpa [mem_preimage, hy_eq] using hyB⟩⟩
    let ub := OpenPartialHomeomorph.univBall (σ a) ε
    let τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      σ₁.trans ub.symm
    have hτ_src : τ.source = V := by
      rw [OpenPartialHomeomorph.trans_source, hσ₁_src, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.univBall_target (σ a) hε]
      refine inter_eq_left.mpr fun x hx ↦ ?_
      change σ₁ x ∈ B
      exact hx.2
    have hτ_tgt : τ.target = Set.univ := by
      rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        OpenPartialHomeomorph.univBall_source, univ_inter, hσ₁_tgt]
      ext y
      simp only [mem_preimage, OpenPartialHomeomorph.symm_symm, mem_univ, iff_true]
      dsimp [B]
      rw [← OpenPartialHomeomorph.univBall_target (σ a) hε]
      exact ub.map_source (by simp [ub])
    have hτ_cd : ContDiffOn ℝ 1 τ V := by
      have hfun : (⇑τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
          ub.symm ∘ σ := rfl
      rw [hfun]
      have hub_symm : ContDiffOn ℝ 1 ub.symm B := by
        simpa using (OpenPartialHomeomorph.contDiffOn_univBall_symm
          (n := (1 : ℕ∞)) (c := σ a) (r := ε)).of_le (by norm_num)
      exact hub_symm.comp (hσ.mono inter_subset_left) fun x hx ↦ hx.2
    have hτ_symm_cd : ContDiff ℝ 1 τ.symm := by
      have hfun : (⇑τ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
          σ.symm ∘ ub := rfl
      rw [hfun]
      have hub_cd : ContDiff ℝ 1 ub := by
        simpa using (OpenPartialHomeomorph.contDiff_univBall
          (n := (1 : ℕ∞)) (c := σ a) (r := ε)).of_le (by norm_num)
      have hσs_cd : ContDiffOn ℝ 1 σ.symm B := by
        refine hσsymm.mono ?_
        rw [← σ.image_source_eq_target, hsrc] at hball
        exact hball
      rw [← contDiffOn_univ]
      refine hσs_cd.comp hub_cd.contDiffOn fun y _ ↦ ?_
      dsimp [B]
      rw [← OpenPartialHomeomorph.univBall_target (σ a) hε]
      exact ub.map_source (by simp [ub])
    have hτ_img : τ '' (V ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin n))) := by
      have hmem_iff : ∀ x ∈ V, (x ∈ M ↔ τ x ∈ (Z : Set (EuclideanSpace ℝ (Fin n)))) := by
        intro x hx
        have hτx : τ x = ub.symm (σ x) := rfl
        rw [hτx, SetLike.mem_coe, univBall_symm_mem_submodule_iff hcZ hε hx.2]
        have hxU : x ∈ U := hx.1
        constructor
        · intro hxM
          have hmem : σ x ∈ σ '' (U ∩ M) := mem_image_of_mem σ ⟨hxU, hxM⟩
          rw [himg] at hmem
          exact hmem.1
        · intro hxZ
          have hmem : σ x ∈ (Z : Set (EuclideanSpace ℝ (Fin n))) ∩ (σ '' U) :=
            ⟨hxZ, mem_image_of_mem σ hxU⟩
          rw [← himg] at hmem
          obtain ⟨y, ⟨hyU, hyM⟩, hyx⟩ := hmem
          have hxy : y = x := σ.injOn (hsrc ▸ hyU) (hsrc ▸ hxU) hyx
          exact hxy ▸ hyM
      ext y
      constructor
      · rintro ⟨x, ⟨hxV, hxM⟩, rfl⟩
        exact (hmem_iff x hxV).mp hxM
      · intro hyZ
        have hyt : y ∈ τ.target := hτ_tgt ▸ mem_univ y
        have hsymmV : τ.symm y ∈ V := hτ_src ▸ τ.map_target hyt
        refine ⟨τ.symm y, ⟨hsymmV, (hmem_iff (τ.symm y) hsymmV).mpr ?_⟩, τ.right_inv hyt⟩
        rwa [τ.right_inv hyt]
    refine ⟨V, Z, τ, hV, haV, hτ_src, hτ_tgt, hdim, hτ_cd, hτ_symm_cd, hτ_img⟩
  · intro hM
    rw [isLocalC1Hypersurface_iff]
    intro a haM
    obtain ⟨U, Z, σ, hU, haU, hsrc, htgt, hdim, hσ, hσsymm, himg⟩ := hM a haM
    have himgU : σ '' U = Set.univ := by
      rw [← hsrc, σ.image_source_eq_target, htgt]
    refine ⟨U, Z, σ, hU, haU, hsrc, hdim, hσ, ?_, ?_⟩
    · rw [himgU]
      exact hσsymm.contDiffOn
    · rw [himgU, inter_univ, himg]

/-- `IsC1Hypersurface M` is equivalent to nonemptiness of `M` together with
surjective $\mathbb{R}^n$-codomain $C^1$ flattening charts around every point of `M`. -/
theorem isC1Hypersurface_iff_surjective_diffeomorph {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1Hypersurface M ↔
      M.Nonempty ∧
      ∀ a ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (Z : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen U ∧ a ∈ U ∧ σ.source = U ∧ σ.target = Set.univ ∧
          Module.finrank ℝ Z + 1 = n ∧ ContDiffOn ℝ 1 σ U ∧ ContDiff ℝ 1 σ.symm ∧
          σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [isC1Hypersurface_iff, isLocalC1Hypersurface_iff_surjective_diffeomorph]

end SurjectiveDiffeomorph

/-! ### Equivalence with embedded submanifolds and invariance of domain -/

section EmbeddedSubmanifoldAndInvariance

@[instance_reducible]
private noncomputable def chartedSpaceEuclideanOfPi {d : ℕ} {X : Type*} [TopologicalSpace X]
    (C : ChartedSpace (Fin d → ℝ) X) : ChartedSpace (EuclideanSpace ℝ (Fin d)) X :=
  let L : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
  { atlas := (fun e : OpenPartialHomeomorph X (Fin d → ℝ) ↦ e.transHomeomorph L) '' C.atlas
    chartAt := fun x ↦ (C.chartAt x).transHomeomorph L
    mem_chart_source := fun x ↦ by
      simpa only [OpenPartialHomeomorph.transHomeomorph_source] using C.mem_chart_source x
    chart_mem_atlas := fun x ↦ ⟨C.chartAt x, C.chart_mem_atlas x, rfl⟩ }

/-- For $1 \le n$, `IsLocalC1Hypersurface M` holds if and only if $M$ is an
$(n - 1)$-dimensional $C^1$ embedded submanifold of $\mathbb{R}^n$. -/
theorem isLocalC1Hypersurface_iff_isEmbeddedSubmanifold {n : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsLocalC1Hypersurface M ↔
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (n - 1) M := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfinE : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  constructor
  · intro hM
    refine Manifold.isEmbeddedSubmanifold_of_sliceCharts
      (F := Fin (n - 1) → ℝ) (G := Fin 1 → ℝ)
      (by simp) (by simp; omega) fun a haM ↦ ?_
    obtain ⟨U, Z, σ, hU, haU, hsrc, hdim, hσ, hσsymm, himg⟩ :=
      isLocalC1Hypersurface_iff.mp hM a haM
    have hZ_fin : Module.finrank ℝ Z = n - 1 := by omega
    have hZort_fin : Module.finrank ℝ Zᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal Z
      rw [hfinE] at hsum
      omega
    let L₀ : E ≃ₗ[ℝ] (Z × Zᗮ) := (Z.prodEquivOfIsCompl Zᗮ Z.isCompl_orthogonal).symm
    let Φ₁ : Z ≃ₗ[ℝ] (Fin (n - 1) → ℝ) :=
      LinearEquiv.ofFinrankEq Z (Fin (n - 1) → ℝ) (by rw [hZ_fin, Module.finrank_fin_fun])
    let Φ₂ : Zᗮ ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      LinearEquiv.ofFinrankEq Zᗮ (Fin 1 → ℝ) (by rw [hZort_fin, Module.finrank_fin_fun])
    let A : E ≃L[ℝ] ((Fin (n - 1) → ℝ) × (Fin 1 → ℝ)) :=
      (L₀.trans (Φ₁.prodCongr Φ₂)).toContinuousLinearEquiv
    let e : OpenPartialHomeomorph E ((Fin (n - 1) → ℝ) × (Fin 1 → ℝ)) :=
      σ.transHomeomorph A.toHomeomorph
    have he_src : e.source = U := by
      rw [OpenPartialHomeomorph.transHomeomorph_source, hsrc]
    have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (Fin 1 → ℝ))) M := by
      refine TauCeti.isSliceChart_iff.mpr fun z hz ↦ ?_
      rw [he_src] at hz
      have hz_iff : z ∈ M ↔ σ z ∈ (Z : Set E) := by
        constructor
        · intro hzM
          have hmem : σ z ∈ σ '' (U ∩ M) := mem_image_of_mem σ ⟨hz, hzM⟩
          rw [himg] at hmem
          exact hmem.1
        · intro hzZ
          have hmem : σ z ∈ (Z : Set E) ∩ (σ '' U) := ⟨hzZ, mem_image_of_mem σ hz⟩
          rw [← himg] at hmem
          obtain ⟨y, ⟨hyU, hyM⟩, hyz⟩ := hmem
          exact (σ.injOn (hsrc ▸ hyU) (hsrc ▸ hz) hyz) ▸ hyM
      have hZ_iff : ∀ y : E, y ∈ (Z : Set E) ↔ (A y).2 = 0 := fun y ↦ by
        have hcomp : (A y).2 = Φ₂ (L₀ y).2 := rfl
        rw [hcomp, map_eq_zero_iff Φ₂ Φ₂.injective, SetLike.mem_coe]
        exact (Z.prodEquivOfIsCompl_symm_apply_snd_eq_zero Zᗮ Z.isCompl_orthogonal).symm
      rw [hz_iff, hZ_iff]
      simp only [e, OpenPartialHomeomorph.transHomeomorph_apply,
        ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply, mem_prod, mem_univ,
        mem_singleton_iff, true_and]
    have he_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin (n - 1) → ℝ) × (Fin 1 → ℝ)) 1 e e.source := by
      rw [contMDiffOn_iff_contDiffOn, he_src]
      have hfun : (⇑e : E → (Fin (n - 1) → ℝ) × (Fin 1 → ℝ)) = A ∘ σ := rfl
      rw [hfun]
      exact A.contDiff.contDiffOn.comp hσ (mapsTo_univ _ _)
    have he_symm_cd :
        ContMDiffOn 𝓘(ℝ, (Fin (n - 1) → ℝ) × (Fin 1 → ℝ)) 𝓘(ℝ, E) 1 e.symm e.target := by
      rw [contMDiffOn_iff_contDiffOn]
      have hfun : (⇑e.symm : (Fin (n - 1) → ℝ) × (Fin 1 → ℝ) → E) = σ.symm ∘ A.symm := rfl
      have htgt : e.target = A.symm ⁻¹' (σ '' U) := by
        rw [OpenPartialHomeomorph.transHomeomorph_target,
          ContinuousLinearEquiv.coe_symm_toHomeomorph, ← σ.image_source_eq_target, hsrc]
      rw [hfun, htgt]
      exact hσsymm.comp A.symm.contDiff.contDiffOn fun _ h ↦ h
    exact ⟨e, he_src ▸ haU, hslice, he_cd, he_symm_cd⟩
  · intro hM
    rw [isLocalC1Hypersurface_iff]
    intro a haM
    obtain ⟨-, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff
      𝓘(ℝ, E) 1 (n - 1) M).mp hM
    obtain ⟨e, ha_src, hmem, he_cd, he_symm_cd⟩ := hcharts a haM
    let F := Fin (n - 1) → ℝ
    let G := Fin (Module.finrank ℝ E - (n - 1)) → ℝ
    have hdimFG : Module.finrank ℝ (F × G) = Module.finrank ℝ E := by
      simp only [F, G, Module.finrank_prod, Module.finrank_fin_fun, hfinE]
      omega
    let B : (F × G) ≃L[ℝ] E := (LinearEquiv.ofFinrankEq (F × G) E hdimFG).toContinuousLinearEquiv
    let BL : (F × G) →ₗ[ℝ] E := B.toLinearEquiv
    let K : Submodule ℝ (F × G) := LinearMap.ker (LinearMap.snd ℝ F G)
    let Z : Submodule ℝ E := Submodule.map BL K
    have hZ_dim : Module.finrank ℝ Z + 1 = n := by
      have hK_eq : K = LinearMap.range (LinearMap.inl ℝ F G) := by
        ext ⟨u, v⟩
        simp [K, eq_comm]
      have hK_fin : Module.finrank ℝ K = n - 1 := by
        rw [hK_eq, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
        simp [F]
      have hZ_fin : Module.finrank ℝ Z = Module.finrank ℝ K :=
        LinearEquiv.finrank_map_eq B.toLinearEquiv K
      rw [hZ_fin, hK_fin]
      omega
    let σ : OpenPartialHomeomorph E E := e.transHomeomorph B.toHomeomorph
    have hσ_src : σ.source = e.source := OpenPartialHomeomorph.transHomeomorph_source e _
    have hσ_cd : ContDiffOn ℝ 1 σ e.source := by
      have hfun : (⇑σ : E → E) = B ∘ e := rfl
      rw [hfun]
      exact B.contDiff.contDiffOn.comp (contMDiffOn_iff_contDiffOn.mp he_cd) (mapsTo_univ _ _)
    have hσ_symm_cd : ContDiffOn ℝ 1 σ.symm (σ '' e.source) := by
      have hfun : (⇑σ.symm : E → E) = e.symm ∘ B.symm := rfl
      have himg_eq : σ '' e.source = B.symm ⁻¹' e.target := by
        rw [← hσ_src, σ.image_source_eq_target, OpenPartialHomeomorph.transHomeomorph_target,
          ContinuousLinearEquiv.coe_symm_toHomeomorph]
      rw [hfun, himg_eq]
      exact (contMDiffOn_iff_contDiffOn.mp he_symm_cd).comp B.symm.contDiff.contDiffOn
        fun _ h ↦ h
    have hσ_img : σ '' (e.source ∩ M) = (Z : Set E) ∩ (σ '' e.source) := by
      have hZ_iff : ∀ p : F × G, B p ∈ Z ↔ p.2 = 0 := fun p ↦ by
        change BL p ∈ Submodule.map BL K ↔ p.2 = 0
        rw [Submodule.mem_map]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
          have hqp' : q = p := B.injective hqp
          simpa [K, ← hqp'] using hq,
          fun hp ↦ ⟨p, hp, rfl⟩⟩
      ext y
      constructor
      · rintro ⟨z, ⟨hz_src, hzM⟩, rfl⟩
        refine ⟨?_, mem_image_of_mem σ hz_src⟩
        exact (hZ_iff (e z)).mpr ((hmem z hz_src).mp hzM)
      · rintro ⟨hyZ, ⟨z, hz_src, rfl⟩⟩
        refine ⟨z, ⟨hz_src, (hmem z hz_src).mpr ?_⟩, rfl⟩
        exact (hZ_iff (e z)).mp hyZ
    refine ⟨e.source, Z, σ, e.open_source, ha_src, hσ_src, hZ_dim, hσ_cd, hσ_symm_cd, hσ_img⟩

/-- For $1 \le n$, `IsC1Hypersurface M` is equivalent to nonemptiness of $M$
together with $M$ being an $(n - 1)$-dimensional $C^1$ embedded submanifold of $\mathbb{R}^n$. -/
theorem isC1Hypersurface_iff_nonempty_and_isEmbeddedSubmanifold {n : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1Hypersurface M ↔
      M.Nonempty ∧
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (n - 1) M := by
  rw [isC1Hypersurface_iff, isLocalC1Hypersurface_iff_isEmbeddedSubmanifold hn]

/-- **Invariance of domain for local $C^1$-hypersurfaces**: any continuous injective map
`g : W → M₂` from an open subset `W` of a local $C^1$-hypersurface `M₁ ⊆ ℝⁿ` into a local
$C^1$-hypersurface `M₂ ⊆ ℝⁿ` has open range in `M₂`. -/
theorem IsLocalC1Hypersurface.isOpen_range_of_continuous_injective {n : ℕ}
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin n))} (hM₁ : IsLocalC1Hypersurface M₁)
    (hM₂ : IsLocalC1Hypersurface M₂) {W : Set ↥M₁} (hW : IsOpen W) {g : ↥W → ↥M₂}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) : IsOpen (Set.range g) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, _⟩
  · rw [Set.range_eq_empty]
    exact isOpen_empty
  · have hn : 1 ≤ n := hM₁.one_le_of_nonempty ⟨w₀.1, w₀.2⟩
    have hEmb₁ := (isLocalC1Hypersurface_iff_isEmbeddedSubmanifold hn).mp hM₁
    have hEmb₂ := (isLocalC1Hypersurface_iff_isEmbeddedSubmanifold hn).mp hM₂
    obtain ⟨C₁, -⟩ := hEmb₁.exists_inducedManifold
    obtain ⟨C₂, -⟩ := hEmb₂.exists_inducedManifold
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ↥M₁ := chartedSpaceEuclideanOfPi C₁
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ↥M₂ := chartedSpaceEuclideanOfPi C₂
    exact (ChartedSpace.isOpenMap_of_continuous_injective_subtype (n - 1) hW hg_cont
      hg_inj).isOpen_range

end EmbeddedSubmanifoldAndInvariance

/-! ### Regular level sets of $C^1$ functions -/

section RegularLevelSet

/-- If $\varphi \colon \mathbb{R}^n \to \mathbb{R}$ is $C^1$ on an open set $U$ with
$\nabla \varphi(x) \ne 0$ for all $x \in U$, then $U \cap \{x \mid \varphi(x) = r\}$ is locally a
$C^1$-hypersurface for every $r \in \mathbb{R}$. -/
theorem isLocalC1Hypersurface_inter_levelSet_of_contDiffOn_gradient_ne_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    (hgrad : ∀ x ∈ U, gradient φ x ≠ 0) (r : ℝ) :
    IsLocalC1Hypersurface (U ∩ {x | φ x = r}) := by
  rcases (U ∩ {x | φ x = r}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact isLocalC1Hypersurface_empty
  · obtain ⟨x₀, hx₀U, -⟩ := hne
    have hn : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hgrad x₀ hx₀U (Subsingleton.elim _ _)
    rw [isLocalC1Hypersurface_iff_isEmbeddedSubmanifold hn]
    let E := EuclideanSpace ℝ (Fin n)
    have hfinE : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
    let G := Fin (Module.finrank ℝ E - (n - 1)) → ℝ
    have hfinG : Module.finrank ℝ E - (n - 1) = 1 := by omega
    refine Manifold.isEmbeddedSubmanifold_of_local_submersion (I := 𝓘(ℝ, E)) (r := 1)
      (d := n - 1) le_rfl (by omega) fun y hy ↦ ?_
    let g : E → G := fun z _ ↦ φ z - r
    have hg_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G) 1 g U := by
      rw [contMDiffOn_iff_contDiffOn]
      exact contDiffOn_pi.mpr fun _ ↦ hφ.sub contDiffOn_const
    have hloc : (U ∩ {x | φ x = r}) ∩ U = {z ∈ U | g z = 0} := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, g]
      constructor
      · rintro ⟨⟨hzU, hφz⟩, -⟩
        exact ⟨hzU, funext fun _ ↦ sub_eq_zero.mpr hφz⟩
      · rintro ⟨hzU, hgz⟩
        exact ⟨⟨hzU, sub_eq_zero.mp (congrFun hgz ⟨0, by omega⟩)⟩, hzU⟩
    have hdiff_φ : DifferentiableAt ℝ φ y :=
      (hφ.contDiffAt (hU.mem_nhds hy.1)).differentiableAt one_ne_zero
    have hderiv_g : fderiv ℝ g y =
        ContinuousLinearMap.pi fun (_ : Fin (Module.finrank ℝ E - (n - 1))) ↦ fderiv ℝ φ y := by
      have hg_has : HasFDerivAt g
          (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ φ y) y := by
        rw [hasFDerivAt_pi]
        intro _
        exact hdiff_φ.hasFDerivAt.sub_const r
      exact hg_has.fderiv
    have hsurj_fderiv : Function.Surjective (fderiv ℝ g y) := by
      rw [hderiv_g]
      intro w
      let i₀ : Fin (Module.finrank ℝ E - (n - 1)) := ⟨0, by omega⟩
      let u := gradient φ y
      have hu_ne : u ≠ 0 := hgrad y hy.1
      have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
      refine ⟨(w i₀ / ‖u‖ ^ 2) • u, funext fun i ↦ ?_⟩
      have hi : i = i₀ := Fin.ext (by omega)
      rw [ContinuousLinearMap.pi_apply, ← inner_gradient_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hi]
      dsimp [u] at hnorm_ne ⊢
      field_simp [hnorm_ne]
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g y) := by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)).symm.surjective.comp
        (hsurj_fderiv.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).surjective)
    exact ⟨U, g, hU, hy.1, hg_cd, hloc, hsurj⟩

/-- If $\varphi \colon \mathbb{R}^n \to \mathbb{R}$ is $C^1$ on an open set $U$ with unit gradient
$\|\nabla \varphi(x)\| = 1$ on $U$, then every nonempty level set $U \cap \{x \mid \varphi(x) = r\}$
is a $C^1$-hypersurface. -/
theorem isC1Hypersurface_inter_levelSet_of_contDiffOn_norm_gradient_eq_one {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 1 φ U)
    (hgrad : ∀ x ∈ U, ‖gradient φ x‖ = 1) (r : ℝ)
    (hne : (U ∩ {x | φ x = r}).Nonempty) :
    IsC1Hypersurface (U ∩ {x | φ x = r}) := by
  refine isC1Hypersurface_iff.mpr ⟨hne, ?_⟩
  refine isLocalC1Hypersurface_inter_levelSet_of_contDiffOn_gradient_ne_zero hU hφ ?_ r
  intro x hx hzero
  have h1 := hgrad x hx
  rw [hzero, norm_zero] at h1
  exact zero_ne_one h1

end RegularLevelSet

/-! ### Local continuous unit-normal field and 1D Federer normal cone -/

section UnitNormalAndNormalCone

/-- Around every point $p_0 \in M$ of a local $C^1$-hypersurface $M \subseteq \mathbb{R}^n$, there
exist an open neighborhood $V$ of $p_0$ and a map $\nu \colon \mathbb{R}^n \to \mathbb{R}^n$ that
is continuous and unit-valued on $V \cap M$ and satisfies
$\mathrm{Tan}^+(M, x) = (\mathbb{R}\nu(x))^\perp$ and $N(M, x) = \mathbb{R}\nu(x)$ for every
$x \in V \cap M$. -/
theorem IsLocalC1Hypersurface.exists_continuousOn_unitNormal {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsLocalC1Hypersurface M)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ M) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ p₀ ∈ V ∧ ContinuousOn ν (V ∩ M) ∧ (∀ x ∈ V ∩ M, ‖ν x‖ = 1) ∧
        (∀ x ∈ V ∩ M, Metric.IsBilateralTangentSubspace M x (ℝ ∙ ν x)ᗮ) ∧
        (∀ x ∈ V ∩ M, Metric.federerNormalCone M x =
          ((ℝ ∙ ν x : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨U, Z, σ, hU, hp₀U, hsrc, hdim, hσ, hσsymm, himg⟩ :=
    isLocalC1Hypersurface_iff.mp hM p₀ hp₀
  have hZort_fin : Module.finrank ℝ Zᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal Z
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  have hZort_nt : Nontrivial Zᗮ := Module.nontrivial_of_finrank_eq_succ hZort_fin
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : Zᗮ)
  have hw₀_ne : (w₀ : E) ≠ 0 := fun h ↦ hw₀ (Subtype.ext h)
  let w : E := ‖(w₀ : E)‖⁻¹ • (w₀ : E)
  have hw_mem : w ∈ Zᗮ := Zᗮ.smul_mem _ w₀.2
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hw_ne : w ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hw_norm
    exact zero_ne_one hw_norm
  have hspan_eq : ℝ ∙ w = Zᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) ?_
    rw [finrank_span_singleton hw_ne, hZort_fin]
  have hZ_eq : Z = (ℝ ∙ w)ᗮ := by
    rw [hspan_eq, Submodule.orthogonal_orthogonal]
  let φ : E → ℝ := fun x ↦ ⟪w, σ x⟫
  let ν : E → E := fun x ↦ ‖gradient φ x‖⁻¹ • gradient φ x
  have hφ_cd : ContDiffOn ℝ 1 φ U :=
    (innerSL ℝ w).contDiff.contDiffOn.comp hσ (mapsTo_univ _ _)
  have hσ_diff : ∀ x ∈ U, DifferentiableAt ℝ σ x := fun x hx ↦
    (hσ.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hσsymm_diff : ∀ x ∈ U, DifferentiableAt ℝ σ.symm (σ x) := fun x hx ↦ by
    have htgt : σ x ∈ σ '' U := mem_image_of_mem σ hx
    have hopen_tgt : IsOpen (σ '' U) := by
      rw [← hsrc, σ.image_source_eq_target]
      exact σ.open_target
    exact (hσsymm.contDiffAt (hopen_tgt.mem_nhds htgt)).differentiableAt one_ne_zero
  have hcomp_deriv : ∀ x ∈ U,
      (fderiv ℝ σ x).comp (fderiv ℝ σ.symm (σ x)) = ContinuousLinearMap.id ℝ E := fun x hx ↦ by
    have hxtgt : σ x ∈ σ.target := σ.map_source (hsrc ▸ hx)
    have hev : (σ ∘ σ.symm) =ᶠ[𝓝 (σ x)] id := by
      filter_upwards [σ.open_target.mem_nhds hxtgt] with y hy
      exact σ.right_inv hy
    have hσ_at : DifferentiableAt ℝ σ (σ.symm (σ x)) := by
      rw [σ.left_inv (hsrc ▸ hx)]
      exact hσ_diff x hx
    have hcomp := hσ_at.hasFDerivAt.comp (σ x) (hσsymm_diff x hx).hasFDerivAt
    rw [σ.left_inv (hsrc ▸ hx)] at hcomp
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (σ x))
  have hφ_deriv : ∀ x ∈ U, fderiv ℝ φ x = (innerSL ℝ w).comp (fderiv ℝ σ x) := fun x hx ↦
    ((innerSL ℝ w).hasFDerivAt.comp x (hσ_diff x hx).hasFDerivAt).fderiv
  have hgrad_ne : ∀ x ∈ U, gradient φ x ≠ 0 := fun x hx hzero ↦ by
    let v := fderiv ℝ σ.symm (σ x) w
    have h1 : ⟪gradient φ x, v⟫ = fderiv ℝ φ x v := inner_gradient_left
    rw [hzero, inner_zero_left, hφ_deriv x hx, ContinuousLinearMap.comp_apply] at h1
    have hcomp_val :
        (fderiv ℝ σ x) (fderiv ℝ σ.symm (σ x) w) =
          ((fderiv ℝ σ x).comp (fderiv ℝ σ.symm (σ x))) w := rfl
    rw [hcomp_val, hcomp_deriv x hx, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hw_norm, one_pow] at h1
    exact zero_ne_one h1
  have hν_cont : ContinuousOn ν (U ∩ M) := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ φ) U :=
      hφ_cd.continuousOn_fderiv_of_isOpen hU le_rfl
    have hgrad_cont : ContinuousOn (gradient φ) U := by
      change ContinuousOn (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)) U
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hfderiv_cont
    exact ((hgrad_cont.norm.inv₀ fun x hx ↦
      norm_ne_zero_iff.mpr (hgrad_ne x hx)).smul hgrad_cont).mono inter_subset_left
  have hν_norm : ∀ x ∈ U ∩ M, ‖ν x‖ = 1 := fun x hx ↦ by
    have hne : ‖gradient φ x‖ ≠ 0 := norm_ne_zero_iff.mpr (hgrad_ne x hx.1)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]
  have hbilat : ∀ x ∈ U ∩ M, Metric.IsBilateralTangentSubspace M x (ℝ ∙ ν x)ᗮ := by
    rintro x ⟨hxU, hxM⟩
    have hx_img : σ x ∈ (Z : Set E) ∩ (σ '' U) := himg ▸ mem_image_of_mem σ ⟨hxU, hxM⟩
    have hσxZ : σ x ∈ Z := hx_img.1
    let g : Z → E := fun z ↦ σ.symm (σ x + (z : E))
    let L : Z →L[ℝ] E := (fderiv ℝ σ.symm (σ x)).comp Z.subtypeL
    have hg_deriv : HasFDerivAt g L 0 := by
      have haff : HasFDerivAt (fun z : Z ↦ σ x + (z : E)) Z.subtypeL 0 := by
        simpa using Z.subtypeL.hasFDerivAt.const_add (σ x)
      have hsymm_at : HasFDerivAt σ.symm (fderiv ℝ σ.symm (σ x)) (σ x + ((0 : Z) : E)) := by
        simpa using (hσsymm_diff x hxU).hasFDerivAt
      exact hsymm_at.comp (0 : Z) haff
    have hg0 : g 0 = x := by
      simp only [g, ZeroMemClass.coe_zero, add_zero]
      exact σ.left_inv (hsrc ▸ hxU)
    have hmem : ∀ᶠ u in 𝓝 (0 : Z), g u ∈ M := by
      have hxtgt : σ x ∈ σ.target := σ.map_source (hsrc ▸ hxU)
      have hcont : Continuous fun u : Z ↦ σ x + (u : E) :=
        continuous_const.add Z.subtypeL.continuous
      have h0 : σ x + ((0 : Z) : E) ∈ σ.target := by simpa using hxtgt
      filter_upwards [(hcont.continuousAt.tendsto.eventually
        (σ.open_target.mem_nhds h0))] with u hu
      have hsumZ : σ x + (u : E) ∈ Z := Z.add_mem hσxZ u.2
      have hsum_img : σ x + (u : E) ∈ (Z : Set E) ∩ (σ '' U) := by
        rw [← hsrc, σ.image_source_eq_target]
        exact ⟨hsumZ, hu⟩
      rw [← himg] at hsum_img
      obtain ⟨y, ⟨hyU, hyM⟩, hy_eq⟩ := hsum_img
      have hgy : g u = y := by
        dsimp [g]
        rw [← hy_eq, σ.left_inv (hsrc ▸ hyU)]
      exact hgy ▸ hyM
    let ψ : E → Z := fun y ↦ Z.orthogonalProjectionOnto (σ y - σ x)
    let Lψ : E →L[ℝ] Z := Z.orthogonalProjectionOnto.comp (fderiv ℝ σ x)
    have hψ_deriv : HasFDerivAt ψ Lψ x :=
      Z.orthogonalProjectionOnto.hasFDerivAt.comp x ((hσ_diff x hxU).hasFDerivAt.sub_const (σ x))
    have hψx : ψ x = 0 := by simp [ψ]
    have hret : ∀ y ∈ M ∩ U, g (ψ y) = y := by
      rintro y ⟨hyM, hyU⟩
      have hy_img : σ y ∈ (Z : Set E) ∩ (σ '' U) := himg ▸ mem_image_of_mem σ ⟨hyU, hyM⟩
      have hσyZ : σ y ∈ Z := hy_img.1
      have hsubZ : σ y - σ x ∈ Z := Z.sub_mem hσyZ hσxZ
      have hproj : Z.starProjection (σ y - σ x) = σ y - σ x :=
        Z.starProjection_eq_self_iff.mpr hsubZ
      change σ.symm (σ x + Z.starProjection (σ y - σ x)) = y
      rw [hproj, add_sub_cancel]
      exact σ.left_inv (hsrc ▸ hyU)
    have hrange_bilat := Metric.isBilateralTangentSubspace_of_hasFDerivAt_retraction
      hg_deriv hg0 hmem hψ_deriv hψx (hU.mem_nhds hxU) hret
    have hrange_eq : LinearMap.range L.toLinearMap = (ℝ ∙ ν x)ᗮ := by
      ext v
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hgrad_inner : ⟪v, gradient φ x⟫ = ⟪w, fderiv ℝ σ x v⟫ := by
        rw [real_inner_comm, inner_gradient_left, hφ_deriv x hxU, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply]
      have hν_zero : ⟪ν x, v⟫ = 0 ↔ ⟪w, fderiv ℝ σ x v⟫ = 0 := by
        dsimp [ν]
        rw [real_inner_comm, real_inner_smul_right, hgrad_inner, mul_eq_zero]
        have hinv_ne : ‖gradient φ x‖⁻¹ ≠ 0 :=
          inv_ne_zero (norm_ne_zero_iff.mpr (hgrad_ne x hxU))
        simp [hinv_ne]
      rw [hν_zero]
      constructor
      · rintro ⟨z, rfl⟩
        change ⟪w, ((fderiv ℝ σ x).comp (fderiv ℝ σ.symm (σ x))) (z : E)⟫ = 0
        rw [hcomp_deriv x hxU, ContinuousLinearMap.id_apply]
        have hz_orth : (z : E) ∈ (ℝ ∙ w)ᗮ := hZ_eq ▸ z.2
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz_orth
      · intro hinner
        have hmemZ : fderiv ℝ σ x v ∈ Z := by
          rw [hZ_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact hinner
        refine ⟨⟨fderiv ℝ σ x v, hmemZ⟩, ?_⟩
        change fderiv ℝ σ.symm (σ x) (fderiv ℝ σ x v) = v
        have hcomp_left :
            (fderiv ℝ σ.symm (σ x)).comp (fderiv ℝ σ x) = ContinuousLinearMap.id ℝ E := by
          have hev : (σ.symm ∘ σ) =ᶠ[𝓝 x] id := by
            filter_upwards [hU.mem_nhds hxU] with y hy
            exact σ.left_inv (hsrc ▸ hy)
          have hcomp := (hσsymm_diff x hxU).hasFDerivAt.comp x (hσ_diff x hxU).hasFDerivAt
          exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id x)
        have hcomp_val :
            fderiv ℝ σ.symm (σ x) (fderiv ℝ σ x v) =
              ((fderiv ℝ σ.symm (σ x)).comp (fderiv ℝ σ x)) v := rfl
        rw [hcomp_val, hcomp_left, ContinuousLinearMap.id_apply]
    rwa [hrange_eq] at hrange_bilat
  have hcone : ∀ x ∈ U ∩ M, Metric.federerNormalCone M x =
      ((ℝ ∙ ν x : Submodule ℝ E) : Set E) := by
    intro x hx
    rw [(hbilat x hx).federerNormalCone_eq, Submodule.orthogonal_orthogonal]
  exact ⟨U, ν, hU, hp₀U, hν_cont, hν_norm, hbilat, hcone⟩

/-- At every point $p \in M$ of a local $C^1$-hypersurface $M \subseteq \mathbb{R}^n$, there exists
a unit vector $\nu$ spanning the 1-dimensional Federer normal cone $N(M, p) = \mathbb{R}\nu$ with
bilateral tangent hyperplane $\mathrm{Tan}^+(M, p) = (\mathbb{R}\nu)^\perp$. -/
theorem IsLocalC1Hypersurface.exists_unit_federerNormalCone {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsLocalC1Hypersurface M)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    ∃ ν : EuclideanSpace ℝ (Fin n),
      ‖ν‖ = 1 ∧ Metric.IsBilateralTangentSubspace M p (ℝ ∙ ν)ᗮ ∧
        Metric.federerNormalCone M p =
          ((ℝ ∙ ν : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨V, ν, _, hpV, _, hnorm, hbilat, hcone⟩ := hM.exists_continuousOn_unitNormal hp
  exact ⟨ν p, hnorm p ⟨hpV, hp⟩, hbilat p ⟨hpV, hp⟩, hcone p ⟨hpV, hp⟩⟩

end UnitNormalAndNormalCone

/-! ### $C^1$-hypersurface and $C^1$-boundary properties of graphs -/

section HypersurfaceGraphs

private def euclideanInitCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun := euclideanInit
  map_add' x y := by
    ext i
    simp [euclideanInit_apply]
  map_smul' c x := by
    ext i
    simp [euclideanInit_apply]
  cont := continuous_euclideanInit

private def euclideanLastCLM {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ where
  toFun := euclideanLast hn
  map_add' x y := by
    simp [euclideanLast_def]
  map_smul' c x := by
    simp [euclideanLast_def]
  cont := continuous_euclideanLast hn

private def hypersurfaceGraphPointCLM {n : ℕ} :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := hypersurfaceGraphPoint p.1 p.2
  map_add' p q := by
    ext i
    by_cases hi : i.1 < n - 1 <;> simp [hypersurfaceGraphPoint_apply, hi]
  map_smul' c p := by
    ext i
    by_cases hi : i.1 < n - 1 <;> simp [hypersurfaceGraphPoint_apply, hi]
  cont := continuous_hypersurfaceGraphPoint

private noncomputable def graphShearChart {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hf : Continuous f) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := fun x ↦
        hypersurfaceGraphPoint (euclideanInit x) (euclideanLast hn x - f (euclideanInit x))
      invFun := fun x ↦
        hypersurfaceGraphPoint (euclideanInit x) (euclideanLast hn x + f (euclideanInit x))
      left_inv := fun x ↦ by
        simp [hypersurfaceGraphPoint_euclideanInit_euclideanLast hn]
      right_inv := fun x ↦ by
        simp [hypersurfaceGraphPoint_euclideanInit_euclideanLast hn]
      continuous_toFun := continuous_hypersurfaceGraphPoint.comp
        (continuous_euclideanInit.prodMk
          ((continuous_euclideanLast hn).sub (hf.comp continuous_euclideanInit)))
      continuous_invFun := continuous_hypersurfaceGraphPoint.comp
        (continuous_euclideanInit.prodMk
          ((continuous_euclideanLast hn).add (hf.comp continuous_euclideanInit))) }

private lemma graphShearChart_source {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hf : Continuous f) :
    (graphShearChart hn f hf).source = Set.univ := by
  simp [graphShearChart]

private lemma graphShearChart_target {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hf : Continuous f) :
    (graphShearChart hn f hf).target = Set.univ := by
  simp [graphShearChart]

private lemma graphShearChart_image_univ {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hf : Continuous f) :
    graphShearChart hn f hf '' Set.univ = Set.univ := by
  have h1 : graphShearChart hn f hf '' (graphShearChart hn f hf).source = Set.univ := by
    rw [(graphShearChart hn f hf).image_source_eq_target, graphShearChart_target]
  rwa [graphShearChart_source] at h1

private lemma contDiffOn_graphShearChart {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiffOn ℝ 1 (graphShearChart hn f hf.continuous) Set.univ := by
  rw [contDiffOn_univ]
  have hfun : (⇑(graphShearChart hn f hf.continuous) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ hypersurfaceGraphPointCLM
        (euclideanInitCLM x, euclideanLastCLM hn x - f (euclideanInitCLM x)) := rfl
  rw [hfun]
  exact hypersurfaceGraphPointCLM.contDiff.comp
    (euclideanInitCLM.contDiff.prodMk
      ((euclideanLastCLM hn).contDiff.sub (hf.comp euclideanInitCLM.contDiff)))

private lemma contDiffOn_graphShearChart_symm {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiffOn ℝ 1 (graphShearChart hn f hf.continuous).symm
      ((graphShearChart hn f hf.continuous) '' Set.univ) := by
  rw [graphShearChart_image_univ, contDiffOn_univ]
  have hfun : (⇑(graphShearChart hn f hf.continuous).symm :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ hypersurfaceGraphPointCLM
        (euclideanInitCLM x, euclideanLastCLM hn x + f (euclideanInitCLM x)) := rfl
  rw [hfun]
  exact hypersurfaceGraphPointCLM.contDiff.comp
    (euclideanInitCLM.contDiff.prodMk
      ((euclideanLastCLM hn).contDiff.add (hf.comp euclideanInitCLM.contDiff)))

private lemma norm_lastBasisVec {n : ℕ} (hn : 1 ≤ n) :
    ‖hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 : ℝ)‖ = 1 := by
  have hvec : hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 : ℝ) =
      euclideanSplitEquiv hn (WithLp.toLp 2 (0, 1)) := by
    rw [euclideanSplitEquiv_apply]
    rfl
  rw [hvec, (euclideanSplitEquiv hn).norm_map]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  simp

private lemma inner_lastBasisVec {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 : ℝ), y⟫ =
      euclideanLast hn y := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  rw [PiLp.inner_apply, Finset.sum_eq_single iLast]
  · have hlast : hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 : ℝ) iLast = 1 :=
      hypersurfaceGraphPoint_apply_last hn 0 1
    rw [hlast, real_inner_comm, RCLike.inner_apply, conj_trivial, one_mul, ← euclideanLast_def hn y]
  · intro i _ hi
    have hilt : i.1 < n - 1 := by
      by_contra hge
      apply hi
      apply Fin.ext
      dsimp [iLast]
      omega
    rw [hypersurfaceGraphPoint_apply_lt (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 : ℝ) i hilt]
    simp
  · intro hnot
    exact (hnot (Finset.mem_univ iLast)).elim

/-- For $1 \le n$ and any $C^1$ function $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$, the graph
`hypersurfaceGraph f` is a $C^1$-hypersurface in $\mathbb{R}^n$. -/
theorem isC1Hypersurface_hypersurfaceGraph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContDiff ℝ 1 f) :
    IsC1Hypersurface (hypersurfaceGraph f) := by
  refine isC1Hypersurface_iff.mpr ⟨hypersurfaceGraph_nonempty f, ?_⟩
  rw [isLocalC1Hypersurface_iff]
  intro a _
  let σ := graphShearChart hn f hf.continuous
  let e : EuclideanSpace ℝ (Fin n) :=
    hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) 1
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ e)ᗮ
  have he_norm : ‖e‖ = 1 := norm_lastBasisVec hn
  have he_ne : e ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at he_norm
    exact zero_ne_one he_norm
  have hZ_dim : Module.finrank ℝ Z + 1 = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (ℝ ∙ e)ᗮ + 1 = n
    omega
  have hσ_img : σ '' (Set.univ ∩ hypersurfaceGraph f) =
      (Z : Set (EuclideanSpace ℝ (Fin n))) ∩ (σ '' Set.univ) := by
    rw [graphShearChart_image_univ hn f hf.continuous, univ_inter, inter_univ]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_hypersurfaceGraph_iff_of_one_le hn] at hx
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪e, σ x⟫ = 0
      rw [inner_lastBasisVec hn]
      change euclideanLast hn (hypersurfaceGraphPoint (euclideanInit x)
        (euclideanLast hn x - f (euclideanInit x))) = 0
      rw [euclideanLast_hypersurfaceGraphPoint hn, hx, sub_self]
    · intro hyZ
      refine ⟨σ.symm y, ?_, σ.right_inv (graphShearChart_target hn f hf.continuous ▸ mem_univ y)⟩
      rw [mem_hypersurfaceGraph_iff_of_one_le hn]
      have hy_inner : ⟪e, y⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hyZ
      rw [inner_lastBasisVec hn] at hy_inner
      change euclideanLast hn (hypersurfaceGraphPoint (euclideanInit y)
        (euclideanLast hn y + f (euclideanInit y))) =
          f (euclideanInit (hypersurfaceGraphPoint (euclideanInit y)
            (euclideanLast hn y + f (euclideanInit y))))
      rw [euclideanLast_hypersurfaceGraphPoint hn, euclideanInit_hypersurfaceGraphPoint,
        hy_inner, zero_add]
  exact ⟨Set.univ, Z, σ, isOpen_univ, mem_univ a, graphShearChart_source hn f hf.continuous,
    hZ_dim, contDiffOn_graphShearChart hn hf, contDiffOn_graphShearChart_symm hn hf, hσ_img⟩

/-- For $1 \le n$ and continuous $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$, the topological
frontier of `strictEpigraph hn f` equals `hypersurfaceGraph f`. -/
theorem frontier_strictEpigraph_eq_hypersurfaceGraph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : Continuous f) :
    frontier (strictEpigraph hn f) = hypersurfaceGraph f := by
  have hopen := isOpen_strictEpigraph hn hf
  rw [hopen.frontier_eq]
  ext x
  constructor
  · rintro ⟨hxcl, hxnmem⟩
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) |
        f (euclideanInit z) ≤ euclideanLast hn z} :=
      isClosed_le (hf.comp continuous_euclideanInit) (continuous_euclideanLast hn)
    have hsub : strictEpigraph hn f ⊆ {z | f (euclideanInit z) ≤ euclideanLast hn z} :=
      fun z hz ↦ (mem_strictEpigraph_iff hn).mp hz |>.le
    have hle : f (euclideanInit x) ≤ euclideanLast hn x :=
      hclosed.closure_subset_iff.mpr hsub hxcl
    have hnlt : ¬ f (euclideanInit x) < euclideanLast hn x := by
      simpa [mem_strictEpigraph_iff hn] using hxnmem
    rw [mem_hypersurfaceGraph_iff_of_one_le hn]
    linarith
  · intro hx
    rw [mem_hypersurfaceGraph_iff_of_one_le hn] at hx
    refine ⟨?_, ?_⟩
    · let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
        hypersurfaceGraphPoint (euclideanInit x) (euclideanLast hn x + ((k : ℝ) + 1)⁻¹)
      have hseq_mem : ∀ k, seq k ∈ strictEpigraph hn f := fun k ↦ by
        rw [mem_strictEpigraph_iff hn]
        dsimp [seq]
        rw [euclideanInit_hypersurfaceGraphPoint, euclideanLast_hypersurfaceGraphPoint hn, hx]
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      have hseq_tend : Tendsto seq atTop (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ ↦ hypersurfaceGraphPoint (euclideanInit x) t) :=
          continuous_hypersurfaceGraphPoint.comp (continuous_const.prodMk continuous_id)
        have ht : Tendsto (fun k : ℕ ↦ euclideanLast hn x + ((k : ℝ) + 1)⁻¹) atTop
            (𝓝 (euclideanLast hn x + 0)) :=
          tendsto_const_nhds.add
            (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hlim := (hcont.tendsto (euclideanLast hn x)).comp (by simpa using ht)
        rw [hypersurfaceGraphPoint_euclideanInit_euclideanLast hn] at hlim
        exact hlim
      exact mem_closure_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)
    · rw [mem_strictEpigraph_iff hn, hx]
      exact lt_irrefl _

/-- For $1 \le n$ and continuous $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$, the topological
frontier of `strictHypograph hn f` equals `hypersurfaceGraph f`. -/
theorem frontier_strictHypograph_eq_hypersurfaceGraph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : Continuous f) :
    frontier (strictHypograph hn f) = hypersurfaceGraph f := by
  have hopen := isOpen_strictHypograph hn hf
  rw [hopen.frontier_eq]
  ext x
  constructor
  · rintro ⟨hxcl, hxnmem⟩
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) |
        euclideanLast hn z ≤ f (euclideanInit z)} :=
      isClosed_le (continuous_euclideanLast hn) (hf.comp continuous_euclideanInit)
    have hsub : strictHypograph hn f ⊆ {z | euclideanLast hn z ≤ f (euclideanInit z)} :=
      fun z hz ↦ (mem_strictHypograph_iff hn).mp hz |>.le
    have hle : euclideanLast hn x ≤ f (euclideanInit x) :=
      hclosed.closure_subset_iff.mpr hsub hxcl
    have hnlt : ¬ euclideanLast hn x < f (euclideanInit x) := by
      simpa [mem_strictHypograph_iff hn] using hxnmem
    rw [mem_hypersurfaceGraph_iff_of_one_le hn]
    linarith
  · intro hx
    rw [mem_hypersurfaceGraph_iff_of_one_le hn] at hx
    refine ⟨?_, ?_⟩
    · let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
        hypersurfaceGraphPoint (euclideanInit x) (euclideanLast hn x - ((k : ℝ) + 1)⁻¹)
      have hseq_mem : ∀ k, seq k ∈ strictHypograph hn f := fun k ↦ by
        rw [mem_strictHypograph_iff hn]
        dsimp [seq]
        rw [euclideanInit_hypersurfaceGraphPoint, euclideanLast_hypersurfaceGraphPoint hn, hx]
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      have hseq_tend : Tendsto seq atTop (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ ↦ hypersurfaceGraphPoint (euclideanInit x) t) :=
          continuous_hypersurfaceGraphPoint.comp (continuous_const.prodMk continuous_id)
        have ht : Tendsto (fun k : ℕ ↦ euclideanLast hn x - ((k : ℝ) + 1)⁻¹) atTop
            (𝓝 (euclideanLast hn x - 0)) :=
          tendsto_const_nhds.sub
            (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hlim := (hcont.tendsto (euclideanLast hn x)).comp (by simpa using ht)
        rw [hypersurfaceGraphPoint_euclideanInit_euclideanLast hn] at hlim
        exact hlim
      exact mem_closure_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)
    · rw [mem_strictHypograph_iff hn, hx]
      exact lt_irrefl _

/-- For $1 \le n$ and $C^1$ $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$, the open strict epigraph
`strictEpigraph hn f` has $C^1$-boundary (`HasC1Boundary`). -/
theorem hasC1Boundary_strictEpigraph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContDiff ℝ 1 f) :
    HasC1Boundary (strictEpigraph hn f) := by
  rw [hasC1Boundary_iff]
  intro a _
  let σ := graphShearChart hn f hf.continuous
  let e : EuclideanSpace ℝ (Fin n) :=
    hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) 1
  have he_norm : ‖e‖ = 1 := norm_lastBasisVec hn
  have hlast_σ : ∀ x, euclideanLast hn (σ x) = euclideanLast hn x - f (euclideanInit x) := fun x ↦
    euclideanLast_hypersurfaceGraphPoint hn _ _
  have hlast_symm : ∀ y,
      euclideanLast hn (σ.symm y) = euclideanLast hn y + f (euclideanInit y) := fun y ↦
    euclideanLast_hypersurfaceGraphPoint hn _ _
  have hinit_symm : ∀ y, euclideanInit (σ.symm y) = euclideanInit y := fun y ↦
    euclideanInit_hypersurfaceGraphPoint _ _
  refine ⟨Set.univ, e, σ, isOpen_univ, mem_univ a,
    graphShearChart_source hn f hf.continuous, he_norm,
    contDiffOn_graphShearChart hn hf, contDiffOn_graphShearChart_symm hn hf, ?_, ?_⟩
  · rw [graphShearChart_image_univ hn f hf.continuous, univ_inter]
    ext y
    simp only [mem_image, mem_strictEpigraph_iff hn, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [inner_lastBasisVec hn, hlast_σ]
      linarith
    · intro hy
      refine ⟨σ.symm y, ?_, σ.right_inv (graphShearChart_target hn f hf.continuous ▸ mem_univ y)⟩
      rw [hlast_symm, hinit_symm]
      rw [inner_lastBasisVec hn] at hy
      linarith
  · rw [graphShearChart_image_univ hn f hf.continuous, univ_inter,
      frontier_strictEpigraph_eq_hypersurfaceGraph hn hf.continuous]
    ext y
    simp only [mem_image, mem_hypersurfaceGraph_iff_of_one_le hn, mem_ofPred_eq, mem_univ,
      true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [inner_lastBasisVec hn, hlast_σ, hx, sub_self]
    · intro hy
      refine ⟨σ.symm y, ?_, σ.right_inv (graphShearChart_target hn f hf.continuous ▸ mem_univ y)⟩
      rw [hlast_symm, hinit_symm]
      rw [inner_lastBasisVec hn] at hy
      linarith

/-- For $1 \le n$ and $C^1$ $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$, the open strict hypograph
`strictHypograph hn f` has $C^1$-boundary (`HasC1Boundary`). -/
theorem hasC1Boundary_strictHypograph {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContDiff ℝ 1 f) :
    HasC1Boundary (strictHypograph hn f) := by
  rw [hasC1Boundary_iff]
  intro a _
  let σ := graphShearChart hn f hf.continuous
  let e : EuclideanSpace ℝ (Fin n) :=
    -(hypersurfaceGraphPoint (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_neg, norm_lastBasisVec hn]
  have hinner_e : ∀ y, ⟪e, y⟫ = -euclideanLast hn y := fun y ↦ by
    dsimp [e]
    rw [inner_neg_left, inner_lastBasisVec hn]
  have hlast_σ : ∀ x, euclideanLast hn (σ x) = euclideanLast hn x - f (euclideanInit x) := fun x ↦
    euclideanLast_hypersurfaceGraphPoint hn _ _
  have hlast_symm : ∀ y,
      euclideanLast hn (σ.symm y) = euclideanLast hn y + f (euclideanInit y) := fun y ↦
    euclideanLast_hypersurfaceGraphPoint hn _ _
  have hinit_symm : ∀ y, euclideanInit (σ.symm y) = euclideanInit y := fun y ↦
    euclideanInit_hypersurfaceGraphPoint _ _
  refine ⟨Set.univ, e, σ, isOpen_univ, mem_univ a,
    graphShearChart_source hn f hf.continuous, he_norm,
    contDiffOn_graphShearChart hn hf, contDiffOn_graphShearChart_symm hn hf, ?_, ?_⟩
  · rw [graphShearChart_image_univ hn f hf.continuous, univ_inter]
    ext y
    simp only [mem_image, mem_strictHypograph_iff hn, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hinner_e, hlast_σ]
      linarith
    · intro hy
      refine ⟨σ.symm y, ?_, σ.right_inv (graphShearChart_target hn f hf.continuous ▸ mem_univ y)⟩
      rw [hlast_symm, hinit_symm]
      rw [hinner_e] at hy
      linarith
  · rw [graphShearChart_image_univ hn f hf.continuous, univ_inter,
      frontier_strictHypograph_eq_hypersurfaceGraph hn hf.continuous]
    ext y
    simp only [mem_image, mem_hypersurfaceGraph_iff_of_one_le hn, mem_ofPred_eq, mem_univ,
      true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hinner_e, hlast_σ, hx, sub_self, neg_zero]
    · intro hy
      refine ⟨σ.symm y, ?_, σ.right_inv (graphShearChart_target hn f hf.continuous ▸ mem_univ y)⟩
      rw [hlast_symm, hinit_symm]
      rw [hinner_e] at hy
      linarith

end HypersurfaceGraphs

/-! ### Definition 2.1 sharpness counterexamples in $\mathbb{R}^2$ -/

section DefinitionSharpness

/-- Planar sharpness counterexample for the basepoint-neighborhood convention $a \in U$: the union
$M = \{x \in \mathbb{R}^2 \mid x_1 = 0\} \cup \overline{B}((0, 2), \tfrac{1}{2})$ fails
`IsLocalC1Hypersurface M` (since $(0, 2) \in \mathrm{Int}(M)$ has 0-dimensional normal cone), yet
satisfies the unpointed slice condition (with $a \in U$ omitted) via the single open half-plane
$U = \{x \in \mathbb{R}^2 \mid x_1 < 1\}$ and the identity chart $\sigma = \mathrm{id}|_U$. -/
theorem exists_not_isLocalC1Hypersurface_satisfying_unpointed_slice_fin_two :
    ∃ M : Set (EuclideanSpace ℝ (Fin 2)),
      ¬ IsLocalC1Hypersurface M ∧
      (∀ a ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
        (Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
        IsOpen U ∧ σ.source = U ∧ Module.finrank ℝ Z + 1 = 2 ∧
          ContDiffOn ℝ 1 σ U ∧ ContDiffOn ℝ 1 σ.symm (σ '' U) ∧
          σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin 2))) ∩ (σ '' U)) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let M : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∪ Metric.closedBall p₀ (1 / 2)
  refine ⟨M, ?_, ?_⟩
  · intro hM
    have hp₀M : p₀ ∈ M := Or.inr (Metric.mem_closedBall_self (by norm_num))
    obtain ⟨ν, hν_norm, -, hν_cone⟩ := hM.exists_unit_federerNormalCone hp₀M
    have hM_nhds : M ∈ 𝓝 p₀ := by
      refine Filter.mem_of_superset (Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 2)) ?_
      exact Metric.ball_subset_closedBall.trans subset_union_right
    have htan : tangentConeAt ℝ≥0 M p₀ = Set.univ := tangentConeAt_of_mem_nhds hM_nhds
    have hν_mem : ν ∈ Metric.federerNormalCone M p₀ := by
      rw [hν_cone]
      exact Submodule.mem_span_singleton_self ν
    have hle := Metric.mem_federerNormalCone_iff.mp hν_mem ν (htan ▸ mem_univ ν)
    rw [real_inner_self_eq_norm_sq, hν_norm, one_pow] at hle
    linarith
  · intro _ _
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) | x 1 < 1}
    let hU : IsOpen U :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ e₁)ᗮ
    let σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      (OpenPartialHomeomorph.refl _).restrOpen U hU
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [e₁]
    have he₁_ne : e₁ ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at he₁_norm
      exact zero_ne_one he₁_norm
    have hZ_dim : Module.finrank ℝ Z + 1 = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁)
      rw [finrank_span_singleton he₁_ne, finrank_euclideanSpace_fin] at hsum
      change Module.finrank ℝ (ℝ ∙ e₁)ᗮ + 1 = 2
      omega
    have hZ_mem : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Z ↔ x 1 = 0 := fun x ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₁]
    have hσ_src : σ.source = U := by
      rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.refl_source, univ_inter]
    have hσ_cd : ContDiffOn ℝ 1 σ U :=
      contDiffOn_id.congr fun x _ ↦ rfl
    have hσ_img_U : σ '' U = U := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
    have hσ_symm_cd : ContDiffOn ℝ 1 σ.symm (σ '' U) := by
      rw [hσ_img_U]
      exact contDiffOn_id.congr fun x _ ↦ rfl
    have hσ_img : σ '' (U ∩ M) = (Z : Set (EuclideanSpace ℝ (Fin 2))) ∩ (σ '' U) := by
      rw [hσ_img_U]
      have hUM : U ∩ M = U ∩ (Z : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext x
        simp only [mem_inter_iff, SetLike.mem_coe, hZ_mem, mem_union, mem_ofPred_eq, U, M]
        constructor
        · rintro ⟨hxU, hx0 | hxball⟩
          · exact ⟨hxU, hx0⟩
          · exfalso
            rw [Metric.mem_closedBall, dist_eq_norm] at hxball
            have hcoord : |x 1 - p₀ 1| ≤ ‖x - p₀‖ := by
              simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - p₀) (1 : Fin 2)
            have hp₀1 : p₀ 1 = 2 := by simp [p₀]
            linarith [(abs_le.mp (hcoord.trans hxball)).1]
        · rintro ⟨hxU, hx0⟩
          exact ⟨hxU, Or.inl hx0⟩
      have h_img_UM : σ '' (U ∩ M) = U ∩ M := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
      rw [h_img_UM, hUM, inter_comm]
    exact ⟨U, Z, σ, hU, hσ_src, hZ_dim, hσ_cd, hσ_symm_cd, hσ_img⟩

/-- For the closed unit disk $K = \overline{B}(0, 1) \subseteq \mathbb{R}^2$, the distance-$2$
complement parallel set $\{x \in \mathbb{R}^2 \mid d(x, K^c) = 2\}$ is empty. -/
theorem parallelSet_closedBall_compl_eq_empty_fin_two :
    {x : EuclideanSpace ℝ (Fin 2) |
      Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 2} = ∅ := by
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [u]
  have hle : Metric.infDist x Kᶜ ≤ 3 / 2 := by
    by_cases hinner : 0 ≤ ⟪x, u⟫
    · let y := x + (3 / 2 : ℝ) • u
      have hy_norm_sq : 1 < ‖y‖ ^ 2 := by
        dsimp [y]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by norm_num)]
        nlinarith [sq_nonneg ‖x‖]
      have hy_compl : y ∈ Kᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        nlinarith [norm_nonneg y]
      have hdist : dist x y = 3 / 2 := by
        dsimp [y]
        rw [dist_comm, dist_self_add_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      exact (Metric.infDist_le_dist_of_mem hy_compl).trans_eq hdist
    · let y := x - (3 / 2 : ℝ) • u
      have hy_norm_sq : 1 < ‖y‖ ^ 2 := by
        dsimp [y]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by norm_num)]
        nlinarith [sq_nonneg ‖x‖]
      have hy_compl : y ∈ Kᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        nlinarith [norm_nonneg y]
      have hdist : dist x y = 3 / 2 := by
        dsimp [y]
        rw [dist_comm, dist_self_sub_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      exact (Metric.infDist_le_dist_of_mem hy_compl).trans_eq hdist
  linarith

/-- Sharpness witness for nonemptiness in `IsC1Hypersurface`: the empty parallel
set $\{x \in \mathbb{R}^2 \mid d(x, \overline{B}(0, 1)^c) = 2\}$ satisfies
`IsLocalC1Hypersurface` vacuously while failing `IsC1Hypersurface`. -/
theorem isLocalC1Hypersurface_and_not_isC1Hypersurface_parallelSet_closedBall_fin_two :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 2}
    IsLocalC1Hypersurface S ∧ ¬ IsC1Hypersurface S := by
  dsimp only
  rw [parallelSet_closedBall_compl_eq_empty_fin_two]
  exact ⟨isLocalC1Hypersurface_empty, not_isC1Hypersurface_empty⟩

end DefinitionSharpness

end Papers.arxiv_2604_26764

end
