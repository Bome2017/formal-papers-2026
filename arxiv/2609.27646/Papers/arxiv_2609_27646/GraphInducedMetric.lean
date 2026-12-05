module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.GraphFlatness
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Intrinsic Riemannian Metric and Curvature Bridge for Graph Hypersurfaces

Intrinsic Riemannian geometry bridge for Section 4 of
Chen–Deshmukh–Turki–Vîlcu–Vîlcu (*A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions*, `arXiv:2609.27646`), connecting
the Gauss-equation form `Papers.arxiv_2609_27646.graphRiemannCurvature` and flatness predicate
`Papers.arxiv_2609_27646.IsFlatGraphOn` to the induced Riemannian metric and Levi-Civita
curvature tensors on `TauCeti.WithMetric`.

## Main declarations
- `Papers.arxiv_2609_27646.graphInducedMetric`,
  `Papers.arxiv_2609_27646.graphInducedMetric_inner`,
  `Papers.arxiv_2609_27646.graphInducedMetric_inner_single`,
  `Papers.arxiv_2609_27646.instT2SpaceWithMetricGraphInducedMetric`.
- `Papers.arxiv_2609_27646.riemannCurvatureTensor_withMetric_graphInducedMetric_eq`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_iff_riemannCurvatureTensor_eq_zero`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_iff_curvatureTensor_eq_zero`.

## Source correspondence
- `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
  (Section 4, lines 644–726): intrinsic metric `g_{ij} = δ_{ij} + Z_i Z_j`,
  Gauss equation, and vanishing of the intrinsic Riemann curvature tensor.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_27646

open Bundle FiberBundle Function InnerProductSpace Manifold Matrix TopologicalSpace
open scoped ContDiff Gradient Manifold RealInnerProductSpace Topology

private noncomputable def graphBaseInclusionCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

private lemma graphImmersion_eq_base_add_last {n : ℕ} (Z : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.graphImmersion Z x =
      graphBaseInclusionCLM n x + Z x • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [graphBaseInclusionCLM, Fin.castSucc_ne_last]
  · simp [graphBaseInclusionCLM, Pi.single_apply, Fin.castSucc_inj, Fin.castSucc_ne_last]

private lemma contMDiff_graphImmersion_opens {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (∞ + 1)
      (fun p : U ↦ TauCeti.graphImmersion Z p.1) := by
  have hZ' : ContDiffOn ℝ ∞ (TauCeti.graphImmersion Z) U := by
    have hfun : TauCeti.graphImmersion Z =
        fun x ↦ graphBaseInclusionCLM n x + Z x • EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
      funext (graphImmersion_eq_base_add_last Z)
    rw [hfun]
    exact (graphBaseInclusionCLM n).contDiff.contDiffOn.add (hZ.smul contDiffOn_const)
  have hm : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (TauCeti.graphImmersion Z) U :=
    (contMDiffOn_iff_contDiffOn (s := (U : Set (EuclideanSpace ℝ (Fin n))))).mpr hZ'
  have hcomp : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun p : U ↦ TauCeti.graphImmersion Z p.1) :=
    hm.comp_contMDiff contMDiff_subtype_val (fun p ↦ p.2)
  simpa using hcomp

private lemma differentiableAt_of_contDiffOn_opens {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} (hZ : ContDiffOn ℝ ∞ Z U) (p : U) :
    DifferentiableAt ℝ Z p.1 :=
  ((hZ.contDiffAt (U.isOpen.mem_nhds p.2)).of_le (by simp)).differentiableAt one_ne_zero

private lemma mvfderiv_graphImmersion_opens_apply {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U)
    (p : U) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : U ↦ TauCeti.graphImmersion Z q.1) p v =
      fderiv ℝ (TauCeti.graphImmersion Z) p.1 v := by
  have hdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (TauCeti.graphImmersion Z) p.1 := by
    have hfun : TauCeti.graphImmersion Z =
        fun x ↦ graphBaseInclusionCLM n x + Z x • EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
      funext (graphImmersion_eq_base_add_last Z)
    have hd : DifferentiableAt ℝ (TauCeti.graphImmersion Z) p.1 := by
      rw [hfun]
      exact (graphBaseInclusionCLM n).differentiableAt.add
        ((differentiableAt_of_contDiffOn_opens hZ p).smul_const _)
    exact hd.mdifferentiableAt
  rw [mvfderiv_apply_eq_mfderiv_apply,
    show (fun q : U ↦ TauCeti.graphImmersion Z q.1) =
      TauCeti.graphImmersion Z ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin n)) from rfl,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (x := p) v]
  have hv_eq : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v) = v :=
    (NormedSpace.fromTangentSpace_apply _ _).trans
      (TauCeti.Manifold.tangentSpaceOpenEquiv_apply p v)
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (TauCeti.graphImmersion Z) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v) =
      fderiv ℝ (TauCeti.graphImmersion Z) p.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v)) :=
    (mvfderiv_apply_eq_mfderiv_apply (TauCeti.graphImmersion Z) p.1 _).symm.trans
      (TauCeti.mvfderiv_eq_fderiv_apply (TauCeti.graphImmersion Z) p.1 _)
  have h2 : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (TauCeti.graphImmersion Z) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v) =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (TauCeti.graphImmersion Z) p.1 v := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact h2.symm.trans (h1.trans (congrArg (fderiv ℝ (TauCeti.graphImmersion Z) p.1) hv_eq))

private lemma injective_mvfderiv_graphImmersion_opens {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U) (p : U) :
    Function.Injective (mvfderiv (𝓡 n) (fun q : U ↦ TauCeti.graphImmersion Z q.1) p) := by
  intro v w hvw
  rw [mvfderiv_graphImmersion_opens_apply U Z hZ p v,
    mvfderiv_graphImmersion_opens_apply U Z hZ p w] at hvw
  exact TauCeti.injective_fderiv_graphImmersion (differentiableAt_of_contDiffOn_opens hZ p) hvw

/-- The smooth Riemannian metric on an open subset `U ⊆ ℝⁿ` induced by the graphical immersion
`TauCeti.graphImmersion Z : ℝⁿ → ℝ^{n+1}` for a smooth height function `Z ∈ C^∞(U)`. -/
noncomputable def graphInducedMetric {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U) :
    Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : U ↦ TangentSpace (𝓡 n) p) :=
  TauCeti.inducedRiemannianMetric (fun p : U ↦ TauCeti.graphImmersion Z p.1)
    (contMDiff_graphImmersion_opens U Z hZ)
    (injective_mvfderiv_graphImmersion_opens U Z hZ)

/-- Evaluation of `Papers.arxiv_2609_27646.graphInducedMetric`: at `p : U`, the induced inner
product of `v, w` equals `⟪v, w⟫_ℝ + (DZ(p)(v)) (DZ(p)(w))`. -/
theorem graphInducedMetric_inner {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U)
    (p : U) (v w : TangentSpace (𝓡 n) p) :
    (graphInducedMetric U Z hZ).inner p v w =
      ⟪NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v),
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p w)⟫_ℝ +
        fderiv ℝ Z p.1 v * fderiv ℝ Z p.1 w := by
  rw [graphInducedMetric, TauCeti.inducedRiemannianMetric_inner,
    mvfderiv_graphImmersion_opens_apply U Z hZ p v,
    mvfderiv_graphImmersion_opens_apply U Z hZ p w]
  have hvE : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v) = v :=
    (NormedSpace.fromTangentSpace_apply _ _).trans
      (TauCeti.Manifold.tangentSpaceOpenEquiv_apply p v)
  have hwE : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p w) = w :=
    (NormedSpace.fromTangentSpace_apply _ _).trans
      (TauCeti.Manifold.tangentSpaceOpenEquiv_apply p w)
  have h1 : fderiv ℝ (TauCeti.graphImmersion Z) p.1 v =
      fderiv ℝ (TauCeti.graphImmersion Z) p.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v)) :=
    congrArg (fderiv ℝ (TauCeti.graphImmersion Z) p.1) hvE.symm
  have h2 : fderiv ℝ (TauCeti.graphImmersion Z) p.1 w =
      fderiv ℝ (TauCeti.graphImmersion Z) p.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p w)) :=
    congrArg (fderiv ℝ (TauCeti.graphImmersion Z) p.1) hwE.symm
  have h3 : fderiv ℝ Z p.1 v = fderiv ℝ Z p.1
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p v)) :=
    congrArg (fderiv ℝ Z p.1) hvE.symm
  have h4 : fderiv ℝ Z p.1 w = fderiv ℝ Z p.1
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p w)) :=
    congrArg (fderiv ℝ Z p.1) hwE.symm
  rw [h1, h2, h3, h4]
  exact TauCeti.inner_fderiv_graphImmersion (differentiableAt_of_contDiffOn_opens hZ p) _ _

/-- On standard basis vectors `eᵢ, eⱼ`, `Papers.arxiv_2609_27646.graphInducedMetric`
reproduces the graphical first fundamental form matrix `TauCeti.graphMetricMatrix (∇ Z p.1)`. -/
theorem graphInducedMetric_inner_single {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U)
    (p : U) (i j : Fin n) :
    (graphInducedMetric U Z hZ).inner p
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (EuclideanSpace.single i (1 : ℝ))))
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (EuclideanSpace.single j (1 : ℝ)))) =
      TauCeti.graphMetricMatrix (∇ Z p.1) i j := by
  let ei : TangentSpace (𝓡 n) p :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (EuclideanSpace.single i (1 : ℝ)))
  let ej : TangentSpace (𝓡 n) p :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (EuclideanSpace.single j (1 : ℝ)))
  have h := graphInducedMetric_inner U Z hZ p ei ej
  have hei_eq : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p ei) =
      EuclideanSpace.single i (1 : ℝ) := by
    simp only [ei, ContinuousLinearEquiv.apply_symm_apply]
  have hej_eq : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p ej) =
      EuclideanSpace.single j (1 : ℝ) := by
    simp only [ej, ContinuousLinearEquiv.apply_symm_apply]
  have hei : (ei : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single i (1 : ℝ) := by
    rw [← hei_eq, NormedSpace.fromTangentSpace_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  have hej : (ej : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single j (1 : ℝ) := by
    rw [← hej_eq, NormedSpace.fromTangentSpace_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rw [hei_eq, hej_eq] at h
  have hf_eq : fderiv ℝ Z p.1 ei * fderiv ℝ Z p.1 ej =
      fderiv ℝ Z p.1 (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ Z p.1 (EuclideanSpace.single j (1 : ℝ)) := by
    rw [hei, hej]
  rw [hf_eq, EuclideanSpace.inner_single_left,
    ← TauCeti.gradient_euclidean_apply, ← TauCeti.gradient_euclidean_apply] at h
  rw [TauCeti.graphMetricMatrix_apply]
  simpa [ei, ej, Pi.single_apply, eq_comm] using h

/-- `TauCeti.WithMetric (graphInducedMetric U Z hZ)` is Hausdorff (`T2Space`), inheriting separation
from the open subset `U ⊆ ℝⁿ`. -/
instance instT2SpaceWithMetricGraphInducedMetric {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U) :
    T2Space (TauCeti.WithMetric (graphInducedMetric U Z hZ)) :=
  (TauCeti.WithMetric.homeomorph (graphInducedMetric U Z hZ)).isEmbedding.t2Space

private lemma manifoldSecondFundamentalForm_withMetric_graphImmersion {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U)
    (x : TauCeti.WithMetric (graphInducedMetric U Z hZ))
    (a b : TangentSpace (𝓡 n) x) :
    CovariantDerivative.manifoldSecondFundamentalForm (𝓡 n)
        (fun y : TauCeti.WithMetric (graphInducedMetric U Z hZ) ↦
          TauCeti.graphImmersion Z y.ofWithMetric.1)
        x a b =
      TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x.ofWithMetric.1 a b := by
  let g := graphInducedMetric U Z hZ
  let fU : U → EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦ TauCeti.graphImmersion Z p.1
  let Φ : TauCeti.WithMetric g → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ TauCeti.graphImmersion Z y.ofWithMetric.1
  have hΦ_eq : Φ = fU ∘ TauCeti.WithMetric.ofWithMetric := rfl
  have hfU_cont : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ fU := by
    simpa using contMDiff_graphImmersion_opens U Z hZ
  have hΦ_cont : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ Φ :=
    hfU_cont.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g))
  have hΦ_2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 Φ x :=
    (hΦ_cont x).of_le (by simp)
  have hΦ_1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 Φ x :=
    (hΦ_cont x).of_le (by simp)
  have hg_iso : ∀ y (v w : TangentSpace (𝓡 n) y),
      ⟪v, w⟫ = ⟪mvfderiv (𝓡 n) Φ y v, mvfderiv (𝓡 n) Φ y w⟫ := by
    intro y v w
    rw [TauCeti.WithMetric.inner_def, hΦ_eq,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    exact TauCeti.inducedRiemannianMetric_inner fU (contMDiff_graphImmersion_opens U Z hZ)
      (injective_mvfderiv_graphImmersion_opens U Z hZ) y.ofWithMetric _ _
  have hmvf_Φ (v : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) Φ x v = fderiv ℝ (TauCeti.graphImmersion Z) x.ofWithMetric.1 v := by
    rw [hΦ_eq, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact mvfderiv_graphImmersion_opens_apply U Z hZ x.ofWithMetric v
  have hrange : (mvfderiv (𝓡 n) Φ x).range =
      (fderiv ℝ (TauCeti.graphImmersion Z) x.ofWithMetric.1).range := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, (hmvf_Φ v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, hmvf_Φ v⟩
  let Y : Π y : TauCeti.WithMetric g, TangentSpace (𝓡 n) y :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b
  have hY := mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) b (x := x)
  have hYb : Y x = b := extend_apply_self (EuclideanSpace ℝ (Fin n)) b
  have hmem : CovariantDerivative.manifoldSecondFundamentalForm (𝓡 n) Φ x a b ∈
      (fderiv ℝ (TauCeti.graphImmersion Z) x.ofWithMetric.1).rangeᗮ := by
    rw [← hrange]
    exact CovariantDerivative.manifoldSecondFundamentalForm_mem_orthogonal hΦ_2 hg_iso a b
  have hproj_lhs : (fderiv ℝ (TauCeti.graphImmersion Z) x.ofWithMetric.1).rangeᗮ.starProjection
      (CovariantDerivative.manifoldSecondFundamentalForm (𝓡 n) Φ x a b) =
      CovariantDerivative.manifoldSecondFundamentalForm (𝓡 n) Φ x a b :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hform := CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt
    hΦ_2 a (Y := Y) hY
  rw [hYb] at hform
  have hproj_conn : (fderiv ℝ (TauCeti.graphImmersion Z) x.ofWithMetric.1).rangeᗮ.starProjection
      (mvfderiv (𝓡 n) Φ x (CovariantDerivative.leviCivitaConnection (𝓡 n)
        (TauCeti.WithMetric g) Y x a)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    refine Submodule.le_orthogonal_orthogonal _ ?_
    rw [← hrange]
    exact LinearMap.mem_range_self _ _
  have hev_chart : (fun z : EuclideanSpace ℝ (Fin n) ↦
      Φ ((extChartAt (𝓡 n) x).symm z)) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)]
      TauCeti.graphImmersion Z := by
    have hUmem : (U : Set (EuclideanSpace ℝ (Fin n))) ∈ 𝓝 (extChartAt (𝓡 n) x x) := by
      rw [TauCeti.WithMetric.extChartAt_apply]
      have hpt : extChartAt (𝓡 n) x.ofWithMetric x.ofWithMetric = x.ofWithMetric.1 := by
        simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
      rw [hpt]
      exact U.isOpen.mem_nhds x.ofWithMetric.2
    filter_upwards [hUmem] with z hz
    have hzt : z ∈ (extChartAt (𝓡 n) x.ofWithMetric).target := by
      rwa [TopologicalSpace.Opens.extChartAt_opens_target]
    have hcoe : ((extChartAt (𝓡 n) x.ofWithMetric).symm z : EuclideanSpace ℝ (Fin n)) = z := by
      rw [TopologicalSpace.Opens.coe_extChartAt_symm_apply U x.ofWithMetric hzt]
      simp [extChartAt]
    simp only [Φ, TauCeti.WithMetric.extChartAt_symm_apply, hcoe]
  have hev_fderiv : (fun z : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (Φ ∘ (extChartAt (𝓡 n) x).symm) z b) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)]
      fun z ↦ fderiv ℝ (TauCeti.graphImmersion Z) z b := by
    filter_upwards [hev_chart.eventuallyEq_nhds] with z hz
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) ↦ L b)
      (Filter.EventuallyEq.fderiv_eq hz)
  have hev_mvf : (fun y : TauCeti.WithMetric g ↦ mvfderiv (𝓡 n) Φ y (Y y)) =ᶠ[𝓝 x]
      (fun z : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (TauCeti.graphImmersion Z) z b) ∘
        extChartAt (𝓡 n) x := by
    have h1 := TauCeti.Manifold.mvfderiv_extend_eventuallyEq hΦ_1 b
    have h2 : ((fun z ↦ fderiv ℝ (Φ ∘ (extChartAt (𝓡 n) x).symm) z b) ∘ extChartAt (𝓡 n) x) =ᶠ[𝓝 x]
        (fun z ↦ fderiv ℝ (TauCeti.graphImmersion Z) z b) ∘ extChartAt (𝓡 n) x :=
      (continuousAt_extChartAt x).eventually hev_fderiv
    exact h1.trans h2
  have hZ_2 : ContDiffAt ℝ 2 Z x.ofWithMetric.1 :=
    (hZ.contDiffAt (U.isOpen.mem_nhds x.ofWithMetric.2)).of_le (by simp)
  have hG_2 : ContDiffAt ℝ 2 (TauCeti.graphImmersion Z) x.ofWithMetric.1 := by
    have hfun : TauCeti.graphImmersion Z =
        fun z ↦ graphBaseInclusionCLM n z + Z z • EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
      funext (graphImmersion_eq_base_add_last Z)
    rw [hfun]
    exact (graphBaseInclusionCLM n).contDiff.contDiffAt.add (hZ_2.smul contDiffAt_const)
  have hG_fd_diff : DifferentiableAt ℝ (fderiv ℝ (TauCeti.graphImmersion Z)) x.ofWithMetric.1 :=
    (hG_2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hGb_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (TauCeti.graphImmersion Z) z b)
      (extChartAt (𝓡 n) x x) := by
    have hpt : extChartAt (𝓡 n) x x = x.ofWithMetric.1 := by
      rw [TauCeti.WithMetric.extChartAt_apply]
      simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
    rw [hpt]
    exact hG_fd_diff.clm_apply (differentiableAt_const b)
  have h_deriv_eq : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) Φ y (Y y)) x a =
      fderiv ℝ (fderiv ℝ (TauCeti.graphImmersion Z)) x.ofWithMetric.1 a b := by
    rw [hev_mvf.mvfderiv_eq,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hGb_diff
        (mdifferentiableAt_extChartAt (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)) a]
    have hpt : extChartAt (𝓡 n) x x = x.ofWithMetric.1 := by
      rw [TauCeti.WithMetric.extChartAt_apply]
      simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
    have hchart : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x a = (a : EuclideanSpace ℝ (Fin n)) :=
      TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl a
    have h_clm : fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.graphImmersion Z) z b) x.ofWithMetric.1 =
        (fderiv ℝ (fderiv ℝ (TauCeti.graphImmersion Z)) x.ofWithMetric.1).flip b :=
      (hG_2.hasFDerivAt_fderiv_apply le_rfl b).fderiv
    rw [hchart, hpt, h_clm]
    rfl
  rw [← hproj_lhs, hform, map_sub, hproj_conn, sub_zero, h_deriv_eq]
  exact (TauCeti.secondFundamentalForm_apply (TauCeti.graphImmersion Z) x.ofWithMetric.1 a b).symm

/-- **Intrinsic-extrinsic Riemann curvature bridge**: on `M := TauCeti.WithMetric
(graphInducedMetric U Z hZ)`, the metric-lowered Riemann curvature tensor of the intrinsic
Levi-Civita connection agrees at every point `x : M` with
`Papers.arxiv_2609_27646.graphRiemannCurvature`. -/
theorem riemannCurvatureTensor_withMetric_graphInducedMetric_eq {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U)
    (x : TauCeti.WithMetric (graphInducedMetric U Z hZ))
    (u v w z : TangentSpace (𝓡 n) x) :
    (CovariantDerivative.leviCivitaConnection (𝓡 n)
        (TauCeti.WithMetric (graphInducedMetric U Z hZ))).riemannCurvatureTensor x u v w z =
      graphRiemannCurvature Z x.ofWithMetric.1 u v w z := by
  let g := graphInducedMetric U Z hZ
  let fU : U → EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦ TauCeti.graphImmersion Z p.1
  let Φ : TauCeti.WithMetric g → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ TauCeti.graphImmersion Z y.ofWithMetric.1
  have hfU_cont : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ fU := by
    simpa using contMDiff_graphImmersion_opens U Z hZ
  have hΦ_cont : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ Φ :=
    hfU_cont.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g))
  have hg_iso : ∀ y (a b : TangentSpace (𝓡 n) y),
      ⟪a, b⟫ = ⟪mvfderiv (𝓡 n) Φ y a, mvfderiv (𝓡 n) Φ y b⟫ := by
    intro y a b
    rw [TauCeti.WithMetric.inner_def,
      show Φ = fU ∘ TauCeti.WithMetric.ofWithMetric from rfl,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    exact TauCeti.inducedRiemannianMetric_inner fU (contMDiff_graphImmersion_opens U Z hZ)
      (injective_mvfderiv_graphImmersion_opens U Z hZ) y.ofWithMetric _ _
  rw [CovariantDerivative.riemannCurvatureTensor_eq_gauss hΦ_cont hg_iso x u v w z,
    manifoldSecondFundamentalForm_withMetric_graphImmersion U Z hZ x u z,
    manifoldSecondFundamentalForm_withMetric_graphImmersion U Z hZ x v w,
    manifoldSecondFundamentalForm_withMetric_graphImmersion U Z hZ x u w,
    manifoldSecondFundamentalForm_withMetric_graphImmersion U Z hZ x v z]
  exact (graphRiemannCurvature_apply Z x.ofWithMetric.1 u v w z).symm

/-- For a smooth height function `Z ∈ C^∞(U)` on an open set `U : Opens ℝⁿ`,
`Papers.arxiv_2609_27646.IsFlatGraphOn U Z` holds if and only if the intrinsic `(0, 4)` Riemann
curvature tensor of the Levi-Civita connection on
`TauCeti.WithMetric (graphInducedMetric U Z hZ)` vanishes everywhere. -/
theorem isFlatGraphOn_iff_riemannCurvatureTensor_eq_zero {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U) :
    IsFlatGraphOn (U : Set (EuclideanSpace ℝ (Fin n))) Z ↔
      ∀ x : TauCeti.WithMetric (graphInducedMetric U Z hZ),
        (CovariantDerivative.leviCivitaConnection (𝓡 n)
          (TauCeti.WithMetric (graphInducedMetric U Z hZ))).riemannCurvatureTensor x = 0 := by
  rw [isFlatGraphOn_iff]
  constructor
  · intro hflat x
    ext u v w z
    rw [riemannCurvatureTensor_withMetric_graphInducedMetric_eq U Z hZ x u v w z]
    exact hflat x.ofWithMetric.1 x.ofWithMetric.2 u v w z
  · intro hrm x hx u v w z
    have hpt : ∀ p : TauCeti.WithMetric (graphInducedMetric U Z hZ), p.ofWithMetric.1 = x →
        graphRiemannCurvature Z x u v w z = 0 := by
      intro p hp_eq
      have hr := riemannCurvatureTensor_withMetric_graphInducedMetric_eq U Z hZ p u v w z
      rw [hrm p] at hr
      simp only [hp_eq] at hr
      exact hr.symm
    exact hpt (TauCeti.WithMetric.toWithMetric (graphInducedMetric U Z hZ) ⟨x, hx⟩) rfl

private lemma riemannCurvatureTensor_eq_zero_iff_curvatureTensor_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x = 0 ↔
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x = 0 := by
  constructor
  · intro hrm
    ext u v w
    refine ext_inner_right ℝ fun z ↦ ?_
    have hrm_eval := LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hrm u) v) w) z
    rw [CovariantDerivative.riemannCurvatureTensor_apply] at hrm_eval
    simpa only [LinearMap.zero_apply, inner_zero_left] using hrm_eval
  · intro hcurv
    ext u v w z
    rw [CovariantDerivative.riemannCurvatureTensor_apply, hcurv]
    simp

/-- For a smooth height function `Z ∈ C^∞(U)` on an open set `U : Opens ℝⁿ`,
`Papers.arxiv_2609_27646.IsFlatGraphOn U Z` holds if and only if the intrinsic `(1, 3)` curvature
tensor of the Levi-Civita connection on `TauCeti.WithMetric (graphInducedMetric U Z hZ)` vanishes
everywhere. -/
theorem isFlatGraphOn_iff_curvatureTensor_eq_zero {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) (hZ : ContDiffOn ℝ ∞ Z U) :
    IsFlatGraphOn (U : Set (EuclideanSpace ℝ (Fin n))) Z ↔
      ∀ x : TauCeti.WithMetric (graphInducedMetric U Z hZ),
        (CovariantDerivative.leviCivitaConnection (𝓡 n)
          (TauCeti.WithMetric (graphInducedMetric U Z hZ))).curvatureTensor x = 0 := by
  rw [isFlatGraphOn_iff_riemannCurvatureTensor_eq_zero U Z hZ]
  exact forall_congr' fun x ↦ riemannCurvatureTensor_eq_zero_iff_curvatureTensor_eq_zero x

end Papers.arxiv_2609_27646
