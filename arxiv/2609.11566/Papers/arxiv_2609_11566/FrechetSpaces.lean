module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanya Li, "Diffeomorphism Invariance of
   the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation",
   arXiv:2609.11566, https://arxiv.org/abs/2609.11566. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.Analysis.Distribution.SmoothMapFrechet
public import PaperLib.Analysis.LocallyConvex.BastianiSmooth
public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Compactness.Paracompact

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Fréchet Spaces and Bastiani Smoothness

Sections 1.1 and 1.2 of Yuanya Li, *"Diffeomorphism Invariance of the Favre-Filtered Compressible
Navier--Stokes System under Spacetime Dilation"* (`arXiv:2609.11566`).

This module establishes the Fréchet-space and Bastiani differential calculus prerequisites used by
the infinite-dimensional manifold framework:
- paracompactness of Fréchet spaces and their open subsets via metrizability;
- equivalence between `IsFrechetSpace ℝ F` and countable seminorm families, together with the
  finite-seminorm boundedness characterization of continuous linear maps;
- the archetypal Fréchet space `SmoothMap Ω (EuclideanSpace ℝ (Fin d))` equipped with its
  compact-open $C^\infty$ seminorm families;
- Bastiani $C^1$ and $C^\infty$ smoothness characterizations, the continuous linear differential
  `frechet_bastianiDerivCLM`, continuity, and the chain rule on open subsets of Fréchet spaces.

## Main declarations

- `paracompactSpace_of_isFrechetSpace`, `paracompactSpace_opens_of_isFrechetSpace`:
  paracompactness from metrizability.
- `isFrechetSpace_iff_countable_seminormFamily`, `continuous_linearMap_iff_seminorm_bound`,
  `continuous_linearMap_iff_frechet_seminorms`: seminorm characterizations of Fréchet spaces and
  continuous linear operators (Definition 1.1).
- `smoothMap_euclidean_isFrechetSpace`, `smoothMap_euclidean_withSeminorms_countable`,
  `smoothMap_euclidean_withSeminorms`, `smoothMap_euclidean_withSeminorms_partialSup`: the
  Fréchet space $C^\infty(\Omega, \R^d)$ (Definition 1.1).
- `contDiffBastianiOn_one_iff`, `contDiffBastianiSmoothOn_iff_all`, `frechet_bastianiDerivCLM`,
  `frechet_contDiffBastianiSmoothOn_continuousOn`, `frechet_contDiffBastianiSmoothOn_comp`,
  `frechet_hasDirectionalDerivAt_comp`: Bastiani $C^1$ and $C^\infty$ calculus (Definition 1.2).

## Source correspondence

- `diffeomorphism_one.tex` (`\label{sec:infdim}`):
  - Definition 1.1: `isFrechetSpace_iff_countable_seminormFamily`,
    `continuous_linearMap_iff_seminorm_bound`, `continuous_linearMap_iff_frechet_seminorms`,
    `smoothMap_euclidean_isFrechetSpace`, `smoothMap_euclidean_withSeminorms_countable`,
    `smoothMap_euclidean_withSeminorms`, `smoothMap_euclidean_withSeminorms_partialSup`.
  - Definition 1.2: `contDiffBastianiOn_one_iff`, `contDiffBastianiSmoothOn_iff_all`,
    `frechet_bastianiDerivCLM`, `frechet_contDiffBastianiSmoothOn_continuousOn`,
    `frechet_contDiffBastianiSmoothOn_comp`, `frechet_hasDirectionalDerivAt_comp`.

## Scope and conventions

- Definition 1.1 (`diffeomorphism_one.tex:82-86`) states the finite-seminorm bound equivalence
  `‖f(v)‖'_m ≤ C max_j ‖v‖_{k_j}` for continuous maps without stating linearity;
  `continuous_linearMap_iff_seminorm_bound` and `continuous_linearMap_iff_frechet_seminorms`
  establish the equivalence for linear maps `T : E →ₗ[ℝ] F` (alongside `continuous_def` for
  arbitrary maps).
-/

@[expose] public section

open Filter LocallyConvex Set TopologicalSpace WithSeminorms
open scoped ContDiff Distributions NNReal Topology

namespace Papers.arxiv_2609_11566

universe u v w

/-! ### Section 1.1: Fréchet spaces and seminorm continuity characterization -/

section FrechetSpaces

/-- Any Fréchet space over `ℝ` is paracompact (via metrizability of its countably generated
uniformity). -/
theorem paracompactSpace_of_isFrechetSpace (F : Type*) [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] : ParacompactSpace F := by
  have : IsCompletelyMetrizableSpace F := hF.isCompletelyMetrizableSpace
  have : PseudoMetrizableSpace F :=
    (inferInstance : TopologicalSpace.MetrizableSpace F).toPseudoMetrizableSpace
  let _ : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  exact Metric.instParacompactSpace

/-- Any open subset of a real Fréchet space is paracompact in the subspace topology. -/
theorem paracompactSpace_opens_of_isFrechetSpace {F : Type*} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [hF : IsFrechetSpace ℝ F] (Ω : Opens F) : ParacompactSpace Ω := by
  have : IsCompletelyMetrizableSpace F := hF.isCompletelyMetrizableSpace
  have : PseudoMetrizableSpace F :=
    (inferInstance : TopologicalSpace.MetrizableSpace F).toPseudoMetrizableSpace
  let _ : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  exact Metric.instParacompactSpace

/-- A complete Hausdorff uniform `ℝ`-vector space is a Fréchet space iff its topology is
generated by a countable family of continuous `ℝ`-seminorms. -/
theorem isFrechetSpace_iff_countable_seminormFamily {F : Type u} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsUniformAddGroup F] [T2Space F] [CompleteSpace F] :
    IsFrechetSpace ℝ F ↔
      ∃ (ι : Type) (_ : Countable ι) (p : SeminormFamily ℝ F ι), WithSeminorms p := by
  constructor
  · intro hF
    obtain ⟨p, -, hp⟩ := hF.exists_monotone_nat
    exact ⟨ℕ, inferInstance, p, hp⟩
  · rintro ⟨ι, _, p, hp⟩
    exact IsFrechetSpace.of_withSeminorms hp

/-- A linear map between locally convex spaces whose topologies are induced by seminorm families
`p` and `q` is continuous iff every target seminorm is bounded by a positive multiple of a finite
supremum of source seminorms. -/
theorem continuous_linearMap_iff_seminorm_bound {E F ι ι' : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {p : SeminormFamily ℝ E ι}
    (hp : WithSeminorms p) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {q : SeminormFamily ℝ F ι'} (hq : WithSeminorms q) (T : E →ₗ[ℝ] F) :
    Continuous T ↔
      ∀ m : ι', ∃ (s : Finset ι) (C : ℝ), 0 < C ∧ ∀ v : E, q m (T v) ≤ C * (s.sup p) v := by
  constructor
  · intro hT m
    have hcont : Continuous ((q m).comp T) := (hq.continuous_seminorm m).comp hT
    obtain ⟨s, C, hCne, hle⟩ := Seminorm.bound_of_continuous hp ((q m).comp T) hcont
    exact ⟨s, (C : ℝ), NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hCne), fun v ↦ hle v⟩
  · intro hbound
    refine WithSeminorms.continuous_of_isBounded hp hq T fun m ↦ ?_
    obtain ⟨s, C, hC, hle⟩ := hbound m
    exact ⟨s, ⟨C, hC.le⟩, fun v ↦ hle v⟩

/-- For any real Fréchet spaces `E` and `F`, there exist countable seminorm sequences `p` on `E`
and `q` on `F` generating their topologies such that continuity of any linear map `T : E →ₗ[ℝ] F`
is equivalent to finite-seminorm boundedness. -/
theorem continuous_linearMap_iff_frechet_seminorms (E F : Type*)
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F] :
    ∃ (p : ℕ → Seminorm ℝ E) (q : ℕ → Seminorm ℝ F),
      WithSeminorms p ∧ WithSeminorms q ∧
      ∀ T : E →ₗ[ℝ] F, Continuous T ↔
        ∀ m : ℕ, ∃ (s : Finset ℕ) (C : ℝ), 0 < C ∧ ∀ v : E, q m (T v) ≤ C * (s.sup p) v := by
  obtain ⟨p, -, hp⟩ := hE.exists_monotone_nat
  obtain ⟨q, -, hq⟩ := hF.exists_monotone_nat
  exact ⟨p, q, hp, hq, fun T ↦ continuous_linearMap_iff_seminorm_bound hp hq T⟩

/-- For an open subset `Ω` of `ℝⁿ`, the space `SmoothMap Ω (EuclideanSpace ℝ (Fin d))` is a
real Fréchet space. -/
theorem smoothMap_euclidean_isFrechetSpace (n d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsFrechetSpace ℝ (SmoothMap Ω (EuclideanSpace ℝ (Fin d))) :=
  inferInstance

/-- The Fréchet topology on `SmoothMap Ω (EuclideanSpace ℝ (Fin d))` is generated by the
countable compact-open `C^∞` seminorm family `SmoothMap.countableSeminormFamily`. -/
theorem smoothMap_euclidean_withSeminorms_countable (n d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    WithSeminorms (SmoothMap.countableSeminormFamily ℝ Ω (EuclideanSpace ℝ (Fin d))) :=
  SmoothMap.withSeminorms_countableSeminormFamily ℝ Ω (EuclideanSpace ℝ (Fin d))

/-- The Fréchet topology on `SmoothMap Ω (EuclideanSpace ℝ (Fin d))` is generated by the full
compact-open `C^∞` seminorm family `SmoothMap.seminormFamily` indexed by `Compacts Ω × ℕ`. -/
theorem smoothMap_euclidean_withSeminorms (n d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    WithSeminorms (SmoothMap.seminormFamily ℝ Ω (EuclideanSpace ℝ (Fin d))) :=
  SmoothMap.withSeminorms_seminormFamily ℝ

/-- The finite-order compact-open supremum seminorms
`‖f‖_{K, k} = sup_{j ≤ k} sup_{x ∈ K} ‖D^j f(x)‖` generate the same Fréchet topology on
`SmoothMap Ω (EuclideanSpace ℝ (Fin d))`. -/
theorem smoothMap_euclidean_withSeminorms_partialSup (n d : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    WithSeminorms (fun p : Compacts Ω × ℕ ↦
      (Finset.Iic p.2).sup (fun j ↦ SmoothMap.seminorm ℝ p.1 j :
        ℕ → Seminorm ℝ (SmoothMap Ω (EuclideanSpace ℝ (Fin d))))) := by
  classical
  let q : Compacts Ω × ℕ → Seminorm ℝ (SmoothMap Ω (EuclideanSpace ℝ (Fin d))) :=
    fun p ↦ (Finset.Iic p.2).sup (fun j ↦ SmoothMap.seminorm ℝ p.1 j)
  change WithSeminorms q
  refine (smoothMap_euclidean_withSeminorms n d Ω).congr (q := q) ?_ ?_
  · rintro ⟨K, k⟩
    refine ⟨(Finset.Iic k).image (fun j ↦ (K, j)), 1, fun f ↦ ?_⟩
    rw [one_smul, Seminorm.comp_apply, LinearMap.id_apply]
    refine Seminorm.le_def.mp (Finset.sup_le fun j hj ↦ ?_) f
    rw [← SmoothMap.seminormFamily_apply]
    exact Finset.le_sup (Finset.mem_image_of_mem (fun j ↦ (K, j)) hj)
  · rintro ⟨K, k⟩
    refine ⟨{(K, k)}, 1, fun f ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
      SmoothMap.seminormFamily_apply]
    exact Seminorm.le_def.mp (Finset.le_sup (Finset.mem_Iic.mpr le_rfl)) f

end FrechetSpaces

/-! ### Section 1.2: Bastiani smooth maps between Fréchet spaces -/

section BastianiOnFrechet

variable {F G H : Type*}
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup G] [Module ℝ G] [UniformSpace G]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H]

/-- Characterization of Bastiani $C^1$ smoothness on `U` via existence of directional derivatives
and joint continuity of `(v, w) ↦ directionalDeriv f v w` on `U ×ˢ Set.univ`. -/
theorem contDiffBastianiOn_one_iff (f : F → G) (U : Set F) :
    ContDiffBastianiOn 1 f U ↔
      (∀ v ∈ U, ∀ w : F, ∃ y : G, HasDirectionalDerivAt f y v w) ∧
        ContinuousOn (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
  Iff.rfl

/-- Characterization of Bastiani $C^\infty$ smoothness as Bastiani $C^k$ smoothness for every
`k : ℕ`. -/
theorem contDiffBastianiSmoothOn_iff_all (f : F → G) (U : Set F) :
    ContDiffBastianiSmoothOn f U ↔ ∀ k : ℕ, ContDiffBastianiOn k f U :=
  contDiffBastianiSmoothOn_iff

/-- Continuous `ℝ`-linear differential `Df(v) : F →L[ℝ] G` of a Bastiani smooth map on an open
subset `U` of a Fréchet space `F` into a Fréchet space `G`. -/
noncomputable def frechet_bastianiDerivCLM [hF : IsFrechetSpace ℝ F] [hG : IsFrechetSpace ℝ G]
    {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U)
    {v : F} (hv : v ∈ U) : F →L[ℝ] G :=
  have := hF.isUniformAddGroup
  have := hG.isUniformAddGroup
  have := hG.t2Space
  bastianiDerivCLM (hf 1) hU hv

@[simp]
theorem frechet_bastianiDerivCLM_apply [hF : IsFrechetSpace ℝ F] [hG : IsFrechetSpace ℝ G]
    {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U)
    {v : F} (hv : v ∈ U) (w : F) :
    frechet_bastianiDerivCLM hf hU hv w = directionalDeriv f v w :=
  rfl

/-- Every Bastiani smooth map on an open subset of a Fréchet space into a Fréchet space is
continuous on `U`. -/
theorem frechet_contDiffBastianiSmoothOn_continuousOn [hF : IsFrechetSpace ℝ F]
    [hG : IsFrechetSpace ℝ G] {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U)
    (hU : IsOpen U) : ContinuousOn f U :=
  have := hF.isUniformAddGroup
  have := hG.isUniformAddGroup
  have := hG.t2Space
  hf.continuousOn hU

/-- Composition of Bastiani smooth maps on open subsets of Fréchet spaces is Bastiani smooth. -/
theorem frechet_contDiffBastianiSmoothOn_comp [hF : IsFrechetSpace ℝ F] [hG : IsFrechetSpace ℝ G]
    [hH : IsFrechetSpace ℝ H] {g : G → H} {f : F → G} {V : Set G} {U : Set F}
    (hg : ContDiffBastianiSmoothOn g V) (hf : ContDiffBastianiSmoothOn f U)
    (hV : IsOpen V) (hU : IsOpen U) (hmaps : MapsTo f U V) :
    ContDiffBastianiSmoothOn (g ∘ f) U :=
  have := hF.isUniformAddGroup
  have := hG.isUniformAddGroup
  have := hG.t2Space
  have := hH.isUniformAddGroup
  have := hH.t2Space
  hg.comp hf hV hU hmaps

omit [UniformSpace F] in
/-- Chain rule for directional derivatives of maps between Fréchet spaces. -/
theorem frechet_hasDirectionalDerivAt_comp [hG : IsFrechetSpace ℝ G] [hH : IsFrechetSpace ℝ H]
    {g : G → H} {V : Set G} {f : F → G} {y : G} {x v : F}
    (hg : ContDiffBastianiOn 1 g V) (hV : IsOpen V)
    (hf : HasDirectionalDerivAt f y x v) (hfx : f x ∈ V) :
    HasDirectionalDerivAt (g ∘ f) (directionalDeriv g (f x) y) x v :=
  have := hG.isUniformAddGroup
  have := hH.isUniformAddGroup
  have := hH.t2Space
  hf.comp hg hV hfx

/-- Pointwise multiplication of two Bastiani smooth `SmoothMap Ω ℝ`-valued maps on an open subset
of a Fréchet space is Bastiani smooth. -/
theorem smoothMap_mul_contDiffBastianiSmoothOn [hF : IsFrechetSpace ℝ F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
    {f₁ f₂ : F → SmoothMap Ω ℝ} {U : Set F}
    (hf₁ : ContDiffBastianiSmoothOn f₁ U) (hf₂ : ContDiffBastianiSmoothOn f₂ U)
    (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ f₁ x * f₂ x) U := by
  have := hF.isUniformAddGroup
  exact hf₁.bilinear (LinearMap.mul ℝ (SmoothMap Ω ℝ)) continuous_mul hf₂ hU

end BastianiOnFrechet

end Papers.arxiv_2609_11566
