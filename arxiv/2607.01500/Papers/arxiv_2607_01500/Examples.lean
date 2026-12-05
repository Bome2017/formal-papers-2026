module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Chun-Kit Lai,
   Kailing Lai, Jinjun Li, "Spectrality of factors of product spectral measures",
   arXiv:2607.01500v1, https://arxiv.org/abs/2607.01500v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice
public import Papers.arxiv_2607_01500.Factors

import Mathlib.NumberTheory.Real.Irrational

/-!
# Examples of Product Spectrality and Rank-One Lattice Fourier Zeros

Section 4 of `arXiv:2607.01500` (*"Spectrality of factors of product spectral measures"* by Mihail
N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li), formalized in Lean with standard
axioms:

1. **Parallelepiped remark** (`parallelepipedSet`,
   `isFiniteSpectralMeasure_prodMeasure_restrict_parallelepiped_iff`,
   `isSpectralSet_prodSet_parallelepiped_iff`): for any invertible continuous linear map
   $L : \mathbb{R}^d \simeq_L \mathbb{R}^d$ and parallelepiped $P = L([0, 1]^d)$,
   $\mathrm{vol}|_P \times \nu$ is a finite spectral measure if and only if $\nu$ is a finite
   spectral measure (and $P \times \Omega$ is a spectral set if and only if $\Omega$ is a spectral
   set).
2. **Three-interval fundamental domain** (`threeIntervalSet`,
   `isAddFundamentalDomain_threeIntervalSet`, `fourierZeroSet_restrict_threeIntervalSet`,
   `isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff`,
   `isSpectralSet_prodSet_threeIntervalSet_iff`): the disconnected union
   $\Omega = [0, \frac{1}{3}] \cup [\frac{5}{3}, 2] \cup [\frac{7}{3}, \frac{8}{3}] \subset
   \mathbb{R}^1$ is a fundamental domain for $\mathbb{Z}$ with Fourier zero set
   $\mathbb{Z} \setminus \{0\}$, so $\mathrm{vol}|_\Omega \times \nu$ is spectral if and only if
   $\nu$ is spectral.
3. **Rank-one lattice Fourier zeros without spectrality** (`tentSquareMeasure`,
   `fourierMeasure_tentSquareMeasure`, `rankOneZeroMatrices`, `rankOneZeroMeasure`,
   `fourierZeroSet_rankOneZeroMeasure_union_zero`,
   `not_isSpectrumOf_rankOneZeroMeasure_rankOneLattice`,
   `not_isFiniteSpectralMeasure_prodMeasure_rankOneZeroMeasure`): an explicit four-term convex
   combination $\mu = \frac{1}{4}\sum_{i=1}^4 (A_i^{-1})_\# \mu_0$ of linear images of
   $\mu_0 = \mathrm{vol}|_{[0,1]^2} * \mathrm{vol}|_{-[0,1]^2}$ satisfies
   $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = \mathbb{Z} \times \{0\}$, a rank-one lattice in
   $\mathbb{R}^2$, yet $\mathbb{Z} \times \{0\}$ is not a spectrum of $\mu$ and $\mu \times \nu$
   is never a finite spectral measure for any nonzero finite Borel measure $\nu$.

## Main declarations

* `Papers.«arxiv-2607.01500».parallelepipedSet`,
  `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_prodMeasure_restrict_parallelepiped_iff`,
  `Papers.«arxiv-2607.01500».isSpectralSet_prodSet_parallelepiped_iff`
* `Papers.«arxiv-2607.01500».threeIntervalSet`,
  `Papers.«arxiv-2607.01500».isAddFundamentalDomain_threeIntervalSet`,
  `Papers.«arxiv-2607.01500».fourierZeroSet_restrict_threeIntervalSet`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_restrict_threeIntervalSet_zLattice`,
  `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff`,
  `Papers.«arxiv-2607.01500».isSpectralSet_prodSet_threeIntervalSet_iff`
* `Papers.«arxiv-2607.01500».tentSquareMeasure`,
  `Papers.«arxiv-2607.01500».fourierMeasure_tentSquareMeasure`,
  `Papers.«arxiv-2607.01500».rankOneZeroMatrices`,
  `Papers.«arxiv-2607.01500».isUnit_det_rankOneZeroMatrices`,
  `Papers.«arxiv-2607.01500».rankOneZeroMeasure`,
  `Papers.«arxiv-2607.01500».fourierZeroSet_rankOneZeroMeasure_union_zero`,
  `Papers.«arxiv-2607.01500».not_isSpectrumOf_rankOneZeroMeasure_rankOneLattice`,
  `Papers.«arxiv-2607.01500».not_isFiniteSpectralMeasure_prodMeasure_rankOneZeroMeasure`

## Source correspondence

* `factor.tex`:
  * §4, Remark on parallelepipeds (line 924): `parallelepipedSet`,
    `isFiniteSpectralMeasure_prodMeasure_restrict_parallelepiped_iff`,
    `isSpectralSet_prodSet_parallelepiped_iff`
  * §4, Example 4.1 (lines 926–932): `threeIntervalSet`,
    `isAddFundamentalDomain_threeIntervalSet`, `fourierMeasure_restrict_threeIntervalSet`,
    `fourierZeroSet_restrict_threeIntervalSet`, `isSpectrumOf_restrict_threeIntervalSet_zLattice`,
    `isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff`,
    `isSpectralSet_prodSet_threeIntervalSet_iff`
  * §4, Example 4.2 (lines 942–981): `tentSquareMeasure`, `fourierMeasure_tentSquareMeasure`,
    `rankOneZeroMatrices`, `isUnit_det_rankOneZeroMatrices`, `rankOneZeroMeasure`,
    `fourierZeroSet_rankOneZeroMeasure_union_zero`,
    `not_isSpectrumOf_rankOneZeroMeasure_rankOneLattice`,
    `not_isFiniteSpectralMeasure_prodMeasure_rankOneZeroMeasure`
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Convolution ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Parallelepiped Remark -/

section Parallelepiped

/-- The parallelepiped $P = L([0, 1]^d) \subseteq \mathbb{R}^d$ generated by an invertible
continuous linear map $L : \mathbb{R}^d \simeq_L \mathbb{R}^d$. -/
@[expose] def parallelepipedSet {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  L '' MeasureTheory.unitCubeIcc d

lemma parallelepipedSet_def {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    parallelepipedSet L = L '' MeasureTheory.unitCubeIcc d := rfl

@[simp, grind =] lemma mem_parallelepipedSet_iff {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ parallelepipedSet L ↔ L.symm x ∈ MeasureTheory.unitCubeIcc d := by
  rw [parallelepipedSet_def]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, ContinuousLinearEquiv.symm_apply_apply]; exact hy,
    fun hx ↦ ⟨L.symm x, hx, ContinuousLinearEquiv.apply_symm_apply L x⟩⟩

/-- Every parallelepiped $L([0, 1]^d)$ is Borel measurable. -/
theorem measurableSet_parallelepipedSet {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (parallelepipedSet L) :=
  L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    (MeasureTheory.measurableSet_unitCubeIcc d)

/-- The Lebesgue measure of $L([0, 1]^d)$ equals $|\det L|$. -/
theorem volume_parallelepipedSet {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    volume (parallelepipedSet L) =
      ENNReal.ofReal
        |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| := by
  rw [parallelepipedSet_def, Measure.addHaar_image_continuousLinearEquiv,
    MeasureTheory.volume_unitCubeIcc, mul_one]

private lemma map_restrict_parallelepipedSet_symm {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (volume.restrict (parallelepipedSet L)).map L.symm =
      ENNReal.ofReal
        |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| •
          volume.restrict (MeasureTheory.unitCubeIcc d) := by
  ext s hs
  rw [Measure.map_apply L.symm.continuous.measurable hs,
    Measure.restrict_apply (L.symm.continuous.measurable hs),
    smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hinter : L.symm ⁻¹' s ∩ parallelepipedSet L = L '' (s ∩ MeasureTheory.unitCubeIcc d) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_parallelepipedSet_iff, Set.mem_image]
    exact ⟨fun ⟨hxs, hxu⟩ ↦ ⟨L.symm x, ⟨hxs, hxu⟩, ContinuousLinearEquiv.apply_symm_apply L x⟩,
      fun ⟨y, ⟨hys, hyu⟩, hyx⟩ ↦ by
        rw [← hyx, ContinuousLinearEquiv.symm_apply_apply]; exact ⟨hys, hyu⟩⟩
  rw [hinter, Measure.addHaar_image_continuousLinearEquiv]

private lemma map_prodMeasure_parallelepiped {d m : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    (prodMeasure (volume.restrict (parallelepipedSet L)) ν).map
        ((pairContinuousLinearEquiv d m).symm.trans
          (((L.symm).prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))).trans
            (pairContinuousLinearEquiv d m))) =
      prodMeasure ((volume.restrict (parallelepipedSet L)).map L.symm) ν := by
  let T : EuclideanSpace ℝ (Fin (d + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + m)) :=
    (pairContinuousLinearEquiv d m).symm.trans
      (((L.symm).prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))).trans
        (pairContinuousLinearEquiv d m))
  have hT_pair : ∀ x y,
      (T : EuclideanSpace ℝ (Fin (d + m)) →L[ℝ] EuclideanSpace ℝ (Fin (d + m))) (pairVec x y) =
        pairVec (L.symm x) y := fun x y ↦ by
    simp [T]
  have : IsFiniteMeasure (volume.restrict (parallelepipedSet L)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_parallelepipedSet]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume.restrict (parallelepipedSet L)).map L.symm) :=
    ⟨by
      rw [Measure.map_apply L.symm.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top _ _⟩
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  change MeasureTheory.fourierMeasure
      ((prodMeasure (volume.restrict (parallelepipedSet L)) ν).map T.toContinuousLinearMap) ξ = _
  rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_prodMeasure,
    fourierMeasure_prodMeasure]
  change _ = MeasureTheory.fourierMeasure
      ((volume.restrict (parallelepipedSet L)).map L.symm.toContinuousLinearMap) (fstVec ξ) * _
  rw [MeasureTheory.fourierMeasure_map_continuousLinearMap]
  have hfst : fstVec (T.toContinuousLinearMap.adjoint ξ) =
      L.symm.toContinuousLinearMap.adjoint (fstVec ξ) := by
    apply ext_inner_right ℝ; intro u
    have hadj1 := ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap (pairVec u 0) ξ
    have hadj2 := ContinuousLinearMap.adjoint_inner_left L.symm.toContinuousLinearMap u (fstVec ξ)
    rw [hT_pair] at hadj1
    conv_lhs at hadj1 =>
      rw [← pairVec_fstVec_sndVec (T.toContinuousLinearMap.adjoint ξ),
        inner_pairVec, inner_zero_right, add_zero]
    conv_rhs at hadj1 =>
      rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, add_zero]
    exact hadj1.trans hadj2.symm
  have hsnd : sndVec (T.toContinuousLinearMap.adjoint ξ) = sndVec ξ := by
    apply ext_inner_right ℝ; intro v
    have hadj := ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap (pairVec 0 v) ξ
    rw [hT_pair, map_zero] at hadj
    conv_lhs at hadj =>
      rw [← pairVec_fstVec_sndVec (T.toContinuousLinearMap.adjoint ξ),
        inner_pairVec, inner_zero_right, zero_add]
    conv_rhs at hadj =>
      rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, zero_add]
    exact hadj
  rw [hfst, hsnd]

private lemma prodMeasure_smul_left {n m : ℕ} {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    prodMeasure (c • μ) ν = c • prodMeasure μ ν := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hctop.lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (c • prodMeasure μ ν) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hctop.lt_top (measure_lt_top _ _)⟩
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  rw [fourierMeasure_prodMeasure, MeasureTheory.fourierMeasure_smul,
    MeasureTheory.fourierMeasure_smul, fourierMeasure_prodMeasure, mul_assoc]

/-- **Parallelepiped product spectrality.** For any invertible continuous linear map
$L : \mathbb{R}^d \simeq_L \mathbb{R}^d$ and any finite Borel measure $\nu$ on $\mathbb{R}^m$,
$\mathrm{vol}|_{L([0,1]^d)} \times \nu$ is a finite spectral measure on $\mathbb{R}^{d+m}$ if and
only if $\nu$ is a finite spectral measure on $\mathbb{R}^m$. -/
theorem isFiniteSpectralMeasure_prodMeasure_restrict_parallelepiped_iff {d m : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    IsFiniteSpectralMeasure (prodMeasure (volume.restrict (parallelepipedSet L)) ν) ↔
      IsFiniteSpectralMeasure ν := by
  let T : EuclideanSpace ℝ (Fin (d + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + m)) :=
    (pairContinuousLinearEquiv d m).symm.trans
      (((L.symm).prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))).trans
        (pairContinuousLinearEquiv d m))
  let c : ℝ≥0∞ :=
    ENNReal.ofReal
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hdet_ne :
      LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    have hcomp :
        (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
          (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id := by
      ext v i; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (L.symm_apply_apply v)
    have hmul :
        LinearMap.det (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
          LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_ne)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) :=
    ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
        exact ENNReal.one_lt_top⟩
  rw [← isFiniteSpectralMeasure_map_continuousLinearEquiv T, map_prodMeasure_parallelepiped,
    map_restrict_parallelepipedSet_symm, prodMeasure_smul_left hctop]
  have hsmul_iff :
      IsFiniteSpectralMeasure (c • prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν) ↔
        IsFiniteSpectralMeasure (prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν) :=
    ⟨fun ⟨Λ, hΛ⟩ ↦ by
      have h1 : (c⁻¹ • (c • prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν)) =
          prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν := by
        rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
      exact ⟨Λ, h1 ▸ hΛ.smul (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)⟩,
     fun ⟨Λ, hΛ⟩ ↦ ⟨Λ, hΛ.smul hc0 hctop⟩⟩
  rw [hsmul_iff, isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff]

/-- Spectral-set specialization for parallelepiped products: for any invertible continuous linear
map $L : \mathbb{R}^d \simeq_L \mathbb{R}^d$ and measurable set $\Omega \subseteq \mathbb{R}^m$ of
finite volume, $L([0,1]^d) \times \Omega$ is a spectral set iff $\Omega$ is a spectral set. -/
theorem isSpectralSet_prodSet_parallelepiped_iff {d m : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    MeasureTheory.IsSpectralSet (prodSet (parallelepipedSet L) Ω) ↔
      MeasureTheory.IsSpectralSet Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    and_iff_right (measurableSet_prodSet (measurableSet_parallelepipedSet L) hmeas),
    and_iff_right hmeas, ← prodMeasure_restrict_volume,
    isFiniteSpectralMeasure_prodMeasure_restrict_parallelepiped_iff]

end Parallelepiped

/-! ### 2. Example 4.1: Three-Interval Fundamental Domain -/

section ThreeIntervalExample

/-- The disconnected three-interval union
$\Omega = [0, \frac{1}{3}] \cup [\frac{5}{3}, 2] \cup [\frac{7}{3}, \frac{8}{3}] \subset
\mathbb{R}^1$. -/
@[expose] def threeIntervalSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 3) ∪ Set.Icc (5 / 3 : ℝ) 2 ∪ Set.Icc (7 / 3 : ℝ) (8 / 3)}

lemma threeIntervalSet_def :
    threeIntervalSet =
      {x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Icc (0 : ℝ) (1 / 3) ∪ Set.Icc (5 / 3 : ℝ) 2 ∪ Set.Icc (7 / 3 : ℝ) (8 / 3)} :=
  rfl

@[simp, grind =] lemma mem_threeIntervalSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threeIntervalSet ↔
      x 0 ∈ Set.Icc (0 : ℝ) (1 / 3) ∪ Set.Icc (5 / 3 : ℝ) 2 ∪ Set.Icc (7 / 3 : ℝ) (8 / 3) :=
  Iff.rfl

private def threeIntervalSetIco : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Ico (0 : ℝ) (1 / 3) ∪ Set.Ico (5 / 3 : ℝ) 2 ∪ Set.Ico (7 / 3 : ℝ) (8 / 3)}

private lemma measurableSet_threeIntervalSetIco : MeasurableSet threeIntervalSetIco := by
  have hp : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  exact ((measurableSet_Ico.union measurableSet_Ico).union measurableSet_Ico).preimage hp

/-- `threeIntervalSet` is Borel measurable. -/
theorem measurableSet_threeIntervalSet : MeasurableSet threeIntervalSet := by
  have hp : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  exact ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).preimage hp

private lemma threeIntervalSetIco_ae_eq :
    threeIntervalSetIco =ᵐ[volume] threeIntervalSet := by
  have hsub : threeIntervalSetIco ⊆ threeIntervalSet := fun x hx ↦ by
    rcases hx with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Ico_subset_Icc_self h1))
    · exact Or.inl (Or.inr (Ico_subset_Icc_self h2))
    · exact Or.inr (Ico_subset_Icc_self h3)
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr hsub], ?_⟩
  have hdiff_sub : threeIntervalSet \ threeIntervalSetIco ⊆
      ({WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 3 : ℝ)),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (8 / 3 : ℝ))} : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x ⟨hx_cc, hx_co⟩
    have hx0 : x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0) := by ext i; fin_cases i; rfl
    rw [hx0]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx_cc with (⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩
    · rcases eq_or_lt_of_le h1 with heq | hlt
      · exact Or.inl (by congr 1; ext i; fin_cases i; exact heq)
      · exact (hx_co (Or.inl (Or.inl ⟨h0, hlt⟩))).elim
    · rcases eq_or_lt_of_le h1 with heq | hlt
      · exact Or.inr (Or.inl (by congr 1; ext i; fin_cases i; exact heq))
      · exact (hx_co (Or.inl (Or.inr ⟨h0, hlt⟩))).elim
    · rcases eq_or_lt_of_le h1 with heq | hlt
      · exact Or.inr (Or.inr (by congr 1; ext i; fin_cases i; exact heq))
      · exact (hx_co (Or.inr ⟨h0, hlt⟩)).elim
  exact measure_mono_null hdiff_sub ((Set.toFinite _).measure_zero volume)

private lemma int_eq_of_real_between {k m : ℤ}
    (h1 : (m : ℝ) - 1 < k) (h2 : (k : ℝ) < m + 1) : k = m := by
  have h1' : (m : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h2' : (k : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hge : m ≤ k := Int.le_of_lt_add_one (by exact_mod_cast h1')
  have hle : k ≤ m := Int.le_of_lt_add_one (by exact_mod_cast h2')
  omega

private lemma int_false_of_real_between {k m : ℤ}
    (h1 : (m : ℝ) < k) (h2 : (k : ℝ) < m + 1) : False := by
  have h1' : ((m + 1 : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h2' : (k : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hge : m + 1 ≤ k := Int.le_of_lt_add_one (by exact_mod_cast h1')
  have hle : k ≤ m := Int.le_of_lt_add_one (by exact_mod_cast h2')
  omega

private lemma isAddFundamentalDomain_threeIntervalSetIco :
    MeasureTheory.IsAddFundamentalDomain
      (MeasureTheory.zLattice 1) threeIntervalSetIco volume := by
  refine MeasureTheory.IsAddFundamentalDomain.mk'
    measurableSet_threeIntervalSetIco.nullMeasurableSet fun x ↦ ?_
  let r : ℝ := x 0 - (⌊x 0⌋ : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le (x 0))
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x 0))
  let m : ℤ := if r < 1 / 3 then -⌊x 0⌋ else if r < 2 / 3 then 2 - ⌊x 0⌋ else 1 - ⌊x 0⌋
  have hm_mem : MeasureTheory.zLatticeVec (fun _ : Fin 1 ↦ m) +ᵥ x ∈ threeIntervalSetIco := by
    change (MeasureTheory.zLatticeVec (fun _ : Fin 1 ↦ m) + x) 0 ∈
      Set.Ico (0 : ℝ) (1 / 3) ∪ Set.Ico (5 / 3 : ℝ) 2 ∪ Set.Ico (7 / 3 : ℝ) (8 / 3)
    rw [PiLp.add_apply, MeasureTheory.zLatticeVec_apply]
    dsimp only [m]
    split_ifs with h1 h2
    · push_cast; exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · push_cast; exact Or.inr ⟨by linarith, by linarith⟩
    · push_cast; exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  refine ⟨⟨MeasureTheory.zLatticeVec (fun _ : Fin 1 ↦ m), _, rfl⟩, hm_mem, ?_⟩
  rintro ⟨_, k, rfl⟩ hk
  refine Subtype.ext (congrArg MeasureTheory.zLatticeVec (funext fun i ↦ ?_))
  fin_cases i
  change (MeasureTheory.zLatticeVec k + x) 0 ∈
    Set.Ico (0 : ℝ) (1 / 3) ∪ Set.Ico (5 / 3 : ℝ) 2 ∪ Set.Ico (7 / 3 : ℝ) (8 / 3) at hk
  rw [PiLp.add_apply, MeasureTheory.zLatticeVec_apply] at hk
  dsimp only [m]
  split_ifs with hr_a hr_b
  · rcases hk with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · exact int_eq_of_real_between (by push_cast; linarith) (by push_cast; linarith)
    · exact (int_false_of_real_between (m := 1 - ⌊x 0⌋)
        (by push_cast; linarith) (by push_cast; linarith)).elim
    · exact (int_false_of_real_between (m := 2 - ⌊x 0⌋)
        (by push_cast; linarith) (by push_cast; linarith)).elim
  · rcases hk with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · exact (int_false_of_real_between (m := -1 - ⌊x 0⌋)
        (by push_cast; linarith) (by push_cast; linarith)).elim
    · exact (int_false_of_real_between (m := 1 - ⌊x 0⌋)
        (by push_cast; linarith) (by push_cast; linarith)).elim
    · exact int_eq_of_real_between (by push_cast; linarith) (by push_cast; linarith)
  · rcases hk with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · exact (int_false_of_real_between (m := -1 - ⌊x 0⌋)
        (by push_cast; linarith) (by push_cast; linarith)).elim
    · exact int_eq_of_real_between (by push_cast; linarith) (by push_cast; linarith)
    · exact (int_false_of_real_between (m := 1 - ⌊x 0⌋)
        (by push_cast; linarith) (by push_cast; linarith)).elim

/-- **Three-interval fundamental domain.** The set
$\Omega = [0, \frac{1}{3}] \cup [\frac{5}{3}, 2] \cup [\frac{7}{3}, \frac{8}{3}] \subset
\mathbb{R}^1$ is an additive fundamental domain for $\mathbb{Z}$. -/
theorem isAddFundamentalDomain_threeIntervalSet :
    MeasureTheory.IsAddFundamentalDomain (MeasureTheory.zLattice 1) threeIntervalSet volume := by
  have hfund := isAddFundamentalDomain_threeIntervalSetIco
  have hsub : threeIntervalSetIco ⊆ threeIntervalSet := fun x hx ↦ by
    rcases hx with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Ico_subset_Icc_self h1))
    · exact Or.inl (Or.inr (Ico_subset_Icc_self h2))
    · exact Or.inr (Ico_subset_Icc_self h3)
  refine
    { nullMeasurableSet := measurableSet_threeIntervalSet.nullMeasurableSet
      ae_covers := hfund.ae_covers.mono fun x ⟨g, hg⟩ ↦ ⟨g, hsub hg⟩
      aedisjoint := fun g₁ g₂ hne ↦ ?_ }
  have hae : ∀ g : MeasureTheory.zLattice 1,
      g +ᵥ threeIntervalSetIco =ᵐ[volume] g +ᵥ threeIntervalSet := fun g ↦ by
    have hs : ∀ s t : Set (EuclideanSpace ℝ (Fin 1)), (g +ᵥ s) \ (g +ᵥ t) = g +ᵥ (s \ t) :=
      fun _ _ ↦ by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
    rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
    exact ae_eq_set.mp threeIntervalSetIco_ae_eq
  exact (hfund.aedisjoint hne).congr (hae g₁).symm (hae g₂).symm

/-- `threeIntervalSet` has Lebesgue measure $1$. -/
theorem volume_threeIntervalSet : volume threeIntervalSet = 1 :=
  (isAddFundamentalDomain_threeIntervalSet.measure_eq
    (MeasureTheory.isAddFundamentalDomain_unitCubeIco 1)).trans (MeasureTheory.volume_unitCubeIco 1)

/-- Explicit Fourier transform formula for $\mathrm{vol}|_\Omega$:
$\widehat{\mathrm{vol}|_\Omega}(\xi) = \widehat{\mathrm{vol}|_{[0,1/3]}}(\xi)
(1 + e^{-2\pi i (5/3)\xi_0} + e^{-2\pi i (7/3)\xi_0})$. -/
theorem fourierMeasure_restrict_threeIntervalSet (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure (volume.restrict threeIntervalSet) ξ =
      (∫ t in (0 : ℝ)..(1 / 3), Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I)) *
        (1 + Complex.exp (-(2 * Real.pi * (5 / 3 : ℝ) * ξ 0 : ℝ) * Complex.I) +
          Complex.exp (-(2 * Real.pi * (7 / 3 : ℝ) * ξ 0 : ℝ) * Complex.I)) := by
  let I₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i : Fin 1, x i ∈ Set.Ico (0 : ℝ) (1 / 3)}
  let a₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (5 / 3 : ℝ))
  let a₃ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (7 / 3 : ℝ))
  have hI₁_meas : MeasurableSet I₁ := by
    have hpre : I₁ = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ico (0 : ℝ) (1 / 3) := by
      ext x; simp [I₁]
    rw [hpre]
    exact measurableSet_Ico.preimage
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable)
  have hdisj12 : Disjoint I₁ (a₂ +ᵥ I₁) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem] at h2
    have h10 := h1 0; have h20 := h2 0
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, a₂, Set.mem_Ico] at h10 h20; linarith
  have hdisj13 : Disjoint I₁ (a₃ +ᵥ I₁) := Set.disjoint_left.mpr fun x h1 h3 ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem] at h3
    have h10 := h1 0; have h30 := h3 0
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, a₃, Set.mem_Ico] at h10 h30; linarith
  have hdisj23 : Disjoint (a₂ +ᵥ I₁) (a₃ +ᵥ I₁) := Set.disjoint_left.mpr fun x h2 h3 ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem] at h2 h3
    have h20 := h2 0; have h30 := h3 0
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, a₂, a₃, Set.mem_Ico] at h20 h30
    linarith
  have hunion : threeIntervalSetIco = (I₁ ∪ (a₂ +ᵥ I₁)) ∪ (a₃ +ᵥ I₁) := by
    ext x
    simp only [threeIntervalSetIco, Set.mem_ofPred_eq, Set.mem_union, I₁,
      mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico]
    have ha₂0 : a₂ 0 = 5 / 3 := rfl
    have ha₃0 : a₃ 0 = 7 / 3 := rfl
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl (Or.inl fun i ↦ by fin_cases i; exact h1)
      · refine Or.inl (Or.inr fun i ↦ ?_)
        fin_cases i
        change -(5 / 3 : ℝ) + x 0 ∈ Set.Ico 0 (1 / 3)
        simp only [Set.mem_Ico]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · refine Or.inr fun i ↦ ?_
        fin_cases i
        change -(7 / 3 : ℝ) + x 0 ∈ Set.Ico 0 (1 / 3)
        simp only [Set.mem_Ico]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · rintro ((h1 | h2) | h3)
      · exact Or.inl (Or.inl (h1 0))
      · have h20 := h2 0; rw [ha₂0] at h20
        exact Or.inl (Or.inr ⟨by linarith [h20.1], by linarith [h20.2]⟩)
      · have h30 := h3 0; rw [ha₃0] at h30
        exact Or.inr ⟨by linarith [h30.1], by linarith [h30.2]⟩
  have hrestrict_eq : volume.restrict threeIntervalSet =
      volume.restrict I₁ + (volume.restrict I₁).map (· + a₂) +
        (volume.restrict I₁).map (· + a₃) := by
    rw [← Measure.restrict_congr_set threeIntervalSetIco_ae_eq, hunion,
      Measure.restrict_union (hdisj13.union_left hdisj23) (hI₁_meas.const_vadd a₃),
      Measure.restrict_union hdisj12 (hI₁_meas.const_vadd a₂)]
    have hmap : ∀ a : EuclideanSpace ℝ (Fin 1),
        (volume.restrict I₁).map (· + a) = volume.restrict (a +ᵥ I₁) := fun a ↦ by
      have himg : (· + a) '' I₁ = a +ᵥ I₁ := by
        ext y; simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
      rw [← himg]
      exact ((measurePreserving_add_right volume a).restrict_image_emb
        (measurableEmbedding_addRight a) I₁).map_eq
    rw [hmap a₂, hmap a₃]
  have hfin1 : IsFiniteMeasure (volume.restrict I₁) := by
    have hsub : I₁ ⊆ MeasureTheory.unitCubeIco 1 := fun x hx i ↦
      ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩
    have hlt : volume I₁ < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub)
        (by rw [MeasureTheory.volume_unitCubeIco]; exact ENNReal.one_lt_top)
    exact ⟨by rw [Measure.restrict_apply_univ]; exact hlt⟩
  have hfin2 : IsFiniteMeasure ((volume.restrict I₁).map (· + a₂)) :=
    ⟨by
      rw [Measure.map_apply (measurable_add_const a₂) MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top _ _⟩
  have hfin3 : IsFiniteMeasure ((volume.restrict I₁).map (· + a₃)) :=
    ⟨by
      rw [Measure.map_apply (measurable_add_const a₃) MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top _ _⟩
  rw [hrestrict_eq, MeasureTheory.fourierMeasure_add, MeasureTheory.fourierMeasure_add,
    MeasureTheory.fourierMeasure_map_add_const, MeasureTheory.fourierMeasure_map_add_const]
  have hbase : MeasureTheory.fourierMeasure (volume.restrict I₁) ξ =
      ∫ t in (0 : ℝ)..(1 / 3), Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I) := by
    dsimp only [I₁]
    rw [MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ ↦ 1 / 3) (fun _ ↦ by norm_num), Fin.prod_univ_one]
  have hexp_shift : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin 1)), a 0 = c →
      MeasureTheory.expChar ξ a =
        Complex.exp (-(2 * Real.pi * c * ξ 0 : ℝ) * Complex.I) := fun c a ha ↦ by
    rw [MeasureTheory.expChar_def]; congr 1
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, ha]; push_cast; ring
  rw [hbase, hexp_shift (5 / 3) a₂ rfl, hexp_shift (7 / 3) a₃ rfl]
  ring

private lemma unit_circle_sum_three_eq_zero {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1)
    (hsum : 1 + z₁ + z₂ = 0) : z₁ ^ 2 + z₁ + 1 = 0 ∧ z₂ = -1 - z₁ := by
  have hz₂_eq : z₂ = -1 - z₁ := by linear_combination hsum
  have hnorm1 : z₁.re * z₁.re + z₁.im * z₁.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz₁, one_pow]
  have hnorm2 : (-1 - z₁.re) * (-1 - z₁.re) + (-z₁.im) * (-z₁.im) = 1 := by
    have h2 : ‖z₂‖ ^ 2 = 1 := by rw [hz₂, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz₂_eq] at h2
    simpa only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
      Complex.one_im, neg_zero, zero_sub] using h2
  have hre : z₁.re = -(1 / 2 : ℝ) := by linarith
  have him : z₁.im * z₁.im = 3 / 4 := by nlinarith
  refine ⟨?_, hz₂_eq⟩
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]; nlinarith
  · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]; nlinarith

private lemma one_add_pow_five_add_pow_seven_eq_zero_of_cube_root {k : ℤ}
    (hk : ¬ ∃ q : ℤ, k = 3 * q) :
    let ω : ℂ := Complex.exp ((-(2 * Real.pi * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I)
    1 + ω ^ 5 + ω ^ 7 = 0 := by
  intro ω
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨-k, by push_cast; ring⟩
  have hω1 : ω ≠ 1 := by
    dsimp only [ω]
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have hm' : (-(2 * Real.pi * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I =
        ((m : ℂ) * (2 * Real.pi)) * Complex.I := by linear_combination hm
    have hm_real : -(2 * Real.pi * (k : ℝ) / 3) = (m : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hm'
    have hcancel := mul_left_cancel₀ hpi
      (show (2 * Real.pi) * (-((k : ℝ) / 3)) = (2 * Real.pi) * (m : ℝ) by linarith)
    have hint_eq : k = 3 * (-m) := by
      exact_mod_cast (show (k : ℝ) = ((3 * (-m) : ℤ) : ℝ) by push_cast; linarith)
    exact hk ⟨-m, hint_eq⟩
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  calc 1 + ω ^ 5 + ω ^ 7 = 1 + ω ^ 3 * ω ^ 2 + (ω ^ 3) ^ 2 * ω := by ring
    _ = ω ^ 2 + ω + 1 := by rw [hω3]; ring
    _ = 0 := hquad

/-- **Fourier zero set of the three-interval fundamental domain.**
$\mathcal{Z}(\widehat{\mathrm{vol}|_\Omega}) = \mathbb{Z} \setminus \{0\}$. -/
theorem fourierZeroSet_restrict_threeIntervalSet :
    fourierZeroSet (volume.restrict threeIntervalSet) =
      Set.range (MeasureTheory.zLatticeVec (d := 1)) \ {0} := by
  ext ξ
  rw [mem_fourierZeroSet_iff, fourierMeasure_restrict_threeIntervalSet, mul_eq_zero]
  let ω : ℂ := Complex.exp ((-(2 * Real.pi * ξ 0 / 3 : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * ξ 0 / 3))
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω5 : Complex.exp (-(2 * Real.pi * (5 / 3 : ℝ) * ξ 0 : ℝ) * Complex.I) = ω ^ 5 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hω7 : Complex.exp (-(2 * Real.pi * (7 / 3 : ℝ) * ξ 0 : ℝ) * Complex.I) = ω ^ 7 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hω5, hω7]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hint_zero_iff :
      (∫ t in (0 : ℝ)..(1 / 3), Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I)) = 0 ↔
        ∃ m : ℤ, m ≠ 0 ∧ ξ 0 = 3 * (m : ℝ) := by
    by_cases hξ0 : ξ 0 = 0
    · simp [hξ0]
    · let c : ℂ := -(2 * Real.pi * ξ 0 : ℝ) * Complex.I
      have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero hpi hξ0))) Complex.I_ne_zero
      have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I := fun t ↦ by
        dsimp only [c]; push_cast; ring
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 3),
          HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
            (Complex.exp (-(2 * Real.pi * ξ 0 * x : ℝ) * Complex.I)) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using h1.cexp.div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 3)), ← sub_div,
        div_eq_zero_iff, or_iff_left hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        sub_eq_zero, Complex.exp_eq_one_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hk' : (-(2 * Real.pi * ξ 0 * (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I =
            ((k : ℂ) * (2 * Real.pi)) * Complex.I := by
          dsimp only [c] at hk; push_cast at hk ⊢; linear_combination hk
        have hk_real : -(2 * Real.pi * ξ 0 * (1 / 3 : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
          exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk'
        have hcancel := mul_left_cancel₀ hpi
          (show (2 * Real.pi) * (-(ξ 0 / 3)) = (2 * Real.pi) * (k : ℝ) by linarith)
        refine ⟨-k, fun hmk ↦ ?_, by push_cast; linarith⟩
        have hk0 : k = 0 := neg_eq_zero.mp hmk
        subst hk0; exact hξ0 (by push_cast at hcancel; linarith)
      · rintro ⟨m, _, hm⟩
        refine ⟨-m, ?_⟩
        dsimp only [c]; rw [hm]; push_cast; ring
  constructor
  · rintro (hint0 | hpoly0)
    · obtain ⟨m, hm0, hξm⟩ := hint_zero_iff.mp hint0
      refine ⟨⟨fun _ ↦ 3 * m, ?_⟩, fun hξ_eq0 ↦ hm0 ?_⟩
      · ext i; fin_cases i; simp [MeasureTheory.zLatticeVec_apply, hξm]
      · rw [Set.mem_singleton_iff] at hξ_eq0
        have h0 : ξ 0 = 0 := by rw [hξ_eq0]; simp
        rw [hξm] at h0
        exact_mod_cast (mul_eq_zero.mp h0).resolve_left (by norm_num)
    · obtain ⟨hquad, hz2⟩ := unit_circle_sum_three_eq_zero
        (by rw [norm_pow, hω_norm, one_pow]) (by rw [norm_pow, hω_norm, one_pow]) hpoly0
      have hω10 : ω ^ 10 + ω ^ 5 + 1 = 0 := by linear_combination hquad
      have hω15 : ω ^ 15 = 1 := by linear_combination (ω ^ 5 - 1) * hω10
      have hω12 : ω ^ 12 = 1 := by
        calc ω ^ 12 = ω ^ 5 * ω ^ 7 := by ring
          _ = ω ^ 5 * (-1 - ω ^ 5) := by rw [hz2]
          _ = 1 := by linear_combination -hquad
      have hω3 : ω ^ 3 = 1 := by
        have h15 : ω ^ 12 * ω ^ 3 = ω ^ 12 * 1 := by
          calc ω ^ 12 * ω ^ 3 = ω ^ 15 := by ring
            _ = 1 := hω15
            _ = ω ^ 12 * 1 := by rw [hω12, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero 12 hω_ne) h15
      have hexp1 : Complex.exp ((-(2 * Real.pi * ξ 0 : ℝ) : ℂ) * Complex.I) = 1 := by
        have h3 : ω ^ 3 = Complex.exp ((-(2 * Real.pi * ξ 0 : ℝ) : ℂ) * Complex.I) := by
          dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rwa [h3] at hω3
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hk' : (-(2 * Real.pi * ξ 0 : ℝ) : ℂ) * Complex.I =
          ((k : ℂ) * (2 * Real.pi)) * Complex.I := by linear_combination hk
      have hk_real : -(2 * Real.pi * ξ 0) = (k : ℝ) * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk'
      have hcancel := mul_left_cancel₀ hpi
        (show (2 * Real.pi) * (-ξ 0) = (2 * Real.pi) * (k : ℝ) by linarith)
      have hξk : ξ 0 = ((-k : ℤ) : ℝ) := by push_cast; linarith
      refine ⟨⟨fun _ ↦ -k, ?_⟩, fun hξ_eq0 ↦ ?_⟩
      · ext i; fin_cases i; simp [MeasureTheory.zLatticeVec_apply, hξk]
      · rw [Set.mem_singleton_iff] at hξ_eq0
        have h0 : ξ 0 = 0 := by rw [hξ_eq0]; simp
        have hω1 : ω = 1 := by dsimp only [ω]; rw [h0]; simp
        rw [hω1] at hpoly0; norm_num at hpoly0
  · rintro ⟨⟨f, rfl⟩, hne0⟩
    have hf0 : f 0 ≠ 0 := fun h0 ↦ hne0 (by
      ext i; fin_cases i; simp [MeasureTheory.zLatticeVec_apply, h0])
    have hξ0 : MeasureTheory.zLatticeVec f 0 = (f 0 : ℝ) := rfl
    by_cases hdiv3 : ∃ q : ℤ, f 0 = 3 * q
    · obtain ⟨q, hq⟩ := hdiv3
      left
      refine hint_zero_iff.mpr ⟨q, fun hq0 ↦ hf0 (by omega), ?_⟩
      rw [hξ0, hq]; push_cast; ring
    · right
      simpa only [ω, hξ0] using one_add_pow_five_add_pow_seven_eq_zero_of_cube_root hdiv3

/-- The integer lattice $\mathbb{Z}$ is a spectrum of $\mathrm{vol}|_\Omega$ for the three-interval
fundamental domain $\Omega$. -/
theorem isSpectrumOf_restrict_threeIntervalSet_zLattice :
    IsSpectrumOf (volume.restrict threeIntervalSet)
      (Set.range (MeasureTheory.zLatticeVec (d := 1))) := by
  have : IsProbabilityMeasure (volume.restrict threeIntervalSet) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_threeIntervalSet]⟩
  have : IsProbabilityMeasure (volume.restrict (MeasureTheory.unitCubeIco 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIco]⟩
  have hunit_spec :
      IsSpectrumOf (volume.restrict (MeasureTheory.unitCubeIco 1))
        (Set.range (MeasureTheory.zLatticeVec (d := 1))) := by
    rw [isSpectrumOf_iff_isSpectralPair_normalized, Measure.restrict_apply_univ,
      MeasureTheory.volume_unitCubeIco, inv_one, one_smul]
    exact ⟨inferInstance, NeZero.ne _, MeasureTheory.isSpectralPair_restrict_unitCubeIco 1⟩
  rw [isSpectrumOf_iff_spectralSum_eq]
  intro ξ
  rw [Measure.real_def, Measure.restrict_apply_univ, volume_threeIntervalSet,
    ENNReal.toReal_one, one_pow]
  let a₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let a₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  let S₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ico (0 : ℝ) (1 / 3)}
  let S₂ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ico (1 / 3 : ℝ) (2 / 3)}
  let S₃ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ico (2 / 3 : ℝ) 1}
  let ψ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦
    MeasureTheory.expChar ξ x *
      if x 0 < 1 / 3 then 1 else if x 0 < 2 / 3 then MeasureTheory.expChar ξ a₂
      else MeasureTheory.expChar ξ a₁
  have hψ_norm : ∀ x, ‖ψ x‖ = 1 := fun x ↦ by
    dsimp only [ψ]; rw [norm_mul, MeasureTheory.norm_expChar, one_mul]; split_ifs <;> simp
  have hp : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hψ_meas : Measurable ψ := by
    dsimp only [ψ]
    exact (MeasureTheory.measurable_expChar ξ).mul
      (Measurable.ite (measurableSet_lt hp measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt hp measurable_const) measurable_const measurable_const))
  have hψ_mem : MemLp ψ 2 (volume.restrict (MeasureTheory.unitCubeIco 1)) :=
    MemLp.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ (hψ_norm x).le)
  let f : Lp ℂ 2 (volume.restrict (MeasureTheory.unitCubeIco 1)) := hψ_mem.toLp ψ
  have hf_norm_sq : ‖f‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def]
    have hff :
        (∫ x, ⟪(f : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ ∂volume.restrict (MeasureTheory.unitCubeIco 1)) =
          1 := by
      have hae :
          (fun x ↦ ⟪(f : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ)
            =ᵐ[volume.restrict (MeasureTheory.unitCubeIco 1)] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hψ_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hψ_norm x, one_pow, Complex.ofReal_one]
      rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        MeasureTheory.volume_unitCubeIco, ENNReal.toReal_one, one_smul]
    rw [hff]; norm_num
  have hS₁ : MeasurableSet S₁ := measurableSet_Ico.preimage hp
  have hS₂ : MeasurableSet S₂ := measurableSet_Ico.preimage hp
  have hS₃ : MeasurableSet S₃ := measurableSet_Ico.preimage hp
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    have h10 : x 0 ∈ Set.Ico (0 : ℝ) (1 / 3) := h1
    have h20 : x 0 ∈ Set.Ico (1 / 3 : ℝ) (2 / 3) := h2
    linarith [h10.2, h20.1]
  have hd13 : Disjoint S₁ S₃ := Set.disjoint_left.mpr fun x h1 h3 ↦ by
    have h10 : x 0 ∈ Set.Ico (0 : ℝ) (1 / 3) := h1
    have h30 : x 0 ∈ Set.Ico (2 / 3 : ℝ) 1 := h3
    linarith [h10.2, h30.1]
  have hd23 : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun x h2 h3 ↦ by
    have h20 : x 0 ∈ Set.Ico (1 / 3 : ℝ) (2 / 3) := h2
    have h30 : x 0 ∈ Set.Ico (2 / 3 : ℝ) 1 := h3
    linarith [h20.2, h30.1]
  have hQ_eq : MeasureTheory.unitCubeIco 1 = S₁ ∪ S₂ ∪ S₃ := by
    ext x
    simp only [MeasureTheory.mem_unitCubeIco_iff, S₁, S₂, S₃, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_Ico]
    constructor
    · intro hx; have h0 := hx 0; by_cases h1 : x 0 < 1 / 3
      · exact Or.inl (Or.inl ⟨h0.1, h1⟩)
      · by_cases h2 : x 0 < 2 / 3
        · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
        · exact Or.inr ⟨not_lt.mp h2, h0.2⟩
    · rintro ((h1 | h2) | h3) i <;> fin_cases i
      · exact ⟨h1.1, h1.2.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans h2.1, h2.2.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans h3.1, h3.2⟩
  have hω_split : threeIntervalSetIco = (S₁ ∪ (a₁ +ᵥ S₃)) ∪ (a₂ +ᵥ S₂) := by
    ext x
    simp only [threeIntervalSetIco, S₁, S₂, S₃, Set.mem_union, Set.mem_ofPred_eq,
      mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, PiLp.add_apply, PiLp.neg_apply,
      a₁, a₂, Set.mem_Ico]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
      · exact Or.inr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · rintro ((h1 | h2) | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
      · exact Or.inr ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hd_a1 : Disjoint S₁ (a₁ +ᵥ S₃) := Set.disjoint_left.mpr fun x h1 h3 ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem] at h3
    have h10 : x 0 ∈ Set.Ico (0 : ℝ) (1 / 3) := h1
    have h30 : (-a₁ + x) 0 ∈ Set.Ico (2 / 3 : ℝ) 1 := h3
    simp only [PiLp.add_apply, PiLp.neg_apply, a₁, Set.mem_Ico] at h30
    linarith [h10.2, h30.1]
  have hd_a2 : Disjoint (S₁ ∪ (a₁ +ᵥ S₃)) (a₂ +ᵥ S₂) := Set.disjoint_left.mpr fun x h12 h3 ↦ by
    rw [mem_vadd_set_iff_neg_vadd_mem] at h3
    have h30 : (-a₂ + x) 0 ∈ Set.Ico (1 / 3 : ℝ) (2 / 3) := h3
    simp only [PiLp.add_apply, PiLp.neg_apply, a₂, Set.mem_Ico] at h30
    rcases h12 with h1 | h2
    · have h10 : x 0 ∈ Set.Ico (0 : ℝ) (1 / 3) := h1; linarith [h10.2, h30.1]
    · rw [mem_vadd_set_iff_neg_vadd_mem] at h2
      have h20 : (-a₁ + x) 0 ∈ Set.Ico (2 / 3 : ℝ) 1 := h2
      simp only [PiLp.add_apply, PiLp.neg_apply, a₁, Set.mem_Ico] at h20
      linarith [h20.2, h30.1]
  have hcoeff : ∀ k : Fin 1 → ℤ,
      ⟪expFuncLp (volume.restrict (MeasureTheory.unitCubeIco 1))
        (MeasureTheory.zLatticeVec k), f⟫_ℂ =
        MeasureTheory.fourierMeasure (volume.restrict threeIntervalSet)
          (ξ + MeasureTheory.zLatticeVec k) := fun k ↦ by
    rw [L2.inner_def]
    have hint1 :
        (∫ x, ⟪(expFuncLp (volume.restrict (MeasureTheory.unitCubeIco 1))
              (MeasureTheory.zLatticeVec k) : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ
          ∂volume.restrict (MeasureTheory.unitCubeIco 1)) =
        ∫ x in MeasureTheory.unitCubeIco 1,
          ψ x * MeasureTheory.expChar (MeasureTheory.zLatticeVec k) x := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_mem.coeFn_toLp,
        expFuncLp_ae_eq (volume.restrict (MeasureTheory.unitCubeIco 1))
          (MeasureTheory.zLatticeVec k)] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, ← Complex.star_def, star_expFunc]
    rw [hint1]
    have hint_bound : IntegrableOn
        (fun x ↦ ψ x * MeasureTheory.expChar (MeasureTheory.zLatticeVec k) x)
        (MeasureTheory.unitCubeIco 1) volume := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((hψ_meas.mul (MeasureTheory.measurable_expChar _)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, hψ_norm, MeasureTheory.norm_expChar, mul_one]
    have hsub12 : S₁ ∪ S₂ ⊆ MeasureTheory.unitCubeIco 1 := by
      rw [hQ_eq]; exact Set.subset_union_left
    have hsub3 : S₃ ⊆ MeasureTheory.unitCubeIco 1 := by
      rw [hQ_eq]; exact Set.subset_union_right
    rw [hQ_eq, setIntegral_union (hd13.union_left hd23) hS₃
        (hint_bound.mono_set hsub12) (hint_bound.mono_set hsub3),
      setIntegral_union hd12 hS₂
        (hint_bound.mono_set (Set.subset_union_left.trans hsub12))
        (hint_bound.mono_set (Set.subset_union_right.trans hsub12))]
    have hper_k : ∀ a : Fin 1 → ℤ,
        MeasureTheory.expChar (MeasureTheory.zLatticeVec k) (MeasureTheory.zLatticeVec a) = 1 :=
      fun a ↦ by
        rw [MeasureTheory.expChar_def, Complex.exp_eq_one_iff]
        refine ⟨-(k 0 * a 0), ?_⟩
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [MeasureTheory.zLatticeVec_apply, RCLike.inner_apply, conj_trivial]
        push_cast; ring
    have ha₁_vec : a₁ = MeasureTheory.zLatticeVec (fun _ : Fin 1 ↦ 1) := by
      ext i; fin_cases i; simp [a₁, MeasureTheory.zLatticeVec_apply]
    have ha₂_vec : a₂ = MeasureTheory.zLatticeVec (fun _ : Fin 1 ↦ 2) := by
      ext i; fin_cases i; simp [a₂, MeasureTheory.zLatticeVec_apply]
    have hI_S₁ : (∫ x in S₁, ψ x * MeasureTheory.expChar (MeasureTheory.zLatticeVec k) x) =
        ∫ x in S₁, MeasureTheory.expChar (ξ + MeasureTheory.zLatticeVec k) x := by
      refine setIntegral_congr_fun hS₁ fun x hx ↦ ?_
      dsimp only [ψ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), mul_one,
        MeasureTheory.expChar_add_left]
    have hI_S₂ : (∫ x in S₂, ψ x * MeasureTheory.expChar (MeasureTheory.zLatticeVec k) x) =
        ∫ x in a₂ +ᵥ S₂, MeasureTheory.expChar (ξ + MeasureTheory.zLatticeVec k) x := by
      have himg : a₂ +ᵥ S₂ = (· + a₂) '' S₂ := by
        ext y; simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
      rw [himg, (measurePreserving_add_right volume a₂).setIntegral_image_emb
        (measurableEmbedding_addRight a₂) _ S₂]
      refine setIntegral_congr_fun hS₂ fun x hx ↦ ?_
      dsimp only [ψ]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hx.1 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), MeasureTheory.expChar_add_right,
        MeasureTheory.expChar_add_left, MeasureTheory.expChar_add_left, ha₂_vec, hper_k, mul_one]
      ring
    have hI_S₃ : (∫ x in S₃, ψ x * MeasureTheory.expChar (MeasureTheory.zLatticeVec k) x) =
        ∫ x in a₁ +ᵥ S₃, MeasureTheory.expChar (ξ + MeasureTheory.zLatticeVec k) x := by
      have himg : a₁ +ᵥ S₃ = (· + a₁) '' S₃ := by
        ext y; simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
      rw [himg, (measurePreserving_add_right volume a₁).setIntegral_image_emb
        (measurableEmbedding_addRight a₁) _ S₃]
      refine setIntegral_congr_fun hS₃ fun x hx ↦ ?_
      dsimp only [ψ]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim
            (not_lt.mpr ((by norm_num : (1 / 3 : ℝ) ≤ 2 / 3).trans hx.1) h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hx.1 h)),
        MeasureTheory.expChar_add_right,
        MeasureTheory.expChar_add_left, MeasureTheory.expChar_add_left, ha₁_vec, hper_k, mul_one]
      ring
    have : IsFiniteMeasure (volume.restrict threeIntervalSetIco) :=
      ⟨by
        rw [Measure.restrict_apply_univ, measure_congr threeIntervalSetIco_ae_eq,
          volume_threeIntervalSet]
        exact ENNReal.one_lt_top⟩
    rw [hI_S₁, hI_S₂, hI_S₃, MeasureTheory.fourierMeasure_def,
      ← setIntegral_congr_set threeIntervalSetIco_ae_eq]
    have hint_ω : IntegrableOn (MeasureTheory.expChar (ξ + MeasureTheory.zLatticeVec k))
        threeIntervalSetIco volume :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (MeasureTheory.measurable_expChar _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [MeasureTheory.norm_expChar])
    have hω12 : S₁ ∪ (a₁ +ᵥ S₃) ⊆ threeIntervalSetIco := by
      rw [hω_split]; exact Set.subset_union_left
    have hω3 : a₂ +ᵥ S₂ ⊆ threeIntervalSetIco := by
      rw [hω_split]; exact Set.subset_union_right
    rw [hω_split, setIntegral_union hd_a2 (hS₂.const_vadd a₂)
        (hint_ω.mono_set hω12) (hint_ω.mono_set hω3),
      setIntegral_union hd_a1 (hS₃.const_vadd a₁)
        (hint_ω.mono_set (Set.subset_union_left.trans hω12))
        (hint_ω.mono_set (Set.subset_union_right.trans hω12))]
    ring
  have hparseval :=
    ((isSpectrumOf_iff_tsum_parseval (volume.restrict (MeasureTheory.unitCubeIco 1))
      (Set.range (MeasureTheory.zLatticeVec (d := 1)))).mp hunit_spec).2 f
  rw [Measure.real_def, Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIco,
    ENNReal.toReal_one, one_mul, hf_norm_sq] at hparseval
  rw [MeasureTheory.spectralSum_def]
  let e := Equiv.ofInjective _ (MeasureTheory.zLatticeVec_injective 1)
  rw [← e.tsum_eq] at hparseval ⊢
  refine (tsum_congr fun k ↦ ?_).trans hparseval
  change ‖MeasureTheory.fourierMeasure (volume.restrict threeIntervalSet)
      (ξ + MeasureTheory.zLatticeVec k)‖ ^ 2 =
    ‖⟪f, expFuncLp (volume.restrict (MeasureTheory.unitCubeIco 1))
      (MeasureTheory.zLatticeVec k)⟫_ℂ‖ ^ 2
  rw [norm_inner_symm, hcoeff k]

/-- **Example 4.1 (product spectrality for the three-interval fundamental domain).** For any
finite Borel measure $\nu$ on $\mathbb{R}^m$, $\mathrm{vol}|_\Omega \times \nu$ is a finite
spectral measure if and only if $\nu$ is a finite spectral measure. -/
theorem isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff {m : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    IsFiniteSpectralMeasure (prodMeasure (volume.restrict threeIntervalSet) ν) ↔
      IsFiniteSpectralMeasure ν := by
  have : IsFiniteMeasure (volume.restrict threeIntervalSet) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_threeIntervalSet]; exact ENNReal.one_lt_top⟩
  refine ⟨fun hρ ↦ ?_, fun hν ↦ ?_⟩
  · have hZ : fourierZeroSet (volume.restrict threeIntervalSet) ∪ {0} =
        (MeasureTheory.zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [fourierZeroSet_restrict_threeIntervalSet, MeasureTheory.zLattice_def]
      exact Set.sdiff_union_of_subset
        (Set.singleton_subset_iff.mpr ⟨0, MeasureTheory.zLatticeVec_zero 1⟩)
    exact (isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq
      (MeasureTheory.zLattice 1) hZ hρ).1
  · have h3 : IsFiniteSpectralMeasure (volume.restrict threeIntervalSet) :=
      ⟨_, isSpectrumOf_restrict_threeIntervalSet_zLattice⟩
    exact h3.prodMeasure hν

/-- Spectral-set specialization of
`isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff`. -/
theorem isSpectralSet_prodSet_threeIntervalSet_iff {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    MeasureTheory.IsSpectralSet (prodSet threeIntervalSet Ω) ↔
      MeasureTheory.IsSpectralSet Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    and_iff_right (measurableSet_prodSet measurableSet_threeIntervalSet hmeas),
    and_iff_right hmeas, ← prodMeasure_restrict_volume,
    isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff]

end ThreeIntervalExample

/-! ### 3. Example 4.2: Rank-One Lattice Fourier Zeros and Non-Spectral Product -/

section RankOneLatticeExample

/-- The tent-square convolution measure
$\mu_0 = \mathrm{vol}|_{[0,1]^2} * \mathrm{vol}|_{-[0,1]^2}$ on $\mathbb{R}^2$. -/
@[expose] def tentSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (MeasureTheory.unitCubeIcc 2)) ∗
    (volume.restrict ((fun x ↦ -x) '' MeasureTheory.unitCubeIcc 2))

lemma tentSquareMeasure_def :
    tentSquareMeasure =
      (volume.restrict (MeasureTheory.unitCubeIcc 2)) ∗
        (volume.restrict ((fun x ↦ -x) '' MeasureTheory.unitCubeIcc 2)) := rfl

private lemma volume_restrict_neg_unitCube_eq :
    (volume.restrict ((fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) '' MeasureTheory.unitCubeIcc 2)) =
      (volume.restrict (MeasureTheory.unitCubeIcc 2)).map (fun x ↦ -x) :=
  ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving.restrict_image_emb
    (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
    (MeasureTheory.unitCubeIcc 2)).map_eq.symm

private lemma isProbabilityMeasure_tentSquareMeasure :
    IsProbabilityMeasure tentSquareMeasure := by
  have : IsProbabilityMeasure
      (volume.restrict
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) '' MeasureTheory.unitCubeIcc 2)) := by
    rw [volume_restrict_neg_unitCube_eq]
    exact ⟨by
      rw [Measure.map_apply continuous_neg.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  refine ⟨?_⟩
  rw [tentSquareMeasure_def]
  change ((volume.restrict (MeasureTheory.unitCubeIcc 2)).prod _).map
    (fun p ↦ p.1 + p.2) Set.univ = 1
  rw [Measure.map_apply (Continuous.measurable (by fun_prop)) MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, one_mul]

/-- The Fourier transform of $\mu_0 = \mathrm{vol}|_{[0,1]^2} * \mathrm{vol}|_{-[0,1]^2}$ is
nonnegative real-valued: $\widehat{\mu_0}(x) = |\widehat{\mathrm{vol}|_{[0,1]^2}}(x)|^2$. -/
theorem fourierMeasure_tentSquareMeasure (x : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.fourierMeasure tentSquareMeasure x =
      ((‖MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 2)) x‖ ^ 2 : ℝ) :
        ℂ) := by
  have hfin_neg : IsFiniteMeasure
      (volume.restrict
        ((fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) '' MeasureTheory.unitCubeIcc 2)) := by
    rw [volume_restrict_neg_unitCube_eq]
    exact ⟨by
      rw [Measure.map_apply continuous_neg.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
      exact ENNReal.one_lt_top⟩
  rw [tentSquareMeasure_def, MeasureTheory.fourierMeasure_conv, volume_restrict_neg_unitCube_eq,
    MeasureTheory.fourierMeasure_def (μ := (volume.restrict (MeasureTheory.unitCubeIcc 2)).map _),
    integral_map continuous_neg.aemeasurable
      (MeasureTheory.measurable_expChar x).aestronglyMeasurable]
  have hconj :
      (∫ y, MeasureTheory.expChar x (-y) ∂volume.restrict (MeasureTheory.unitCubeIcc 2)) =
        star (MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 2)) x) := by
    rw [MeasureTheory.fourierMeasure_def, Complex.star_def, ← integral_conj]
    congr 1; ext y; exact MeasureTheory.expChar_neg_right x y
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The four invertible $2 \times 2$ real matrices
$A_1 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$,
$A_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$,
$A_3 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, and
$A_4 = \begin{pmatrix} 1+\sqrt{2} & 1 \\ \sqrt{2} & 1 \end{pmatrix}$. -/
@[expose] def rankOneZeroMatrices : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => 1
  | 1 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 1 | 1, 1 => 1
  | 2 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => 0 | 1, 1 => 1
  | 3 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 + Real.sqrt 2 | 0, 1 => 1
      | 1, 0 => Real.sqrt 2 | 1, 1 => 1

lemma rankOneZeroMatrices_def :
    rankOneZeroMatrices =
      fun i : Fin 4 ↦ match i with
        | 0 => Matrix.of fun a b ↦ match a, b with
            | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
        | 1 => Matrix.of fun a b ↦ match a, b with
            | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1
        | 2 => Matrix.of fun a b ↦ match a, b with
            | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
        | 3 => Matrix.of fun a b ↦ match a, b with
            | 0, 0 => 1 + Real.sqrt 2 | 0, 1 => 1 | 1, 0 => Real.sqrt 2 | 1, 1 => 1 := by
  funext i; fin_cases i <;> rfl

/-- Each of the four matrices $A_i$ has determinant $1$. -/
theorem rankOneZeroMatrices_det (i : Fin 4) : (rankOneZeroMatrices i).det = 1 := by
  fin_cases i <;> simp [rankOneZeroMatrices, Matrix.det_fin_two]

/-- Each of the four matrices $A_i$ is invertible. -/
theorem isUnit_det_rankOneZeroMatrices (i : Fin 4) : IsUnit (rankOneZeroMatrices i).det := by
  rw [rankOneZeroMatrices_det]
  exact isUnit_one

/-- The probability measure $\mu = \frac{1}{4}\sum_{i=1}^4 (A_i^{-1})_\# \mu_0$ on $\mathbb{R}^2$
whose Fourier zero set is $(\mathbb{Z} \setminus \{0\}) \times \{0\}$. -/
@[expose] def rankOneZeroMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4,
    tentSquareMeasure.map
      ((rankOneZeroMatrices i).toEuclideanCLE (isUnit_det_rankOneZeroMatrices i).ne_zero).symm

lemma rankOneZeroMeasure_def :
    rankOneZeroMeasure =
      (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4,
        tentSquareMeasure.map
          ((rankOneZeroMatrices i).toEuclideanCLE
            (isUnit_det_rankOneZeroMatrices i).ne_zero).symm :=
  rfl

private def rankOneComponentMeasure (i : Fin 4) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  tentSquareMeasure.map
    ((rankOneZeroMatrices i).toEuclideanCLE (isUnit_det_rankOneZeroMatrices i).ne_zero).symm

private lemma isProbabilityMeasure_rankOneComponentMeasure (i : Fin 4) :
    IsProbabilityMeasure (rankOneComponentMeasure i) := by
  have := isProbabilityMeasure_tentSquareMeasure
  exact ⟨by
    rw [rankOneComponentMeasure,
      Measure.map_apply ((rankOneZeroMatrices i).toEuclideanCLE
        (isUnit_det_rankOneZeroMatrices i).ne_zero).symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `rankOneZeroMeasure` is a probability measure. -/
theorem isProbabilityMeasure_rankOneZeroMeasure :
    IsProbabilityMeasure rankOneZeroMeasure := by
  have : ∀ i : Fin 4, IsProbabilityMeasure (rankOneComponentMeasure i) :=
    isProbabilityMeasure_rankOneComponentMeasure
  refine ⟨?_⟩
  rw [rankOneZeroMeasure_def]
  change ((1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, rankOneComponentMeasure i) Set.univ = 1
  rw [smul_apply, Fin.sum_univ_four, add_apply, add_apply, add_apply]
  simp only [measure_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma rankOneCLE_symm_eq (i : Fin 4) (u v : EuclideanSpace ℝ (Fin 2))
    (h : (rankOneZeroMatrices i).toEuclideanCLE
      (isUnit_det_rankOneZeroMatrices i).ne_zero v = u) :
    ((rankOneZeroMatrices i).toEuclideanCLE
      (isUnit_det_rankOneZeroMatrices i).ne_zero).symm u = v := by
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]

private lemma toEuclideanCLE_fin_two_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    A.toEuclideanCLE hA v =
      WithLp.toLp 2 (fun i : Fin 2 ↦ A i 0 * v 0 + A i 1 * v 1) := by
  ext i
  change ((A.toEuclideanCLE hA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v) i = _
  rw [Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]

private lemma rankOneComponent_adjoint_coords (x : EuclideanSpace ℝ (Fin 2)) :
    let L : Fin 4 → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i ↦
      ((rankOneZeroMatrices i).toEuclideanCLE (isUnit_det_rankOneZeroMatrices i).ne_zero).symm
    (L 0).toContinuousLinearMap.adjoint x 0 = x 0 ∧
      (L 0).toContinuousLinearMap.adjoint x 1 = x 1 ∧
      (L 1).toContinuousLinearMap.adjoint x 0 = x 0 - x 1 ∧
      (L 1).toContinuousLinearMap.adjoint x 1 = x 1 ∧
      (L 2).toContinuousLinearMap.adjoint x 0 = x 0 ∧
      (L 2).toContinuousLinearMap.adjoint x 1 = x 1 - x 0 ∧
      (L 3).toContinuousLinearMap.adjoint x 0 = x 0 - Real.sqrt 2 * x 1 ∧
      (L 3).toContinuousLinearMap.adjoint x 1 = (1 + Real.sqrt 2) * x 1 - x 0 := by
  intro L
  have hadj : ∀ (i : Fin 4) (u : EuclideanSpace ℝ (Fin 2)),
      ⟪(L i).toContinuousLinearMap.adjoint x, u⟫_ℝ = ⟪x, L i u⟫_ℝ := fun i u ↦
    ContinuousLinearMap.adjoint_inner_left (L i).toContinuousLinearMap u x
  have h0_eq : L 0 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    rankOneCLE_symm_eq 0 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h1_eq : L 0 (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 :=
    rankOneCLE_symm_eq 0 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h10_eq : L 1 (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 :=
    rankOneCLE_symm_eq 1 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h11_eq : L 1 (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 :=
    rankOneCLE_symm_eq 1 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h20_eq : L 2 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    rankOneCLE_symm_eq 2 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h21_eq : L 2 (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1 :=
    rankOneCLE_symm_eq 2 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h30_eq : L 3 (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 - Real.sqrt 2 • EuclideanSpace.single 1 1 :=
    rankOneCLE_symm_eq 3 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have h31_eq : L 3 (EuclideanSpace.single 1 1) =
      (1 + Real.sqrt 2) • EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1 :=
    rankOneCLE_symm_eq 3 _ _ (by
      rw [toEuclideanCLE_fin_two_apply]
      ext k; fin_cases k <;> simp [rankOneZeroMatrices, EuclideanSpace.single])
  have he0 : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪y, EuclideanSpace.single 0 1⟫_ℝ = y 0 := fun y ↦ by
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have he1 : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪y, EuclideanSpace.single 1 1⟫_ℝ = y 1 := fun y ↦ by
    simp [PiLp.inner_apply, EuclideanSpace.single]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← he0, hadj 0, h0_eq, he0]
  · rw [← he1, hadj 0, h1_eq, he1]
  · rw [← he0, hadj 1, h10_eq, inner_sub_right, he0, he1]
  · rw [← he1, hadj 1, h11_eq, he1]
  · rw [← he0, hadj 2, h20_eq, he0]
  · rw [← he1, hadj 2, h21_eq, inner_sub_right, he1, he0]
  · rw [← he0, hadj 3, h30_eq, inner_sub_right, inner_smul_right, he0, he1]
  · rw [← he1, hadj 3, h31_eq, inner_sub_right, inner_smul_right, he1, he0]

private lemma fourierMeasure_rankOneZeroMeasure (x : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.fourierMeasure rankOneZeroMeasure x =
      (1 / 4 : ℂ) * ∑ i : Fin 4, MeasureTheory.fourierMeasure (rankOneComponentMeasure i) x := by
  have : ∀ i : Fin 4, IsProbabilityMeasure (rankOneComponentMeasure i) :=
    isProbabilityMeasure_rankOneComponentMeasure
  rw [rankOneZeroMeasure_def]
  change MeasureTheory.fourierMeasure
      ((1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, rankOneComponentMeasure i) x = _
  rw [MeasureTheory.fourierMeasure_smul, Fin.sum_univ_four,
    MeasureTheory.fourierMeasure_add, MeasureTheory.fourierMeasure_add,
    MeasureTheory.fourierMeasure_add, Fin.sum_univ_four]
  have h14 : (((1 / 4 : ℝ≥0∞)).toReal : ℂ) = (1 / 4 : ℂ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    push_cast; rfl
  rw [h14]

private lemma fourierMeasure_rankOneComponent_eq_zero_iff (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.fourierMeasure (rankOneComponentMeasure i) x = 0 ↔
      let y := (((rankOneZeroMatrices i).toEuclideanCLE
        (isUnit_det_rankOneZeroMatrices i).ne_zero).symm).toContinuousLinearMap.adjoint x
      y 0 ∈ Set.range (Int.cast : ℤ → ℝ) \ {0} ∨
        y 1 ∈ Set.range (Int.cast : ℤ → ℝ) \ {0} := by
  change MeasureTheory.fourierMeasure
      (tentSquareMeasure.map
        (((rankOneZeroMatrices i).toEuclideanCLE
          (isUnit_det_rankOneZeroMatrices i).ne_zero).symm).toContinuousLinearMap) x = 0 ↔ _
  rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_tentSquareMeasure,
    Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero, ← mem_fourierZeroSet_iff,
    fourierZeroSet_restrict_unitCube 2]
  simp only [Set.mem_ofPred_eq, Fin.exists_fin_two]

private lemma forall_fin_four_iff (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- **Example 4.2 (rank-one lattice Fourier zero set).** For the measure
$\mu = \mathrm{rankOneZeroMeasure}$ on $\mathbb{R}^2$,
$\mathcal{Z}(\widehat{\mu}) \cup \{0\} = \mathbb{Z} \times \{0\}$. -/
theorem fourierZeroSet_rankOneZeroMeasure_union_zero :
    fourierZeroSet rankOneZeroMeasure ∪ {0} =
      {x : EuclideanSpace ℝ (Fin 2) | (∃ k : ℤ, x 0 = (k : ℝ)) ∧ x 1 = 0} := by
  have hZ_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ fourierZeroSet rankOneZeroMeasure ↔
        ∀ i : Fin 4, MeasureTheory.fourierMeasure (rankOneComponentMeasure i) x = 0 := fun x ↦ by
    rw [mem_fourierZeroSet_iff, fourierMeasure_rankOneZeroMeasure, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
    have hnonneg : ∀ i : Fin 4,
        ∃ r : ℝ, 0 ≤ r ∧ MeasureTheory.fourierMeasure (rankOneComponentMeasure i) x = (r : ℂ) :=
      fun i ↦ by
        change ∃ r : ℝ, 0 ≤ r ∧ MeasureTheory.fourierMeasure
          (tentSquareMeasure.map
            (((rankOneZeroMatrices i).toEuclideanCLE
              (isUnit_det_rankOneZeroMatrices i).ne_zero).symm).toContinuousLinearMap) x = (r : ℂ)
        rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_tentSquareMeasure]
        exact ⟨_, sq_nonneg _, rfl⟩
    choose r hr_nn hr_eq using hnonneg
    simp_rw [hr_eq, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hr_nn i]
    refine forall_congr' fun i ↦ ?_
    simp only [Finset.mem_univ, true_implies]
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, hZ_iff,
    forall_fin_four_iff, fourierMeasure_rankOneComponent_eq_zero_iff]
  obtain ⟨hc00, hc01, hc10, hc11, hc20, hc21, hc30, hc31⟩ := rankOneComponent_adjoint_coords x
  dsimp only at hc00 hc01 hc10 hc11 hc20 hc21 hc30 hc31
  rw [hc00, hc01, hc10, hc11, hc20, hc21, hc30, hc31]
  simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hS1, hS2, hS3, hS4⟩ | rfl)
    · have hZ2 : (∃ k₀ : ℤ, x 0 = (k₀ : ℝ)) ∧ (∃ k₁ : ℤ, x 1 = (k₁ : ℝ)) := by
        rcases hS1 with ⟨⟨k₀, hk₀⟩, _⟩ | ⟨⟨k₁, hk₁⟩, _⟩
        · refine ⟨⟨k₀, hk₀.symm⟩, ?_⟩
          rcases hS2 with ⟨⟨m, hm⟩, _⟩ | ⟨⟨k₁, hk₁⟩, _⟩
          · exact ⟨k₀ - m, by push_cast; linarith⟩
          · exact ⟨k₁, hk₁.symm⟩
        · refine ⟨?_, ⟨k₁, hk₁.symm⟩⟩
          rcases hS3 with ⟨⟨k₀, hk₀⟩, _⟩ | ⟨⟨m, hm⟩, _⟩
          · exact ⟨k₀, hk₀.symm⟩
          · exact ⟨k₁ - m, by push_cast; linarith⟩
      obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩ := hZ2
      refine ⟨⟨k₀, hk₀⟩, ?_⟩
      have hk₁0 : k₁ = 0 := by
        rcases hS4 with ⟨⟨m, hm⟩, _⟩ | ⟨⟨m, hm⟩, _⟩
        · by_contra hk1_ne
          rw [hk₀, hk₁] at hm
          have hrat : (Real.sqrt 2 : ℝ) = ((k₀ - m : ℤ) : ℝ) / (k₁ : ℝ) := by
            rw [eq_div_iff (Int.cast_ne_zero.mpr hk1_ne)]; push_cast; linarith
          push_cast at hrat
          exact irrational_sqrt_two
            ⟨((k₀ - m : ℤ) : ℚ) / (k₁ : ℚ), by push_cast; exact hrat.symm⟩
        · by_contra hk1_ne
          rw [hk₀, hk₁] at hm
          have hrat : (Real.sqrt 2 : ℝ) = ((m + k₀ - k₁ : ℤ) : ℝ) / (k₁ : ℝ) := by
            rw [eq_div_iff (Int.cast_ne_zero.mpr hk1_ne)]; push_cast; linarith
          push_cast at hrat
          exact irrational_sqrt_two
            ⟨((m + k₀ - k₁ : ℤ) : ℚ) / (k₁ : ℚ), by push_cast; exact hrat.symm⟩
      rw [hk₁, hk₁0, Int.cast_zero]
    · exact ⟨⟨0, by simp⟩, by simp⟩
  · rintro ⟨⟨k₀, hk₀⟩, hx1⟩
    by_cases hk₀0 : k₀ = 0
    · right; ext i; fin_cases i
      · simp [hk₀, hk₀0]
      · simp [hx1]
    · left
      have hk_ne : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀0
      refine ⟨Or.inl ⟨⟨k₀, hk₀.symm⟩, hk₀ ▸ hk_ne⟩,
        Or.inl ⟨⟨k₀, by simp [hk₀, hx1]⟩, by simp [hk₀, hx1, hk_ne]⟩,
        Or.inl ⟨⟨k₀, hk₀.symm⟩, hk₀ ▸ hk_ne⟩,
        Or.inl ⟨⟨k₀, by simp [hk₀, hx1]⟩, by simp [hk₀, hx1, hk_ne]⟩⟩

/-- **Example 4.2 (the rank-one lattice is not a spectrum of $\mu$).** The lattice
$\mathbb{Z} \times \{0\}$ is not a spectrum of `rankOneZeroMeasure`. -/
theorem not_isSpectrumOf_rankOneZeroMeasure_rankOneLattice :
    ¬ IsSpectrumOf rankOneZeroMeasure
      {x : EuclideanSpace ℝ (Fin 2) | (∃ k : ℤ, x 0 = (k : ℝ)) ∧ x 1 = 0} := by
  intro hspec
  have := isProbabilityMeasure_rankOneZeroMeasure
  have := isProbabilityMeasure_rankOneComponentMeasure 3
  let Γ₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (∃ k : ℤ, x 0 = (k : ℝ)) ∧ x 1 = 0}
  have horth3 : IsExpOrthogonalSet (rankOneComponentMeasure 3) Γ₀ := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    have hdiff_mem : γ₁ - γ₂ ∈ Γ₀ := by
      obtain ⟨⟨k₁, hk₁⟩, hy₁⟩ := hγ₁
      obtain ⟨⟨k₂, hk₂⟩, hy₂⟩ := hγ₂
      exact ⟨⟨k₁ - k₂, by simp [hk₁, hk₂]⟩, by simp [hy₁, hy₂]⟩
    have hdiff_Z : γ₁ - γ₂ ∈ fourierZeroSet rankOneZeroMeasure := by
      have hu : γ₁ - γ₂ ∈ fourierZeroSet rankOneZeroMeasure ∪ {0} := by
        rw [fourierZeroSet_rankOneZeroMeasure_union_zero]; exact hdiff_mem
      rw [Set.mem_union, Set.mem_singleton_iff] at hu
      exact hu.resolve_right (sub_ne_zero.mpr hne)
    rw [mem_fourierZeroSet_iff, fourierMeasure_rankOneZeroMeasure, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0), Fin.sum_univ_four] at hdiff_Z
    have hnonneg : ∀ i : Fin 4,
        ∃ r : ℝ, 0 ≤ r ∧
          MeasureTheory.fourierMeasure (rankOneComponentMeasure i) (γ₁ - γ₂) = (r : ℂ) :=
      fun i ↦ by
        change ∃ r : ℝ, 0 ≤ r ∧ MeasureTheory.fourierMeasure
          (tentSquareMeasure.map
            (((rankOneZeroMatrices i).toEuclideanCLE
              (isUnit_det_rankOneZeroMatrices i).ne_zero).symm).toContinuousLinearMap)
          (γ₁ - γ₂) = (r : ℂ)
        rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_tentSquareMeasure]
        exact ⟨_, sq_nonneg _, rfl⟩
    choose r hr_nn hr_eq using hnonneg
    simp_rw [hr_eq, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hdiff_Z
    have hr3 : r 3 = 0 := by linarith [hr_nn 0, hr_nn 1, hr_nn 2, hr_nn 3]
    rw [hr_eq 3, hr3, Complex.ofReal_zero]
  let ξ₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => 0 | 1 => 1)
  have hvanish012 : ∀ γ ∈ Γ₀,
      MeasureTheory.fourierMeasure (rankOneComponentMeasure 0) (ξ₀ + γ) = 0 ∧
        MeasureTheory.fourierMeasure (rankOneComponentMeasure 1) (ξ₀ + γ) = 0 ∧
        MeasureTheory.fourierMeasure (rankOneComponentMeasure 2) (ξ₀ + γ) = 0 := by
    rintro γ ⟨⟨k, hk⟩, hγ1⟩
    have h0 : (ξ₀ + γ) 0 = (k : ℝ) := by simp [ξ₀, hk]
    have h1 : (ξ₀ + γ) 1 = 1 := by simp [ξ₀, hγ1]
    obtain ⟨hc00, hc01, hc10, hc11, hc20, hc21, _, _⟩ := rankOneComponent_adjoint_coords (ξ₀ + γ)
    dsimp only at hc00 hc01 hc10 hc11 hc20 hc21
    simp only [fourierMeasure_rankOneComponent_eq_zero_iff, Set.mem_sdiff, Set.mem_range,
      Set.mem_singleton_iff]
    rw [hc01, hc11, hc20, hc21, h0, h1]
    refine ⟨Or.inr ⟨⟨1, by norm_num⟩, by norm_num⟩,
      Or.inr ⟨⟨1, by norm_num⟩, by norm_num⟩, ?_⟩
    by_cases hk1 : k = 1
    · exact Or.inl ⟨⟨1, by simp [hk1]⟩, by simp [hk1]⟩
    · refine Or.inr ⟨⟨1 - k, by push_cast; ring⟩, ?_⟩
      have hk_ne1 : (k : ℝ) ≠ 1 := by exact_mod_cast hk1
      intro hsub
      exact hk_ne1 (sub_eq_zero.mp hsub).symm
  have hterm : ∀ γ : Γ₀,
      ‖MeasureTheory.fourierMeasure rankOneZeroMeasure (ξ₀ + γ.1)‖ ^ 2 =
        (1 / 16 : ℝ) *
          ‖MeasureTheory.fourierMeasure (rankOneComponentMeasure 3) (ξ₀ + γ.1)‖ ^ 2 :=
    fun γ ↦ by
      obtain ⟨hv0, hv1, hv2⟩ := hvanish012 γ.1 γ.2
      rw [fourierMeasure_rankOneZeroMeasure, Fin.sum_univ_four, hv0, hv1, hv2,
        zero_add, zero_add, zero_add, norm_mul, mul_pow]
      norm_num
  have hsum_le : MeasureTheory.spectralSum rankOneZeroMeasure Γ₀ ξ₀ ≤ 1 / 16 := by
    rw [MeasureTheory.spectralSum_def]
    simp_rw [hterm]
    rw [tsum_mul_left, ← MeasureTheory.spectralSum_def]
    have hbessel := ((isExpOrthogonalSet_iff_spectralSum_le (rankOneComponentMeasure 3) Γ₀).mp
      horth3 ξ₀).2
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one, one_pow] at hbessel
    linarith
  have hsum_eq := (isSpectrumOf_iff_spectralSum_eq rankOneZeroMeasure Γ₀).mp hspec ξ₀
  rw [Measure.real_def, measure_univ, ENNReal.toReal_one, one_pow] at hsum_eq
  linarith

/-- **Example 4.2 (failure of product spectrality when Fourier zeros generate a proper subgroup).**
For any finite Borel measure $\nu$ on $\mathbb{R}^m$, $\mu \times \nu$ is never a finite
spectral measure, where $\mu = \mathrm{rankOneZeroMeasure}$. -/
theorem not_isFiniteSpectralMeasure_prodMeasure_rankOneZeroMeasure {m : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    ¬ IsFiniteSpectralMeasure (prodMeasure rankOneZeroMeasure ν) := by
  have := isProbabilityMeasure_rankOneZeroMeasure
  let Γ₀ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | (∃ k : ℤ, x 0 = (k : ℝ)) ∧ x 1 = 0}
      zero_mem' := ⟨⟨0, by simp⟩, by simp⟩
      add_mem' := by
        rintro a b ⟨⟨k₁, hk₁⟩, ha1⟩ ⟨⟨k₂, hk₂⟩, hb1⟩
        exact ⟨⟨k₁ + k₂, by simp [hk₁, hk₂]⟩, by simp [ha1, hb1]⟩
      neg_mem' := by
        rintro a ⟨⟨k, hk⟩, ha1⟩
        exact ⟨⟨-k, by simp [hk]⟩, by simp [ha1]⟩ }
  intro hprod
  have hspec_Γ₀ :=
    (isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq
      Γ₀ fourierZeroSet_rankOneZeroMeasure_union_zero hprod).2
  exact not_isSpectrumOf_rankOneZeroMeasure_rankOneLattice hspec_Γ₀

end RankOneLatticeExample

end Papers.arxiv_2607_01500
