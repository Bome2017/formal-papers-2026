module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiregular.VectorSobolev
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Core Definitions for Weakly Quasiregular Mappings and Distributional Degree

This module formalizes the foundational definitions from Section 1 of Stanislav Hencl and Yi Ru-Ya
Zhang, *Bounded Continuous weak quasiregular mappings that fail to be quasiregular*
(`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`):

1. **Weakly $K$-quasiregular and $K$-quasiregular mappings**
   (`Papers.«arxiv-2605.01535».IsWeaklyQuasiregular`, `Papers.«arxiv-2605.01535».IsQuasiregular`),
   together with equivalence to the sphere-extrema dilatation inequality
   $\max_{\xi \in \mathbb{S}^{n-1}} \|Df(x)\xi\| \le K \min_{\xi \in \mathbb{S}^{n-1}} \|Df(x)\xi\|$
   and two-way comparison with the outer distortion inequality $\|Df(x)\|^n \le K |\det Df(x)|$
   (`Papers.«arxiv-2605.01535».IsDistortionQuasiregular`).
2. **The Iwaniec–Martin regularity conjectures**
   (`Papers.«arxiv-2605.01535».IwaniecMartinConjecture` and
   `Papers.«arxiv-2605.01535».IwaniecMartinWeakLpConjecture`).
3. **The $L^1$-blowup singular set** `Papers.«arxiv-2605.01535».singularSet`.
4. **The distributional Jacobian** `Papers.«arxiv-2605.01535».distributionalJacobian`, **ball
   distributional degree** `Papers.«arxiv-2605.01535».HasDistributionalDegreeOnBall`, and the
   **weakly orientation-preserving class**
   `Papers.«arxiv-2605.01535».IsWeaklyOrientationPreservingOnBalls`.

## Main declarations

* `Papers.«arxiv-2605.01535».IsWeaklyQuasiregular`,
  `Papers.«arxiv-2605.01535».isWeaklyQuasiregular_iff_sSup_le_mul_sInf`.
* `Papers.«arxiv-2605.01535».IsQuasiregular`.
* `Papers.«arxiv-2605.01535».IsDistortionQuasiregular`,
  `Papers.«arxiv-2605.01535».IsWeaklyQuasiregular.isDistortionQuasiregular`,
  `Papers.«arxiv-2605.01535».IsDistortionQuasiregular.isWeaklyQuasiregular`.
* `Papers.«arxiv-2605.01535».IwaniecMartinConjecture`,
  `Papers.«arxiv-2605.01535».IwaniecMartinWeakLpConjecture`.
* `Papers.«arxiv-2605.01535».singularSet`.
* `Papers.«arxiv-2605.01535».distributionalJacobian`,
  `Papers.«arxiv-2605.01535».HasDistributionalDegreeOnBall`,
  `Papers.«arxiv-2605.01535».IsWeaklyOrientationPreservingOnBalls`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 233–237: `IsWeaklyQuasiregular`, `IsQuasiregular`.
  * Lines 241–248 (`\begin{conj}`, `\eqref{weak IM}`): `IwaniecMartinConjecture`,
    `IwaniecMartinWeakLpConjecture`.
  * Lines 272–275: `singularSet`.
  * Lines 286–307: `distributionalJacobian`, `HasDistributionalDegreeOnBall`,
    `IsWeaklyOrientationPreservingOnBalls`.
  * Line 310: `IsDistortionQuasiregular`.

-/

@[expose] public section

noncomputable section

open Filter Gradient MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section QuasiregularDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A mapping `f : E → E` of class `W^{1,1}_loc(Ω; E)` on an open set `Ω ⊆ E` is **weakly
`K`-quasiregular** (`1 ≤ K`) if its weak Jacobian determinant `det Df` is non-sign-changing almost
everywhere on `Ω` (`det Df ≥ 0` a.e. or `det Df ≤ 0` a.e.) and its directional stretching on the
unit sphere satisfies `‖Df(x) ξ‖ ≤ K ‖Df(x) η‖` for all `ξ, η ∈ sphere 0 1` at almost every
`x ∈ Ω`. -/
def IsWeaklyQuasiregular (K : ℝ) (Ω : Opens E) (f : E → E) : Prop :=
  1 ≤ K ∧
    MemW1pLoc volume Ω 1 f ∧
    ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
      (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ∀ ξ ∈ sphere (0 : E) 1, ∀ η ∈ sphere (0 : E) 1,
        ‖weakFDeriv Ω f x ξ‖ ≤ K * ‖weakFDeriv Ω f x η‖

/-- Unfolding identity for `IsWeaklyQuasiregular`. -/
theorem isWeaklyQuasiregular_def (K : ℝ) (Ω : Opens E) (f : E → E) :
    IsWeaklyQuasiregular K Ω f =
      (1 ≤ K ∧
        MemW1pLoc volume Ω 1 f ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
          (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E),
          ∀ ξ ∈ sphere (0 : E) 1, ∀ η ∈ sphere (0 : E) 1,
            ‖weakFDeriv Ω f x ξ‖ ≤ K * ‖weakFDeriv Ω f x η‖) := rfl

@[simp, grind =]
theorem isWeaklyQuasiregular_iff {K : ℝ} {Ω : Opens E} {f : E → E} :
    IsWeaklyQuasiregular K Ω f ↔
      1 ≤ K ∧
        MemW1pLoc volume Ω 1 f ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
          (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E),
          ∀ ξ ∈ sphere (0 : E) 1, ∀ η ∈ sphere (0 : E) 1,
            ‖weakFDeriv Ω f x ξ‖ ≤ K * ‖weakFDeriv Ω f x η‖ := Iff.rfl

/-- Weak `K`-quasiregularity is monotone in the distortion constant `K`. -/
theorem IsWeaklyQuasiregular.mono_const {K K' : ℝ} {Ω : Opens E} {f : E → E}
    (hf : IsWeaklyQuasiregular K Ω f) (hKK' : K ≤ K') : IsWeaklyQuasiregular K' Ω f := by
  refine ⟨hf.1.trans hKK', hf.2.1, hf.2.2.1, hf.2.2.2.mono fun x hx ξ hξ η hη ↦ ?_⟩
  exact (hx ξ hξ η hη).trans (mul_le_mul_of_nonneg_right hKK' (norm_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Equivalence between the pointwise unit-sphere directional bound and the sphere-supremum /
sphere-infimum dilatation inequality `sup_{ξ ∈ S} ‖L ξ‖ ≤ K * inf_{η ∈ S} ‖L η‖` when
`1 ≤ finrank ℝ E`. -/
theorem forall_sphere_norm_le_mul_iff_sSup_le_mul_sInf (h1 : 1 ≤ finrank ℝ E)
    {K : ℝ} (hK : 0 ≤ K) (L : E →L[ℝ] E) :
    (∀ ξ ∈ sphere (0 : E) 1, ∀ η ∈ sphere (0 : E) 1, ‖L ξ‖ ≤ K * ‖L η‖) ↔
      sSup ((fun ξ ↦ ‖L ξ‖) '' sphere (0 : E) 1) ≤
        K * sInf ((fun η ↦ ‖L η‖) '' sphere (0 : E) 1) := by
  have hpos_dim : 0 < finrank ℝ E := Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos_dim
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have himg_ne : ((fun ξ ↦ ‖L ξ‖) '' sphere (0 : E) 1).Nonempty := hne.image _
  have hcomp : IsCompact (sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hcont : Continuous (fun ξ : E ↦ ‖L ξ‖) := L.continuous.norm
  have hbdd_above : BddAbove ((fun ξ ↦ ‖L ξ‖) '' sphere (0 : E) 1) :=
    (hcomp.image hcont).bddAbove
  have hbdd_below : BddBelow ((fun ξ ↦ ‖L ξ‖) '' sphere (0 : E) 1) :=
    (hcomp.image hcont).bddBelow
  constructor
  · intro h
    refine csSup_le himg_ne ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    by_cases hK0 : K = 0
    · subst hK0
      have h0 := h ξ hξ ξ hξ
      simpa using h0
    · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      rw [← div_le_iff₀' hKpos]
      refine le_csInf himg_ne ?_
      rintro _ ⟨η, hη, rfl⟩
      rw [div_le_iff₀' hKpos]
      exact h ξ hξ η hη
  · intro h ξ hξ η hη
    calc ‖L ξ‖ ≤ sSup ((fun ζ ↦ ‖L ζ‖) '' sphere (0 : E) 1) :=
          le_csSup hbdd_above ⟨ξ, hξ, rfl⟩
      _ ≤ K * sInf ((fun ζ ↦ ‖L ζ‖) '' sphere (0 : E) 1) := h
      _ ≤ K * ‖L η‖ :=
          mul_le_mul_of_nonneg_left (csInf_le hbdd_below ⟨η, hη, rfl⟩) hK

/-- Characterization of `IsWeaklyQuasiregular` in terms of `sSup` and `sInf` on `sphere 0 1`. -/
theorem isWeaklyQuasiregular_iff_sSup_le_mul_sInf (h1 : 1 ≤ finrank ℝ E)
    {K : ℝ} {Ω : Opens E} {f : E → E} :
    IsWeaklyQuasiregular K Ω f ↔
      1 ≤ K ∧
        MemW1pLoc volume Ω 1 f ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
          (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E),
          sSup ((fun ξ ↦ ‖weakFDeriv Ω f x ξ‖) '' sphere (0 : E) 1) ≤
            K * sInf ((fun η ↦ ‖weakFDeriv Ω f x η‖) '' sphere (0 : E) 1) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun x hx ↦
      (forall_sphere_norm_le_mul_iff_sSup_le_mul_sInf h1 (zero_le_one.trans h.1) _).1 hx⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun x hx ↦
      (forall_sphere_norm_le_mul_iff_sSup_le_mul_sInf h1 (zero_le_one.trans h.1) _).2 hx⟩⟩

/-- A mapping `f : E → E` is **`K`-quasiregular** on `Ω` if it is weakly `K`-quasiregular on `Ω`
and belongs to the critical local Sobolev space `W^{1, n}_loc(Ω; E)` where `n = finrank ℝ E`. -/
def IsQuasiregular (K : ℝ) (Ω : Opens E) (f : E → E) : Prop :=
  MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f ∧ IsWeaklyQuasiregular K Ω f

/-- Unfolding identity for `IsQuasiregular`. -/
theorem isQuasiregular_def (K : ℝ) (Ω : Opens E) (f : E → E) :
    IsQuasiregular K Ω f =
      (MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f ∧
        IsWeaklyQuasiregular K Ω f) := rfl

@[simp, grind =]
theorem isQuasiregular_iff {K : ℝ} {Ω : Opens E} {f : E → E} :
    IsQuasiregular K Ω f ↔
      MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f ∧
        IsWeaklyQuasiregular K Ω f := Iff.rfl

/-- Every `K`-quasiregular mapping is weakly `K`-quasiregular. -/
theorem IsQuasiregular.isWeaklyQuasiregular {K : ℝ} {Ω : Opens E} {f : E → E}
    (hf : IsQuasiregular K Ω f) : IsWeaklyQuasiregular K Ω f := hf.2

/-- Every `K`-quasiregular mapping belongs to `W^{1, n}_loc(Ω; E)`. -/
theorem IsQuasiregular.memW1pLoc {K : ℝ} {Ω : Opens E} {f : E → E}
    (hf : IsQuasiregular K Ω f) :
    MemW1pLoc volume Ω (ENNReal.ofReal (finrank ℝ E : ℝ)) f := hf.1

/-- `K`-quasiregularity is monotone in `K`. -/
theorem IsQuasiregular.mono_const {K K' : ℝ} {Ω : Opens E} {f : E → E}
    (hf : IsQuasiregular K Ω f) (hKK' : K ≤ K') : IsQuasiregular K' Ω f :=
  ⟨hf.1, hf.2.mono_const hKK'⟩

/-- Outer-distortion form of weak `K`-quasiregularity: `f ∈ W^{1,1}_loc(Ω; E)` has
non-sign-changing weak Jacobian determinant and satisfies `‖Df(x)‖^n ≤ K |det Df(x)|` a.e.
on `Ω`. -/
def IsDistortionQuasiregular (K : ℝ) (Ω : Opens E) (f : E → E) : Prop :=
  1 ≤ K ∧
    MemW1pLoc volume Ω 1 f ∧
    ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
      (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖weakFDeriv Ω f x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f x).det|

theorem isDistortionQuasiregular_def (K : ℝ) (Ω : Opens E) (f : E → E) :
    IsDistortionQuasiregular K Ω f =
      (1 ≤ K ∧
        MemW1pLoc volume Ω 1 f ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
          (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E),
          ‖weakFDeriv Ω f x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f x).det|) := rfl

@[simp, grind =]
theorem isDistortionQuasiregular_iff {K : ℝ} {Ω : Opens E} {f : E → E} :
    IsDistortionQuasiregular K Ω f ↔
      1 ≤ K ∧
        MemW1pLoc volume Ω 1 f ∧
        ((∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (weakFDeriv Ω f x).det) ∨
          (∀ᵐ x ∂volume.restrict (Ω : Set E), (weakFDeriv Ω f x).det ≤ 0)) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E),
          ‖weakFDeriv Ω f x‖ ^ finrank ℝ E ≤ K * |(weakFDeriv Ω f x).det| := Iff.rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_det_le_prod_norm_basis {n : ℕ} (hn : finrank ℝ E = n)
    (b : OrthonormalBasis (Fin n) ℝ E) (T : E →L[ℝ] E) :
    |T.det| ≤ ∏ i : Fin n, ‖T (b i)‖ := by
  let gs : OrthonormalBasis (Fin n) ℝ E :=
    InnerProductSpace.gramSchmidtOrthonormalBasis (hn.trans (Fintype.card_fin n).symm)
      (fun i ↦ T (b i))
  have hunit : |(gs.toBasis.toMatrix b.toBasis).det| = 1 := by
    simpa [Module.Basis.det_apply, Real.norm_eq_abs] using gs.det_to_matrix_orthonormalBasis b
  have hmat : gs.toBasis.toMatrix (fun i ↦ T (b i)) =
      gs.toBasis.toMatrix b.toBasis * LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap := by
    have h1 := LinearMap.toMatrix_comp b.toBasis b.toBasis gs.toBasis LinearMap.id T.toLinearMap
    rw [LinearMap.id_comp, LinearMap.toMatrix_id_eq_basis_toMatrix] at h1
    rw [← h1]
    ext r c
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hdet_eq : |T.det| = |gs.toBasis.det (fun i ↦ T (b i))| := by
    change |LinearMap.det T.toLinearMap| = _
    rw [← LinearMap.det_toMatrix b.toBasis T.toLinearMap, Module.Basis.det_apply, hmat,
      Matrix.det_mul, abs_mul, hunit, one_mul]
  rw [hdet_eq, InnerProductSpace.gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ ?_
  exact (abs_real_inner_le_norm (gs c) (T (b c))).trans (by rw [gs.orthonormal.1 c, one_mul])

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise comparison: if `‖L ξ‖ ≤ K ‖L η‖` for all unit vectors `ξ, η` (`1 ≤ K` and
`1 ≤ finrank ℝ E`), then `‖L‖ ^ finrank ℝ E ≤ K ^ (finrank ℝ E - 1) * |L.det|`. -/
theorem opNorm_pow_le_mul_abs_det_of_forall_sphere (h1 : 1 ≤ finrank ℝ E)
    {K : ℝ} (hK : 1 ≤ K) (L : E →L[ℝ] E)
    (hL : ∀ ξ ∈ sphere (0 : E) 1, ∀ η ∈ sphere (0 : E) 1, ‖L ξ‖ ≤ K * ‖L η‖) :
    ‖L‖ ^ finrank ℝ E ≤ K ^ (finrank ℝ E - 1) * |L.det| := by
  have hpos_dim : 0 < finrank ℝ E := Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos_dim
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  by_cases hL0 : L = 0
  · subst hL0; rw [norm_zero, zero_pow hpos_dim.ne']; positivity
  · have hLnorm_pos : 0 < ‖L‖ := norm_pos_iff.2 hL0
    have hunit_lb : ∀ η ∈ sphere (0 : E) 1, ‖L‖ ≤ K * ‖L η‖ := fun η hη ↦ by
      refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg hKpos.le (norm_nonneg _)) fun v ↦ ?_
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_mem : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
        have hstep := hL (‖v‖⁻¹ • v) hv_mem η hη
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_le_iff₀ (norm_pos_iff.2 hv)] at hstep
        linarith [mul_comm ‖v‖ (K * ‖L η‖), mul_assoc K ‖L η‖ ‖v‖]
    have hinj : Function.Injective L := by
      intro x₁ x₂ hxeq
      rw [← sub_eq_zero]
      by_contra hv0
      set v := x₁ - x₂
      have hv_mem : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
      have hpos := hunit_lb _ hv_mem
      have hzero : L (‖v‖⁻¹ • v) = 0 := by rw [map_smul, map_sub, sub_eq_zero.2 hxeq, smul_zero]
      rw [hzero, norm_zero, mul_zero] at hpos
      linarith
    let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
    let L_inv : E →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp_id : L.toLinearMap.comp L_inv.toLinearMap = LinearMap.id := by
      ext v; exact e.apply_symm_apply v
    have hdet_mul : L.det * L_inv.det = 1 := by
      change LinearMap.det L.toLinearMap * LinearMap.det L_inv.toLinearMap = 1
      rw [← LinearMap.det_comp, hcomp_id, LinearMap.det_id]
    have hL_inv_le : ‖L_inv‖ ≤ K * ‖L‖⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound L_inv (by positivity) fun v ↦ ?_
      by_cases hv : v = 0
      · subst hv; simp
      · set w := L_inv v
        have hw : w ≠ 0 := fun hw0 ↦ hv (by
          have : L w = v := e.apply_symm_apply v
          rw [hw0, map_zero] at this; exact this.symm)
        have hw_mem : ‖w‖⁻¹ • w ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
        have h1' := hunit_lb _ hw_mem
        have hLw : L w = v := e.apply_symm_apply v
        rw [map_smul, hLw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))] at h1'
        have h2' : ‖L‖ * ‖w‖ ≤ K * ‖v‖ := by
          have := mul_le_mul_of_nonneg_right h1' (norm_nonneg w)
          have hmul_rhs : K * (‖w‖⁻¹ * ‖v‖) * ‖w‖ = K * ‖v‖ := by
            calc K * (‖w‖⁻¹ * ‖v‖) * ‖w‖ = K * ‖v‖ * (‖w‖⁻¹ * ‖w‖) := by ring
              _ = K * ‖v‖ * 1 := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
              _ = K * ‖v‖ := mul_one _
          linarith
        calc ‖w‖ = ‖L‖⁻¹ * (‖L‖ * ‖w‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hLnorm_pos.ne', one_mul]
          _ ≤ ‖L‖⁻¹ * (K * ‖v‖) := mul_le_mul_of_nonneg_left h2' (inv_nonneg.2 hLnorm_pos.le)
          _ = K * ‖L‖⁻¹ * ‖v‖ := by ring
    obtain ⟨v₀, hv₀_mem, hv₀_norm⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMaxOn (NormedSpace.sphere_nonempty.2 zero_le_one)
        L.continuous.norm.continuousOn
    have hLv₀ : ‖L v₀‖ = ‖L‖ := by
      refine le_antisymm ((L.le_opNorm v₀).trans (by simp [mem_sphere_zero_iff_norm.1 hv₀_mem])) ?_
      refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun w ↦ ?_
      by_cases hw : w = 0
      · subst hw; simp
      · have hw_mem : ‖w‖⁻¹ • w ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
        have hm' : ‖L (‖w‖⁻¹ • w)‖ ≤ ‖L v₀‖ := hv₀_norm hw_mem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_le_iff₀ (norm_pos_iff.2 hw)] at hm'
        linarith [mul_comm ‖L v₀‖ ‖w‖]
    let i₀ : Fin (finrank ℝ E) := ⟨0, hpos_dim⟩
    let u₀ : E := ‖L‖⁻¹ • L v₀
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLnorm_pos.le), hLv₀,
        inv_mul_cancel₀ hLnorm_pos.ne']
    have horth_u : Orthonormal ℝ (domRestrict {i₀} (fun _ : Fin (finrank ℝ E) ↦ u₀)) := by
      rw [orthonormal_iff_ite]
      intro a b'
      have hab : a = b' := Subsingleton.elim a b'
      subst hab
      simp [domRestrict, hu₀_norm]
    obtain ⟨b', hb'0⟩ := horth_u.exists_orthonormalBasis_extension_of_card_eq
      (Fintype.card_fin (finrank ℝ E)).symm
    have hb'_i₀ : b' i₀ = u₀ := hb'0 i₀ (Set.mem_singleton i₀)
    have hprod' := abs_det_le_prod_norm_basis rfl b' L_inv
    have hL_inv_u₀ : ‖L_inv (b' i₀)‖ = ‖L‖⁻¹ := by
      rw [hb'_i₀, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLnorm_pos.le)]
      have hLv₀_inv : L_inv (L v₀) = v₀ := e.symm_apply_apply v₀
      rw [hLv₀_inv, mem_sphere_zero_iff_norm.1 hv₀_mem, mul_one]
    have hprod_le : ∏ i : Fin (finrank ℝ E), ‖L_inv (b' i)‖ ≤
        ‖L‖⁻¹ * (K * ‖L‖⁻¹) ^ (finrank ℝ E - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hL_inv_u₀]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hLnorm_pos.le)
      calc ∏ i ∈ Finset.univ.erase i₀, ‖L_inv (b' i)‖
          ≤ ∏ _i ∈ Finset.univ.erase i₀, (K * ‖L‖⁻¹) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            exact (L_inv.le_opNorm (b' i)).trans
              (by simpa [b'.norm_eq_one i] using hL_inv_le)
        _ = (K * ‖L‖⁻¹) ^ (finrank ℝ E - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    have hhad' : |L_inv.det| ≤ ‖L‖⁻¹ * (K * ‖L‖⁻¹) ^ (finrank ℝ E - 1) :=
      hprod'.trans hprod_le
    have hdet_ne : L.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_mul
    have hinv_det : |L_inv.det| = |L.det|⁻¹ := by
      have : |L.det| * |L_inv.det| = 1 := by rw [← abs_mul, hdet_mul, abs_one]
      exact eq_inv_of_mul_eq_one_right this
    have hbound_pos : 0 < ‖L‖⁻¹ * (K * ‖L‖⁻¹) ^ (finrank ℝ E - 1) :=
      mul_pos (inv_pos.2 hLnorm_pos) (pow_pos (mul_pos hKpos (inv_pos.2 hLnorm_pos)) _)
    rw [hinv_det, inv_le_comm₀ (abs_pos.2 hdet_ne) hbound_pos] at hhad'
    have hinv_eq : (‖L‖⁻¹ * (K * ‖L‖⁻¹) ^ (finrank ℝ E - 1))⁻¹ =
        ‖L‖ ^ finrank ℝ E * (K ^ (finrank ℝ E - 1))⁻¹ := by
      rw [mul_inv, inv_inv, ← inv_pow, mul_inv, inv_inv, mul_pow, inv_pow,
        ← mul_assoc, mul_comm ‖L‖, mul_assoc (K ^ (finrank ℝ E - 1))⁻¹,
        ← pow_succ', Nat.sub_add_cancel h1, mul_comm]
    rw [hinv_eq] at hhad'
    have hKpow1 : 0 < K ^ (finrank ℝ E - 1) := pow_pos hKpos _
    have := mul_le_mul_of_nonneg_left hhad' hKpow1.le
    rwa [← mul_assoc, mul_comm (K ^ (finrank ℝ E - 1)) (‖L‖ ^ finrank ℝ E), mul_assoc,
      mul_inv_cancel₀ hKpow1.ne', mul_one] at this

/-- Every weakly `K`-quasiregular mapping on `Ω` (`1 ≤ finrank ℝ E`) satisfies the outer distortion
inequality `‖Df(x)‖^n ≤ K^(n - 1) |det Df(x)|` a.e. on `Ω`. -/
theorem IsWeaklyQuasiregular.isDistortionQuasiregular (h1 : 1 ≤ finrank ℝ E)
    {K : ℝ} {Ω : Opens E} {f : E → E} (hf : IsWeaklyQuasiregular K Ω f) :
    IsDistortionQuasiregular (K ^ (finrank ℝ E - 1)) Ω f :=
  ⟨one_le_pow₀ hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.mono fun _ hx ↦
    opNorm_pow_le_mul_abs_det_of_forall_sphere h1 hf.1 _ hx⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise converse: if `1 ≤ K`, `1 ≤ finrank ℝ E`, and `‖L‖ ^ finrank ℝ E ≤ K * |L.det|`,
then `‖L ξ‖ ≤ K * ‖L η‖` for all unit vectors `ξ, η ∈ sphere 0 1`. -/
theorem forall_sphere_norm_le_mul_of_opNorm_pow_le (h1 : 1 ≤ finrank ℝ E)
    {K : ℝ} (hK : 1 ≤ K) (L : E →L[ℝ] E)
    (hL : ‖L‖ ^ finrank ℝ E ≤ K * |L.det|) :
    ∀ ξ ∈ sphere (0 : E) 1, ∀ η ∈ sphere (0 : E) 1, ‖L ξ‖ ≤ K * ‖L η‖ := by
  have hpos_dim : 0 < finrank ℝ E := Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  intro ξ hξ η hη
  by_cases hL0 : L = 0
  · subst hL0; simp
  · have hLnorm_pos : 0 < ‖L‖ := norm_pos_iff.2 hL0
    let i₀ : Fin (finrank ℝ E) := ⟨0, hpos_dim⟩
    have horth : Orthonormal ℝ (domRestrict {i₀} (fun _ : Fin (finrank ℝ E) ↦ η)) := by
      rw [orthonormal_iff_ite]
      intro a b'
      have hab : a = b' := Subsingleton.elim a b'
      subst hab
      simp [domRestrict, mem_sphere_zero_iff_norm.1 hη]
    obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (Fintype.card_fin (finrank ℝ E)).symm
    have hb_i₀ : b i₀ = η := hb0 i₀ (Set.mem_singleton i₀)
    have hhad : |L.det| ≤ ‖L η‖ * ‖L‖ ^ (finrank ℝ E - 1) := by
      have hprod := abs_det_le_prod_norm_basis rfl b L
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hb_i₀] at hprod
      refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ∏ i ∈ Finset.univ.erase i₀, ‖L (b i)‖
          ≤ ∏ _i ∈ Finset.univ.erase i₀, ‖L‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
              simpa [b.norm_eq_one i] using L.le_opNorm (b i)
        _ = ‖L‖ ^ (finrank ℝ E - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    have hpow_split : ‖L‖ ^ finrank ℝ E = ‖L‖ * ‖L‖ ^ (finrank ℝ E - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
    have hL_le : ‖L‖ ≤ K * ‖L η‖ := by
      have hmul : ‖L‖ * ‖L‖ ^ (finrank ℝ E - 1) ≤ (K * ‖L η‖) * ‖L‖ ^ (finrank ℝ E - 1) := by
        calc ‖L‖ * ‖L‖ ^ (finrank ℝ E - 1) = ‖L‖ ^ finrank ℝ E := hpow_split.symm
          _ ≤ K * |L.det| := hL
          _ ≤ K * (‖L η‖ * ‖L‖ ^ (finrank ℝ E - 1)) :=
              mul_le_mul_of_nonneg_left hhad hKpos.le
          _ = (K * ‖L η‖) * ‖L‖ ^ (finrank ℝ E - 1) := by ring
      exact le_of_mul_le_mul_right hmul (pow_pos hLnorm_pos _)
    have hLξ : ‖L ξ‖ ≤ ‖L‖ := by
      simpa [mem_sphere_zero_iff_norm.1 hξ] using L.le_opNorm ξ
    exact hLξ.trans hL_le

/-- Outer distortion `‖Df(x)‖^n ≤ K |det Df(x)|` a.e. together with `W^{1,1}_loc` and a.e. sign
constancy of `det Df` implies `IsWeaklyQuasiregular K Ω f`. -/
theorem IsDistortionQuasiregular.isWeaklyQuasiregular (h1 : 1 ≤ finrank ℝ E)
    {K : ℝ} {Ω : Opens E} {f : E → E} (hf : IsDistortionQuasiregular K Ω f) :
    IsWeaklyQuasiregular K Ω f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.mono fun _ hx ↦
    forall_sphere_norm_le_mul_of_opNorm_pow_le h1 hf.1 _ hx⟩

end QuasiregularDefs

section ConjecturesAndSingularSet

/-- **Iwaniec–Martin Sobolev regularity conjecture** (`arXiv:2605.01535`, Section 1):
for every `n ≥ 2`, `K ≥ 1`, open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, and `p ≥ n K / (K + 1)`,
every weakly `K`-quasiregular mapping `f ∈ W^{1,p}_loc(Ω; ℝ^n)` is `K`-quasiregular. -/
def IwaniecMartinConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (K : ℝ), 1 ≤ K →
    ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ),
      (n : ℝ) * K / (K + 1) ≤ p →
      ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        MemW1pLoc volume Ω (ENNReal.ofReal p) f →
        IsWeaklyQuasiregular K Ω f →
        IsQuasiregular K Ω f

/-- **Iwaniec–Martin weak `L^{nK}` regularity conjecture** (`arXiv:2605.01535`, eq. (1.1)):
every weakly `K`-quasiregular mapping `f ∈ L^{nK}_loc(Ω; ℝ^n)` is `K`-quasiregular. (Disproved
in dimensions `n ≥ 3` by `Papers.«arxiv-2605.01535».not_iwaniecMartinWeakLpConjecture`.) -/
def IwaniecMartinWeakLpConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (K : ℝ), 1 ≤ K →
    ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ s : Set (EuclideanSpace ℝ (Fin n)),
        s ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) → IsCompact s →
        MemLp f (ENNReal.ofReal ((n : ℝ) * K)) (volume.restrict s)) →
      IsWeaklyQuasiregular K Ω f →
      IsQuasiregular K Ω f

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **$L^1$-blowup singular set** `S_f` of a mapping `f : E → E` on an open set `Ω ⊆ E`:
`S_f := {x ∈ Ω : limsup_{r → 0^+} ⨍_{B(x, r)} ‖f(y)‖ dy = ∞}`. -/
def singularSet (Ω : Opens E) (f : E → E) : Set E :=
  {x ∈ (Ω : Set E) |
    Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (⨍ y in ball x r, ‖f y‖))
      (nhdsWithin 0 (Ioi 0)) = ⊤}

theorem mem_singularSet_iff {Ω : Opens E} {f : E → E} {x : E} :
    x ∈ singularSet Ω f ↔
      x ∈ (Ω : Set E) ∧
        Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (⨍ y in ball x r, ‖f y‖))
          (nhdsWithin 0 (Ioi 0)) = ⊤ := Iff.rfl

end ConjecturesAndSingularSet

section DistributionalJacobianAndDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **distributional Jacobian** pairing `⟨𝒥_f, φ⟩` of `f : E → E` on `Ω` against a test
function `φ : E → ℝ`:
`⟨𝒥_f, φ⟩ = -(1 / n) ∫_Ω ⟪adj(Df(x))(f(x)), ∇φ(x)⟫ dx`, where `n = finrank ℝ E`. -/
def distributionalJacobian (Ω : Opens E) (f : E → E) (φ : E → ℝ) : ℝ :=
  -(1 / (finrank ℝ E : ℝ)) *
    ∫ x in (Ω : Set E), ⟪(weakFDeriv Ω f x).adjugate (f x), gradient φ x⟫_ℝ

theorem distributionalJacobian_def (Ω : Opens E) (f : E → E) (φ : E → ℝ) :
    distributionalJacobian Ω f φ =
      -(1 / (finrank ℝ E : ℝ)) *
        ∫ x in (Ω : Set E), ⟪(weakFDeriv Ω f x).adjugate (f x), gradient φ x⟫_ℝ := rfl

/-- An integrable density `d : E → ℝ` represents the **distributional degree** `Deg(f, B(x, r), ·)`
of `f` on the ball `B(x, r)` if for every `C¹` vector field `g : E → E`,
`∫_E d(y) tr(Dg(y)) dy = ∫_{∂B(x, r)} ⟪adj(Df(z))(g(f(z))), r⁻¹ • (z - x)⟫ dℋ^{n-1}(z)`. -/
def HasDistributionalDegreeOnBall (Ω : Opens E) (f : E → E) (x : E) (r : ℝ)
    (d : E → ℝ) : Prop :=
  Integrable d ∧
    ∀ g : E → E, ContDiff ℝ 1 g →
      ∫ y : E, d y * LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E) =
        ∫ z in sphere x r,
          ⟪(weakFDeriv Ω f z).adjugate (g (f z)), r⁻¹ • (z - x)⟫_ℝ
            ∂MeasureTheory.Measure.euclideanHausdorffMeasure (finrank ℝ E - 1)

theorem hasDistributionalDegreeOnBall_def (Ω : Opens E) (f : E → E) (x : E) (r : ℝ)
    (d : E → ℝ) :
    HasDistributionalDegreeOnBall Ω f x r d =
      (Integrable d ∧
        ∀ g : E → E, ContDiff ℝ 1 g →
          ∫ y : E, d y * LinearMap.trace ℝ E (fderiv ℝ g y : E →ₗ[ℝ] E) =
            ∫ z in sphere x r,
              ⟪(weakFDeriv Ω f z).adjugate (g (f z)), r⁻¹ • (z - x)⟫_ℝ
                ∂MeasureTheory.Measure.euclideanHausdorffMeasure (finrank ℝ E - 1)) := rfl

/-- A mapping `f : E → E` **weakly preserves orientation** on balls (`f ∈ WOP(Ω)`) if for every
center `x ∈ Ω` and almost every radius `r > 0` with `closedBall x r ⊆ Ω`, the ball distributional
degree `Deg(f, B(x, r), y)` exists and satisfies `Deg(f, B(x, r), y) ≥ 0` for a.e. `y ∈ E`. -/
def IsWeaklyOrientationPreservingOnBalls (Ω : Opens E) (f : E → E) : Prop :=
  ∀ x ∈ (Ω : Set E),
    ∀ᵐ r ∂volume.restrict {r : ℝ | 0 < r ∧ closedBall x r ⊆ (Ω : Set E)},
      ∃ d : E → ℝ, HasDistributionalDegreeOnBall Ω f x r d ∧ ∀ᵐ y : E, 0 ≤ d y

theorem isWeaklyOrientationPreservingOnBalls_def (Ω : Opens E) (f : E → E) :
    IsWeaklyOrientationPreservingOnBalls Ω f =
      (∀ x ∈ (Ω : Set E),
        ∀ᵐ r ∂volume.restrict {r : ℝ | 0 < r ∧ closedBall x r ⊆ (Ω : Set E)},
          ∃ d : E → ℝ, HasDistributionalDegreeOnBall Ω f x r d ∧ ∀ᵐ y : E, 0 ≤ d y) := rfl

end DistributionalJacobianAndDegree

end Papers.arxiv_2605_01535
