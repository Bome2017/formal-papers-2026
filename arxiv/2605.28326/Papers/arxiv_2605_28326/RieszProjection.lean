module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kanno, Rei Nishimura, Hiroshi
   Yamauchi, Yoshi-aki Shimada, "Gauge Geometry of Hodge Zero-Mode Transport in
   Parameter-Dependent Topological Data Analysis", arXiv:2605.28326v1,
   https://arxiv.org/abs/2605.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Riesz Zero-Mode Projection, Resolvent Bounds, and Regularity

Formalizes the spectral-gap and regular-region definitions, singular set and regular part,
uniform resolvent estimate, resolvent identity, Riesz contour-integral representation and
`C^r` regularity of the orthogonal zero-mode projection, and the shared projection-curvature
formula from arXiv:2605.28326v1 (§3.2, §3.4, Appendix B).

All proofs rely only on standard Lean axioms.
-/

open scoped ComplexConjugate Topology ContDiff
open Filter Metric Set

namespace Papers.arxiv_2605_28326

public section

/-! ## Spectral Gap, Regular Regions, and Singular Set -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator `L` on `H` has a uniform spectral gap `γ > 0` separating `0` from
its nonzero spectrum. -/
def HasSpectralGap (L : H →L[ℂ] H) (γ : ℝ) : Prop :=
  0 < γ ∧ IsSelfAdjoint L ∧ spectrum ℂ L ⊆ ({0} ∪ ((↑) : ℝ → ℂ) '' Set.Ici γ)

theorem hasSpectralGap_def (L : H →L[ℂ] H) (γ : ℝ) :
    HasSpectralGap L γ =
      (0 < γ ∧ IsSelfAdjoint L ∧ spectrum ℂ L ⊆ ({0} ∪ ((↑) : ℝ → ℂ) '' Set.Ici γ)) := by rfl

@[simp]
theorem hasSpectralGap_iff (L : H →L[ℂ] H) (γ : ℝ) :
    HasSpectralGap L γ ↔
      0 < γ ∧ IsSelfAdjoint L ∧ spectrum ℂ L ⊆ ({0} ∪ ((↑) : ℝ → ℂ) '' Set.Ici γ) := by rfl

/-- The singular set `Σ` of an operator family `L`, consisting of parameters where either the
zero-mode dimension fails to be locally constant or no uniform spectral gap holds locally. -/
def singularSet (L : E → H →L[ℂ] H) : Set E :=
  {x : E |
    ¬ (∀ᶠ y in 𝓝 x, Module.finrank ℂ (LinearMap.ker (L y).toLinearMap) =
        Module.finrank ℂ (LinearMap.ker (L x).toLinearMap)) ∨
    ¬ (∃ W ∈ 𝓝 x, ∃ γ > 0, ∀ y ∈ W, HasSpectralGap (L y) γ)}

theorem singularSet_def (L : E → H →L[ℂ] H) :
    singularSet L =
      {x : E |
        ¬ (∀ᶠ y in 𝓝 x, Module.finrank ℂ (LinearMap.ker (L y).toLinearMap) =
            Module.finrank ℂ (LinearMap.ker (L x).toLinearMap)) ∨
        ¬ (∃ W ∈ 𝓝 x, ∃ γ > 0, ∀ y ∈ W, HasSpectralGap (L y) γ)} := by rfl

@[simp]
theorem mem_singularSet_iff (L : E → H →L[ℂ] H) (x : E) :
    x ∈ singularSet L ↔
      ¬ (∀ᶠ y in 𝓝 x, Module.finrank ℂ (LinearMap.ker (L y).toLinearMap) =
          Module.finrank ℂ (LinearMap.ker (L x).toLinearMap)) ∨
      ¬ (∃ W ∈ 𝓝 x, ∃ γ > 0, ∀ y ∈ W, HasSpectralGap (L y) γ) := by rfl

/-- The regular part of the parameter space, defined as the complement of `singularSet L`. -/
def regularPart (L : E → H →L[ℂ] H) : Set E :=
  Set.univ \ singularSet L

theorem regularPart_def (L : E → H →L[ℂ] H) :
    regularPart L = Set.univ \ singularSet L := by rfl

@[simp]
theorem mem_regularPart_iff (L : E → H →L[ℂ] H) (x : E) :
    x ∈ regularPart L ↔ x ∉ singularSet L := by
  simp [regularPart]

variable [NormedSpace ℝ E]

/-- An open set `U ⊆ E` is a `C^r` regular region for the operator family `L` with spectral gap
`γ` and zero-mode dimension `m`. -/
def IsRegularRegion (L : E → H →L[ℂ] H) (U : Set E) (r : WithTop ℕ∞) (γ : ℝ) (m : ℕ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ r L U ∧ (∀ x ∈ U, HasSpectralGap (L x) γ) ∧
    (∀ x ∈ U, Module.finrank ℂ (LinearMap.ker (L x).toLinearMap) = m)

theorem isRegularRegion_def (L : E → H →L[ℂ] H) (U : Set E) (r : WithTop ℕ∞) (γ : ℝ) (m : ℕ) :
    IsRegularRegion L U r γ m =
      (IsOpen U ∧ ContDiffOn ℝ r L U ∧ (∀ x ∈ U, HasSpectralGap (L x) γ) ∧
        (∀ x ∈ U, Module.finrank ℂ (LinearMap.ker (L x).toLinearMap) = m)) := by rfl

@[simp]
theorem isRegularRegion_iff (L : E → H →L[ℂ] H) (U : Set E) (r : WithTop ℕ∞) (γ : ℝ) (m : ℕ) :
    IsRegularRegion L U r γ m ↔
      IsOpen U ∧ ContDiffOn ℝ r L U ∧ (∀ x ∈ U, HasSpectralGap (L x) γ) ∧
        (∀ x ∈ U, Module.finrank ℂ (LinearMap.ker (L x).toLinearMap) = m) := by rfl

/-- Every regular region is contained in the regular part of the parameter space. -/
theorem isRegularRegion_subset_regularPart {L : E → H →L[ℂ] H} {U : Set E} {r : WithTop ℕ∞}
    {γ : ℝ} {m : ℕ} (hU : IsRegularRegion L U r γ m) :
    U ⊆ regularPart L := by
  rcases hU with ⟨hopen, _, hgap, hdim⟩
  intro x hx
  rw [mem_regularPart_iff, mem_singularSet_iff]
  push Not
  refine ⟨?_, U, hopen.mem_nhds hx, γ, (hgap x hx).1, hgap⟩
  filter_upwards [hopen.mem_nhds hx] with y hy
  rw [hdim y hy, hdim x hx]

end Definitions

/-! ## Resolvent, Uniform Resolvent Estimate, and Resolvent Identity -/

section Resolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The resolvent operator `(z - L)⁻¹` on `H`, realized via `Ring.inverse`. -/
noncomputable def opResolvent (L : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  Ring.inverse (z • (1 : H →L[ℂ] H) - L)

theorem opResolvent_def (L : H →L[ℂ] H) (z : ℂ) :
    opResolvent L z = Ring.inverse (z • (1 : H →L[ℂ] H) - L) := by rfl

/-- The resolvent identity `(z - L)⁻¹ - (z - L')⁻¹ = (z - L)⁻¹ (L - L') (z - L')⁻¹`. -/
theorem opResolvent_sub_opResolvent {L L' : H →L[ℂ] H} {z : ℂ}
    (hL : IsUnit (z • (1 : H →L[ℂ] H) - L)) (hL' : IsUnit (z • (1 : H →L[ℂ] H) - L')) :
    opResolvent L z - opResolvent L' z =
      opResolvent L z ∘L (L - L') ∘L opResolvent L' z := by
  have h1 : opResolvent L z * (z • (1 : H →L[ℂ] H) - L) = 1 := Ring.inverse_mul_cancel _ hL
  have h2 : (z • (1 : H →L[ℂ] H) - L') * opResolvent L' z = 1 := Ring.mul_inverse_cancel _ hL'
  have hdiff : (z • (1 : H →L[ℂ] H) - L') - (z • (1 : H →L[ℂ] H) - L) = L - L' := by abel
  change opResolvent L z - opResolvent L' z = opResolvent L z * ((L - L') * opResolvent L' z)
  calc opResolvent L z - opResolvent L' z
      = opResolvent L z * ((z • (1 : H →L[ℂ] H) - L') * opResolvent L' z) -
          (opResolvent L z * (z • (1 : H →L[ℂ] H) - L)) * opResolvent L' z := by
        rw [h2, h1, mul_one, one_mul]
    _ = opResolvent L z *
          (((z • (1 : H →L[ℂ] H) - L') - (z • (1 : H →L[ℂ] H) - L)) * opResolvent L' z) := by
        simp only [mul_assoc, sub_mul, mul_sub]
    _ = opResolvent L z * ((L - L') * opResolvent L' z) := by rw [hdiff]

/-- Every real eigenvalue from the orthonormal eigenbasis of a symmetric operator `L` belongs
to `spectrum ℂ L`. -/
theorem eigenvalue_mem_spectrum [FiniteDimensional ℂ H] {L : H →L[ℂ] H}
    (hT : L.toLinearMap.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ H = n) (i : Fin n) :
    (hT.eigenvalues hn i : ℂ) ∈ spectrum ℂ L := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have hsub : ((hT.eigenvalues hn i : ℂ) • (1 : H →L[ℂ] H) - L) (hT.eigenvectorBasis hn i) = 0 := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]
    exact (hT.apply_eigenvectorBasis hn i).symm
  have hinv := congrArg
    (fun T : H →L[ℂ] H ↦ ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (T (hT.eigenvectorBasis hn i))) hu
  rw [hsub, map_zero] at hinv
  have h1 : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) (hT.eigenvectorBasis hn i)) =
      hT.eigenvectorBasis hn i := by
    change (((u⁻¹ : (H →L[ℂ] H)ˣ) * u : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (hT.eigenvectorBasis hn i) = _
    rw [inv_mul_cancel, Units.val_one, one_apply_eq_self]
  exact (hT.eigenvectorBasis hn).orthonormal.ne_zero i (h1 ▸ hinv)

/-- Action of the resolvent on an eigenvector of a symmetric operator. -/
theorem opResolvent_apply_eigenvector [FiniteDimensional ℂ H] {L : H →L[ℂ] H}
    (hT : L.toLinearMap.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ H = n) {z : ℂ}
    (hu : IsUnit (z • (1 : H →L[ℂ] H) - L)) (i : Fin n) :
    opResolvent L z (hT.eigenvectorBasis hn i) =
      (z - (hT.eigenvalues hn i : ℂ))⁻¹ • hT.eigenvectorBasis hn i := by
  have hsub : (z • (1 : H →L[ℂ] H) - L) (hT.eigenvectorBasis hn i) =
      (z - (hT.eigenvalues hn i : ℂ)) • hT.eigenvectorBasis hn i := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, sub_smul]
    congr 1; exact hT.apply_eigenvectorBasis hn i
  have hne : z - (hT.eigenvalues hn i : ℂ) ≠ 0 := fun hzero ↦
    (spectrum.mem_iff.mp (show z ∈ spectrum ℂ L by
      rw [sub_eq_zero.mp hzero]; exact eigenvalue_mem_spectrum hT hn i))
      (by rwa [Algebra.algebraMap_eq_smul_one])
  have hmul : opResolvent L z ∘L (z • (1 : H →L[ℂ] H) - L) = 1 :=
    Ring.inverse_mul_cancel (z • (1 : H →L[ℂ] H) - L) hu
  have h1 : opResolvent L z ((z • (1 : H →L[ℂ] H) - L) (hT.eigenvectorBasis hn i)) =
      hT.eigenvectorBasis hn i := by
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T (hT.eigenvectorBasis hn i)) hmul
  rw [hsub, map_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hne] using
    congrArg (fun w : H ↦ (z - (hT.eigenvalues hn i : ℂ))⁻¹ • w) h1

variable [CompleteSpace H]

private lemma isSelfAdjoint_iff_isSymmetric (L : H →L[ℂ] H) :
    IsSelfAdjoint L ↔ L.toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric

/-- On the contour `|z| = γ / 2`, the operator `z - L` is invertible whenever `L` has spectral
gap `γ`. -/
theorem isUnit_sub_of_hasSpectralGap {L : H →L[ℂ] H} {γ : ℝ} (hL : HasSpectralGap L γ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) (γ / 2)) :
    IsUnit (z • (1 : H →L[ℂ] H) - L) := by
  rcases hL with ⟨hγ, _, hspec⟩
  have hz_norm : ‖z‖ = γ / 2 := by simpa [Metric.mem_sphere] using hz
  have hnotmem : z ∉ spectrum ℂ L := fun hmem ↦ by
    rcases hspec hmem with h0 | ⟨t, ht, htz⟩
    · rw [Set.mem_singleton_iff] at h0; rw [h0, norm_zero] at hz_norm; linarith
    · rw [← htz, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (le_of_lt hγ) (Set.mem_Ici.mp ht))] at hz_norm
      linarith [Set.mem_Ici.mp ht]
  simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnotmem

/-- Continuity of the resolvent `z ↦ (z - L)⁻¹` on the circle `|z| = γ / 2`. -/
theorem continuousOn_opResolvent_sphere {L : H →L[ℂ] H} {γ : ℝ} (hL : HasSpectralGap L γ) :
    ContinuousOn (opResolvent L) (Metric.sphere (0 : ℂ) (γ / 2)) := by
  intro z hz
  rcases isUnit_sub_of_hasSpectralGap hL hz with ⟨u, hu⟩
  have hinv_cont : ContinuousAt (Ring.inverse : (H →L[ℂ] H) → (H →L[ℂ] H))
      (z • (1 : H →L[ℂ] H) - L) := by
    rw [← hu]; exact (contDiffAt_ringInverse (𝕜 := ℂ) (n := (0 : ℕ)) u).continuousAt
  exact (ContinuousAt.comp (g := (Ring.inverse : (H →L[ℂ] H) → (H →L[ℂ] H)))
    (f := fun w : ℂ ↦ w • (1 : H →L[ℂ] H) - L) hinv_cont
    ((continuousAt_id.smul continuousAt_const).sub continuousAt_const)).continuousWithinAt

private lemma norm_sub_eigenvalue_ge [FiniteDimensional ℂ H] {L : H →L[ℂ] H} {γ : ℝ}
    (hL : HasSpectralGap L γ) {n : ℕ} (hn : Module.finrank ℂ H = n) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) (γ / 2)) (i : Fin n) :
    γ / 2 ≤ ‖z - ((isSelfAdjoint_iff_isSymmetric L).mp hL.2.1 |>.eigenvalues hn i : ℂ)‖ := by
  set hT := (isSelfAdjoint_iff_isSymmetric L).mp hL.2.1
  have hz_norm : ‖z‖ = γ / 2 := by simpa [Metric.mem_sphere] using hz
  rcases hL.2.2 (eigenvalue_mem_spectrum hT hn i) with h0 | ⟨t, ht, htz⟩
  · rw [Set.mem_singleton_iff] at h0; rw [h0, sub_zero, hz_norm]
  · rw [Complex.ofReal_injective htz.symm]
    have htri := norm_sub_norm_le (t : ℂ) z
    rw [norm_sub_rev, hz_norm, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (le_of_lt hL.1) (Set.mem_Ici.mp ht))] at htri
    linarith [Set.mem_Ici.mp ht]

/-- Uniform resolvent estimate on the circle `|z| = γ / 2`: `‖(z - L)⁻¹‖ ≤ 2 / γ`. -/
theorem norm_opResolvent_le [FiniteDimensional ℂ H] {L : H →L[ℂ] H} {γ : ℝ}
    (hL : HasSpectralGap L γ) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) (γ / 2)) :
    ‖opResolvent L z‖ ≤ 2 / γ := by
  have hγ : 0 < γ := hL.1
  have hu : IsUnit (z • (1 : H →L[ℂ] H) - L) := isUnit_sub_of_hasSpectralGap hL hz
  set n := Module.finrank ℂ H
  set hT := (isSelfAdjoint_iff_isSymmetric L).mp hL.2.1
  set b := hT.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v ↦ ?_)
  have hRv : opResolvent L z v =
      ∑ i : Fin n, (b.repr v i * (z - (hT.eigenvalues rfl i : ℂ))⁻¹) • b i := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul, opResolvent_apply_eigenvector hT rfl hu i, smul_smul]
  have hrepr : ∀ i : Fin n,
      b.repr (opResolvent L z v) i = b.repr v i * (z - (hT.eigenvalues rfl i : ℂ))⁻¹ := fun i ↦ by
    rw [hRv, map_sum]; simp [Pi.single_apply]
  have hnorm_sq : ‖opResolvent L z v‖ ^ 2 ≤ (2 / γ * ‖v‖) ^ 2 := by
    rw [← b.repr.norm_map (opResolvent L z v), ← b.repr.norm_map v, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    rw [hrepr i, norm_mul, mul_pow, mul_comm ((2 / γ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [norm_inv]
    exact pow_le_pow_left₀ (by positivity)
      (by simpa [inv_div] using inv_anti₀ (by positivity) (norm_sub_eigenvalue_ge hL rfl hz i)) 2
  nlinarith [norm_nonneg (opResolvent L z v), norm_nonneg v, show 0 ≤ 2 / γ * ‖v‖ by positivity]

end Resolvent

/-! ## Riesz Zero-Mode Projection and Spectral Identification -/

section RieszProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Riesz contour-integral projection onto the zero-mode space of `L` using the circle
of radius `γ / 2` centered at `0`. -/
noncomputable def rieszZeroProjection (L : H →L[ℂ] H) (γ : ℝ) : H →L[ℂ] H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C((0 : ℂ), γ / 2), opResolvent L z)

theorem rieszZeroProjection_def (L : H →L[ℂ] H) (γ : ℝ) :
    rieszZeroProjection L γ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C((0 : ℂ), γ / 2), opResolvent L z) := by rfl

private lemma continuous_deriv_circleMap_zero (R : ℝ) :
    Continuous (deriv (circleMap (0 : ℂ) R)) := by
  have h : deriv (circleMap (0 : ℂ) R) = fun θ ↦ circleMap 0 R θ * Complex.I := by
    ext θ; exact deriv_circleMap 0 R θ
  rw [h]
  exact (continuous_circleMap 0 R).mul continuous_const

private lemma circleIntegral_inv_sub_smul_eq_zero {γ t : ℝ} (hγ : 0 < γ) (ht : γ ≤ t) (v : H) :
    (∮ z in C((0 : ℂ), γ / 2), (z - (t : ℂ))⁻¹ • v) = 0 := by
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) (γ / 2), z - (t : ℂ) ≠ 0 := by
    intro z hz h0
    rw [sub_eq_zero.mp h0, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (le_of_lt hγ) ht)] at hz
    linarith
  have hdiffOn : DifferentiableOn ℂ (fun z : ℂ ↦ (z - (t : ℂ))⁻¹ • v)
      (Metric.closedBall 0 (γ / 2)) :=
    fun z hz ↦ (((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (t : ℂ))).inv
      (hne z hz) |>.smul_const v).differentiableWithinAt
  exact (⟨hdiffOn.mono Metric.ball_subset_closedBall,
    hdiffOn.continuousOn.mono Metric.closure_ball_subset_closedBall⟩ :
    DiffContOnCl ℂ _ _).circleIntegral_eq_zero (by positivity)

variable [CompleteSpace H]

private lemma circleIntegral_opResolvent_apply {L : H →L[ℂ] H} {γ : ℝ} (hL : HasSpectralGap L γ)
    (v : H) :
    (∮ z in C((0 : ℂ), γ / 2), opResolvent L z) v =
      ∮ z in C((0 : ℂ), γ / 2), opResolvent L z v := by
  have hres_cont : Continuous (fun θ : ℝ ↦ opResolvent L (circleMap (0 : ℂ) (γ / 2) θ)) :=
    (continuousOn_opResolvent_sphere hL).comp_continuous (continuous_circleMap 0 (γ / 2))
      (fun θ ↦ circleMap_mem_sphere 0 (by linarith [hL.1]) θ)
  have hint := ((continuous_deriv_circleMap_zero (γ / 2)).smul hres_cont).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  simpa [circleIntegral] using
    ((ContinuousLinearMap.apply ℂ H v).intervalIntegral_comp_comm hint).symm

/-- On any operator with spectral gap `γ`, the Riesz contour-integral projection equals the
orthogonal projection onto `ker L`. -/
theorem rieszZeroProjection_eq_starProjection [FiniteDimensional ℂ H] {L : H →L[ℂ] H} {γ : ℝ}
    (hL : HasSpectralGap L γ) :
    rieszZeroProjection L γ = (LinearMap.ker L.toLinearMap).starProjection := by
  set n := Module.finrank ℂ H
  set hT := (isSelfAdjoint_iff_isSymmetric L).mp hL.2.1
  set b := hT.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  ext v
  conv_lhs => rw [← b.sum_repr v, map_sum]
  conv_rhs => rw [← b.sum_repr v, map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [map_smul, map_smul]; congr 1
  rw [rieszZeroProjection, smul_apply, circleIntegral_opResolvent_apply hL]
  have hcongr :
      (∮ z in C((0 : ℂ), γ / 2), opResolvent L z (b i)) =
        ∮ z in C((0 : ℂ), γ / 2), (z - (hT.eigenvalues rfl i : ℂ))⁻¹ • b i :=
    circleIntegral.integral_congr (by linarith [hL.1]) (fun z hz ↦
      opResolvent_apply_eigenvector hT rfl (isUnit_sub_of_hasSpectralGap hL hz) i)
  rw [hcongr]
  rcases hL.2.2 (eigenvalue_mem_spectrum hT rfl i) with h0 | ⟨t, ht, htz⟩
  · rw [Set.mem_singleton_iff] at h0
    have hker : b i ∈ LinearMap.ker L.toLinearMap := by
      change L (b i) = 0
      rw [show L (b i) = (hT.eigenvalues rfl i : ℂ) • b i from hT.apply_eigenvectorBasis rfl i,
        h0, zero_smul]
    rw [Submodule.starProjection_eq_self_iff.mpr hker, h0,
      show (∮ z in C((0 : ℂ), γ / 2), (z - 0)⁻¹ • b i) =
        (∮ z in C((0 : ℂ), γ / 2), (z - 0)⁻¹) • b i by simp [circleIntegral, smul_smul],
      circleIntegral.integral_sub_inv_of_mem_ball
        (by rw [Metric.mem_ball, dist_self]; linarith [hL.1]),
      smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  · have htγ : γ ≤ t := Set.mem_Ici.mp ht
    have htr : hT.eigenvalues rfl i = t := Complex.ofReal_injective htz.symm
    rw [htr, circleIntegral_inv_sub_smul_eq_zero hL.1 htγ (b i), smul_zero]
    have hortho : b i ∈ (LinearMap.ker L.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hsym : inner ℂ (L w) (b i) = inner ℂ w (L (b i)) := hT w (b i)
      have hvec : L (b i) = (t : ℂ) • b i := by
        have h := hT.apply_eigenvectorBasis rfl i; rwa [htr] at h
      rw [show L w = 0 from LinearMap.mem_ker.mp hw, inner_zero_left, hvec,
        inner_smul_right] at hsym
      exact (mul_eq_zero.mp hsym.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hL.1 htγ)))
    exact ((LinearMap.ker L.toLinearMap).starProjection_apply_eq_zero_iff.mpr hortho).symm

end RieszProjection

/-! ## Parametric `C^r` Regularity of Interval Integrals -/

section ParametricIntegral

private lemma exists_ball_norm_le_on_uIcc {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] {U : Set E} (hU : IsOpen U) (a b : ℝ) {f : E × ℝ → G}
    (hf : ContinuousOn f (U ×ˢ Set.univ)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, Metric.ball x₀ r ⊆ U ∧
      ∃ C : ℝ, ∀ x ∈ Metric.ball x₀ r, ∀ t ∈ Set.uIcc a b, ‖f (x, t)‖ ≤ C := by
  have hloc : ∀ t ∈ Set.uIcc a b,
      ∃ r > 0, ∃ s > 0, Metric.ball x₀ r ⊆ U ∧
        ∀ x ∈ Metric.ball x₀ r, ∀ τ ∈ Metric.ball t s, ‖f (x, τ)‖ ≤ ‖f (x₀, t)‖ + 1 := by
    intro t _
    have hmem : {p : E × ℝ | ‖f p‖ < ‖f (x₀, t)‖ + 1} ∈ 𝓝 (x₀, t) :=
      (hf.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx₀, Set.mem_univ t⟩)).norm.eventually
        (gt_mem_nhds (lt_add_one _))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨V, hV, W, hW, hVW⟩
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hU.mem_nhds hx₀)) with ⟨r, hr, hbr⟩
    rcases Metric.mem_nhds_iff.mp hW with ⟨s, hs, hbs⟩
    exact ⟨r, hr, s, hs, fun x hx ↦ (hbr hx).2, fun x hx τ hτ ↦ le_of_lt (hVW ⟨(hbr hx).1, hbs hτ⟩)⟩
  choose r hr s hs _ hbound using hloc
  rcases isCompact_uIcc.elim_finite_subcover (fun t : Set.uIcc a b ↦ Metric.ball (t : ℝ) (s t t.2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hs t ht)⟩) with ⟨F, hF⟩
  have hF_ne : F.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hF (Set.left_mem_uIcc (a := a) (b := b)); simp [hne] at this
  rcases Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀) with ⟨r₀, hr₀, hball₀⟩
  refine ⟨min r₀ (F.inf' hF_ne (fun t ↦ r t t.2)),
    lt_min hr₀ ((Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ hr t t.2),
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀,
    max 0 (F.sup' hF_ne (fun t ↦ ‖f (x₀, t)‖ + 1)), fun x hx t ht ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF ht) with ⟨t₀, ht₀F, ht_ball⟩
  exact (hbound t₀ t₀.2 x
    (Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le _ ht₀F)) hx) t ht_ball).trans
    ((Finset.le_sup' (fun u : Set.uIcc a b ↦ ‖f (x₀, u)‖ + 1) ht₀F).trans (le_max_right _ _))

private lemma continuousOn_intervalIntegral_of_continuousOn {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U) (a b : ℝ) {f : E × ℝ → G}
    (hf : ContinuousOn f (U ×ˢ Set.univ)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f (x, t)) U := by
  intro x₀ hx₀
  rcases exists_ball_norm_le_on_uIcc hU a b hf hx₀ with ⟨r, hr, hball, C, hC⟩
  refine (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_).continuousWithinAt
  · filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    exact (hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t ↦ ⟨hball hx, Set.mem_univ t⟩)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    exact Filter.Eventually.of_forall (fun t ht ↦ hC x hx t (Set.uIoc_subset_uIcc ht))
  · exact Filter.Eventually.of_forall (fun t _ ↦
      ContinuousAt.comp (g := f) (f := fun x : E ↦ (x, t))
        (hf.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx₀, Set.mem_univ t⟩))
        (continuousAt_id.prodMk continuousAt_const))

private lemma hasFDerivAt_intervalIntegral_of_contDiffOn {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E}
    (hU : IsOpen U) (a b : ℝ) {f : E × ℝ → G} (hf : ContDiffOn ℝ 1 f (U ×ˢ Set.univ))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x ↦ ∫ t in a..b, f (x, t))
      (∫ t in a..b, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have hopen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  have hf_diff : DifferentiableOn ℝ f (U ×ˢ Set.univ) := hf.differentiableOn (by decide)
  have hf'_cont : ContinuousOn (fun p : E × ℝ ↦
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)) (U ×ˢ Set.univ) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (0 : ℕ))).mp hf).2.2.continuousOn
  rcases exists_ball_norm_le_on_uIcc hU a b hf'_cont hx₀ with ⟨r, hr, hball, C, hC⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := MeasureTheory.volume) (a := a) (b := b) (F := fun x t ↦ f (x, t))
    (F' := fun x t ↦ (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (s := Metric.ball x₀ r) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds x₀ hr) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    exact (hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t ↦ ⟨hball hx, Set.mem_univ t⟩)).aestronglyMeasurable
  · exact (hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t ↦ ⟨hx₀, Set.mem_univ t⟩)).intervalIntegrable a b
  · exact (hf'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t ↦ ⟨hx₀, Set.mem_univ t⟩)).aestronglyMeasurable
  · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
      (fun t ht x hx ↦ hC x hx t (Set.uIoc_subset_uIcc ht))
  · refine Filter.Eventually.of_forall (fun t x hx ↦ ?_)
    have hmem : (x, t) ∈ U ×ˢ (Set.univ : Set ℝ) := ⟨hball hx, Set.mem_univ t⟩
    have hinl : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (hf_diff.differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt.comp x hinl

private lemma contDiffOn_intervalIntegral_succ_step {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E}
    (hU : IsOpen U) (a b : ℝ) {n : ℕ} {f : E × ℝ → G}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (U ×ˢ Set.univ))
    (ih : ContDiffOn ℝ (n : ℕ)
      (fun p : E × ℝ ↦ (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)) (U ×ˢ Set.univ) →
      ContDiffOn ℝ (n : ℕ)
        (fun x ↦ ∫ t in a..b, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) U) :
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ ∫ t in a..b, f (x, t)) U := by
  have hf1 : ContDiffOn ℝ 1 f (U ×ˢ Set.univ) := hf.of_le (by exact_mod_cast Nat.succ_pos n)
  have hfd : ∀ x ∈ U, HasFDerivAt (fun y ↦ ∫ t in a..b, f (y, t))
      (∫ t in a..b, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    fun x hx ↦ hasFDerivAt_intervalIntegral_of_contDiffOn hU a b hf1 hx
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  have hfd_cd : ContDiffOn ℝ (n : ℕ) (fderiv ℝ f) (U ×ˢ Set.univ) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (hU.prod isOpen_univ) (n := (n : ℕ))).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using hf)).2.2
  exact (ih (((ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip
    (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp_contDiffOn hfd_cd)).congr
    (fun x hx ↦ (hfd x hx).fderiv)

private lemma contDiffOn_intervalIntegral_aux.{u, v} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (a b : ℝ) :
    ∀ (n : ℕ) {G : Type max u v} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : E × ℝ → G}, ContDiffOn ℝ (n : ℕ) f (U ×ˢ Set.univ) →
      ContDiffOn ℝ (n : ℕ) (fun x ↦ ∫ t in a..b, f (x, t)) U
  | 0, _, _, _, _, hf => by
      simp only [Nat.cast_zero, contDiffOn_zero] at hf ⊢
      exact continuousOn_intervalIntegral_of_continuousOn hU a b hf
  | n + 1, _, _, _, _, hf =>
      contDiffOn_intervalIntegral_succ_step hU a b hf (contDiffOn_intervalIntegral_aux hU a b n)

private lemma contDiffOn_intervalIntegral_nat {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E}
    (hU : IsOpen U) (a b : ℝ) :
    ∀ (n : ℕ) {f : E × ℝ → G}, ContDiffOn ℝ (n : ℕ) f (U ×ˢ Set.univ) →
      ContDiffOn ℝ (n : ℕ) (fun x ↦ ∫ t in a..b, f (x, t)) U
  | 0, _, hf => by
      simp only [Nat.cast_zero, contDiffOn_zero] at hf ⊢
      exact continuousOn_intervalIntegral_of_continuousOn hU a b hf
  | n + 1, _, hf =>
      contDiffOn_intervalIntegral_succ_step hU a b hf (contDiffOn_intervalIntegral_aux hU a b n)

end ParametricIntegral

/-! ## Fréchet Derivative and `C^r` Regularity of the Riesz Projection -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The first-order Fréchet derivative operator of `rieszZeroProjection (L ·) γ` given the
derivative `L'` of `L`. -/
noncomputable def rieszZeroProjectionFDeriv (L : H →L[ℂ] H) (L' : E →L[ℝ] (H →L[ℂ] H)) (γ : ℝ) :
    E →L[ℝ] (H →L[ℂ] H) :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    (∮ z in C((0 : ℂ), γ / 2),
      (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
        (opResolvent L z) (opResolvent L z)).comp L')

theorem rieszZeroProjectionFDeriv_def (L : H →L[ℂ] H) (L' : E →L[ℝ] (H →L[ℂ] H)) (γ : ℝ) :
    rieszZeroProjectionFDeriv L L' γ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ z in C((0 : ℂ), γ / 2),
          (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
            (opResolvent L z) (opResolvent L z)).comp L') := by rfl

variable [CompleteSpace H]

/-- Evaluation of `rieszZeroProjectionFDeriv` on a tangent vector `v : E`. -/
theorem rieszZeroProjectionFDeriv_apply {L : H →L[ℂ] H} {γ : ℝ} (hL : HasSpectralGap L γ)
    (L' : E →L[ℝ] (H →L[ℂ] H)) (v : E) :
    rieszZeroProjectionFDeriv L L' γ v =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ z in C((0 : ℂ), γ / 2), opResolvent L z ∘L L' v ∘L opResolvent L z) := by
  have hres_cont : Continuous (fun θ : ℝ ↦ opResolvent L (circleMap (0 : ℂ) (γ / 2) θ)) :=
    (continuousOn_opResolvent_sphere hL).comp_continuous (continuous_circleMap 0 (γ / 2))
      (fun θ ↦ circleMap_mem_sphere 0 (by linarith [hL.1]) θ)
  have hmlr_cont : Continuous (fun θ : ℝ ↦
      (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
        (opResolvent L (circleMap (0 : ℂ) (γ / 2) θ))
        (opResolvent L (circleMap (0 : ℂ) (γ / 2) θ))).comp L') :=
    ((ContinuousLinearMap.compL ℝ E (H →L[ℂ] H) (H →L[ℂ] H)).flip L').continuous.comp
      (((ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)).continuous.comp
        hres_cont).clm_apply hres_cont)
  have hint := ((continuous_deriv_circleMap_zero (γ / 2)).smul hmlr_cont).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [rieszZeroProjectionFDeriv, smul_apply]; congr 1
  simpa [circleIntegral, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
    ((ContinuousLinearMap.apply ℝ (H →L[ℂ] H) v).intervalIntegral_comp_comm hint).symm

/-- Fréchet derivative of the resolvent `y ↦ (z - L y)⁻¹` at `x`. -/
theorem hasFDerivAt_opResolvent {L : E → H →L[ℂ] H} {L' : E →L[ℝ] (H →L[ℂ] H)} {x : E} {z : ℂ}
    (hL : HasFDerivAt L L' x) (hu : IsUnit (z • (1 : H →L[ℂ] H) - L x)) :
    HasFDerivAt (fun y ↦ opResolvent (L y) z)
      ((ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
        (opResolvent (L x) z) (opResolvent (L x) z)).comp L') x := by
  rcases hu with ⟨u, hu⟩
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hsub : HasFDerivAt (fun y ↦ z • (1 : H →L[ℂ] H) - L y) (-L') x := by
    rw [← zero_sub L']; exact (hasFDerivAt_const (z • (1 : H →L[ℂ] H)) x).sub hL
  rw [hu] at hinv
  have hcomp := hinv.comp x hsub
  have hu_inv : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = opResolvent (L x) z := by
    rw [opResolvent, ← hu, Ring.inverse_unit]
  have hder :
      ((-ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
          ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)).comp (-L')) =
        (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
          (opResolvent (L x) z) (opResolvent (L x) z)).comp L' := by ext v; simp [hu_inv]
  rwa [hder] at hcomp

private lemma contDiffOn_circleIntegrand {L : E → H →L[ℂ] H} {U : Set E} {r : ℕ∞} {γ : ℝ}
    (hU : IsOpen U) (hL : ContDiffOn ℝ (r : WithTop ℕ∞) L U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) :
    ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun p : E × ℝ ↦ deriv (circleMap (0 : ℂ) (γ / 2)) p.2 •
        opResolvent (L p.1) (circleMap (0 : ℂ) (γ / 2) p.2))
      (U ×ˢ Set.univ) := by
  have hcircle_cd : ContDiff ℝ (r : WithTop ℕ∞) (circleMap (0 : ℂ) (γ / 2)) := by
    have : circleMap (0 : ℂ) (γ / 2) =
        fun θ : ℝ ↦ ((γ / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      ext θ; simp [circleMap]
    rw [this]
    exact contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ) (n := (r : WithTop ℕ∞))).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hderiv_cd : ContDiff ℝ (r : WithTop ℕ∞) (deriv (circleMap (0 : ℂ) (γ / 2))) := by
    have : deriv (circleMap (0 : ℂ) (γ / 2)) = fun θ ↦ circleMap 0 (γ / 2) θ * Complex.I := by
      ext θ; exact deriv_circleMap 0 (γ / 2) θ
    rw [this]; exact hcircle_cd.mul contDiff_const
  have harg_cd : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun p : E × ℝ ↦ circleMap (0 : ℂ) (γ / 2) p.2 • (1 : H →L[ℂ] H) - L p.1) (U ×ˢ Set.univ) :=
    (((hcircle_cd.comp contDiff_snd).smul contDiff_const).contDiffOn).sub
      (hL.comp contDiffOn_fst (fun _ hp ↦ hp.1))
  refine ((hderiv_cd.comp contDiff_snd).contDiffOn).smul (fun p hp ↦ ?_)
  rcases isUnit_sub_of_hasSpectralGap (hgap p.1 hp.1)
    (circleMap_mem_sphere 0 (by linarith [(hgap p.1 hp.1).1]) p.2) with ⟨u, hu⟩
  have hinv_at : ContDiffAt ℝ (r : WithTop ℕ∞) (Ring.inverse : (H →L[ℂ] H) → (H →L[ℂ] H))
      (circleMap (0 : ℂ) (γ / 2) p.2 • (1 : H →L[ℂ] H) - L p.1) := by
    rw [← hu]; exact contDiffAt_ringInverse (𝕜 := ℝ) u
  exact (hinv_at.comp p (harg_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds hp))).contDiffWithinAt

/-- Fréchet derivative formula for the Riesz zero-mode projection. -/
theorem hasFDerivAt_rieszZeroProjection {L : E → H →L[ℂ] H} {U : Set E} {r : WithTop ℕ∞} {γ : ℝ}
    (hU : IsOpen U) (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ rieszZeroProjection (L y) γ)
      (rieszZeroProjectionFDeriv (L x) (fderiv ℝ L x) γ) x := by
  let g : E × ℝ → H →L[ℂ] H := fun p ↦
    deriv (circleMap (0 : ℂ) (γ / 2)) p.2 • opResolvent (L p.1) (circleMap (0 : ℂ) (γ / 2) p.2)
  have hL1 : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) L U := hL.of_le hr
  have hf_cd : ContDiffOn ℝ 1 g (U ×ˢ Set.univ) := contDiffOn_circleIntegrand (r := 1) hU hL1 hgap
  have hfd_smul : HasFDerivAt (fun y ↦ rieszZeroProjection (L y) γ)
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (fderiv ℝ g (x, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ))
      x :=
    (hasFDerivAt_intervalIntegral_of_contDiffOn hU 0 (2 * Real.pi) hf_cd hx).const_smul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hL_at := ((hL1.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have heq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (fderiv ℝ g (x, θ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) =
      ∮ z in C((0 : ℂ), γ / 2),
        (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H)
          (opResolvent (L x) z) (opResolvent (L x) z)).comp (fderiv ℝ L x) := by
    refine intervalIntegral.integral_congr (fun θ _ ↦ ?_)
    have hmem : (x, θ) ∈ U ×ˢ (Set.univ : Set ℝ) := ⟨hx, Set.mem_univ θ⟩
    have hfd_p := ((hf_cd.differentiableOn (by decide)).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds hmem)).hasFDerivAt
    have hinl : HasFDerivAt (fun y : E ↦ (y, θ)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
    have hu := isUnit_sub_of_hasSpectralGap (hgap x hx)
      (circleMap_mem_sphere 0 (by linarith [(hgap x hx).1]) θ)
    exact (hfd_p.comp x hinl).unique
      ((hasFDerivAt_opResolvent hL_at hu).const_smul (deriv (circleMap (0 : ℂ) (γ / 2)) θ))
  rwa [heq] at hfd_smul

/-- Directional derivative formula for the Riesz zero-mode projection. -/
theorem fderiv_rieszZeroProjection_apply {L : E → H →L[ℂ] H} {U : Set E} {r : WithTop ℕ∞} {γ : ℝ}
    (hU : IsOpen U) (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (fun y ↦ rieszZeroProjection (L y) γ) x v =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ z in C((0 : ℂ), γ / 2),
          opResolvent (L x) z ∘L fderiv ℝ L x v ∘L opResolvent (L x) z) := by
  rw [(hasFDerivAt_rieszZeroProjection hU hr hL hgap hx).fderiv]
  exact rieszZeroProjectionFDeriv_apply (hgap x hx) (fderiv ℝ L x) v

/-- If `L` is `C^r` on an open set `U` with uniform spectral gap `γ`, then
`x ↦ rieszZeroProjection (L x) γ` is also `C^r` on `U` (for every `r : ℕ∞`, i.e., finite `C^k`
and `C^∞`). -/
theorem contDiffOn_rieszZeroProjection {L : E → H →L[ℂ] H} {U : Set E} {r : ℕ∞} {γ : ℝ}
    (hU : IsOpen U) (hL : ContDiffOn ℝ (r : WithTop ℕ∞) L U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (fun x ↦ rieszZeroProjection (L x) γ) U := by
  have hnat : ∀ n : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) L U →
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ rieszZeroProjection (L x) γ) U := fun n hLn ↦
    (contDiffOn_intervalIntegral_nat hU 0 (2 * Real.pi) n
      (contDiffOn_circleIntegrand (r := (n : ℕ∞)) hU hLn hgap)).const_smul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  cases r with
  | top =>
      change ContDiffOn ℝ ∞ (fun x ↦ rieszZeroProjection (L x) γ) U
      rw [contDiffOn_infty]
      exact fun n ↦ hnat n (hL.of_le (by simp))
  | coe n => exact hnat n hL

/-- The orthogonal zero-mode projection `x ↦ (ker L x).starProjection` is `C^r` on `U` whenever
`L` is `C^r` on `U` with uniform spectral gap `γ`. -/
theorem contDiffOn_starProjection_ker [FiniteDimensional ℂ H] {L : E → H →L[ℂ] H} {U : Set E}
    {r : ℕ∞} {γ : ℝ} (hU : IsOpen U) (hL : ContDiffOn ℝ (r : WithTop ℕ∞) L U)
    (hgap : ∀ x ∈ U, HasSpectralGap (L x) γ) :
    ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun x ↦ (LinearMap.ker (L x).toLinearMap).starProjection) U :=
  (contDiffOn_rieszZeroProjection hU hL hgap).congr (fun x hx ↦
    (rieszZeroProjection_eq_starProjection (hgap x hx)).symm)

end Regularity

/-! ## Projection-Curvature Formula -/

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The intrinsic projection curvature `F(v, w) = P [dP(v), dP(w)] P` evaluated on tangent
vectors `v, w : E`. -/
noncomputable def projectionCurvature (P : E → H →L[ℂ] H) (x : E) (v w : E) : H →L[ℂ] H :=
  P x ∘L (fderiv ℝ P x v ∘L fderiv ℝ P x w - fderiv ℝ P x w ∘L fderiv ℝ P x v) ∘L P x

theorem projectionCurvature_def (P : E → H →L[ℂ] H) (x : E) (v w : E) :
    projectionCurvature P x v w =
      P x ∘L (fderiv ℝ P x v ∘L fderiv ℝ P x w - fderiv ℝ P x w ∘L fderiv ℝ P x v) ∘L P x := by
  rfl

/-- The intrinsic projection curvature as a continuous bilinear map
`E →L[ℝ] E →L[ℝ] (H →L[ℂ] H)`. -/
noncomputable def projectionCurvatureCLM (P : E → H →L[ℂ] H) (x : E) :
    E →L[ℝ] E →L[ℝ] (H →L[ℂ] H) :=
  let D := fderiv ℝ P x
  let M : E →L[ℝ] E →L[ℝ] (H →L[ℂ] H) :=
    ((ContinuousLinearMap.compL ℝ E (H →L[ℂ] H) (H →L[ℂ] H)).flip D).comp
      ((ContinuousLinearMap.mul ℝ (H →L[ℂ] H)).comp D)
  let S := ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (P x) (P x)
  (ContinuousLinearMap.compL ℝ E (H →L[ℂ] H) (H →L[ℂ] H) S).comp (M - M.flip)

@[simp]
theorem projectionCurvatureCLM_apply (P : E → H →L[ℂ] H) (x v w : E) :
    projectionCurvatureCLM P x v w = projectionCurvature P x v w := by
  simp [projectionCurvatureCLM, projectionCurvature, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

/-- Antisymmetry of the projection curvature `F(v, w) = -F(w, v)`. -/
theorem projectionCurvature_antisymm (P : E → H →L[ℂ] H) (x v w : E) :
    projectionCurvature P x v w = -projectionCurvature P x w v := by
  simp only [projectionCurvature, ← neg_sub (fderiv ℝ P x w ∘L fderiv ℝ P x v),
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]

end Curvature

end

end Papers.arxiv_2605_28326
