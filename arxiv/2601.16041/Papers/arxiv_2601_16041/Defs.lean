module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Core Definitions and Running-Example Geometry

Shared definitions and foundational lemmas for the formalization of Omar Al-Ghattas,
*Risk reversal for least squares estimators under nested convex constraints* (`arXiv:2601.16041v2`).

## Main declarations

- `Papers.arxiv_2601_16041.exposedFace`: the exposed face
  `F_Θ(u) = {x ∈ Θ | ∀ y ∈ Θ, ⟪y, u⟫ ≤ ⟪x, u⟫}` in direction `u`.
- `Papers.arxiv_2601_16041.lseRisk`: squared-error risk `R_σ(θ⋆; Θ) = E ‖Π_Θ(θ⋆ + σ Z) - θ⋆‖²`
  in the `d`-dimensional Gaussian sequence model.
- `Papers.arxiv_2601_16041.limitingRisk`: diverging-noise limiting risk
  `R_∞(θ⋆; Θ) = E ‖Π_{F_Θ(U)}(θ⋆) - θ⋆‖²` with `U = Z / ‖Z‖` and exposed face
  `F_Θ(u) = exposedFace Θ u`.
- `Papers.arxiv_2601_16041.statDim`: statistical dimension `δ(C) = E ‖Π_C(Z)‖²`.
- `Papers.arxiv_2601_16041.v1`, `v2`, `v3`, `vx`, `alphaC`, `thetaS`, `thetaL`, `thetaX`:
  vertices and nested convex polytopes from the running examples.
- Gaussian moment, null-set, and 2D product-measure bridge lemmas.

## Source correspondence

- `risk-reversal-combined.tex` Section 1.1 (Eq. (1)): `lseRisk`,
  `lseRisk_eq_integral_of_hasLaw`.
- `risk-reversal-combined.tex` Example (Running example): `v1`,
  `v2`, `v3`, `alphaC`, `thetaS`, `thetaL`.
- `risk-reversal-combined.tex` Section 2.1: `statDim`.
- `risk-reversal-combined.tex` Section 2.2 (Theorem 2.3, Lemma 2.7): `exposedFace`,
  `limitingRisk`, `vx`, `thetaX`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace Papers.arxiv_2601_16041

/-! ### 0. Exposed faces -/

/-- Exposed face `F_K(u) = argmax_{x ∈ K} ⟪x, u⟫` of a set `K` in direction `u`. -/
def exposedFace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) : Set E :=
  {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}

/-- Definitional unfolding of `exposedFace`. -/
theorem exposedFace_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) :
    exposedFace K u = {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫} := by
  rw [exposedFace]

/-- Membership characterization of `exposedFace`. -/
@[simp] theorem mem_exposedFace_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {u x : E} :
    x ∈ exposedFace K u ↔ x ∈ K ∧ ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫ := by
  rw [exposedFace_def]; rfl

/-- Every exposed face is a subset of the ambient set. -/
theorem exposedFace_subset {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) : exposedFace K u ⊆ K :=
  fun _ hx ↦ (mem_exposedFace_iff.mp hx).1

/-- The exposed face in the zero direction is the entire set. -/
@[simp] theorem exposedFace_zero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) : exposedFace K 0 = K := by
  ext x; simp

/-- Scaling the direction by a positive scalar leaves the exposed face unchanged. -/
theorem exposedFace_smul_of_pos {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) {r : ℝ} (hr : 0 < r) :
    exposedFace K (r • u) = exposedFace K u := by
  ext x
  simp only [mem_exposedFace_iff, inner_smul_right]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hr

/-- The exposed face of a convex set is convex. -/
theorem convex_exposedFace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (u : E) : Convex ℝ (exposedFace K u) := by
  intro x hx y hy a b ha hb hab
  rw [mem_exposedFace_iff] at hx hy ⊢
  refine ⟨hK hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  calc ⟪z, u⟫ = a * ⟪z, u⟫ + b * ⟪z, u⟫ := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪x, u⟫ + b * ⟪y, u⟫ :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)

/-- The exposed face of a compact set is compact. -/
theorem isCompact_exposedFace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (u : E) : IsCompact (exposedFace K u) := by
  have hcl : IsClosed (exposedFace K u) := by
    have heq : exposedFace K u = K ∩ ⋂ y ∈ K, {x : E | ⟪y, u⟫ ≤ ⟪x, u⟫} := by
      ext x; simp
    rw [heq]
    exact hK.isClosed.inter (isClosed_biInter fun y _ ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const))
  exact hK.of_isClosed_subset hcl (exposedFace_subset K u)

/-- Every nonempty compact set has a nonempty exposed face in any direction. -/
theorem exposedFace_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (u : E) :
    (exposedFace K u).Nonempty := by
  have hcont : ContinuousOn (fun x : E ↦ ⟪x, u⟫) K :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hKne hcont
  exact ⟨x, mem_exposedFace_iff.mpr ⟨hxK, fun y hy ↦ hxmax hy⟩⟩

/-! ### 1. Gaussian sequence model risk, limiting risk, and statistical dimension -/

/-- Squared-error risk `R_σ(θ; Θ) = E ‖Π_Θ(θ + σ Z) - θ‖²` of the constrained least squares
estimator in the `d`-dimensional Gaussian sequence model with standard normal noise
`Z ~ N(0, I_d)`. -/
def lseRisk {d : ℕ} (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `lseRisk`. -/
theorem lseRisk_def {d : ℕ} (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    lseRisk σ θ Θ =
      ∫ z, ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [lseRisk]

/-- The squared-error risk `lseRisk` is always nonnegative. -/
theorem lseRisk_nonneg {d : ℕ} (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ lseRisk σ θ Θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Any random vector `Z` with standard Gaussian law yields the same expected squared error as
`lseRisk`. -/
theorem lseRisk_eq_integral_of_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    ∫ ω, ‖Optimization.metricProj Θ (θ + σ • Z ω) - θ‖ ^ 2 ∂P = lseRisk σ θ Θ := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2 := by
    have hproj := Optimization.continuous_metricProj Θ
    fun_prop
  rw [lseRisk_def, ← hZ.map_eq,
    integral_map hZ.aemeasurable hcont.aestronglyMeasurable]

/-- Limiting diverging-noise risk `R_∞(θ; Θ) = E ‖Π_{F_Θ(U)}(θ) - θ‖²`, where `U = Z / ‖Z‖` is
the normalized standard Gaussian direction and `F_Θ(u) = exposedFace Θ u` is the
supporting (exposed) face of `Θ` in direction `u`. -/
def limitingRisk {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `limitingRisk`. -/
theorem limitingRisk_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    limitingRisk θ Θ =
      ∫ z, ‖Optimization.metricProj (exposedFace Θ (‖z‖⁻¹ • z)) θ - θ‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [limitingRisk]

/-- The limiting diverging-noise risk is always nonnegative. -/
theorem limitingRisk_nonneg {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ limitingRisk θ Θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Statistical dimension `δ(C) = E ‖Π_C(Z)‖²` of a set `C ⊆ ℝ^d` under `Z ~ N(0, I_d)`. -/
def statDim {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, ‖Optimization.metricProj C z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `statDim`. -/
theorem statDim_def {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) :
    statDim C =
      ∫ z, ‖Optimization.metricProj C z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [statDim]

/-- The statistical dimension is always nonnegative. -/
theorem statDim_nonneg {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ statDim C :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Any standard Gaussian random vector `Z` computes `statDim C` via `E ‖Π_C(Z)‖²`. -/
theorem statDim_eq_integral_of_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    ∫ ω, ‖Optimization.metricProj C (Z ω)‖ ^ 2 ∂P = statDim C := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj C z‖ ^ 2 := by
    have hproj := Optimization.continuous_metricProj C
    fun_prop
  rw [statDim_def, ← hZ.map_eq,
    integral_map hZ.aemeasurable hcont.aestronglyMeasurable]

/-! ### 2. Standard Gaussian moment, null-set, and 2D product lemmas -/

/-- Every power of the Euclidean norm is integrable under `stdGaussian (EuclideanSpace ℝ (Fin d))`.
-/
theorem integrable_norm_pow_stdGaussian (d n : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ n)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℝ≥0∞)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) n (by simp)
  simpa [id] using hmem.integrable_norm_pow'

/-- The squared Euclidean norm is integrable under `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  integrable_norm_pow_stdGaussian d 2

/-- For `Z ~ N(0, I_d)`, the expected squared norm equals the dimension `d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) := by
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z‖ ^ 2 = ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), z⟫ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [integral_finsetSum]
  · simp_rw [TauCeti.Probability.integral_sq_inner_stdGaussian]
    simp
  · intro i _
    have hmem := TauCeti.Probability.memLp_inner_stdGaussian
      (EuclideanSpace.single i (1 : ℝ)) 2 (by simp)
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow'

/-- Any proper subspace of `EuclideanSpace ℝ (Fin d)` has standard Gaussian measure zero. -/
theorem stdGaussian_submodule_eq_zero {d : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hS : S ≠ ⊤) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (Measure.addHaar_submodule volume S hS)

/-- For `d ≥ 1`, the standard Gaussian vector is nonzero almost surely. -/
theorem stdGaussian_singleton_zero {d : ℕ} (hd : 0 < d) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hbot : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro h
    have hcard := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) ↦ Module.finrank ℝ S) h
    simp at hcard
    omega
  simpa using stdGaussian_submodule_eq_zero (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) hbot

/-- For `d ≥ 1`, `Z ≠ 0` almost surely under `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem stdGaussian_ae_ne_zero {d : ℕ} (hd : 0 < d) :
    ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), z ≠ 0 := by
  rw [ae_iff]
  simpa [Set.ofPred_eq_eq_singleton] using stdGaussian_singleton_zero hd

/-- Any hyperplane `{z | ⟪a, z⟫ = 0}` with `a ≠ 0` has standard Gaussian measure zero. -/
theorem stdGaussian_hyperplane_eq_zero {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {z | ⟪a, z⟫ = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ a)ᗮ
  have hS : S ≠ ⊤ := by
    intro h
    have haS : a ∈ S := by rw [h]; trivial
    have h0 : ⟪a, a⟫ = 0 := haS a (Submodule.mem_span_singleton_self a)
    exact ha (inner_self_eq_zero.mp h0)
  have hset : {z : EuclideanSpace ℝ (Fin d) | ⟪a, z⟫ = 0} = (S : Set _) := by
    ext z
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, S, Submodule.mem_orthogonal,
      Submodule.mem_span_singleton]
    constructor
    · rintro hz _ ⟨r, rfl⟩
      rw [real_inner_smul_left, hz, mul_zero]
    · intro h
      exact h a ⟨1, one_smul ℝ a⟩
  rw [hset]
  exact stdGaussian_submodule_eq_zero S hS

/-- Measurable equivalence identifying `ℝ × ℝ` with `EuclideanSpace ℝ (Fin 2)`. -/
def fin2OfProd : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ WithLp.toLp 2 ![p.1, p.2]

/-- Definitional unfolding of `fin2OfProd`. -/
theorem fin2OfProd_def (p : ℝ × ℝ) : fin2OfProd p = WithLp.toLp 2 ![p.1, p.2] := by
  rw [fin2OfProd]

@[simp]
theorem fin2OfProd_apply_zero (p : ℝ × ℝ) : fin2OfProd p 0 = p.1 := by
  rw [fin2OfProd_def]; rfl

@[simp]
theorem fin2OfProd_apply_one (p : ℝ × ℝ) : fin2OfProd p 1 = p.2 := by
  rw [fin2OfProd_def]; rfl

/-- `fin2OfProd` is continuous. -/
theorem continuous_fin2OfProd : Continuous fin2OfProd := by
  have heq : fin2OfProd =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
    ext p i; fin_cases i <;> simp [fin2OfProd_def]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- `fin2OfProd` pushes the product of two 1D standard Gaussians forward to
`stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem map_fin2OfProd_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fin2OfProd =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hpi : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e =
      Measure.pi (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e,
        MeasurableEquiv.finTwoArrow_symm_apply]
      constructor
      · intro h; exact ⟨h 0, h 1⟩
      · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
  have hcomp : fin2OfProd = (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘ e := by
    ext ⟨x, y⟩ i
    fin_cases i <;> simp [fin2OfProd_def, e]
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable
  rw [hcomp, ← Measure.map_map hmeas_toLp e.measurable, hpi,
    ProbabilityTheory.map_pi_eq_stdGaussian]

/-- Integration against `stdGaussian (EuclideanSpace ℝ (Fin 2))` equals iterated integration
against the product of two 1D standard Gaussians. -/
theorem integral_stdGaussian_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ (Fin 2)))) :
    ∫ z, f z ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      ∫ p : ℝ × ℝ, f (fin2OfProd p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [← map_fin2OfProd_gaussianReal] at hf ⊢
  exact integral_map continuous_fin2OfProd.measurable.aemeasurable hf

/-! ### 3. Running-example vertices and nested convex polytopes -/

/-- The origin vertex `v₁ = (0, 0) ∈ ℝ²` of the running example. -/
def v1 : EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional unfolding of `v1`. -/
theorem v1_def : v1 = (0 : EuclideanSpace ℝ (Fin 2)) := by rw [v1]

@[simp]
theorem v1_apply (i : Fin 2) : v1 i = 0 := by rw [v1_def]; rfl

/-- The upper-right vertex `v₂ = (1/c, 1) ∈ ℝ²` parameterized by `c > 0`. -/
def v2 (c : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c⁻¹, 1]

/-- Definitional unfolding of `v2`. -/
theorem v2_def (c : ℝ) : v2 c = WithLp.toLp 2 ![c⁻¹, 1] := by rw [v2]

@[simp]
theorem v2_apply_zero (c : ℝ) : v2 c 0 = c⁻¹ := by rw [v2_def]; rfl

@[simp]
theorem v2_apply_one (c : ℝ) : v2 c 1 = 1 := by rw [v2_def]; rfl

/-- The upper-left vertex `v₃ = (0, 1) ∈ ℝ²` of the running example. -/
def v3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Definitional unfolding of `v3`. -/
theorem v3_def : v3 = WithLp.toLp 2 ![0, 1] := by rw [v3]

@[simp]
theorem v3_apply_zero : v3 0 = 0 := by rw [v3_def]; rfl

@[simp]
theorem v3_apply_one : v3 1 = 1 := by rw [v3_def]; rfl

/-- The parameterized upper vertex `v_x = (x, 1) ∈ ℝ²`. -/
def vx (x : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 1]

/-- Definitional unfolding of `vx`. -/
theorem vx_def (x : ℝ) : vx x = WithLp.toLp 2 ![x, 1] := by rw [vx]

@[simp]
theorem vx_apply_zero (x : ℝ) : vx x 0 = x := by rw [vx_def]; rfl

@[simp]
theorem vx_apply_one (x : ℝ) : vx x 1 = 1 := by rw [vx_def]; rfl

@[simp]
theorem vx_zero : vx 0 = v3 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem vx_inv (c : ℝ) : vx c⁻¹ = v2 c := by
  ext i; fin_cases i <;> simp

/-- The geometric squared-length constant `α_c = 1 + 1 / c² = ‖v₂‖²`. -/
def alphaC (c : ℝ) : ℝ := 1 + c⁻¹ ^ 2

/-- Definitional unfolding of `alphaC`. -/
theorem alphaC_def (c : ℝ) : alphaC c = 1 + c⁻¹ ^ 2 := by rw [alphaC]

/-- `α_c > 0` for every real `c`. -/
theorem alphaC_pos (c : ℝ) : 0 < alphaC c := by
  rw [alphaC_def]; positivity

/-- `α_c ≥ 1` for every real `c`. -/
theorem one_le_alphaC (c : ℝ) : 1 ≤ alphaC c := by
  rw [alphaC_def]; linarith [sq_nonneg c⁻¹]

/-- Squared Euclidean norm of `v₂(c)` equals `α_c`. -/
@[simp]
theorem norm_v2_sq (c : ℝ) : ‖v2 c‖ ^ 2 = alphaC c := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, alphaC_def]
  simp [add_comm]

/-- Squared Euclidean norm of `v₃` equals `1`. -/
@[simp]
theorem norm_v3_sq : ‖v3‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Squared Euclidean norm of `v_x` equals `1 + x²`. -/
@[simp]
theorem norm_vx_sq (x : ℝ) : ‖vx x‖ ^ 2 = 1 + x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [add_comm]

/-- Squared Euclidean distance between `v₂(c)` and `v_x` equals `(1/c - x)²`. -/
@[simp]
theorem norm_v2_sub_vx_sq (c x : ℝ) : ‖v2 c - vx x‖ ^ 2 = (c⁻¹ - x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The smaller constraint set `Θ_S = conv {v₁, v₂}` (line segment from `(0, 0)` to `(1/c, 1)`). -/
def thetaS (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({v1, v2 c} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `thetaS`. -/
theorem thetaS_def (c : ℝ) :
    thetaS c = convexHull ℝ ({v1, v2 c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [thetaS]

/-- The larger constraint set `Θ_L = conv {v₁, v₂, v₃}` (closed triangle with vertices
`(0, 0)`, `(1/c, 1)`, `(0, 1)`). -/
def thetaL (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({v1, v2 c, v3} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `thetaL`. -/
theorem thetaL_def (c : ℝ) :
    thetaL c = convexHull ℝ ({v1, v2 c, v3} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [thetaL]

/-- The parameterized triangle `Θ_x = conv {v₁, v₂, v_x}` with vertices `(0, 0)`, `(1/c, 1)`,
and `(x, 1)`. -/
def thetaX (c x : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({v1, v2 c, vx x} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `thetaX`. -/
theorem thetaX_def (c x : ℝ) :
    thetaX c x = convexHull ℝ ({v1, v2 c, vx x} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [thetaX]

/-- `Θ_0 = Θ_L`. -/
@[simp]
theorem thetaX_zero_eq_thetaL (c : ℝ) : thetaX c 0 = thetaL c := by
  rw [thetaX_def, thetaL_def, vx_zero]

/-- `Θ_{1/c} = Θ_S`. -/
@[simp]
theorem thetaX_inv_eq_thetaS (c : ℝ) : thetaX c c⁻¹ = thetaS c := by
  rw [thetaX_def, thetaS_def, vx_inv]
  congr 1
  ext z
  simp

theorem convex_thetaS (c : ℝ) : Convex ℝ (thetaS c) := convex_convexHull ℝ _
theorem convex_thetaL (c : ℝ) : Convex ℝ (thetaL c) := convex_convexHull ℝ _
theorem convex_thetaX (c x : ℝ) : Convex ℝ (thetaX c x) := convex_convexHull ℝ _

theorem isCompact_thetaS (c : ℝ) : IsCompact (thetaS c) :=
  (Set.toFinite ({v1, v2 c} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull (𝕜 := ℝ)

theorem isCompact_thetaL (c : ℝ) : IsCompact (thetaL c) :=
  (Set.toFinite ({v1, v2 c, v3} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull (𝕜 := ℝ)

theorem isCompact_thetaX (c x : ℝ) : IsCompact (thetaX c x) :=
  (Set.toFinite ({v1, v2 c, vx x} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull (𝕜 := ℝ)

theorem isClosed_thetaS (c : ℝ) : IsClosed (thetaS c) := (isCompact_thetaS c).isClosed
theorem isClosed_thetaL (c : ℝ) : IsClosed (thetaL c) := (isCompact_thetaL c).isClosed
theorem isClosed_thetaX (c x : ℝ) : IsClosed (thetaX c x) := (isCompact_thetaX c x).isClosed

theorem v1_mem_thetaS (c : ℝ) : v1 ∈ thetaS c := subset_convexHull ℝ _ (by simp)
theorem v2_mem_thetaS (c : ℝ) : v2 c ∈ thetaS c := subset_convexHull ℝ _ (by simp)

theorem v1_mem_thetaL (c : ℝ) : v1 ∈ thetaL c := subset_convexHull ℝ _ (by simp)
theorem v2_mem_thetaL (c : ℝ) : v2 c ∈ thetaL c := subset_convexHull ℝ _ (by simp)
theorem v3_mem_thetaL (c : ℝ) : v3 ∈ thetaL c := subset_convexHull ℝ _ (by simp)

theorem v1_mem_thetaX (c x : ℝ) : v1 ∈ thetaX c x := subset_convexHull ℝ _ (by simp)
theorem v2_mem_thetaX (c x : ℝ) : v2 c ∈ thetaX c x := subset_convexHull ℝ _ (by simp)
theorem vx_mem_thetaX (c x : ℝ) : vx x ∈ thetaX c x := subset_convexHull ℝ _ (by simp)

theorem nonempty_thetaS (c : ℝ) : (thetaS c).Nonempty := ⟨v1, v1_mem_thetaS c⟩
theorem nonempty_thetaL (c : ℝ) : (thetaL c).Nonempty := ⟨v1, v1_mem_thetaL c⟩
theorem nonempty_thetaX (c x : ℝ) : (thetaX c x).Nonempty := ⟨v1, v1_mem_thetaX c x⟩

/-- The nested constraint inclusion `Θ_S ⊆ Θ_L`. -/
theorem thetaS_subset_thetaL (c : ℝ) : thetaS c ⊆ thetaL c :=
  convexHull_mono (by intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto)

/-- Monotonicity of `Θ_x` in `x`: if `x₁ ≤ x₂ ≤ 1/c`, then `Θ_{x₂} ⊆ Θ_{x₁}`. -/
theorem thetaX_subset_thetaX_of_le {c x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (h2c : x₂ ≤ c⁻¹) :
    thetaX c x₂ ⊆ thetaX c x₁ := by
  rw [thetaX_def]
  refine convexHull_min ?_ (convex_thetaX c x₁)
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact v1_mem_thetaX c x₁
  · exact v2_mem_thetaX c x₁
  · by_cases hEq : x₁ = c⁻¹
    · have h2 : x₂ = c⁻¹ := le_antisymm h2c (hEq ▸ h12)
      rw [h2, vx_inv]
      exact v2_mem_thetaX c x₁
    · have hlt : x₁ < c⁻¹ := lt_of_le_of_ne (le_trans h12 h2c) hEq
      have hden : 0 < c⁻¹ - x₁ := sub_pos.mpr hlt
      let t : ℝ := (x₂ - x₁) / (c⁻¹ - x₁)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h12) hden.le
      have ht1 : 0 ≤ 1 - t := by
        rw [sub_nonneg]
        exact (div_le_one hden).mpr (sub_le_sub_right h2c x₁)
      have hconv : (1 - t) • vx x₁ + t • v2 c ∈ thetaX c x₁ :=
        convex_thetaX c x₁ (vx_mem_thetaX c x₁) (v2_mem_thetaX c x₁) ht1 ht0 (by ring)
      have heq : (1 - t) • vx x₁ + t • v2 c = vx x₂ := by
        ext i
        fin_cases i
        · change ((1 - t) • vx x₁ + t • v2 c) 0 = vx x₂ 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vx_apply_zero, v2_apply_zero, t]
          have hd : c⁻¹ - x₁ ≠ 0 := hden.ne'
          calc (1 - (x₂ - x₁) / (c⁻¹ - x₁)) * x₁ + (x₂ - x₁) / (c⁻¹ - x₁) * c⁻¹
              = x₁ + (x₂ - x₁) / (c⁻¹ - x₁) * (c⁻¹ - x₁) := by ring
            _ = x₁ + (x₂ - x₁) := by rw [div_mul_cancel₀ _ hd]
            _ = x₂ := by ring
        · change ((1 - t) • vx x₁ + t • v2 c) 1 = vx x₂ 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vx_apply_one, v2_apply_one]
          ring
      rwa [heq] at hconv

/-- Coordinate characterization of `Θ_S = {t • v₂(c) | t ∈ [0, 1]}`. -/
theorem mem_thetaS_iff (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ thetaS c ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, y = t • v2 c := by
  rw [thetaS_def, convexHull_pair, segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [v1_def]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [v1_def]⟩

/-- Coordinate characterization of `Θ_x = conv {v₁, v₂(c), v_x}` for `c > 0` and `x < 1/c`:
a point `y = (y₀, y₁)` lies in `Θ_x` iff `0 ≤ y₁ ≤ 1`, `x * y₁ ≤ y₀`, and `c * y₀ ≤ y₁`. -/
theorem mem_thetaX_iff {c x : ℝ} (hc : 0 < c) (hx : x < c⁻¹)
    (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ thetaX c x ↔ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ x * y 1 ≤ y 0 ∧ c * y 0 ≤ y 1 := by
  have hden : 0 < c⁻¹ - x := sub_pos.mpr hx
  have hd : c⁻¹ - x ≠ 0 := hden.ne'
  constructor
  · intro hy
    have hsub : thetaX c x ⊆
        {z : EuclideanSpace ℝ (Fin 2) |
          0 ≤ z 1 ∧ z 1 ≤ 1 ∧ x * z 1 ≤ z 0 ∧ c * z 0 ≤ z 1} := by
      rw [thetaX_def]
      refine convexHull_min ?_ ?_
      · intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · simp [v1_apply]
        · refine ⟨by simp, by simp, ?_, ?_⟩
          · simp [hx.le]
          · simp [mul_inv_cancel₀ hc.ne']
        · refine ⟨by simp, by simp, by simp, ?_⟩
          simp only [vx_apply_zero, vx_apply_one]
          have := mul_le_mul_of_nonneg_left hx.le hc.le
          rwa [mul_inv_cancel₀ hc.ne'] at this
      · intro u hu v hv a b ha hb hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hy
  · rintro ⟨hy1_nonneg, hy1_le, hxy, hcy⟩
    let w₂ : ℝ := (y 0 - x * y 1) / (c⁻¹ - x)
    let w₃ : ℝ := (c⁻¹ * y 1 - y 0) / (c⁻¹ - x)
    let w₁ : ℝ := 1 - y 1
    have hw₁ : 0 ≤ w₁ := by linarith
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hden.le
    have hw₃ : 0 ≤ w₃ := by
      refine div_nonneg ?_ hden.le
      have h2 := mul_le_mul_of_nonneg_left hcy (inv_nonneg.mpr hc.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
      linarith
    have h23 : w₂ + w₃ = y 1 := by
      simp only [w₂, w₃]
      rw [← add_div]
      calc (y 0 - x * y 1 + (c⁻¹ * y 1 - y 0)) / (c⁻¹ - x)
          = (y 1 * (c⁻¹ - x)) / (c⁻¹ - x) := by ring
        _ = y 1 := mul_div_cancel_right₀ _ hd
    have hy_eq : y = w₁ • v1 + w₂ • v2 c + w₃ • vx x := by
      ext i
      fin_cases i
      · change y 0 = (w₁ • v1 + w₂ • v2 c + w₃ • vx x) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v1_apply, v2_apply_zero,
          vx_apply_zero, mul_zero, zero_add, w₂, w₃]
        calc y 0 = (y 0 * (c⁻¹ - x)) / (c⁻¹ - x) := (mul_div_cancel_right₀ _ hd).symm
          _ = ((y 0 - x * y 1) * c⁻¹ + (c⁻¹ * y 1 - y 0) * x) / (c⁻¹ - x) := by ring
          _ = (y 0 - x * y 1) / (c⁻¹ - x) * c⁻¹ + (c⁻¹ * y 1 - y 0) / (c⁻¹ - x) * x := by
                rw [add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
      · change y 1 = (w₁ • v1 + w₂ • v2 c + w₃ • vx x) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v1_apply, v2_apply_one,
          vx_apply_one, mul_zero, zero_add, mul_one]
        linarith
    rw [hy_eq]
    by_cases hy1_zero : y 1 = 0
    · have hw₂0 : w₂ = 0 := by linarith
      have hw₃0 : w₃ = 0 := by linarith
      have hw₁1 : w₁ = 1 := by linarith
      simp [hw₁1, hw₂0, hw₃0, v1_mem_thetaX]
    · have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy1_nonneg (Ne.symm hy1_zero)
      let p : EuclideanSpace ℝ (Fin 2) := (w₂ / y 1) • v2 c + (w₃ / y 1) • vx x
      have hp_mem : p ∈ thetaX c x :=
        convex_thetaX c x (v2_mem_thetaX c x) (vx_mem_thetaX c x)
          (div_nonneg hw₂ hy1_pos.le) (div_nonneg hw₃ hy1_pos.le)
          (by rw [← add_div, h23, div_self hy1_pos.ne'])
      have hcomb : w₁ • v1 + y 1 • p ∈ thetaX c x :=
        convex_thetaX c x (v1_mem_thetaX c x) hp_mem hw₁ hy1_pos.le (by linarith)
      convert hcomb using 1
      simp only [p, smul_add, smul_smul, mul_div_cancel₀ _ hy1_pos.ne', add_assoc]

/-- Coordinate characterization of `Θ_L = conv {v₁, v₂(c), v₃}` for `c > 0`:
a point `y = (y₀, y₁)` lies in `Θ_L` iff `0 ≤ y₀`, `0 ≤ y₁ ≤ 1`, and `c * y₀ ≤ y₁`. -/
theorem mem_thetaL_iff {c : ℝ} (hc : 0 < c) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ thetaL c ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ c * y 0 ≤ y 1 := by
  rw [← thetaX_zero_eq_thetaL, mem_thetaX_iff hc (inv_pos.mpr hc)]
  simp only [zero_mul]
  tauto

/-- For any compact convex set `Θ`, `lseRisk σ θ Θ ≤ (Metric.diam Θ) ^ 2` whenever `θ ∈ Θ`. -/
theorem lseRisk_le_diam_sq {d : ℕ} (σ : ℝ) {θ : EuclideanSpace ℝ (Fin d)}
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘcmp : IsCompact Θ) (hΘconv : Convex ℝ Θ) (hθ : θ ∈ Θ) :
    lseRisk σ θ Θ ≤ Metric.diam Θ ^ 2 := by
  rw [lseRisk_def]
  have hne : Θ.Nonempty := ⟨θ, hθ⟩
  have hcl : IsClosed Θ := hΘcmp.isClosed
  have hbdd : Bornology.IsBounded Θ := hΘcmp.isBounded
  have hle : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2 ≤ Metric.diam Θ ^ 2 := by
    intro z
    have hmem : Optimization.metricProj Θ (θ + σ • z) ∈ Θ :=
      Optimization.metricProj_mem hne hcl hΘconv _
    have hd : ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ≤ Metric.diam Θ := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd hmem hθ
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2 := by
    have hproj := Optimization.continuous_metricProj Θ
    fun_prop
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.mono' (integrable_const (Metric.diam Θ ^ 2)) hcont.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z
  calc ∫ z, ‖Optimization.metricProj Θ (θ + σ • z) - θ‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
      ≤ ∫ _z, Metric.diam Θ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        integral_mono hint (integrable_const _) hle
    _ = Metric.diam Θ ^ 2 := by simp

end Papers.arxiv_2601_16041
