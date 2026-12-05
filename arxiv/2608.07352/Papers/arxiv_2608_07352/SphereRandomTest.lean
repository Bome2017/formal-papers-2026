module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Beta.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sphere Inner-Product Geometry and One-Step Random Test (`lem:random-test`)

This module formalizes the geometric preliminaries, Equation `eq:x0`, and Lemma `lem:random-test`
from Section 4 (`sec:dim-reduction`) of arXiv:2608.07352:

* `sphere_dist_sq_eq`: for `q, h ∈ S`, `‖q - h‖ ^ 2 = 2 - 2 * ⟪q, h⟫`.
* `inner_eq_of_mem_affineSpan_orthogonal` (Eq. `eq:x0`): every vector `w` orthogonal to
  `L = vectorSpan ℝ X` has constant inner product `⟪w, x⟫ = ⟪w, x₀⟫` over `x ∈ affineSpan ℝ X`.
* `uniformSphereMeasure_inner_eq_zero`: every hyperplane equator `{w ∈ S(N) | ⟪p, w⟫ = 0}` for
  `p ≠ 0` has measure `0` under `uniformSphereMeasure N`.
* `random_test_prob_one` (Lemma `lem:random-test`) and `random_test_new_point_prob_one`: if
  `H ⊄ affineSpan ℝ X` and `N = Lᗮ ≠ ⊥`, querying `w` and `-w` for `w ~ uniformSphereMeasure N`
  discovers a point outside `affineSpan ℝ X` with probability `1`.
* `stdGaussian_inner_eq_zero` and `map_projSphereDirection_stdGaussian`: standard Gaussian
  hyperplane nullity and projection-normalization onto `uniformSphereMeasure N`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2608_07352

section RandomTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector in a subspace `N ≤ E` lies on the ambient unit sphere `sphere (0 : E) 1`. -/
theorem coe_mem_sphere_of_subspace {N : Submodule ℝ E} (w : sphere (0 : N) 1) :
    ((w : N) : E) ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact mem_sphere_zero_iff_norm.mp w.2

/-- The negation of a unit vector in a subspace `N ≤ E` lies on `sphere (0 : E) 1`. -/
theorem neg_coe_mem_sphere_of_subspace {N : Submodule ℝ E} (w : sphere (0 : N) 1) :
    -((w : N) : E) ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_neg]
  exact mem_sphere_zero_iff_norm.mp w.2

/-- On the unit sphere `S = sphere 0 1`, squared Euclidean distance is `2 - 2 * ⟪q, h⟫`. -/
theorem sphere_dist_sq_eq {q h : E} (hq : q ∈ sphere (0 : E) 1) (hh : h ∈ sphere (0 : E) 1) :
    ‖q - h‖ ^ 2 = 2 - 2 * ⟪q, h⟫ := by
  rw [mem_sphere_zero_iff_norm] at hq hh
  rw [norm_sub_sq_real, hq, hh]
  ring

/-- **Equation `eq:x0`**: if `x₀ ∈ X` and `w ∈ (vectorSpan ℝ X)ᗮ`, then `⟪w, x⟫ = ⟪w, x₀⟫` for
every `x ∈ affineSpan ℝ X`. -/
theorem inner_eq_of_mem_affineSpan_orthogonal {X : Set E} {x₀ : E} (hx₀ : x₀ ∈ X)
    {w : E} (hw : w ∈ (vectorSpan ℝ X)ᗮ) {x : E} (hx : x ∈ affineSpan ℝ X) :
    ⟪w, x⟫ = ⟪w, x₀⟫ := by
  have hx₀A : x₀ ∈ affineSpan ℝ X := subset_affineSpan ℝ X hx₀
  have hsub : x - x₀ ∈ vectorSpan ℝ X := by
    have hdir := (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀A x).mpr hx
    rwa [direction_affineSpan] at hdir
  have horth : ⟪w, x - x₀⟫ = 0 := by
    have h := (Submodule.mem_orthogonal' (vectorSpan ℝ X) w).mp hw (x - x₀) hsub
    exact h
  rw [inner_sub_right] at horth
  linarith

/-- Deterministic core of Lemma `lem:random-test`: if `z ∈ H` and `w ∈ S(N)` has nonzero inner
product with `p = proj_N (z - x₀)`, then at least one of the two antipodal queries `w` or `-w`
returns a point outside `affineSpan ℝ X`. -/
theorem exists_query_outside_affineSpan_of_inner_ne_zero [FiniteDimensional ℝ E]
    {H X : Set E} (hHS : H ⊆ sphere (0 : E) 1) {x₀ : E} (hx₀ : x₀ ∈ X)
    {z : E} (hzH : z ∈ H)
    {f : sphere (0 : E) 1 → E} (hf : IsNearestNeighborMap (sphere (0 : E) 1) H f)
    (w : sphere (0 : (vectorSpan ℝ X)ᗮ) 1)
    (hinner : ⟪((vectorSpan ℝ X)ᗮ).orthogonalProjectionOnto (z - x₀),
      (w : (vectorSpan ℝ X)ᗮ)⟫ ≠ 0) :
    f ⟨((w : (vectorSpan ℝ X)ᗮ) : E), coe_mem_sphere_of_subspace w⟩ ∉
        (affineSpan ℝ X : Set E) ∨
      f ⟨-((w : (vectorSpan ℝ X)ᗮ) : E), neg_coe_mem_sphere_of_subspace w⟩ ∉
        (affineSpan ℝ X : Set E) := by
  let N : Submodule ℝ E := (vectorSpan ℝ X)ᗮ
  let p : N := N.orthogonalProjectionOnto (z - x₀)
  have hwp_eq : ⟪((w : N) : E), z - x₀⟫ = ⟪p, (w : N)⟫ := by
    rw [real_inner_comm (w : N) p]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (w : N) (z - x₀)).symm
  have hcheck : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → 0 < σ * ⟪p, (w : N)⟫ →
      ∀ (qS : sphere (0 : E) 1), (qS : E) = σ • ((w : N) : E) →
        f qS ∉ (affineSpan ℝ X : Set E) := by
    intro σ hσ hpos qS hqS hmemA
    have hfqH : f qS ∈ H := hf.mem_hidden qS
    have hfqS : f qS ∈ sphere (0 : E) 1 := hHS hfqH
    have hzS : z ∈ sphere (0 : E) 1 := hHS hzH
    have hwx : ⟪((w : N) : E), f qS⟫ = ⟪((w : N) : E), x₀⟫ :=
      inner_eq_of_mem_affineSpan_orthogonal hx₀ (w : N).2 hmemA
    have hinner_diff : ⟪(qS : E), z⟫ - ⟪(qS : E), f qS⟫ = σ * ⟪p, (w : N)⟫ := by
      rw [hqS, real_inner_smul_left, real_inner_smul_left, ← mul_sub, hwx, ← inner_sub_right,
        hwp_eq]
    have hsq_lt : ‖(qS : E) - z‖ ^ 2 < ‖(qS : E) - f qS‖ ^ 2 := by
      rw [sphere_dist_sq_eq qS.2 hzS, sphere_dist_sq_eq qS.2 hfqS]
      linarith
    have hdist_le : dist (qS : E) (f qS) ≤ dist (qS : E) z := hf.dist_le qS hzH
    rw [dist_eq_norm, dist_eq_norm] at hdist_le
    have hsq_le : ‖(qS : E) - f qS‖ ^ 2 ≤ ‖(qS : E) - z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
    linarith
  have hinner' : ⟪p, (w : N)⟫ ≠ 0 := hinner
  rcases lt_or_gt_of_ne hinner' with hlt | hgt
  · right
    exact hcheck (-1) (Or.inr rfl) (by nlinarith)
      ⟨-((w : N) : E), neg_coe_mem_sphere_of_subspace w⟩ (by simp)
  · left
    exact hcheck 1 (Or.inl rfl) (by linarith)
      ⟨((w : N) : E), coe_mem_sphere_of_subspace w⟩ (by simp)

/-- For any nonzero vector `p` in a finite-dimensional real inner product space `E`, the equator
`{w ∈ S(E) | ⟪p, w⟫ = 0}` has measure zero under `uniformSphereMeasure E`. -/
theorem uniformSphereMeasure_inner_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {p : E} (hp : p ≠ 0) :
    uniformSphereMeasure E {w : sphere (0 : E) 1 | ⟪p, (w : E)⟫ = 0} = 0 := by
  have _ : Nontrivial E := ⟨⟨p, 0, hp⟩⟩
  have hpos_dim : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  by_cases hdim1 : Module.finrank ℝ E = 1
  · have hemp : {w : sphere (0 : E) 1 | ⟪p, (w : E)⟫ = 0} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hspan_top : Submodule.span ℝ ({p} : Set E) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hp, hdim1]
      have hw_mem : (w : E) ∈ Submodule.span ℝ ({p} : Set E) := by
        rw [hspan_top]
        trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_mem
      have hc0 : c ≠ 0 := by
        intro hc0
        have hw0 : (w : E) = 0 := by rw [← hc, hc0, zero_smul]
        have hw1 : ‖(w : E)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
        rw [hw0, norm_zero] at hw1
        norm_num at hw1
      rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_ne_zero hc0 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
    rw [hemp, measure_empty]
  · have hdim2 : 2 ≤ Module.finrank ℝ E := by omega
    let g : sphere (0 : E) 1 → ℝ := fun w ↦ ⟪p, (w : E)⟫
    have hg : Measurable g :=
      (continuous_const.inner continuous_subtype_val).measurable
    have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure (E := E) hdim2 p
    have h0 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
    have haff : Measurable (fun x : ℝ ↦ ‖p‖ * (-1 + 2 * x)) := by fun_prop
    have hpre_eq : {w : sphere (0 : E) 1 | ⟪p, (w : E)⟫ = 0} = g ⁻¹' {0} := rfl
    rw [hpre_eq, ← Measure.map_apply hg h0, hmap, Measure.map_apply haff h0]
    have hpre_half : (fun x : ℝ ↦ ‖p‖ * (-1 + 2 * x)) ⁻¹' {0} = {1 / 2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mul_eq_zero, norm_eq_zero, hp, false_or]
      constructor <;> intro hx <;> linarith
    rw [hpre_half, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

/-- **Lemma `lem:random-test`**: suppose `X ⊆ S` is nonempty, `L = vectorSpan ℝ X`,
`N = Lᗮ ≠ ⊥`, and `H ⊄ affineSpan ℝ X` (`H ⊆ S`). For `w` drawn uniformly from the unit sphere
`S(N)` of `N`, at least one of the two queries `w` and `-w` returns a point outside
`affineSpan ℝ X` with probability `1` (without requiring measurability of `f`). -/
theorem random_test_prob_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H X : Set E} (hHS : H ⊆ sphere (0 : E) 1) (hXne : X.Nonempty)
    (hN : (vectorSpan ℝ X)ᗮ ≠ ⊥) (hnotSub : ¬ H ⊆ (affineSpan ℝ X : Set E))
    {f : sphere (0 : E) 1 → E} (hf : IsNearestNeighborMap (sphere (0 : E) 1) H f) :
    uniformSphereMeasure ((vectorSpan ℝ X)ᗮ)
      {w : sphere (0 : (vectorSpan ℝ X)ᗮ) 1 |
        f ⟨((w : (vectorSpan ℝ X)ᗮ) : E), coe_mem_sphere_of_subspace w⟩ ∉
            (affineSpan ℝ X : Set E) ∨
        f ⟨-((w : (vectorSpan ℝ X)ᗮ) : E), neg_coe_mem_sphere_of_subspace w⟩ ∉
            (affineSpan ℝ X : Set E)} = 1 := by
  set L : Submodule ℝ E := vectorSpan ℝ X
  set N : Submodule ℝ E := Lᗮ
  have _ : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨z, hzH, hzA⟩ := Set.not_subset.mp hnotSub
  set p : N := N.orthogonalProjectionOnto (z - x₀)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hmem_orth : z - x₀ ∈ Nᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hp0
    have hmem_L : z - x₀ ∈ L := by
      simpa [N, Submodule.orthogonal_orthogonal] using hmem_orth
    have hz_in : z ∈ affineSpan ℝ X := by
      have hx₀A : x₀ ∈ affineSpan ℝ X := subset_affineSpan ℝ X hx₀
      have hdir : z -ᵥ x₀ ∈ (affineSpan ℝ X).direction := by
        rw [direction_affineSpan]
        exact hmem_L
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀A z).mp hdir
    exact hzA hz_in
  set Good : Set (sphere (0 : N) 1) :=
    {w | f ⟨((w : N) : E), coe_mem_sphere_of_subspace w⟩ ∉ (affineSpan ℝ X : Set E) ∨
        f ⟨-((w : N) : E), neg_coe_mem_sphere_of_subspace w⟩ ∉ (affineSpan ℝ X : Set E)}
  set Ep : Set (sphere (0 : N) 1) := {w | ⟪p, (w : N)⟫ = 0}
  have hsub : Goodᶜ ⊆ Ep := by
    intro w hw
    by_contra hne
    exact hw (exists_query_outside_affineSpan_of_inner_ne_zero hHS hx₀ hzH hf w hne)
  have hEp0 : uniformSphereMeasure N Ep = 0 := uniformSphereMeasure_inner_eq_zero hp_ne
  have hcompl0 : uniformSphereMeasure N Goodᶜ = 0 :=
    measure_mono_null hsub hEp0
  have hnull : NullMeasurableSet Good (uniformSphereMeasure N) :=
    (NullMeasurableSet.of_null hcompl0).of_compl
  rw [prob_compl_eq_zero_iff₀ hnull] at hcompl0
  exact hcompl0

/-- Immediate consequence of `random_test_prob_one`: querying both `w` and `-w` discovers a new
hidden point in `H \ X` with probability `1`. -/
theorem random_test_new_point_prob_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H X : Set E} (hHS : H ⊆ sphere (0 : E) 1) (hXne : X.Nonempty)
    (hN : (vectorSpan ℝ X)ᗮ ≠ ⊥) (hnotSub : ¬ H ⊆ (affineSpan ℝ X : Set E))
    {f : sphere (0 : E) 1 → E} (hf : IsNearestNeighborMap (sphere (0 : E) 1) H f) :
    uniformSphereMeasure ((vectorSpan ℝ X)ᗮ)
      {w : sphere (0 : (vectorSpan ℝ X)ᗮ) 1 |
        f ⟨((w : (vectorSpan ℝ X)ᗮ) : E), coe_mem_sphere_of_subspace w⟩ ∈ H \ X ∨
        f ⟨-((w : (vectorSpan ℝ X)ᗮ) : E), neg_coe_mem_sphere_of_subspace w⟩ ∈ H \ X} = 1 := by
  set N : Submodule ℝ E := (vectorSpan ℝ X)ᗮ
  have _ : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  set S1 : Set (sphere (0 : N) 1) :=
    {w | f ⟨((w : N) : E), coe_mem_sphere_of_subspace w⟩ ∉ (affineSpan ℝ X : Set E) ∨
        f ⟨-((w : N) : E), neg_coe_mem_sphere_of_subspace w⟩ ∉ (affineSpan ℝ X : Set E)}
  set S2 : Set (sphere (0 : N) 1) :=
    {w | f ⟨((w : N) : E), coe_mem_sphere_of_subspace w⟩ ∈ H \ X ∨
        f ⟨-((w : N) : E), neg_coe_mem_sphere_of_subspace w⟩ ∈ H \ X}
  have hsub : S1 ⊆ S2 := by
    intro w hw
    rcases hw with h1 | h2
    · exact Or.inl ⟨hf.mem_hidden _, fun hx ↦ h1 (subset_affineSpan ℝ X hx)⟩
    · exact Or.inr ⟨hf.mem_hidden _, fun hx ↦ h2 (subset_affineSpan ℝ X hx)⟩
  have h1 : uniformSphereMeasure N S1 = 1 := random_test_prob_one hHS hXne hN hnotSub hf
  exact le_antisymm prob_le_one (h1 ▸ measure_mono hsub)

/-- For any nonzero vector `p`, the orthogonal hyperplane `{v | ⟪p, v⟫ = 0}` has measure `0` under
the standard Gaussian measure `stdGaussian E`. -/
theorem stdGaussian_inner_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {p : E} (hp : p ≠ 0) :
    stdGaussian E {v : E | ⟪p, v⟫ = 0} = 0 := by
  let W : Submodule ℝ E := (ℝ ∙ p)ᗮ
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hpW : p ∈ W := by rw [htop]; trivial
    have h0 : ⟪p, p⟫ = 0 :=
      (Submodule.mem_orthogonal' (ℝ ∙ p) p).mp hpW p (Submodule.mem_span_singleton_self p)
    rw [real_inner_self_eq_norm_sq] at h0
    exact hp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hset : {v : E | ⟪p, v⟫ = 0} = (W : Set E) := by
    ext v
    simp only [mem_ofPred_eq, SetLike.mem_coe, W,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hW_meas : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  rw [hset, TauCeti.Probability.stdGaussian_eq_withDensity_norm E, withDensity_apply _ hW_meas,
    Measure.restrict_eq_zero.mpr (Measure.addHaar_submodule volume W hW_ne_top),
    lintegral_zero_measure]

/-- Projecting a standard Gaussian vector onto a nontrivial subspace `N` and normalizing via
`sphereDirection` realizes the uniform distribution `uniformSphereMeasure N`. -/
theorem map_projSphereDirection_stdGaussian [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (N : Submodule ℝ E) (e : sphere (0 : N) 1) :
    (stdGaussian E).map (fun x ↦ TauCeti.sphereDirection e (N.orthogonalProjectionOnto x)) =
      uniformSphereMeasure N := by
  change (stdGaussian E).map (TauCeti.sphereDirection e ∘ N.orthogonalProjectionOnto) = _
  rw [← Measure.map_map (TauCeti.measurable_sphereDirection e)
      N.orthogonalProjectionOnto.continuous.measurable,
    Submodule.map_orthogonalProjectionOnto_stdGaussian N,
    TauCeti.Probability.stdGaussian_map_sphereDirection e]

end RandomTest

end Papers.arxiv_2608_07352
