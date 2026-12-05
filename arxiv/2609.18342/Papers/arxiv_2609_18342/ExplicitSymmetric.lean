module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import Papers.arxiv_2609_18342.Defs

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Explicit Symmetric Relative-Interior Bound and Bound Comparison

Explicit relative-inradius cycling bound for symmetric positive-definite operators when `0` lies
in the relative interior of `convexHull ℝ U`, together with the one-dimensional comparison
against the Amaldi–Hauser homogenized relaxation bound, following Section 3.6 and Appendix B of
Tobias Harks, *A Robust Perceptron Cycling Theorem and Applications* (`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».minEigenvalue`, `Papers.«arxiv-2609.18342».maxEigenvalue`:
  extremal eigenvalues of a symmetric endomorphism on a finite-dimensional real inner product
  space, with basis-independence and Rayleigh quotient bounds.
* `Papers.«arxiv-2609.18342».relativeInradiusAtZero`: relative inradius of a set `S` at `0`
  inside `Submodule.span ℝ S`, with boundedness, positivity, closed-ball attainment, and support
  function upper bound on `convexHull ℝ V`.
* `Papers.«arxiv-2609.18342».sqrtImageFinset`, `Papers.«arxiv-2609.18342».explicitSymmetricConst`,
  `Papers.«arxiv-2609.18342».explicit_symmetric_bound`,
  `Papers.«arxiv-2609.18342».explicit_symmetric_simple`,
  `Papers.«arxiv-2609.18342».hasCyclingBound_explicitSymmetricConst`: quadratic drift, sharper
  orthogonal-decomposition bound, explicit symmetric relative-interior bound, and
  `HasCyclingBound`.
* `Papers.«arxiv-2609.18342».boundCompUpdates`, `Papers.«arxiv-2609.18342».homogenizedCompMatrix`,
  `Papers.«arxiv-2609.18342».amaldiHauserCompBound`: parameterized family `U_ε` with uniform
  `5 / 2` bound versus rank, column norms, `2 × 2` determinants, condition number `ε⁻¹`, and
  divergence `M_ε → +∞` as `ε → 0⁺`.

## Source correspondence

Formalized from `arXiv:2609.18342v2`:
* `\label{thm:explicit-symmetric}`, `\label{eq:explicit-symmetric-simple}`:
  `explicit_symmetric_simple`
* `\label{subsec:proof-explicit-symmetric}`, `\label{eq:explicit-symmetric-drift}`,
  `\label{eq:explicit-symmetric-bound}`: `explicit_symmetric_drift`, `explicit_symmetric_bound`,
  `explicitSymmetricConst`, `hasCyclingBound_explicitSymmetricConst`
* `\label{app:bound-comparison}`: `boundCompUpdates`, `abs_le_five_halves_of_boundCompUpdates`,
  `homogenizedCompMatrix`, `rank_homogenizedCompMatrix`, `amaldiHauserCompBound`,
  `tendsto_amaldiHauserCompBound_nhdsGT_zero`
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_18342

section ExtremalEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smallest eigenvalue of a symmetric operator `A` on a finite-dimensional real inner product
space `E` (equal to `0` when `E` is trivial). -/
noncomputable def minEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty then
    Finset.univ.inf' h (hA.eigenvalues rfl)
  else 0

theorem minEigenvalue_def {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    minEigenvalue hA =
      if h : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty then
        Finset.univ.inf' h (hA.eigenvalues rfl)
      else 0 := by
  unfold minEigenvalue; rfl

/-- Largest eigenvalue of a symmetric operator `A` on a finite-dimensional real inner product
space `E` (equal to `0` when `E` is trivial). -/
noncomputable def maxEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty then
    Finset.univ.sup' h (hA.eigenvalues rfl)
  else 0

theorem maxEigenvalue_def {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    maxEigenvalue hA =
      if h : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty then
        Finset.univ.sup' h (hA.eigenvalues rfl)
      else 0 := by
  unfold maxEigenvalue; rfl

@[simp, grind =] theorem minEigenvalue_eq_inf' [Nontrivial E] {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) :
    minEigenvalue hA =
      Finset.univ.inf' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩ (hA.eigenvalues rfl) := by
  rw [minEigenvalue_def, dite_eq_left ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩]

@[simp, grind =] theorem maxEigenvalue_eq_sup' [Nontrivial E] {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) :
    maxEigenvalue hA =
      Finset.univ.sup' ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩ (hA.eigenvalues rfl) := by
  rw [maxEigenvalue_def, dite_eq_left ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩]

/-- Every listed eigenvalue of `A` is bounded below by `minEigenvalue hA`. -/
theorem minEigenvalue_le_eigenvalues {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (i : Fin (Module.finrank ℝ E)) :
    minEigenvalue hA ≤ hA.eigenvalues rfl i := by
  rw [minEigenvalue_def, dite_eq_left ⟨i, Finset.mem_univ i⟩]
  exact Finset.inf'_le (hA.eigenvalues rfl) (Finset.mem_univ i)

/-- Every listed eigenvalue of `A` is bounded above by `maxEigenvalue hA`. -/
theorem eigenvalues_le_maxEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (i : Fin (Module.finrank ℝ E)) :
    hA.eigenvalues rfl i ≤ maxEigenvalue hA := by
  rw [maxEigenvalue_def, dite_eq_left ⟨i, Finset.mem_univ i⟩]
  exact Finset.le_sup' (hA.eigenvalues rfl) (Finset.mem_univ i)

/-- Ordering `minEigenvalue hA ≤ maxEigenvalue hA`. -/
theorem minEigenvalue_le_maxEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    minEigenvalue hA ≤ maxEigenvalue hA := by
  by_cases h : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty
  · obtain ⟨i, _⟩ := h
    exact (minEigenvalue_le_eigenvalues hA i).trans (eigenvalues_le_maxEigenvalue hA i)
  · rw [minEigenvalue_def, maxEigenvalue_def, dite_eq_right h, dite_eq_right h]

/-- On a nontrivial finite-dimensional space, `minEigenvalue hA` is an eigenvalue of `A`. -/
theorem hasEigenvalue_minEigenvalue [Nontrivial E] {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    Module.End.HasEigenvalue A (minEigenvalue hA) := by
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty :=
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  rw [minEigenvalue_def, dite_eq_left hne]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (hA.eigenvalues rfl)
  rw [hi]; exact hA.hasEigenvalue_eigenvalues rfl i

/-- On a nontrivial finite-dimensional space, `maxEigenvalue hA` is an eigenvalue of `A`. -/
theorem hasEigenvalue_maxEigenvalue [Nontrivial E] {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    Module.End.HasEigenvalue A (maxEigenvalue hA) := by
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty :=
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  rw [maxEigenvalue_def, dite_eq_left hne]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (hA.eigenvalues rfl)
  rw [hi]; exact hA.hasEigenvalue_eigenvalues rfl i

/-- Basis-independent lower bound: `minEigenvalue hA` is at most every eigenvalue of `A`. -/
theorem minEigenvalue_le_of_hasEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue A μ) : minEigenvalue hA ≤ μ := by
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq rfl hμ
  exact (show hA.eigenvalues rfl i = μ from mod_cast hi) ▸ minEigenvalue_le_eigenvalues hA i

/-- Basis-independent upper bound: every eigenvalue of `A` is at most `maxEigenvalue hA`. -/
theorem le_maxEigenvalue_of_hasEigenvalue {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue A μ) : μ ≤ maxEigenvalue hA := by
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq rfl hμ
  exact (show hA.eigenvalues rfl i = μ from mod_cast hi) ▸ eigenvalues_le_maxEigenvalue hA i

private theorem inner_apply_self_eq_sum_eigenvalues {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    ⟪A x, x⟫_ℝ =
      ∑ i : Fin (Module.finrank ℝ E),
        hA.eigenvalues rfl i * ((hA.eigenvectorBasis rfl).repr x i) ^ 2 := by
  calc
    ⟪A x, x⟫_ℝ = ⟪(hA.eigenvectorBasis rfl).repr (A x), (hA.eigenvectorBasis rfl).repr x⟫_ℝ :=
      ((hA.eigenvectorBasis rfl).repr.inner_map_map (A x) x).symm
    _ = ∑ i, (hA.eigenvectorBasis rfl).repr x i * (hA.eigenvectorBasis rfl).repr (A x) i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
    _ = ∑ i, hA.eigenvalues rfl i * ((hA.eigenvectorBasis rfl).repr x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA.eigenvectorBasis_apply_self_apply rfl x i]
      simp only [RCLike.ofReal_real_eq_id, id_eq]; ring

private theorem norm_sq_eq_sum_repr {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), ((hA.eigenvectorBasis rfl).repr x i) ^ 2 := by
  let b := hA.eigenvectorBasis rfl
  calc
    ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by rw [b.repr.norm_map]
    _ = ∑ i, ‖b.repr x i‖ ^ 2 := EuclideanSpace.norm_sq_eq (b.repr x)
    _ = ∑ i, (b.repr x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Lower Rayleigh bound `minEigenvalue hA * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ` for all `x : E`. -/
theorem minEigenvalue_mul_norm_sq_le_inner {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    minEigenvalue hA * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
  rw [norm_sq_eq_sum_repr hA x, inner_apply_self_eq_sum_eigenvalues hA x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hA i) (sq_nonneg _)

/-- Upper Rayleigh bound `⟪A x, x⟫_ℝ ≤ maxEigenvalue hA * ‖x‖ ^ 2` for all `x : E`. -/
theorem inner_le_maxEigenvalue_mul_norm_sq {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    ⟪A x, x⟫_ℝ ≤ maxEigenvalue hA * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_repr hA x, inner_apply_self_eq_sum_eigenvalues hA x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigenvalue hA i) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
/-- A symmetric operator satisfying `∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ` is positive in the sense of
`LinearMap.IsPositive`. -/
theorem isPositive_of_isSymmetric_of_inner_pos {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) : A.IsPositive := by
  rw [LinearMap.isPositive_iff]
  refine ⟨hA, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · exact (hpos x hx).le

/-- On a nontrivial finite-dimensional space, positive definiteness gives
`0 < minEigenvalue hA`. -/
theorem minEigenvalue_pos [Nontrivial E] {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) : 0 < minEigenvalue hA := by
  refine eigenvalue_pos_of_pos (hasEigenvalue_minEigenvalue hA) fun x hx ↦ ?_
  rw [real_inner_comm]; simpa using hpos x hx

/-- On a nontrivial finite-dimensional space, a symmetric positive-definite operator is coercive
with modulus `minEigenvalue hA`. -/
theorem isCoerciveLinearMap_of_isSymmetric_of_inner_pos [Nontrivial E] {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) :
    IsCoerciveLinearMap A :=
  (isCoerciveLinearMap_iff A).mpr
    ⟨minEigenvalue hA, minEigenvalue_pos hA hpos, minEigenvalue_mul_norm_sq_le_inner hA⟩

end ExtremalEigenvalues

section RelativeInradius

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative inradius of a set `S` at `0`: the supremum of `s ≥ 0` such that the closed ball of
radius `s` in `Submodule.span ℝ S` is contained in `convexHull ℝ S`. -/
noncomputable def relativeInradiusAtZero (S : Set E) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ ∀ v ∈ Submodule.span ℝ S, ‖v‖ ≤ s → v ∈ convexHull ℝ S}

theorem relativeInradiusAtZero_def (S : Set E) :
    relativeInradiusAtZero S =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ v ∈ Submodule.span ℝ S, ‖v‖ ≤ s → v ∈ convexHull ℝ S} := by
  unfold relativeInradiusAtZero; rfl

@[simp, grind =] theorem relativeInradiusAtZero_apply (S : Set E) :
    relativeInradiusAtZero S =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ v ∈ Submodule.span ℝ S, ‖v‖ ≤ s → v ∈ convexHull ℝ S} := by
  unfold relativeInradiusAtZero; rfl

private theorem norm_le_maxNormFinset_of_mem_convexHull {V : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (V : Set E)) : ‖x‖ ≤ maxNormFinset V := by
  rw [Finset.mem_convexHull] at hx
  rcases hx with ⟨w, hw0, hw1, hsum⟩
  rw [← (by simpa [Finset.centerMass_eq_of_sum_1 V id hw1] using hsum : ∑ v ∈ V, w v • v = x)]
  calc
    ‖∑ v ∈ V, w v • v‖ ≤ ∑ v ∈ V, ‖w v • v‖ := norm_sum_le _ _
    _ = ∑ v ∈ V, w v * ‖v‖ := Finset.sum_congr rfl fun v hv ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 v hv)]
    _ ≤ ∑ v ∈ V, w v * maxNormFinset V :=
      Finset.sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (norm_le_maxNormFinset hv) (hw0 v hv)
    _ = maxNormFinset V := by rw [← Finset.sum_mul, hw1, one_mul]

/-- When `V` contains a nonzero vector, the set of admissible relative-inradius radii at `0` is
bounded above by `maxNormFinset V`. -/
theorem bddAbove_inradiusSet {V : Finset E} (hV0 : ∃ v ∈ V, v ≠ 0) :
    BddAbove {s : ℝ | 0 ≤ s ∧ ∀ v ∈ Submodule.span ℝ (V : Set E),
      ‖v‖ ≤ s → v ∈ convexHull ℝ (V : Set E)} := by
  rcases hV0 with ⟨v₀, hv₀, hv₀_ne⟩
  refine ⟨maxNormFinset V, fun s hs ↦ ?_⟩
  have hu_mem : s • unitDirection v₀ ∈ Submodule.span ℝ (V : Set E) := by
    rw [unitDirection_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span hv₀))
  have hu_norm : ‖s • unitDirection v₀‖ = s := by
    rw [norm_smul, norm_unitDirection hv₀_ne, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact hu_norm ▸ norm_le_maxNormFinset_of_mem_convexHull (hs.2 _ hu_mem hu_norm.le)

/-- If `0 ∈ convexHull ℝ (V : Set E)` and `V` contains a nonzero vector, then
`0 ≤ relativeInradiusAtZero (V : Set E)`. -/
theorem relativeInradiusAtZero_nonneg {V : Finset E} (hV0 : ∃ v ∈ V, v ≠ 0)
    (h0 : (0 : E) ∈ convexHull ℝ (V : Set E)) :
    0 ≤ relativeInradiusAtZero (V : Set E) := by
  rw [relativeInradiusAtZero_def]
  exact le_csSup (bddAbove_inradiusSet hV0) ⟨le_rfl, fun v _ hv ↦ by rwa [norm_le_zero_iff.mp hv]⟩

/-- Upper bound `relativeInradiusAtZero (V : Set E) ≤ maxNormFinset V` when `V` contains a
nonzero vector and `0 ∈ convexHull ℝ (V : Set E)`. -/
theorem relativeInradiusAtZero_le_maxNormFinset {V : Finset E} (hV0 : ∃ v ∈ V, v ≠ 0)
    (h0 : (0 : E) ∈ convexHull ℝ (V : Set E)) :
    relativeInradiusAtZero (V : Set E) ≤ maxNormFinset V := by
  rcases hV0 with ⟨v₀, hv₀, hv₀_ne⟩
  rw [relativeInradiusAtZero_def]
  refine csSup_le ⟨0, le_rfl, fun v _ hv ↦ by rwa [norm_le_zero_iff.mp hv]⟩ fun s hs ↦ ?_
  have hu_mem : s • unitDirection v₀ ∈ Submodule.span ℝ (V : Set E) := by
    rw [unitDirection_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span hv₀))
  have hu_norm : ‖s • unitDirection v₀‖ = s := by
    rw [norm_smul, norm_unitDirection hv₀_ne, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact hu_norm ▸ norm_le_maxNormFinset_of_mem_convexHull (hs.2 _ hu_mem hu_norm.le)

private theorem direction_affineSpan_convexHull_eq_span {S : Set E}
    (h0_mem : (0 : E) ∈ convexHull ℝ S) :
    (affineSpan ℝ (convexHull ℝ S)).direction = Submodule.span ℝ S := by
  have h0_aff : (0 : E) ∈ affineSpan ℝ S := by
    rw [← affineSpan_convexHull]; exact subset_affineSpan ℝ _ h0_mem
  refine le_antisymm ?_ ?_
  · rw [affineSpan_convexHull, direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    exact sub_mem (Submodule.subset_span hy) (Submodule.subset_span hz)
  · rw [affineSpan_convexHull, Submodule.span_le]
    intro x hx
    simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) h0_aff

/-- Strict positivity `0 < relativeInradiusAtZero (V : Set E)` when `V` contains a nonzero vector
and `0` lies in the intrinsic interior of `convexHull ℝ (V : Set E)`. -/
theorem relativeInradiusAtZero_pos {V : Finset E} (hV0 : ∃ v ∈ V, v ≠ 0)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (V : Set E))) :
    0 < relativeInradiusAtZero (V : Set E) := by
  have hdir := direction_affineSpan_convexHull_eq_span (intrinsicInterior_subset h0)
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior h0)
  refine lt_of_lt_of_le (half_pos hδ_pos) ?_
  rw [relativeInradiusAtZero_def]
  refine le_csSup (bddAbove_inradiusSet hV0) ⟨(half_pos hδ_pos).le, fun v hv hnorm ↦ ?_⟩
  have hv_dir : v ∈ (affineSpan ℝ (convexHull ℝ (V : Set E))).direction := hdir.symm ▸ hv
  have hv_ball : (⟨v, hv_dir⟩ : (affineSpan ℝ (convexHull ℝ (V : Set E))).direction) ∈
      Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, ← Submodule.norm_coe]
    exact lt_of_le_of_lt hnorm (half_lt_self hδ_pos)
  simpa using hball hv_ball

/-- Closed-ball attainment: every vector in `Submodule.span ℝ (V : Set E)` of norm at most
`relativeInradiusAtZero (V : Set E)` belongs to `convexHull ℝ (V : Set E)`. -/
theorem mem_convexHull_of_norm_le_relativeInradiusAtZero {V : Finset E}
    (hV0 : ∃ v ∈ V, v ≠ 0) (h0 : (0 : E) ∈ convexHull ℝ (V : Set E)) {v : E}
    (hv : v ∈ Submodule.span ℝ (V : Set E))
    (hnorm : ‖v‖ ≤ relativeInradiusAtZero (V : Set E)) :
    v ∈ convexHull ℝ (V : Set E) := by
  by_cases hr0 : relativeInradiusAtZero (V : Set E) = 0
  · rw [hr0] at hnorm; rwa [norm_le_zero_iff.mp hnorm]
  · have hr_pos : 0 < relativeInradiusAtZero (V : Set E) :=
      lt_of_le_of_ne (relativeInradiusAtZero_nonneg hV0 h0) (Ne.symm hr0)
    rw [← (V.finite_toSet.isClosed_convexHull ℝ).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨0, h0, by simpa using hε⟩
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let η : ℝ := min (relativeInradiusAtZero (V : Set E) / 2) (ε / 2)
      have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hε)
      have hne_set : {s : ℝ | 0 ≤ s ∧ ∀ w ∈ Submodule.span ℝ (V : Set E),
          ‖w‖ ≤ s → w ∈ convexHull ℝ (V : Set E)}.Nonempty :=
        ⟨0, le_rfl, fun w _ hw ↦ by rwa [norm_le_zero_iff.mp hw]⟩
      obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup hne_set
        (sub_lt_self (relativeInradiusAtZero (V : Set E)) hη_pos)
      have hη_le_r : η ≤ relativeInradiusAtZero (V : Set E) / 2 := min_le_left _ _
      have hη_le_eps : η ≤ ε / 2 := min_le_right _ _
      have hs_pos : 0 < s := by linarith
      let t : ℝ := min 1 (s / ‖v‖)
      have ht_nonneg : 0 ≤ t := le_min zero_le_one (div_nonneg hs_pos.le hv_pos.le)
      have htv_norm : ‖t • v‖ ≤ s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq
          (div_mul_cancel₀ s hv_pos.ne')
      refine ⟨t • v, hs_mem.2 _ (Submodule.smul_mem _ t hv) htv_norm, ?_⟩
      rw [dist_eq_norm, show v - t • v = (1 : ℝ) • v - t • v by simp, ← sub_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases le_total 1 (s / ‖v‖) with hcase | hcase
      · simpa [t, min_eq_left hcase] using hε
      · have hcalc : (1 - t) * ‖v‖ = ‖v‖ - s := by
          rw [show t = s / ‖v‖ from min_eq_right hcase, sub_mul, one_mul,
            div_mul_cancel₀ s hv_pos.ne']
        linarith

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support-function upper bound on `Submodule.span ℝ (V : Set E)`: for every `p` in the span of
`V`, `minLinearScore V p ≤ -relativeInradiusAtZero (V : Set E) * ‖p‖`. -/
theorem minLinearScore_le_neg_relativeInradiusAtZero_mul_norm {V : Finset E}
    (hV0 : ∃ v ∈ V, v ≠ 0) (h0 : (0 : E) ∈ convexHull ℝ (V : Set E)) {p : E}
    (hp : p ∈ Submodule.span ℝ (V : Set E)) :
    minLinearScore V p ≤ -relativeInradiusAtZero (V : Set E) * ‖p‖ := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · let r := relativeInradiusAtZero (V : Set E)
    have hr_nonneg : 0 ≤ r := relativeInradiusAtZero_nonneg hV0 h0
    let w : E := -(r • unitDirection p)
    have hw_span : w ∈ Submodule.span ℝ (V : Set E) := by
      simp only [w, unitDirection_def]
      exact neg_mem (Submodule.smul_mem _ r (Submodule.smul_mem _ _ hp))
    have hw_norm : ‖w‖ ≤ r := by
      rw [norm_neg, norm_smul, norm_unitDirection hp0, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr_nonneg]
    have hw_mem := mem_convexHull_of_norm_le_relativeInradiusAtZero hV0 h0 hw_span hw_norm
    rw [Finset.mem_convexHull] at hw_mem
    rcases hw_mem with ⟨c, hc0, hc1, hsum⟩
    have hsum_eq : ∑ v ∈ V, c v • v = w := by
      simpa [Finset.centerMass_eq_of_sum_1 V id hc1] using hsum
    have hinner_w : ⟪p, w⟫_ℝ = -r * ‖p‖ := by
      have hp_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
      rw [show w = (-r * ‖p‖⁻¹) • p by simp [w, smul_smul, neg_mul], real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hp_ne]
    calc
      minLinearScore V p = (∑ v ∈ V, c v) * minLinearScore V p := by rw [hc1, one_mul]
      _ = ∑ v ∈ V, c v * minLinearScore V p := Finset.sum_mul _ _ _
      _ ≤ ∑ v ∈ V, c v * ⟪p, v⟫_ℝ := Finset.sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (minLinearScore_le_inner hv p) (hc0 v hv)
      _ = ⟪p, ∑ v ∈ V, c v • v⟫_ℝ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun v _ ↦ (real_inner_smul_right p v (c v)).symm
      _ = -r * ‖p‖ := by rw [hsum_eq, hinner_w]

end InnerProductSpace

end RelativeInradius

section ExplicitSymmetricBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Image `V = A^{1/2}(U)` of a finite update set `U` under the positive square root of `A`. -/
noncomputable def sqrtImageFinset {A : E →ₗ[ℝ] E} (hA : A.IsPositive) (U : Finset E) :
    Finset E := by
  classical exact U.image hA.sqrt

theorem sqrtImageFinset_def {A : E →ₗ[ℝ] E} (hA : A.IsPositive) (U : Finset E) :
    sqrtImageFinset hA U = @Finset.image E E (Classical.decEq E) hA.sqrt U := by
  unfold sqrtImageFinset; rfl

@[simp, grind =] theorem mem_sqrtImageFinset_iff {A : E →ₗ[ℝ] E} (hA : A.IsPositive)
    {U : Finset E} {v : E} : v ∈ sqrtImageFinset hA U ↔ ∃ u ∈ U, hA.sqrt u = v := by
  classical simp [sqrtImageFinset]

@[simp, grind =] theorem coe_sqrtImageFinset {A : E →ₗ[ℝ] E} (hA : A.IsPositive) (U : Finset E) :
    ((sqrtImageFinset hA U : Finset E) : Set E) = hA.sqrt '' (U : Set E) := by
  classical exact Finset.coe_image

/-- Explicit cycling constant
`max (√(λ_max / λ_min)) (max ((R + R² / (2 r)) / √λ_min) (1 / (r √λ_min)))`. -/
noncomputable def explicitSymmetricConst {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) (U : Finset E) : ℝ :=
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  let V := sqrtImageFinset hA U
  let R := maxNormFinset V
  let r := relativeInradiusAtZero (V : Set E)
  let lmin := minEigenvalue hAsymm
  let lmax := maxEigenvalue hAsymm
  max (Real.sqrt (lmax / lmin))
    (max ((R + R ^ 2 / (2 * r)) / Real.sqrt lmin) (1 / (r * Real.sqrt lmin)))

theorem explicitSymmetricConst_def {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) (U : Finset E) :
    explicitSymmetricConst hAsymm hApos U =
      let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
      let V := sqrtImageFinset hA U
      let R := maxNormFinset V
      let r := relativeInradiusAtZero (V : Set E)
      let lmin := minEigenvalue hAsymm
      let lmax := maxEigenvalue hAsymm
      max (Real.sqrt (lmax / lmin))
        (max ((R + R ^ 2 / (2 * r)) / Real.sqrt lmin) (1 / (r * Real.sqrt lmin))) := by
  unfold explicitSymmetricConst; rfl

private theorem sqrt_injective {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) :
    Function.Injective (isPositive_of_isSymmetric_of_inner_pos hAsymm hApos).sqrt := by
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  rw [← LinearMap.ker_eq_bot, hA.ker_sqrt, Submodule.eq_bot_iff]
  intro x hx; by_contra hx0
  have hpos := hApos x hx0
  rw [LinearMap.mem_ker.mp hx, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- When `U` contains a nonzero vector and `A` is symmetric positive definite, `sqrtImageFinset`
also contains a nonzero vector. -/
theorem exists_ne_zero_sqrtImageFinset {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (hU0 : ∃ u ∈ U, u ≠ 0) :
    ∃ v ∈ sqrtImageFinset (isPositive_of_isSymmetric_of_inner_pos hAsymm hApos) U, v ≠ 0 := by
  rcases hU0 with ⟨u, hu, hu0⟩
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  refine ⟨hA.sqrt u, (mem_sqrtImageFinset_iff hA).mpr ⟨u, hu, rfl⟩, fun hzero ↦ ?_⟩
  exact hu0 (sqrt_injective hAsymm hApos (hzero.trans hA.sqrt.map_zero.symm))

/-- When `0` lies in the intrinsic interior of `convexHull ℝ (U : Set E)` and `A` is symmetric
positive definite, `0` lies in the intrinsic interior of
`convexHull ℝ (sqrtImageFinset hA U : Set E)`. -/
theorem zero_mem_intrinsicInterior_convexHull_sqrtImageFinset {A : E →ₗ[ℝ] E}
    (hAsymm : A.IsSymmetric) (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E}
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))) :
    (0 : E) ∈ intrinsicInterior ℝ
      (convexHull ℝ (sqrtImageFinset (isPositive_of_isSymmetric_of_inner_pos hAsymm hApos) U :
        Set E)) := by
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  have hinj : Function.Injective hA.sqrt := sqrt_injective hAsymm hApos
  let e : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective hA.sqrt ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hcoe : (e.toAffineEquiv : E → E) = hA.sqrt := rfl
  rw [coe_sqrtImageFinset, ← LinearMap.image_convexHull, ← hcoe,
    AffineEquiv.intrinsicInterior_image]
  exact ⟨0, h0, map_zero hA.sqrt⟩

private theorem norm_sqrt_le_sqrt_maxEigenvalue {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) (x : E) :
    ‖(isPositive_of_isSymmetric_of_inner_pos hAsymm hApos).sqrt x‖ ≤
      Real.sqrt (maxEigenvalue hAsymm) * ‖x‖ := by
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  have hsq : ‖hA.sqrt x‖ ^ 2 ≤ maxEigenvalue hAsymm * ‖x‖ ^ 2 := by
    have hnorm := hA.norm_sqrt_apply_sq x
    simp only [RCLike.re_to_real] at hnorm
    exact hnorm ▸ inner_le_maxEigenvalue_mul_norm_sq hAsymm x
  have hmax_nonneg : 0 ≤ maxEigenvalue hAsymm := by
    by_cases hx0 : x = 0
    · by_cases hnt : Nontrivial E
      · exact (minEigenvalue_pos hAsymm hApos).le.trans (minEigenvalue_le_maxEigenvalue hAsymm)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have hemp : ¬ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
          simp [Module.finrank_zero_of_subsingleton]
        rw [maxEigenvalue_def, dite_eq_right hemp]
    · exact nonneg_of_mul_nonneg_left
        ((hApos x hx0).le.trans (inner_le_maxEigenvalue_mul_norm_sq hAsymm x))
        (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  rw [← Real.sqrt_sq (norm_nonneg (hA.sqrt x)), ← Real.sqrt_sq (norm_nonneg x),
    ← Real.sqrt_mul hmax_nonneg]
  exact Real.sqrt_le_sqrt hsq

private theorem norm_le_inv_sqrt_minEigenvalue_mul_norm_sqrt [Nontrivial E] {A : E →ₗ[ℝ] E}
    (hAsymm : A.IsSymmetric) (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) (x : E) :
    ‖x‖ ≤ (Real.sqrt (minEigenvalue hAsymm))⁻¹ *
      ‖(isPositive_of_isSymmetric_of_inner_pos hAsymm hApos).sqrt x‖ := by
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  have hlmin_pos : 0 < minEigenvalue hAsymm := minEigenvalue_pos hAsymm hApos
  have hsq : minEigenvalue hAsymm * ‖x‖ ^ 2 ≤ ‖hA.sqrt x‖ ^ 2 := by
    have hnorm := hA.norm_sqrt_apply_sq x
    simp only [RCLike.re_to_real] at hnorm
    exact hnorm ▸ minEigenvalue_mul_norm_sq_le_inner hAsymm x
  have hmul : Real.sqrt (minEigenvalue hAsymm) * ‖x‖ ≤ ‖hA.sqrt x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hlmin_pos.le,
      ← Real.sqrt_sq (norm_nonneg (hA.sqrt x))]
    exact Real.sqrt_le_sqrt hsq
  rwa [← div_eq_inv_mul, le_div_iff₀' (Real.sqrt_pos.mpr hlmin_pos)]

private theorem inner_apply_eq_inner_starProjection_sqrt {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (z : E) {u : E} (hu : u ∈ U) :
    let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
    let V := sqrtImageFinset hA U
    let L := Submodule.span ℝ (V : Set E)
    ⟪A z, u⟫_ℝ = ⟪L.starProjection (hA.sqrt z), hA.sqrt u⟫_ℝ := by
  intro hA V L
  have hv_mem : hA.sqrt u ∈ L :=
    Submodule.subset_span ((mem_sqrtImageFinset_iff hA).mpr ⟨u, hu, rfl⟩)
  have horth := Submodule.starProjection_inner_eq_zero (hA.sqrt z) (hA.sqrt u) hv_mem
  calc
    ⟪A z, u⟫_ℝ = ⟪(hA.sqrt ∘ₗ hA.sqrt) z, u⟫_ℝ := by rw [hA.sqrt_sq]
    _ = ⟪hA.sqrt z, hA.sqrt u⟫_ℝ := hA.sqrt_isSymmetric (hA.sqrt z) u
    _ = ⟪L.starProjection (hA.sqrt z), hA.sqrt u⟫_ℝ :=
      sub_eq_zero.mp (by rw [← inner_sub_left]; exact horth)

private theorem minLinearScore_apply_eq_minLinearScore_sqrtImageFinset {A : E →ₗ[ℝ] E}
    (hAsymm : A.IsSymmetric) (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E}
    (hU : U.Nonempty) (z : E) :
    let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
    let V := sqrtImageFinset hA U
    let L := Submodule.span ℝ (V : Set E)
    minLinearScore U (A z) = minLinearScore V (L.starProjection (hA.sqrt z)) := by
  intro hA V L
  rcases hU with ⟨u₀, hu₀⟩
  refine le_antisymm ((le_minLinearScore_iff ⟨hA.sqrt u₀, (mem_sqrtImageFinset_iff hA).mpr
    ⟨u₀, hu₀, rfl⟩⟩).mpr fun v hv ↦ ?_) ((le_minLinearScore_iff ⟨u₀, hu₀⟩).mpr fun u hu ↦ ?_)
  · rcases (mem_sqrtImageFinset_iff hA).mp hv with ⟨u, hu, rfl⟩
    rw [← inner_apply_eq_inner_starProjection_sqrt hAsymm hApos z hu]
    exact minLinearScore_le_inner hu (A z)
  · rw [inner_apply_eq_inner_starProjection_sqrt hAsymm hApos z hu]
    exact minLinearScore_le_inner ((mem_sqrtImageFinset_iff hA).mpr ⟨u, hu, rfl⟩) _

/-- One-step quadratic drift for the projected transformed state `p_k = P_L (A^{1/2} z_k)`:
`‖p_{k+1}‖ ^ 2 ≤ ‖p_k‖ ^ 2 - 2 * r * ‖p_k‖ + 2 * B + R ^ 2`. -/
theorem explicit_symmetric_drift {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))) {B : ℝ} {z u : ℕ → E}
    (htraj : IsApproxTrajectory U A B z u) (k : ℕ) :
    let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
    let V := sqrtImageFinset hA U
    let L := Submodule.span ℝ (V : Set E)
    let p : ℕ → E := fun n ↦ L.starProjection (hA.sqrt (z n))
    let R := maxNormFinset V
    let r := relativeInradiusAtZero (V : Set E)
    ‖p (k + 1)‖ ^ 2 ≤ ‖p k‖ ^ 2 - 2 * r * ‖p k‖ + 2 * B + R ^ 2 := by
  intro hA V L p R r
  have hV0 := exists_ne_zero_sqrtImageFinset hAsymm hApos hU0
  have h0V_int := zero_mem_intrinsicInterior_convexHull_sqrtImageFinset hAsymm hApos h0
  have h0V : (0 : E) ∈ convexHull ℝ (V : Set E) := intrinsicInterior_subset h0V_int
  rcases hU0 with ⟨u₀, hu₀, _⟩
  let vk : E := hA.sqrt (u k)
  have hvk_mem_V : vk ∈ V := (mem_sqrtImageFinset_iff hA).mpr ⟨u k, htraj.traj.mem k, rfl⟩
  have hvk_mem_L : vk ∈ L := Submodule.subset_span hvk_mem_V
  have hp_step : p (k + 1) = p k + vk := by
    change L.starProjection (hA.sqrt (z (k + 1))) = p k + vk
    rw [htraj.traj.step k, map_add, map_add, Submodule.starProjection_eq_self_iff.mpr hvk_mem_L]
  have hscore_k : ⟪p k, vk⟫_ℝ ≤ -r * ‖p k‖ + B := by
    have hopt := htraj.score_le k
    rw [inner_apply_eq_inner_starProjection_sqrt hAsymm hApos (z k) (htraj.traj.mem k),
      minLinearScore_apply_eq_minLinearScore_sqrtImageFinset hAsymm hApos ⟨u₀, hu₀⟩ (z k)] at hopt
    linarith [minLinearScore_le_neg_relativeInradiusAtZero_mul_norm hV0 h0V
      (Submodule.starProjection_apply_mem L (hA.sqrt (z k)))]
  have hvk_norm_sq : ‖vk‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg vk, maxNormFinset_nonneg V])
      (norm_le_maxNormFinset hvk_mem_V)
  have hexpand : ‖p (k + 1)‖ ^ 2 = ‖p k‖ ^ 2 + 2 * ⟪p k, vk⟫_ℝ + ‖vk‖ ^ 2 := by
    rw [hp_step, norm_add_sq_real]
  linarith

private theorem proj_norm_le_max {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))) {B : ℝ}
    {z u : ℕ → E} (htraj : IsApproxTrajectory U A B z u) (k : ℕ) :
    let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
    let V := sqrtImageFinset hA U
    let L := Submodule.span ℝ (V : Set E)
    let p : ℕ → E := fun n ↦ L.starProjection (hA.sqrt (z n))
    let R := maxNormFinset V
    let r := relativeInradiusAtZero (V : Set E)
    ‖p k‖ ≤ max ‖p 0‖ (R + (2 * B + R ^ 2) / (2 * r)) := by
  intro hA V L p R r
  have hV0 := exists_ne_zero_sqrtImageFinset hAsymm hApos hU0
  have h0V_int := zero_mem_intrinsicInterior_convexHull_sqrtImageFinset hAsymm hApos h0
  have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two (relativeInradiusAtZero_pos hV0 h0V_int)
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    by_cases hlarge : (2 * B + R ^ 2) / (2 * r) < ‖p k‖
    · have hdrift := explicit_symmetric_drift hAsymm hApos hU0 h0 htraj k
      have hmul : 2 * B + R ^ 2 < 2 * r * ‖p k‖ := (div_lt_iff₀' h2r_pos).mp hlarge
      have hnorm_le : ‖p (k + 1)‖ ≤ ‖p k‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (p (k + 1))), ← Real.sqrt_sq (norm_nonneg (p k))]
        exact Real.sqrt_le_sqrt (by linarith)
      exact hnorm_le.trans ih
    · push Not at hlarge
      let vk : E := hA.sqrt (u k)
      have hvk_mem_V : vk ∈ V := (mem_sqrtImageFinset_iff hA).mpr ⟨u k, htraj.traj.mem k, rfl⟩
      have hvk_mem_L : vk ∈ L := Submodule.subset_span hvk_mem_V
      have hp_step : p (k + 1) = p k + vk := by
        change L.starProjection (hA.sqrt (z (k + 1))) = p k + vk
        rw [htraj.traj.step k, map_add, map_add,
          Submodule.starProjection_eq_self_iff.mpr hvk_mem_L]
      have hstep_norm : ‖p (k + 1)‖ ≤ ‖p k‖ + R := by
        rw [hp_step]
        exact (norm_add_le (p k) vk).trans (add_le_add_right (norm_le_maxNormFinset hvk_mem_V) _)
      exact (hstep_norm.trans (by linarith)).trans (le_max_right _ _)

/-- Sharper orthogonal-decomposition bound: for every `B`-approximate trajectory `(z, u)`,
`‖z k‖ ≤ (√λ_min)⁻¹ * √(‖q_0‖ ^ 2 + max ‖p_0‖ (R + (2 * B + R ^ 2) / (2 * r)) ^ 2)`. -/
theorem explicit_symmetric_bound {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))) {B : ℝ}
    {z u : ℕ → E} (htraj : IsApproxTrajectory U A B z u) (k : ℕ) :
    let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
    let V := sqrtImageFinset hA U
    let L := Submodule.span ℝ (V : Set E)
    let p₀ : E := L.starProjection (hA.sqrt (z 0))
    let q₀ : E := Lᗮ.starProjection (hA.sqrt (z 0))
    let R := maxNormFinset V
    let r := relativeInradiusAtZero (V : Set E)
    ‖z k‖ ≤ (Real.sqrt (minEigenvalue hAsymm))⁻¹ *
      Real.sqrt (‖q₀‖ ^ 2 + max ‖p₀‖ (R + (2 * B + R ^ 2) / (2 * r)) ^ 2) := by
  intro hA V L p₀ q₀ R r
  have hnt : Nontrivial E := by rcases hU0 with ⟨u₀, _, hu₀⟩; exact ⟨⟨u₀, 0, hu₀⟩⟩
  have hq_const : ∀ n : ℕ, Lᗮ.starProjection (hA.sqrt (z n)) = q₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hvn_mem_L : hA.sqrt (u n) ∈ L :=
        Submodule.subset_span ((mem_sqrtImageFinset_iff hA).mpr ⟨u n, htraj.traj.mem n, rfl⟩)
      rw [htraj.traj.step n, map_add, map_add, ih,
        Submodule.starProjection_orthogonal_apply_eq_zero hvn_mem_L, add_zero]
  have hy_norm_sq : ‖hA.sqrt (z k)‖ ^ 2 =
      ‖L.starProjection (hA.sqrt (z k))‖ ^ 2 + ‖q₀‖ ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (hA.sqrt (z k)) L, hq_const k]
  have hp_bound := proj_norm_le_max hAsymm hApos hU0 h0 htraj k
  have hM_nonneg : 0 ≤ max ‖p₀‖ (R + (2 * B + R ^ 2) / (2 * r)) :=
    (norm_nonneg p₀).trans (le_max_left _ _)
  have hpyth : ‖hA.sqrt (z k)‖ ≤
      Real.sqrt (‖q₀‖ ^ 2 + max ‖p₀‖ (R + (2 * B + R ^ 2) / (2 * r)) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (hA.sqrt (z k))), hy_norm_sq, add_comm]
    refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
    exact sq_le_sq' (by linarith [norm_nonneg (L.starProjection (hA.sqrt (z k)))]) hp_bound
  exact (norm_le_inv_sqrt_minEigenvalue_mul_norm_sqrt hAsymm hApos (z k)).trans
    (mul_le_mul_of_nonneg_left hpyth (by positivity))

/-- Explicit symmetric relative-interior bound: for symmetric positive-definite `A`, `U`
containing a nonzero element, and `0 ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))`, every
`B`-approximate trajectory with `B ≥ 0` satisfies
`‖z k‖ ≤ √(λ_max / λ_min) * ‖z 0‖ + (√λ_min)⁻¹ * (R + R ^ 2 / (2 * r) + B / r)`. -/
theorem explicit_symmetric_simple {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))) {B : ℝ} (hB : 0 ≤ B)
    {z u : ℕ → E} (htraj : IsApproxTrajectory U A B z u) (k : ℕ) :
    let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
    let V := sqrtImageFinset hA U
    let R := maxNormFinset V
    let r := relativeInradiusAtZero (V : Set E)
    ‖z k‖ ≤ Real.sqrt (maxEigenvalue hAsymm / minEigenvalue hAsymm) * ‖z 0‖ +
      (Real.sqrt (minEigenvalue hAsymm))⁻¹ * (R + R ^ 2 / (2 * r) + B / r) := by
  intro hA V R r
  have hnt : Nontrivial E := by rcases hU0 with ⟨u₀, _, hu₀⟩; exact ⟨⟨u₀, 0, hu₀⟩⟩
  let L := Submodule.span ℝ (V : Set E)
  let p₀ : E := L.starProjection (hA.sqrt (z 0))
  let q₀ : E := Lᗮ.starProjection (hA.sqrt (z 0))
  have hV0 := exists_ne_zero_sqrtImageFinset hAsymm hApos hU0
  have h0V_int := zero_mem_intrinsicInterior_convexHull_sqrtImageFinset hAsymm hApos h0
  have hr_pos : 0 < r := relativeInradiusAtZero_pos hV0 h0V_int
  have hR_nonneg : 0 ≤ R := maxNormFinset_nonneg V
  let c : ℝ := R + (2 * B + R ^ 2) / (2 * r)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_eq : c = R + R ^ 2 / (2 * r) + B / r := by
    have hr_ne : r ≠ 0 := hr_pos.ne'
    dsimp [c]; field_simp [hr_ne]; ring
  have hmax_le : max ‖p₀‖ c ≤ ‖p₀‖ + c :=
    max_le (le_add_of_nonneg_right hc_nonneg) (le_add_of_nonneg_left (norm_nonneg p₀))
  have hy₀_sq : ‖q₀‖ ^ 2 + ‖p₀‖ ^ 2 = ‖hA.sqrt (z 0)‖ ^ 2 := by
    rw [add_comm, ← Submodule.norm_sq_eq_add_norm_sq_starProjection (hA.sqrt (z 0)) L]
  have htri_sq : ‖q₀‖ ^ 2 + (‖p₀‖ + c) ^ 2 ≤ (‖hA.sqrt (z 0)‖ + c) ^ 2 := by
    nlinarith [hy₀_sq, L.norm_starProjection_apply_le (hA.sqrt (z 0)), hc_nonneg]
  have hsqrt_le : Real.sqrt (‖q₀‖ ^ 2 + max ‖p₀‖ c ^ 2) ≤ ‖hA.sqrt (z 0)‖ + c := by
    have hM0 : 0 ≤ max ‖p₀‖ c := (norm_nonneg p₀).trans (le_max_left _ _)
    have h1 : ‖q₀‖ ^ 2 + max ‖p₀‖ c ^ 2 ≤ ‖q₀‖ ^ 2 + (‖p₀‖ + c) ^ 2 :=
      add_le_add_right (sq_le_sq' (by linarith [norm_nonneg p₀, hM0]) hmax_le) _
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg _) hc_nonneg)]
    exact Real.sqrt_le_sqrt (h1.trans htri_sq)
  have hlmin_pos : 0 < minEigenvalue hAsymm := minEigenvalue_pos hAsymm hApos
  have hlmax_nonneg : 0 ≤ maxEigenvalue hAsymm :=
    hlmin_pos.le.trans (minEigenvalue_le_maxEigenvalue hAsymm)
  have hy₀_bound := norm_sqrt_le_sqrt_maxEigenvalue hAsymm hApos (z 0)
  have hratio : (Real.sqrt (minEigenvalue hAsymm))⁻¹ *
      (Real.sqrt (maxEigenvalue hAsymm) * ‖z 0‖) =
      Real.sqrt (maxEigenvalue hAsymm / minEigenvalue hAsymm) * ‖z 0‖ := by
    rw [Real.sqrt_div hlmax_nonneg]; ring
  calc
    ‖z k‖ ≤ (Real.sqrt (minEigenvalue hAsymm))⁻¹ * Real.sqrt (‖q₀‖ ^ 2 + max ‖p₀‖ c ^ 2) :=
      explicit_symmetric_bound hAsymm hApos hU0 h0 htraj k
    _ ≤ (Real.sqrt (minEigenvalue hAsymm))⁻¹ * (‖hA.sqrt (z 0)‖ + c) := by gcongr
    _ ≤ (Real.sqrt (minEigenvalue hAsymm))⁻¹ *
          (Real.sqrt (maxEigenvalue hAsymm) * ‖z 0‖ + c) := by gcongr
    _ = Real.sqrt (maxEigenvalue hAsymm / minEigenvalue hAsymm) * ‖z 0‖ +
          (Real.sqrt (minEigenvalue hAsymm))⁻¹ * (R + R ^ 2 / (2 * r) + B / r) := by
      rw [mul_add, hratio, hc_eq]

/-- Explicit cycling bound `HasCyclingBound E U A (explicitSymmetricConst hAsymm hApos U)` under
symmetric positive definiteness and relative interiority at zero. -/
theorem hasCyclingBound_explicitSymmetricConst {A : E →ₗ[ℝ] E} (hAsymm : A.IsSymmetric)
    (hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ) {U : Finset E} (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (convexHull ℝ (U : Set E))) :
    HasCyclingBound E U A (explicitSymmetricConst hAsymm hApos U) := by
  have hnt : Nontrivial E := by rcases hU0 with ⟨u₀, _, hu₀⟩; exact ⟨⟨u₀, 0, hu₀⟩⟩
  rw [hasCyclingBound_iff, explicitSymmetricConst_def]
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  let V := sqrtImageFinset hA U
  let R := maxNormFinset V
  let r := relativeInradiusAtZero (V : Set E)
  let lmin := minEigenvalue hAsymm
  let lmax := maxEigenvalue hAsymm
  let C₁ := Real.sqrt (lmax / lmin)
  let C₂ := (R + R ^ 2 / (2 * r)) / Real.sqrt lmin
  let C₃ := 1 / (r * Real.sqrt lmin)
  let C := max C₁ (max C₂ C₃)
  change 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E, IsApproxTrajectory U A B z u →
    ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)
  have hlmin_pos : 0 < lmin := minEigenvalue_pos hAsymm hApos
  have h1_le_C₁ : 1 ≤ C₁ := by
    have hdiv : 1 ≤ lmax / lmin :=
      (one_le_div hlmin_pos).mpr (minEigenvalue_le_maxEigenvalue hAsymm)
    simpa [C₁] using Real.sqrt_le_sqrt hdiv
  refine ⟨h1_le_C₁.trans (le_max_left _ _), fun B hB z u htraj k ↦ ?_⟩
  have hV0 := exists_ne_zero_sqrtImageFinset hAsymm hApos hU0
  have h0V_int := zero_mem_intrinsicInterior_convexHull_sqrtImageFinset hAsymm hApos h0
  have hr_ne : r ≠ 0 := (relativeInradiusAtZero_pos hV0 h0V_int).ne'
  have hsqrt_ne : Real.sqrt lmin ≠ 0 := (Real.sqrt_pos.mpr hlmin_pos).ne'
  have hC₁_le : C₁ ≤ C := le_max_left _ _
  have hC₂_le : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃_le : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hrew : (Real.sqrt lmin)⁻¹ * (R + R ^ 2 / (2 * r) + B / r) = C₂ * 1 + C₃ * B := by
    dsimp [C₂, C₃]; field_simp [hsqrt_ne, hr_ne]
  calc
    ‖z k‖ ≤ C₁ * ‖z 0‖ + (Real.sqrt lmin)⁻¹ * (R + R ^ 2 / (2 * r) + B / r) :=
      explicit_symmetric_simple hAsymm hApos hU0 h0 hB htraj k
    _ = C₂ * 1 + C₁ * ‖z 0‖ + C₃ * B := by rw [hrew]; ring
    _ ≤ C * 1 + C * ‖z 0‖ + C * B := by gcongr
    _ = C * (1 + ‖z 0‖ + B) := by ring

end ExplicitSymmetricBound

section BoundComparison

/-- Parameterized one-dimensional update set `U_ε = {-1, 1, 1 - ε}`. -/
noncomputable def boundCompUpdates (ε : ℝ) : Finset ℝ := {-1, 1, 1 - ε}

theorem boundCompUpdates_def (ε : ℝ) : boundCompUpdates ε = {-1, 1, 1 - ε} := by
  unfold boundCompUpdates; rfl

@[simp, grind =] theorem mem_boundCompUpdates_iff {ε x : ℝ} :
    x ∈ boundCompUpdates ε ↔ x = -1 ∨ x = 1 ∨ x = 1 - ε := by
  unfold boundCompUpdates; simp

@[simp, grind =] theorem coe_boundCompUpdates (ε : ℝ) :
    ((boundCompUpdates ε : Finset ℝ) : Set ℝ) = {-1, 1, 1 - ε} := by
  ext x; simp

/-- For `0 < ε < 1 / 2`, `convexHull ℝ (boundCompUpdates ε : Set ℝ) = Set.Icc (-1) 1`. -/
theorem convexHull_boundCompUpdates {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    convexHull ℝ (boundCompUpdates ε : Set ℝ) = Set.Icc (-1) 1 := by
  refine le_antisymm (convexHull_min ?_ (convex_Icc (-1) 1)) fun x ⟨hx_lo, hx_hi⟩ ↦ ?_
  · intro x hx
    rw [coe_boundCompUpdates] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith
  · have hm1 : (-1 : ℝ) ∈ convexHull ℝ (boundCompUpdates ε : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hp1 : (1 : ℝ) ∈ convexHull ℝ (boundCompUpdates ε : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hcomb := (convex_convexHull ℝ (boundCompUpdates ε : Set ℝ)) hm1 hp1
      (a := (1 - x) / 2) (b := (1 + x) / 2) (by linarith) (by linarith) (by ring)
    convert hcomb using 1; simp only [smul_eq_mul]; ring

/-- For `0 < ε < 1 / 2`, `0` lies in the intrinsic interior of
`convexHull ℝ (boundCompUpdates ε : Set ℝ)`. -/
theorem zero_mem_intrinsicInterior_convexHull_boundCompUpdates {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 2) :
    (0 : ℝ) ∈ intrinsicInterior ℝ (convexHull ℝ (boundCompUpdates ε : Set ℝ)) := by
  rw [convexHull_boundCompUpdates hε0 hε]
  exact interior_subset_intrinsicInterior (by rw [interior_Icc]; constructor <;> norm_num)

/-- For `0 < ε < 1 / 2`, `maxNormFinset (boundCompUpdates ε) = 1`. -/
theorem maxNormFinset_boundCompUpdates {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    maxNormFinset (boundCompUpdates ε) = 1 := by
  have h1 : (1 : ℝ) ∈ boundCompUpdates ε := by simp
  have hne : (boundCompUpdates ε).Nonempty := ⟨1, h1⟩
  refine le_antisymm ?_ (by simpa using norm_le_maxNormFinset h1)
  rw [maxNormFinset_def, dite_eq_left hne]
  refine (Finset.sup'_le_iff hne (fun u ↦ ‖u‖)).mpr fun x hx ↦ ?_
  rw [mem_boundCompUpdates_iff] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- For `0 < ε < 1 / 2`, `relativeInradiusAtZero (boundCompUpdates ε : Set ℝ) = 1`. -/
theorem relativeInradiusAtZero_boundCompUpdates {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    relativeInradiusAtZero (boundCompUpdates ε : Set ℝ) = 1 := by
  have hU0 : ∃ u ∈ boundCompUpdates ε, u ≠ 0 := ⟨1, by simp, one_ne_zero⟩
  have h0_mem : (0 : ℝ) ∈ convexHull ℝ (boundCompUpdates ε : Set ℝ) := by
    rw [convexHull_boundCompUpdates hε0 hε]; constructor <;> norm_num
  refine le_antisymm ((relativeInradiusAtZero_le_maxNormFinset hU0 h0_mem).trans
    (maxNormFinset_boundCompUpdates hε0 hε).le) ?_
  rw [relativeInradiusAtZero_def]
  refine le_csSup (bddAbove_inradiusSet hU0) ⟨zero_le_one, fun v _ hv ↦ ?_⟩
  rw [convexHull_boundCompUpdates hε0 hε]; rwa [Real.norm_eq_abs, abs_le] at hv

private theorem minEigenvalue_id_real :
    minEigenvalue (LinearMap.IsSymmetric.id : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).IsSymmetric) = 1 := by
  have heig : Module.End.HasEigenvalue (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 : ℝ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simp), one_ne_zero⟩
  refine le_antisymm (minEigenvalue_le_of_hasEigenvalue _ heig) ?_
  obtain ⟨v, hv_mem, hv_ne⟩ := (hasEigenvalue_minEigenvalue
    (LinearMap.IsSymmetric.id : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).IsSymmetric)).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, LinearMap.id_apply] at hv_mem
  have hmul :
      minEigenvalue (LinearMap.IsSymmetric.id : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).IsSymmetric) * v =
        1 * v := by simpa using hv_mem.symm
  exact (mul_right_cancel₀ hv_ne hmul).ge

/-- Uniform `5 / 2` bound on `boundCompUpdates ε` for `0 < ε < 1 / 2`: every `1`-approximate
trajectory starting at `z 0 = 0` satisfies `|z k| ≤ 5 / 2` for all `k : ℕ`. -/
theorem abs_le_five_halves_of_boundCompUpdates {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2)
    {z u : ℕ → ℝ} (htraj : IsApproxTrajectory (boundCompUpdates ε) LinearMap.id 1 z u)
    (hz0 : z 0 = 0) (k : ℕ) : |z k| ≤ 5 / 2 := by
  let hAsymm : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).IsSymmetric := LinearMap.IsSymmetric.id
  have hApos : ∀ x : ℝ, x ≠ 0 → 0 < ⟪(LinearMap.id : ℝ →ₗ[ℝ] ℝ) x, x⟫_ℝ := fun x hx ↦ by
    rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hU0 : ∃ w ∈ boundCompUpdates ε, w ≠ 0 := ⟨1, by simp, one_ne_zero⟩
  have h0_int := zero_mem_intrinsicInterior_convexHull_boundCompUpdates hε0 hε
  have hbound := explicit_symmetric_simple hAsymm hApos hU0 h0_int zero_le_one htraj k
  let hA := isPositive_of_isSymmetric_of_inner_pos hAsymm hApos
  have hsqrt_eq : hA.sqrt = (1 : ℝ →ₗ[ℝ] ℝ) := by
    have hA1 : hA = (LinearMap.isPositive_one : (1 : ℝ →ₗ[ℝ] ℝ).IsPositive) :=
      Subsingleton.elim _ _
    exact hA1 ▸ LinearMap.IsPositive.sqrt_one
  have hV_eq : sqrtImageFinset hA (boundCompUpdates ε) = boundCompUpdates ε := by
    ext x; rw [mem_sqrtImageFinset_iff, hsqrt_eq]; simp
  have hlmin : minEigenvalue hAsymm = 1 := minEigenvalue_id_real
  dsimp only at hbound
  rw [hV_eq, maxNormFinset_boundCompUpdates hε0 hε,
    relativeInradiusAtZero_boundCompUpdates hε0 hε, hlmin, hz0, norm_zero, mul_zero, zero_add,
    Real.sqrt_one, inv_one, one_mul, Real.norm_eq_abs] at hbound
  linarith

/-- Homogenized `2 × 4` matrix `[[-1, 1, 1 - ε, 0], [-1, -1, -1, 1]]` for the Amaldi–Hauser
relaxation bound comparison. -/
def homogenizedCompMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 1 - ε, 0], ![-1, -1, -1, 1]]

theorem homogenizedCompMatrix_def (ε : ℝ) :
    homogenizedCompMatrix ε = Matrix.of ![![-1, 1, 1 - ε, 0], ![-1, -1, -1, 1]] := by
  unfold homogenizedCompMatrix; rfl

@[simp, grind =] theorem homogenizedCompMatrix_apply (ε : ℝ) (i : Fin 2) (j : Fin 4) :
    homogenizedCompMatrix ε i j = (![![-1, 1, 1 - ε, 0], ![-1, -1, -1, 1]] i j) := by
  unfold homogenizedCompMatrix; rfl

/-- `j`-th column of `homogenizedCompMatrix ε` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def homogenizedCompCol (ε : ℝ) (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ homogenizedCompMatrix ε i j)

theorem homogenizedCompCol_def (ε : ℝ) (j : Fin 4) :
    homogenizedCompCol ε j = WithLp.toLp 2 (fun i : Fin 2 ↦ homogenizedCompMatrix ε i j) := by
  unfold homogenizedCompCol; rfl

@[simp, grind =] theorem homogenizedCompCol_apply (ε : ℝ) (j : Fin 4) (i : Fin 2) :
    homogenizedCompCol ε j i = homogenizedCompMatrix ε i j := by
  unfold homogenizedCompCol; rfl

/-- The homogenized comparison matrix `homogenizedCompMatrix ε` has rank `2`. -/
theorem rank_homogenizedCompMatrix (ε : ℝ) : Matrix.rank (homogenizedCompMatrix ε) = 2 := by
  refine le_antisymm (Matrix.rank_le_height (homogenizedCompMatrix ε)) ?_
  have hdet : ((homogenizedCompMatrix ε).submatrix id ![0, 3]).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp
  have hsub_rank : Matrix.rank ((homogenizedCompMatrix ε).submatrix id ![0, 3]) = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  exact hsub_rank.symm.le.trans (Matrix.rank_submatrix_le (homogenizedCompMatrix ε) id ![0, 3])

/-- Squared Euclidean column norms of `homogenizedCompMatrix ε`. -/
theorem norm_sq_homogenizedCompCol (ε : ℝ) :
    ‖homogenizedCompCol ε 0‖ ^ 2 = 2 ∧
    ‖homogenizedCompCol ε 1‖ ^ 2 = 2 ∧
    ‖homogenizedCompCol ε 2‖ ^ 2 = (1 - ε) ^ 2 + 1 ∧
    ‖homogenizedCompCol ε 3‖ ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

/-- Minimum and maximum Euclidean column norms of `homogenizedCompMatrix ε` for `0 < ε < 1 / 2`:
minimum `1` (attained at column `3`) and maximum `√2` (attained at columns `0` and `1`). -/
theorem norm_homogenizedCompCol_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ‖homogenizedCompCol ε 3‖ = 1 ∧
    ‖homogenizedCompCol ε 0‖ = Real.sqrt 2 ∧
    ∀ j : Fin 4, 1 ≤ ‖homogenizedCompCol ε j‖ ∧ ‖homogenizedCompCol ε j‖ ≤ Real.sqrt 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := norm_sq_homogenizedCompCol ε
  have hn3 : ‖homogenizedCompCol ε 3‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), h3, Real.sqrt_one]
  have hn0 : ‖homogenizedCompCol ε 0‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg _), h0]
  have hn1 : ‖homogenizedCompCol ε 1‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg _), h1]
  have h1_le_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨hn3, hn0, fun j ↦ ?_⟩
  fin_cases j
  · change 1 ≤ ‖homogenizedCompCol ε 0‖ ∧ ‖homogenizedCompCol ε 0‖ ≤ Real.sqrt 2
    rw [hn0]; exact ⟨h1_le_sqrt2, le_rfl⟩
  · change 1 ≤ ‖homogenizedCompCol ε 1‖ ∧ ‖homogenizedCompCol ε 1‖ ≤ Real.sqrt 2
    rw [hn1]; exact ⟨h1_le_sqrt2, le_rfl⟩
  · change 1 ≤ ‖homogenizedCompCol ε 2‖ ∧ ‖homogenizedCompCol ε 2‖ ≤ Real.sqrt 2
    exact ⟨by rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg _), h2]
              exact Real.sqrt_le_sqrt (by nlinarith),
           by rw [← Real.sqrt_sq (norm_nonneg _), h2]; exact Real.sqrt_le_sqrt (by nlinarith)⟩
  · change 1 ≤ ‖homogenizedCompCol ε 3‖ ∧ ‖homogenizedCompCol ε 3‖ ≤ Real.sqrt 2
    rw [hn3]; exact ⟨le_rfl, h1_le_sqrt2⟩

/-- Absolute `2 × 2` determinant formed by columns `j₁` and `j₂` of `homogenizedCompMatrix ε`. -/
def homogenizedPairAbsDet (ε : ℝ) (j₁ j₂ : Fin 4) : ℝ :=
  |((homogenizedCompMatrix ε).submatrix id ![j₁, j₂]).det|

theorem homogenizedPairAbsDet_def (ε : ℝ) (j₁ j₂ : Fin 4) :
    homogenizedPairAbsDet ε j₁ j₂ =
      |((homogenizedCompMatrix ε).submatrix id ![j₁, j₂]).det| := by
  unfold homogenizedPairAbsDet; rfl

@[simp, grind =] theorem homogenizedPairAbsDet_apply (ε : ℝ) (j₁ j₂ : Fin 4) :
    homogenizedPairAbsDet ε j₁ j₂ =
      |((homogenizedCompMatrix ε).submatrix id ![j₁, j₂]).det| := by
  unfold homogenizedPairAbsDet; rfl

/-- The six ordered column-pair absolute `2 × 2` determinants of `homogenizedCompMatrix ε` for
`0 < ε < 1 / 2` are `{2, 2 - ε, 1, ε, 1, 1 - ε}`, with minimum `ε`. -/
theorem homogenizedPairAbsDet_values {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    homogenizedPairAbsDet ε 0 1 = 2 ∧
    homogenizedPairAbsDet ε 0 2 = 2 - ε ∧
    homogenizedPairAbsDet ε 0 3 = 1 ∧
    homogenizedPairAbsDet ε 1 2 = ε ∧
    homogenizedPairAbsDet ε 1 3 = 1 ∧
    homogenizedPairAbsDet ε 2 3 = 1 - ε ∧
    ∀ j₁ j₂ : Fin 4, homogenizedPairAbsDet ε j₁ j₂ = 0 ∨ ε ≤ homogenizedPairAbsDet ε j₁ j₂ := by
  have hd01 : homogenizedPairAbsDet ε 0 1 = 2 := by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]; simp; norm_num
  have hd02 : homogenizedPairAbsDet ε 0 2 = 2 - ε := by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      homogenizedCompMatrix_apply]
    change |(-1 : ℝ) * -1 - (1 - ε) * -1| = 2 - ε
    rw [show (-1 : ℝ) * -1 - (1 - ε) * -1 = 2 - ε by ring, abs_of_pos (by linarith)]
  have hd03 : homogenizedPairAbsDet ε 0 3 = 1 := by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]; simp
  have hd12 : homogenizedPairAbsDet ε 1 2 = ε := by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      homogenizedCompMatrix_apply]
    change |(1 : ℝ) * -1 - (1 - ε) * -1| = ε
    rw [show (1 : ℝ) * -1 - (1 - ε) * -1 = -ε by ring, abs_neg, abs_of_pos hε0]
  have hd13 : homogenizedPairAbsDet ε 1 3 = 1 := by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]; simp
  have hd23 : homogenizedPairAbsDet ε 2 3 = 1 - ε := by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      homogenizedCompMatrix_apply]
    change |(1 - ε) * 1 - 0 * -1| = 1 - ε
    rw [show (1 - ε) * 1 - 0 * -1 = 1 - ε by ring, abs_of_pos (by linarith)]
  refine ⟨hd01, hd02, hd03, hd12, hd13, hd23, fun j₁ j₂ ↦ ?_⟩
  have hsymm : ∀ a b : Fin 4, homogenizedPairAbsDet ε b a = homogenizedPairAbsDet ε a b := by
    intro a b
    rw [homogenizedPairAbsDet_def, homogenizedPairAbsDet_def, Matrix.det_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← abs_neg]; congr 1; ring
  have hdiag : ∀ a : Fin 4, homogenizedPairAbsDet ε a a = 0 := fun a ↦ by
    rw [homogenizedPairAbsDet_def, Matrix.det_fin_two]; simp
  fin_cases j₁ <;> fin_cases j₂
  · exact Or.inl (hdiag 0)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 0 1; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 0 2; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 0 3; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 1 0; rw [hsymm 0 1]; linarith)
  · exact Or.inl (hdiag 1)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 1 2; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 1 3; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 2 0; rw [hsymm 0 2]; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 2 1; rw [hsymm 1 2]; linarith)
  · exact Or.inl (hdiag 2)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 2 3; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 3 0; rw [hsymm 0 3]; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 3 1; rw [hsymm 1 3]; linarith)
  · exact Or.inr (by change ε ≤ homogenizedPairAbsDet ε 3 2; rw [hsymm 2 3]; linarith)
  · exact Or.inl (hdiag 3)

/-- Amaldi–Hauser condition number `κ = ε⁻¹` (reciprocal of the minimum positive volume `ε`
generated by linearly independent subsets of columns of `homogenizedCompMatrix ε`). -/
noncomputable def homogenizedCondNumber (ε : ℝ) : ℝ := ε⁻¹

theorem homogenizedCondNumber_def (ε : ℝ) : homogenizedCondNumber ε = ε⁻¹ := by
  unfold homogenizedCondNumber; rfl

@[simp, grind =] theorem homogenizedCondNumber_apply (ε : ℝ) : homogenizedCondNumber ε = ε⁻¹ := by
  unfold homogenizedCondNumber; rfl

/-- Amaldi–Hauser relaxation bound `M_ε = 2 * max 1 (1 + √2 * (8 / ε + 1))`. -/
noncomputable def amaldiHauserCompBound (ε : ℝ) : ℝ :=
  2 * max 1 (1 + Real.sqrt 2 * (8 / ε + 1))

theorem amaldiHauserCompBound_def (ε : ℝ) :
    amaldiHauserCompBound ε = 2 * max 1 (1 + Real.sqrt 2 * (8 / ε + 1)) := by
  unfold amaldiHauserCompBound; rfl

@[simp, grind =] theorem amaldiHauserCompBound_apply (ε : ℝ) :
    amaldiHauserCompBound ε = 2 * max 1 (1 + Real.sqrt 2 * (8 / ε + 1)) := by
  unfold amaldiHauserCompBound; rfl

/-- For `0 < ε`, `amaldiHauserCompBound ε = 2 + 2 * √2 * (8 / ε + 1)`. -/
theorem amaldiHauserCompBound_eq {ε : ℝ} (hε0 : 0 < ε) :
    amaldiHauserCompBound ε = 2 + 2 * Real.sqrt 2 * (8 / ε + 1) := by
  rw [amaldiHauserCompBound_def]
  have hnonneg : 0 ≤ Real.sqrt 2 * (8 / ε + 1) := by positivity
  rw [max_eq_right (le_add_of_nonneg_right hnonneg)]; ring

/-- Divergence `lim_{ε ↓ 0} M_ε = +∞` of the Amaldi–Hauser bound as `ε → 0⁺`. -/
theorem tendsto_amaldiHauserCompBound_nhdsGT_zero :
    Filter.Tendsto amaldiHauserCompBound (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  let δ : ℝ := (max 1 b)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 b))
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε0, hε_lt⟩
  rw [amaldiHauserCompBound_eq hε0]
  have hinv_le : max 1 b ≤ ε⁻¹ := by
    have hlt := (inv_lt_inv₀ hδ_pos hε0).mpr hε_lt
    rwa [inv_inv] at hlt |> LT.lt.le
  have hb_le : b ≤ ε⁻¹ := (le_max_right 1 b).trans hinv_le
  have hsqrt2_ge_one : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmul : 1 * (8 * ε⁻¹) ≤ (2 * Real.sqrt 2) * (8 / ε + 1) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith [show (0 : ℝ) ≤ ε⁻¹ by positivity]

end BoundComparison

end Papers.arxiv_2609_18342
