module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Sahin, Mustafa Aslantas, Ishak ALtun,
   "Petrov type extension for multivalued contraction mappings", arXiv:2605.13358,
   https://arxiv.org/abs/2605.13358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.FixedPoint.TrianglePerimeter
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2605_13358.Preliminaries

import PaperLib.Topology.FixedPoint.Edelstein
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multivalued Triangle-Perimeter Contractions and Fixed-Point Theory

Formalization of Section 2 of Sahin, Aslantas, and Altun, *Petrov type extension for multivalued
contraction mappings* (`arXiv:2605.13358`), excluding the concrete finite-metric examples in
`Papers.arxiv_2605_13358.Examples`.

## Main declarations

- `Papers.arxiv_2605_13358.IsMultivaluedTrianglePerimeterContractionWith`,
  `Papers.arxiv_2605_13358.IsMultivaluedTrianglePerimeterContraction`: closed-bounded-valued
  mappings satisfying $H(Tx, Ty) + H(Ty, Tz) + H(Tx, Tz) \le \lambda (d(x, y) + d(y, z) + d(x, z))$
  for all pairwise distinct $x, y, z$.
- `Papers.arxiv_2605_13358.IsMultivaluedTrianglePerimeterContractionWith.continuous_cb`:
  Hausdorff continuity into `Metric.ClosedBoundeds X`.
- `IsMultivaluedTrianglePerimeterContractionWith.hausdorffDist_le_mul_of_accPt`,
  `IsMultivaluedTrianglePerimeterContractionWith.of_perfectSpace`,
  `IsMultivaluedTrianglePerimeterContraction.of_perfectSpace`:
  Nadler contraction bound at accumulation points and collapse to a multivalued contraction when $X$
  has no isolated points.
- `Papers.arxiv_2605_13358.HasFormingTriangleProp`: the property of forming a triangle.
- `Papers.arxiv_2605_13358.hasFormingTriangleProp_of_not_hasMultivaluedPrimePeriod_two`:
  mappings without fixed points and without periodic points of prime period $2$ have the property of
  forming a triangle.
- `Papers.arxiv_2605_13358.exists_isMultivaluedFixedPt_of_lt_half`,
  `Papers.arxiv_2605_13358.exists_isMultivaluedFixedPt_of_not_hasMultivaluedPrimePeriod_two`:
  main fixed-point theorem for $\lambda \in [0, 1/2)$ under the property of forming a triangle and
  its prime-period-$2$ corollary.
-/

@[expose] public section

namespace Papers.arxiv_2605_13358

open Filter Function Metric Set
open scoped Topology

section MultivaluedTrianglePerimeter

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is a *multivalued
$\lambda$-contracting perimeters of triangles* mapping (with $\lambda \in [0, 1)$) if $T$ is
closed-bounded valued and for all pairwise distinct $x, y, z \in X$,
$H(Tx, Ty) + H(Ty, Tz) + H(Tx, Tz) \le \lambda \bigl(d(x, y) + d(y, z) + d(x, z)\bigr)$. -/
def IsMultivaluedTrianglePerimeterContractionWith {X : Type*} [PseudoMetricSpace X]
    (lambda : ℝ) (T : X → Set X) : Prop :=
  IsClosedBoundedValued T ∧ 0 ≤ lambda ∧ lambda < 1 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      hausdorffDist (T x) (T y) + hausdorffDist (T y) (T z) + hausdorffDist (T x) (T z) ≤
        lambda * trianglePerimeter x y z

/-- Definitional unfolding of `IsMultivaluedTrianglePerimeterContractionWith`. -/
lemma isMultivaluedTrianglePerimeterContractionWith_def {X : Type*} [PseudoMetricSpace X]
    (lambda : ℝ) (T : X → Set X) :
    IsMultivaluedTrianglePerimeterContractionWith lambda T =
      (IsClosedBoundedValued T ∧ 0 ≤ lambda ∧ lambda < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          hausdorffDist (T x) (T y) + hausdorffDist (T y) (T z) + hausdorffDist (T x) (T z) ≤
            lambda * trianglePerimeter x y z) :=
  rfl

/-- Unfolding characterization of `IsMultivaluedTrianglePerimeterContractionWith`. -/
@[simp, grind =]
lemma isMultivaluedTrianglePerimeterContractionWith_iff {X : Type*} [PseudoMetricSpace X]
    {lambda : ℝ} {T : X → Set X} :
    IsMultivaluedTrianglePerimeterContractionWith lambda T ↔
      IsClosedBoundedValued T ∧ 0 ≤ lambda ∧ lambda < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          hausdorffDist (T x) (T y) + hausdorffDist (T y) (T z) + hausdorffDist (T x) (T z) ≤
            lambda * trianglePerimeter x y z :=
  Iff.rfl

/-- Bundle a closed-bounded-valued map `T` as a map into the hyperspace `ClosedBoundeds X`. -/
def toClosedBoundedsMap {X : Type*} [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsClosedBoundedValued T) : X → ClosedBoundeds X :=
  fun x ↦ ⟨T x, hT x⟩

/-- Definitional unfolding of `toClosedBoundedsMap`. -/
lemma toClosedBoundedsMap_def {X : Type*} [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsClosedBoundedValued T) :
    toClosedBoundedsMap hT = fun x ↦ ⟨T x, hT x⟩ := rfl

@[simp, grind =]
lemma coe_toClosedBoundedsMap {X : Type*} [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsClosedBoundedValued T) (x : X) :
    ((toClosedBoundedsMap hT x : ClosedBoundeds X) : Set X) = T x := rfl

@[simp]
lemma dist_toClosedBoundedsMap {X : Type*} [PseudoMetricSpace X] {T : X → Set X}
    (hT : IsClosedBoundedValued T) (x y : X) :
    dist (toClosedBoundedsMap hT x) (toClosedBoundedsMap hT y) = hausdorffDist (T x) (T y) := rfl

/-- A multivalued mapping $T$ is a *multivalued triangle-perimeter contraction* if it satisfies
`IsMultivaluedTrianglePerimeterContractionWith lambda T` for some $\lambda \in [0, 1)$. -/
def IsMultivaluedTrianglePerimeterContraction {X : Type*} [PseudoMetricSpace X]
    (T : X → Set X) : Prop :=
  ∃ lambda, IsMultivaluedTrianglePerimeterContractionWith lambda T

/-- Definitional unfolding of `IsMultivaluedTrianglePerimeterContraction`. -/
lemma isMultivaluedTrianglePerimeterContraction_def {X : Type*} [PseudoMetricSpace X]
    (T : X → Set X) :
    IsMultivaluedTrianglePerimeterContraction T =
      (∃ lambda, IsMultivaluedTrianglePerimeterContractionWith lambda T) := rfl

/-- Unfolding characterization of `IsMultivaluedTrianglePerimeterContraction`. -/
@[simp, grind =]
lemma isMultivaluedTrianglePerimeterContraction_iff {X : Type*} [PseudoMetricSpace X]
    {T : X → Set X} :
    IsMultivaluedTrianglePerimeterContraction T ↔
      ∃ lambda, IsMultivaluedTrianglePerimeterContractionWith lambda T := Iff.rfl

/-- Every multivalued $\lambda$-contraction is a multivalued $\lambda$-contracting perimeters of
triangles mapping. -/
theorem IsMultivaluedTrianglePerimeterContractionWith.of_isMultivaluedContractionWith
    {X : Type*} [PseudoMetricSpace X] {lambda : ℝ} {T : X → Set X}
    (hT : IsMultivaluedContractionWith lambda T) :
    IsMultivaluedTrianglePerimeterContractionWith lambda T := by
  refine ⟨hT.isClosedBoundedValued, hT.nonneg, hT.lt_one, fun x y z _ _ _ ↦ ?_⟩
  rw [trianglePerimeter_def]
  have h1 := hT.hausdorffDist_le_mul x y
  have h2 := hT.hausdorffDist_le_mul y z
  have h3 := hT.hausdorffDist_le_mul x z
  linarith

/-- Dropping pairwise distinctness from the multivalued triangle-perimeter inequality yields an
exact equivalence with `IsMultivaluedContractionWith`. -/
theorem forall_hausdorff_trianglePerimeter_iff_isMultivaluedContractionWith
    {X : Type*} [PseudoMetricSpace X] {lambda : ℝ} {T : X → Set X} :
    (IsClosedBoundedValued T ∧ 0 ≤ lambda ∧ lambda < 1 ∧
      ∀ x y z : X,
        hausdorffDist (T x) (T y) + hausdorffDist (T y) (T z) + hausdorffDist (T x) (T z) ≤
          lambda * trianglePerimeter x y z) ↔
      IsMultivaluedContractionWith lambda T := by
  constructor
  · rintro ⟨hcb, h0, h1, h⟩
    refine ⟨hcb, h0, h1, fun x y ↦ ?_⟩
    have hxy := h x y y
    simp only [hausdorffDist_self_zero, trianglePerimeter_self_right] at hxy
    linarith
  · intro h
    refine ⟨h.isClosedBoundedValued, h.nonneg, h.lt_one, fun x y z ↦ ?_⟩
    rw [trianglePerimeter_def]
    linarith [h.hausdorffDist_le_mul x y, h.hausdorffDist_le_mul y z, h.hausdorffDist_le_mul x z]

namespace IsMultivaluedTrianglePerimeterContractionWith

variable {X : Type*} [MetricSpace X] {lambda : ℝ} {T : X → Set X}

/-- **Accumulation-point contraction**: at any accumulation point $x$ of a metric space $X$, a
multivalued $\lambda$-contracting perimeters of triangles mapping satisfies
$H(Tx, Ty) \le \lambda \, d(x, y)$ for all $y \in X$ (in particular, the cardinality condition
$|X| \ge 3$ is not needed). -/
theorem hausdorffDist_le_mul_of_accPt
    (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T)
    {x : X} (hx : AccPt x (⊤ : Filter X)) (y : X) :
    hausdorffDist (T x) (T y) ≤ lambda * dist x y := by
  by_cases hxy : y = x
  · subst hxy
    simp
  · obtain ⟨z, _, hzx, hzy, hlim⟩ := hx.exists_injective_seq_ne_ne_tendsto y
    let F : X → ClosedBoundeds X := toClosedBoundedsMap hT.1
    have hle : ∀ n : ℕ, 2 * hausdorffDist (T x) (T y) ≤ lambda * trianglePerimeter x y (z n) := by
      intro n
      have htri : hausdorffDist (T x) (T y) ≤
          hausdorffDist (T x) (T (z n)) + hausdorffDist (T y) (T (z n)) := by
        rw [← dist_toClosedBoundedsMap hT.1, ← dist_toClosedBoundedsMap hT.1,
          ← dist_toClosedBoundedsMap hT.1, dist_comm (F y) (F (z n))]
        exact dist_triangle (F x) (F (z n)) (F y)
      have hbd := hT.2.2.2 (Ne.symm hxy) (Ne.symm (hzy n)) (Ne.symm (hzx n))
      linarith
    have htend : Tendsto (fun n ↦ lambda * trianglePerimeter x y (z n)) atTop
        (𝓝 (lambda * (2 * dist x y))) :=
      (tendsto_trianglePerimeter_of_tendsto hlim).const_mul lambda
    have h2 : 2 * hausdorffDist (T x) (T y) ≤ lambda * (2 * dist x y) :=
      ge_of_tendsto htend (Eventually.of_forall hle)
    linarith

/-- Continuity at any point of a metric space into `ClosedBoundeds X` equipped with the Hausdorff
metric (the cardinality assumption $|X| \ge 3$ is not needed). -/
theorem continuousAt_cb (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T) (x : X) :
    ContinuousAt (toClosedBoundedsMap hT.1) x := by
  by_cases hx : AccPt x (⊤ : Filter X)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    rw [dist_toClosedBoundedsMap, hausdorffDist_comm]
    calc hausdorffDist (T x) (T y) ≤ lambda * dist x y := hT.hausdorffDist_le_mul_of_accPt hx y
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hT.2.2.1.le dist_nonneg
      _ = dist y x := by rw [one_mul, dist_comm]
      _ < ε := hy
  · exact Metric.continuousAt_of_not_accPt_top hx

/-- Every multivalued $\lambda$-contracting perimeters of triangles mapping is continuous into
`ClosedBoundeds X` with respect to the Hausdorff metric (generalizing $|X| \ge 3$ away). -/
theorem continuous_cb (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T) :
    Continuous (toClosedBoundedsMap hT.1) :=
  continuous_iff_continuousAt.mpr hT.continuousAt_cb

/-- Sequential Hausdorff limit form of continuity: if $x_n \to x_0$, then
$H(Tx_0, Tx_n) \to 0$. -/
theorem tendsto_hausdorffDist_of_tendsto
    (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T) {x₀ : X} {x : ℕ → X}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ hausdorffDist (T x₀) (T (x n))) atTop (𝓝 0) := by
  have hcont := (hT.continuousAt_cb x₀).tendsto.comp hx
  simpa [dist_toClosedBoundedsMap, hausdorffDist_comm] using tendsto_iff_dist_tendsto_zero.mp hcont

/-- **Collapse when no isolated points exist**: if $X$ is a `PerfectSpace`, then any multivalued
$\lambda$-contracting perimeters of triangles mapping is a multivalued $\lambda$-contraction
(generalizing away $|X| \ge 3$, which is automatic when $X$ is nonempty and perfect). -/
theorem of_perfectSpace [PerfectSpace X]
    (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T) :
    IsMultivaluedContractionWith lambda T :=
  ⟨hT.1, hT.2.1, hT.2.2.1, fun x y ↦
    hT.hausdorffDist_le_mul_of_accPt
      (Metric.perfectSpace_iff_forall_accPt_top.mp ‹PerfectSpace X› x) y⟩

end IsMultivaluedTrianglePerimeterContractionWith

/-- On a `PerfectSpace`, every multivalued triangle-perimeter contraction is a multivalued
contraction (generalizing away $|X| \ge 3$). -/
theorem IsMultivaluedTrianglePerimeterContraction.of_perfectSpace {X : Type*} [MetricSpace X]
    [PerfectSpace X] {T : X → Set X} (hT : IsMultivaluedTrianglePerimeterContraction T) :
    IsMultivaluedContraction T := by
  obtain ⟨lambda, hlam⟩ := hT
  exact ⟨lambda, hlam.of_perfectSpace⟩

end MultivaluedTrianglePerimeter

section FormingTriangle

/-- A closed-bounded-valued multivalued mapping $T : X \to CB(X)$ has the *property of forming a
triangle* if for all $x \in X$, $y \in Tx$ with $x \neq y$, and all $\alpha > 0$, there exists
$z \in Ty$ with $H(Tx, Tz) > 0$ such that $d(y, z) \le H(Tx, Ty) + \alpha$. -/
def HasFormingTriangleProp {X : Type*} [PseudoMetricSpace X] (T : X → Set X) : Prop :=
  IsClosedBoundedValued T ∧
    ∀ ⦃x y : X⦄, y ∈ T x → x ≠ y → ∀ ⦃α : ℝ⦄, 0 < α →
      ∃ z ∈ T y, 0 < hausdorffDist (T x) (T z) ∧ dist y z ≤ hausdorffDist (T x) (T y) + α

/-- Definitional unfolding of `HasFormingTriangleProp`. -/
lemma hasFormingTriangleProp_def {X : Type*} [PseudoMetricSpace X] (T : X → Set X) :
    HasFormingTriangleProp T =
      (IsClosedBoundedValued T ∧
        ∀ ⦃x y : X⦄, y ∈ T x → x ≠ y → ∀ ⦃α : ℝ⦄, 0 < α →
          ∃ z ∈ T y, 0 < hausdorffDist (T x) (T z) ∧ dist y z ≤ hausdorffDist (T x) (T y) + α) :=
  rfl

/-- Unfolding characterization of `HasFormingTriangleProp`. -/
@[simp, grind =]
lemma hasFormingTriangleProp_iff {X : Type*} [PseudoMetricSpace X] {T : X → Set X} :
    HasFormingTriangleProp T ↔
      IsClosedBoundedValued T ∧
        ∀ ⦃x y : X⦄, y ∈ T x → x ≠ y → ∀ ⦃α : ℝ⦄, 0 < α →
          ∃ z ∈ T y, 0 < hausdorffDist (T x) (T z) ∧ dist y z ≤ hausdorffDist (T x) (T y) + α :=
  Iff.rfl

/-- On a metric space, every fixed-point-free closed-bounded-valued map $T$ without periodic points
of prime period $2$ has the property of forming a triangle. -/
theorem hasFormingTriangleProp_of_not_hasMultivaluedPrimePeriod_two {X : Type*} [MetricSpace X]
    {T : X → Set X} (hcb : IsClosedBoundedValued T)
    (hnofix : ∀ x : X, ¬ IsMultivaluedFixedPt T x)
    (hper : ∀ x : X, ¬ HasMultivaluedPrimePeriod T 2 x) :
    HasFormingTriangleProp T := by
  refine ⟨hcb, fun x y hy _ α hα ↦ ?_⟩
  have hlt : hausdorffDist (T x) (T y) < hausdorffDist (T x) (T y) + α :=
    lt_add_of_pos_right _ hα
  obtain ⟨z, hz, hdist⟩ := (hcb x).exists_dist_lt_of_hausdorffDist_lt (hcb y) hy hlt
  refine ⟨z, hz, ?_, hdist.le⟩
  by_contra hle0
  have hzero : hausdorffDist (T x) (T z) = 0 := le_antisymm (not_lt.mp hle0) hausdorffDist_nonneg
  have hEq : T x = T z :=
    ((hcb x).isClosed.hausdorffDist_zero_iff_eq (hcb z).isClosed
      ((hcb x).hausdorffEDist_ne_top (hcb z))).mp hzero
  have hyTz : y ∈ T z := hEq ▸ hy
  have hzT2 : z ∈ multivaluedIterate T 2 z := mem_multivaluedIterate_two.mpr ⟨y, hyTz, hz⟩
  exact hper z (hasMultivaluedPrimePeriod_two_iff.mpr ⟨hzT2, hnofix z⟩)

end FormingTriangle

section MainTheorem

private lemma two_step_seq_bound {a : ℕ → ℝ} {c q : ℝ} (hc0 : 0 ≤ c)
    (hstep : ∀ n, a (n + 1) ≤ c * a n + q ^ (n + 1)) (n : ℕ) :
    a n ≤ c ^ n * a 0 + ∑ k ∈ Finset.range n, c ^ (n - 1 - k) * q ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hstep n
    have h2 : c * a n ≤ c * (c ^ n * a 0 + ∑ k ∈ Finset.range n, c ^ (n - 1 - k) * q ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left ih hc0
    have hsum :
        c * ∑ k ∈ Finset.range n, c ^ (n - 1 - k) * q ^ (k + 1) + q ^ (n + 1) =
          ∑ k ∈ Finset.range (n + 1), c ^ (n - k) * q ^ (k + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_eq : n - k = (n - 1 - k) + 1 := by omega
      rw [hk_eq, pow_succ']
      ring
    calc a (n + 1) ≤ c * a n + q ^ (n + 1) := h1
      _ ≤ c * (c ^ n * a 0 + ∑ k ∈ Finset.range n, c ^ (n - 1 - k) * q ^ (k + 1)) +
          q ^ (n + 1) := add_le_add h2 le_rfl
      _ = c ^ (n + 1) * a 0 + ∑ k ∈ Finset.range (n + 1), c ^ (n - k) * q ^ (k + 1) := by
        rw [← hsum, pow_succ']
        ring

private lemma two_step_geom_sum_le {lambda : ℝ} (hlam0 : 0 ≤ lambda) (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * lambda) ^ (n - 1 - k) * lambda ^ (k + 1) ≤ (2 * lambda) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    have hpow_sum :
        ∑ k ∈ Finset.range (m + 1), (2 * lambda) ^ (m - k) * lambda ^ (k + 1) =
          lambda ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [mul_pow]
      have hadd : m - k + (k + 1) = m + 1 := by omega
      calc (2 : ℝ) ^ (m - k) * lambda ^ (m - k) * lambda ^ (k + 1)
          = (2 : ℝ) ^ (m - k) * (lambda ^ (m - k) * lambda ^ (k + 1)) := by ring
        _ = (2 : ℝ) ^ (m - k) * lambda ^ (m - k + (k + 1)) := by rw [← pow_add]
        _ = lambda ^ (m + 1) * (2 : ℝ) ^ (m - k) := by rw [hadd]; ring
    have hgeom2 : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - k) ≤ (2 : ℝ) ^ (m + 1) := by
      have hrev :
          ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - k) =
            ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k :=
        Finset.sum_range_reflect (fun k ↦ (2 : ℝ) ^ k) (m + 1)
      rw [hrev]
      have hid := geom_sum_mul (2 : ℝ) (m + 1)
      linarith
    have hnorm : ∀ k ∈ Finset.range (m + 1), m + 1 - 1 - k = m - k := fun k _ ↦ rfl
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hnorm k hk]]
    rw [hpow_sum, mul_pow]
    calc lambda ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - k)
        ≤ lambda ^ (m + 1) * (2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hgeom2 (pow_nonneg hlam0 (m + 1))
      _ = (2 : ℝ) ^ (m + 1) * lambda ^ (m + 1) := by ring

private lemma exists_formingTriangle_orbit {X : Type*} [MetricSpace X]
    {lambda : ℝ} {T : X → Set X} (hlam_pos : 0 < lambda)
    (hne : Nonempty X) (hfix : ∀ x : X, ¬ IsMultivaluedFixedPt T x)
    (hform : HasFormingTriangleProp T) :
    ∃ x : ℕ → X,
      (∀ n, x (n + 1) ∈ T (x n)) ∧
      (∀ n, x n ≠ x (n + 1)) ∧
      (∀ n, x n ≠ x (n + 2)) ∧
      dist (x 1) (x 2) ≤ hausdorffDist (T (x 0)) (T (x 1)) + lambda ∧
      ∀ k : ℕ,
        dist (x (k + 2)) (x (k + 3)) ≤
          hausdorffDist (T (x (k + 1))) (T (x (k + 2))) +
            min (lambda ^ (k + 2)) (hausdorffDist (T (x k)) (T (x (k + 2)))) := by
  classical
  obtain ⟨x₀⟩ := hne
  obtain ⟨x₁, hx₁⟩ := hform.1.nonempty x₀
  have h01 : x₀ ≠ x₁ := fun h ↦ hfix x₀ (h ▸ hx₁)
  obtain ⟨x₂, hx₂, hH02, h12_le⟩ := hform.2 hx₁ h01 hlam_pos
  have h02 : x₀ ≠ x₂ := fun h ↦ by
    rw [h, hausdorffDist_self_zero] at hH02
    exact lt_irrefl 0 hH02
  let State : ℕ → Type _ := fun n ↦
    { p : X × X × X //
      p.2.1 ∈ T p.1 ∧ p.2.2 ∈ T p.2.1 ∧
      0 < hausdorffDist (T p.1) (T p.2.2) ∧
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 }
  have hnext : ∀ (n : ℕ) (s : State n),
      { z : X //
        z ∈ T s.1.2.2 ∧
        0 < hausdorffDist (T s.1.2.1) (T z) ∧
        dist s.1.2.2 z ≤ hausdorffDist (T s.1.2.1) (T s.1.2.2) +
          min (lambda ^ (n + 2)) (hausdorffDist (T s.1.1) (T s.1.2.2)) } := by
    intro n s
    have hmin_pos :
        0 < min (lambda ^ (n + 2)) (hausdorffDist (T s.1.1) (T s.1.2.2)) :=
      lt_min (pow_pos hlam_pos (n + 2)) s.2.2.2.1
    have hex := hform.2 s.2.2.1 s.2.2.2.2.2.1 hmin_pos
    exact ⟨hex.choose, hex.choose_spec⟩
  let s0 : State 0 := ⟨(x₀, x₁, x₂), hx₁, hx₂, hH02, h01,
    fun h ↦ by
      dsimp only at h
      exact hfix x₁ (show x₁ ∈ T x₁ by rw [h]; exact h ▸ hx₂),
    h02⟩
  let seq : ∀ n : ℕ, State n :=
    Nat.rec s0 fun n s ↦
      let w := hnext n s
      ⟨(s.1.2.1, s.1.2.2, w.1), s.2.2.1, w.2.1, w.2.2.1,
        s.2.2.2.2.2.1,
        fun h ↦ by
          dsimp only at h
          exact hfix s.1.2.2 (show s.1.2.2 ∈ T s.1.2.2 by rw [h]; exact h ▸ w.2.1),
        fun h ↦ by
          dsimp only at h
          let u : X := w.1
          have hu : s.1.2.1 = u := h
          have h0 : 0 < hausdorffDist (T s.1.2.1) (T u) := w.2.2.1
          rw [hu, hausdorffDist_self_zero] at h0
          exact lt_irrefl 0 h0⟩
  let x : ℕ → X := fun n ↦
    match n with
    | 0 => x₀
    | k + 1 => (seq k).1.2.1
  have hx_seq1 : ∀ k, (seq k).1.1 = x k := by
    intro k
    induction k with
    | zero => rfl
    | succ k _ => rfl
  have hx_seq2 : ∀ k, (seq k).1.2.1 = x (k + 1) := fun _ ↦ rfl
  have hx_seq3 : ∀ k, (seq k).1.2.2 = x (k + 2) := fun _ ↦ rfl
  have hx_mem : ∀ n, x (n + 1) ∈ T (x n) := by
    intro n
    have h := (seq n).2.1
    rwa [hx_seq1 n, hx_seq2 n] at h
  have hx_ne1 : ∀ n, x n ≠ x (n + 1) := fun n h ↦ hfix (x n) (h ▸ hx_mem n)
  have hx_ne2 : ∀ n, x n ≠ x (n + 2) := by
    intro n
    have h := (seq n).2.2.2.2.2.2
    rwa [hx_seq1 n, hx_seq3 n] at h
  have hx_step12 : dist (x 1) (x 2) ≤ hausdorffDist (T (x 0)) (T (x 1)) + lambda := by
    change dist (seq 0).1.2.1 (seq 1).1.2.1 ≤ hausdorffDist (T x₀) (T (seq 0).1.2.1) + lambda
    exact h12_le
  have hx_step_ge2 : ∀ k : ℕ,
      dist (x (k + 2)) (x (k + 3)) ≤
        hausdorffDist (T (x (k + 1))) (T (x (k + 2))) +
          min (lambda ^ (k + 2)) (hausdorffDist (T (x k)) (T (x (k + 2)))) := by
    intro k
    have hw := (hnext k (seq k)).2.2.2
    have hw1 : (hnext k (seq k)).1 = x (k + 3) := rfl
    rw [hw1] at hw
    simpa only [hx_seq1 k, hx_seq2 k, hx_seq3 k] using hw
  exact ⟨x, hx_mem, hx_ne1, hx_ne2, hx_step12, hx_step_ge2⟩

private lemma fixedPt_of_tendsto_formingTriangle_orbit {X : Type*} [MetricSpace X]
    {lambda : ℝ} {T : X → Set X}
    (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T)
    {x : ℕ → X} {xStar : X} (hxStar : Tendsto x atTop (𝓝 xStar))
    (hstep_zero : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0))
    (hx_mem : ∀ n, x (n + 1) ∈ T (x n)) (hx_ne1 : ∀ n, x n ≠ x (n + 1)) :
    IsMultivaluedFixedPt T xStar := by
  by_contra hnotfix
  have hnot_freq : ¬ ∃ᶠ n in atTop, x n = xStar := by
    intro hfreq
    have hpos : 0 < infDist xStar (T xStar) := by
      have hne0 : infDist xStar (T xStar) ≠ 0 := by
        intro h0
        exact hnotfix ((hT.1.isClosedBounded xStar).mem_iff_infDist_zero.mpr h0)
      exact lt_of_le_of_ne infDist_nonneg (Ne.symm hne0)
    have hle_freq : ∀ n : ℕ, x n = xStar →
        infDist xStar (T xStar) ≤ dist (x n) (x (n + 1)) := by
      intro n hn
      rw [← hn]
      exact infDist_le_dist_of_mem (hx_mem n)
    have hfreq_le : ∃ᶠ n in atTop, infDist xStar (T xStar) ≤ dist (x n) (x (n + 1)) :=
      hfreq.mono hle_freq
    have hev_lt : ∀ᶠ n in atTop, dist (x n) (x (n + 1)) < infDist xStar (T xStar) :=
      (tendsto_order.1 hstep_zero).2 _ hpos
    obtain ⟨n, hn1, hn2⟩ := (hfreq_le.and_eventually hev_lt).exists
    linarith
  rw [not_frequently, eventually_atTop] at hnot_freq
  obtain ⟨N, hN⟩ := hnot_freq
  have hx_dist : Tendsto (fun n ↦ dist (x n) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hxStar
  have hx1_dist : Tendsto (fun n ↦ dist (x (n + 1)) xStar) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx_dist
  have hinf_le_ev : ∀ n ≥ N,
      infDist (x (n + 1)) (T xStar) ≤
        lambda * (dist (x n) xStar + dist (x n) (x (n + 1)) + dist (x (n + 1)) xStar) := by
    intro n hn
    have hn_ne : x n ≠ xStar := hN n hn
    have hn1_ne : x (n + 1) ≠ xStar := hN (n + 1) (by omega)
    have hdube : infDist (x (n + 1)) (T xStar) ≤ hausdorffDist (T (x n)) (T xStar) :=
      (hT.1.isClosedBounded (x n)).infDist_le_hausdorffDist_of_mem
        (hT.1.isClosedBounded xStar) (hx_mem n)
    have htri := hT.2.2.2 (hx_ne1 n) hn1_ne hn_ne
    rw [trianglePerimeter_def] at htri
    have hle_sum : hausdorffDist (T (x n)) (T xStar) ≤
        hausdorffDist (T (x n)) (T xStar) + hausdorffDist (T (x n)) (T (x (n + 1))) +
          hausdorffDist (T (x (n + 1))) (T xStar) := by
      linarith [hausdorffDist_nonneg (s := T (x n)) (t := T (x (n + 1))),
        hausdorffDist_nonneg (s := T (x (n + 1))) (t := T xStar)]
    linarith
  have hxStar_inf_ev : ∀ n ≥ N,
      infDist xStar (T xStar) ≤
        dist xStar (x (n + 1)) +
          lambda * (dist (x n) xStar + dist (x n) (x (n + 1)) + dist (x (n + 1)) xStar) := by
    intro n hn
    calc infDist xStar (T xStar)
        ≤ infDist (x (n + 1)) (T xStar) + dist xStar (x (n + 1)) := infDist_le_infDist_add_dist
      _ ≤ dist xStar (x (n + 1)) +
          lambda * (dist (x n) xStar + dist (x n) (x (n + 1)) + dist (x (n + 1)) xStar) := by
          linarith [hinf_le_ev n hn]
  have hrhs_tend :
      Tendsto (fun n ↦ dist xStar (x (n + 1)) +
        lambda * (dist (x n) xStar + dist (x n) (x (n + 1)) + dist (x (n + 1)) xStar))
        atTop (𝓝 0) := by
    have hx1_comm : Tendsto (fun n ↦ dist xStar (x (n + 1))) atTop (𝓝 0) := by
      simpa only [dist_comm] using hx1_dist
    simpa using hx1_comm.add
      (((hx_dist.add hstep_zero).add hx1_dist).const_mul lambda)
  have hzero : infDist xStar (T xStar) = 0 :=
    le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend
        (eventually_atTop.mpr ⟨N, hxStar_inf_ev⟩))
      infDist_nonneg
  exact hnotfix ((hT.1.isClosedBounded xStar).mem_iff_infDist_zero.mpr hzero)

/-- **Main Theorem**: Let $(X, \rho)$ be a complete metric space with $|X| \ge 3$ and
$T : X \to CB(X)$ be a multivalued $\lambda$-contracting perimeters of triangles mapping with
$\lambda \in [0, 1/2)$. If $T$ has the property of forming a triangle, then $T$ admits a fixed
point $x^* \in T(x^*)$. -/
theorem exists_isMultivaluedFixedPt_of_lt_half {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcard : 3 ≤ ENat.card X) {lambda : ℝ} {T : X → Set X}
    (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T) (hlam : lambda < 1 / 2)
    (hform : HasFormingTriangleProp T) :
    ∃ x : X, IsMultivaluedFixedPt T x := by
  have hne : Nonempty X :=
    (ENat.one_le_card_iff_nonempty X).mp ((by decide : (1 : ℕ∞) ≤ 3).trans hcard)
  by_cases hfix : ∃ x : X, IsMultivaluedFixedPt T x
  · exact hfix
  · push Not at hfix
    have hlam0 : 0 ≤ lambda := hT.2.1
    by_cases hlam_zero : lambda = 0
    · obtain ⟨x₀⟩ := hne
      obtain ⟨x₁, hx₁⟩ := hT.1.nonempty x₀
      have h01 : x₀ ≠ x₁ := fun h ↦ hfix x₀ (h ▸ hx₁)
      obtain ⟨x₂, hx₂, hH02, _⟩ := hform.2 hx₁ h01 (α := 1) zero_lt_one
      have h02 : x₀ ≠ x₂ := fun h ↦ by
        rw [h, hausdorffDist_self_zero] at hH02
        exact lt_irrefl 0 hH02
      have h12 : x₁ ≠ x₂ := fun h ↦ hfix x₁ (h ▸ hx₂)
      have hH := hT.2.2.2 h01 h12 h02
      rw [hlam_zero, zero_mul] at hH
      have h12_0 : hausdorffDist (T x₁) (T x₂) = 0 :=
        le_antisymm (by linarith [hausdorffDist_nonneg (s := T x₀) (t := T x₁),
          hausdorffDist_nonneg (s := T x₀) (t := T x₂)]) hausdorffDist_nonneg
      have hEq12 : T x₁ = T x₂ :=
        ((hT.1.isClosed x₁).hausdorffDist_zero_iff_eq (hT.1.isClosed x₂)
          (hT.1.hausdorffEDist_ne_top x₁ x₂)).mp h12_0
      exact ⟨x₂, show x₂ ∈ T x₂ by rw [← hEq12]; exact hx₂⟩
    · have hlam_pos : 0 < lambda := lt_of_le_of_ne hlam0 (Ne.symm hlam_zero)
      obtain ⟨x, hx_mem, hx_ne1, hx_ne2, hx_step12, hx_step_ge2⟩ :=
        exists_formingTriangle_orbit hlam_pos hne hfix hform
      let a : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1)) + dist (x (n + 1)) (x (n + 2))
      have ha_step : ∀ n : ℕ, a (n + 1) ≤ (2 * lambda) * a n + lambda ^ (n + 1) := by
        intro n
        have htri : dist (x n) (x (n + 2)) ≤
            dist (x n) (x (n + 1)) + dist (x (n + 1)) (x (n + 2)) :=
          dist_triangle _ _ _
        have hmlcp := hT.2.2.2 (hx_ne1 n) (hx_ne1 (n + 1)) (hx_ne2 n)
        rw [trianglePerimeter_def] at hmlcp
        have h2lam :
            lambda * (dist (x n) (x (n + 1)) + dist (x (n + 1)) (x (n + 2)) +
              dist (x n) (x (n + 2))) ≤ (2 * lambda) * a n := by
          have hsum : dist (x n) (x (n + 1)) + dist (x (n + 1)) (x (n + 2)) +
              dist (x n) (x (n + 2)) ≤ 2 * a n := by
            dsimp [a]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsum hlam0
          linarith
        cases n with
        | zero =>
          have h12 : dist (x 1) (x 2) ≤ hausdorffDist (T (x 0)) (T (x 1)) + lambda := hx_step12
          have h23 : dist (x 2) (x 3) ≤
              hausdorffDist (T (x 1)) (T (x 2)) +
                min (lambda ^ 2) (hausdorffDist (T (x 0)) (T (x 2))) := hx_step_ge2 0
          have hmin : min (lambda ^ 2) (hausdorffDist (T (x 0)) (T (x 2))) ≤
              hausdorffDist (T (x 0)) (T (x 2)) := min_le_right _ _
          dsimp [a]
          linarith
        | succ k =>
          have hk1 := hx_step_ge2 k
          have hk2 := hx_step_ge2 (k + 1)
          have hm1 : min (lambda ^ (k + 2)) (hausdorffDist (T (x k)) (T (x (k + 2)))) ≤
              lambda ^ (k + 2) := min_le_left _ _
          have hm2 : min (lambda ^ (k + 3)) (hausdorffDist (T (x (k + 1))) (T (x (k + 3)))) ≤
              hausdorffDist (T (x (k + 1))) (T (x (k + 3))) := min_le_right _ _
          dsimp [a]
          rw [show (k + 1) + 1 = k + 2 by ring, show k + 2 + 1 = k + 3 by ring]
          linarith
      have h2lam_nonneg : 0 ≤ 2 * lambda := by linarith
      have h2lam_lt : 2 * lambda < 1 := by linarith
      have ha_bound : ∀ n : ℕ, a n ≤ (2 * lambda) ^ n * a 0 + (2 * lambda) ^ n := by
        intro n
        linarith [two_step_seq_bound h2lam_nonneg ha_step n, two_step_geom_sum_le hlam0 n]
      have hdist_le : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ (2 * lambda) ^ n * (a 0 + 1) := by
        intro n
        have hle : dist (x n) (x (n + 1)) ≤ a n := by
          dsimp [a]
          linarith [dist_nonneg (x := x (n + 1)) (y := x (n + 2))]
        exact hle.trans ((ha_bound n).trans (by ring_nf; rfl))
      have hsum : Summable (fun n ↦ dist (x n) (x (n + 1))) :=
        Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist_le
          ((summable_geometric_of_lt_one h2lam_nonneg h2lam_lt).mul_right (a 0 + 1))
      obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
      exact ⟨xStar, fixedPt_of_tendsto_formingTriangle_orbit hT hxStar
        hsum.tendsto_atTop_zero hx_mem hx_ne1⟩

/-- **Corollary (Prime-Period-2 Exclusion)**: Let $(X, \rho)$ be a complete metric space with
$|X| \ge 3$ and $T : X \to CB(X)$ be a multivalued $\lambda$-contracting perimeters of triangles
mapping with $\lambda \in [0, 1/2)$. If $T$ does not possess periodic points of prime period $2$,
then $T$ admits a fixed point $x^* \in T(x^*)$. -/
theorem exists_isMultivaluedFixedPt_of_not_hasMultivaluedPrimePeriod_two
    {X : Type*} [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {lambda : ℝ}
    {T : X → Set X} (hT : IsMultivaluedTrianglePerimeterContractionWith lambda T)
    (hlam : lambda < 1 / 2) (hper : ∀ x : X, ¬ HasMultivaluedPrimePeriod T 2 x) :
    ∃ x : X, IsMultivaluedFixedPt T x := by
  by_contra hnofix
  push Not at hnofix
  have hform : HasFormingTriangleProp T :=
    hasFormingTriangleProp_of_not_hasMultivaluedPrimePeriod_two hT.1 hnofix hper
  exact hnofix (exists_isMultivaluedFixedPt_of_lt_half hcard hT hlam hform).choose
    (exists_isMultivaluedFixedPt_of_lt_half hcard hT hlam hform).choose_spec

end MainTheorem

end Papers.arxiv_2605_13358
