module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import PaperLib.Optimization.IntegerProgramming.GraverEdges
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2606_23556.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Polyhedra, Maximum Entropy, and Quadratic-Penalty Partition Functions

This module formalizes polyhedra in standard form, multivariate geometric distributions and their
maximum-entropy characterization, and the quadratic-penalty partition function `partitionPhi` for
Alexander Barvinok, *Computing Gaussian and exponential integrals in $\mathbb{R}^n$*
(`arXiv:2606.23556v3`, Sections 3.1–3.2).

## Main declarations

* `Papers.«arxiv-2606.23556».polyhedron`, `Papers.«arxiv-2606.23556».polyhedron_def`,
  `Papers.«arxiv-2606.23556».mem_polyhedron_iff`,
  `Papers.«arxiv-2606.23556».convex_polyhedron`, `Papers.«arxiv-2606.23556».polyhedron_smul`,
  `Papers.«arxiv-2606.23556».natCastVec`, `Papers.«arxiv-2606.23556».natCastVec_def`,
  `Papers.«arxiv-2606.23556».natCastVec_apply`,
  `Papers.«arxiv-2606.23556».natCastVec_injective`,
  `Papers.«arxiv-2606.23556».polyhedronIntPoints`,
  `Papers.«arxiv-2606.23556».polyhedronIntPoints_def`,
  `Papers.«arxiv-2606.23556».mem_polyhedronIntPoints_iff`,
  `Papers.«arxiv-2606.23556».polyhedronIntPoints_smul`,
  `Papers.«arxiv-2606.23556».isClosed_polyhedron`,
  `Papers.«arxiv-2606.23556».isCompact_polyhedron_of_isBounded`,
  `Papers.«arxiv-2606.23556».finite_polyhedronIntPoints_of_isBounded`: polyhedra in standard form,
  convexity, positive scaling invariance, closedness/compactness, and finiteness of integer lattice
  points.
* `Papers.«arxiv-2606.23556».geomPMF`, `Papers.«arxiv-2606.23556».geomPMF_def`,
  `Papers.«arxiv-2606.23556».geomPMF_apply`, `Papers.«arxiv-2606.23556».geomPMF_nonneg`,
  `Papers.«arxiv-2606.23556».hasSum_pi_pow_real`,
  `Papers.«arxiv-2606.23556».hasSum_pi_pow_complex`,
  `Papers.«arxiv-2606.23556».summable_geomPMF`,
  `Papers.«arxiv-2606.23556».tsum_geomPMF_eq_one`,
  `Papers.«arxiv-2606.23556».tsum_coord_mul_geomPMF`,
  `Papers.«arxiv-2606.23556».tsum_linear_mul_geomPMF`: multivariate geometric distribution on
  `Fin n → ℕ` and coordinate expectations.
* `Papers.«arxiv-2606.23556».entropyG`, `Papers.«arxiv-2606.23556».entropyG_def`,
  `Papers.«arxiv-2606.23556».entropyG_apply`,
  `Papers.«arxiv-2606.23556».continuousOn_entropyG`,
  `Papers.«arxiv-2606.23556».strictConcaveOn_entropyG`,
  `Papers.«arxiv-2606.23556».maxEntropyProb`, `Papers.«arxiv-2606.23556».maxEntropyProb_def`,
  `Papers.«arxiv-2606.23556».maxEntropyProb_apply`,
  `Papers.«arxiv-2606.23556».maxEntropyProb_mem_Ioo`,
  `Papers.«arxiv-2606.23556».tsum_linear_mul_geomPMF_maxEntropy`,
  `Papers.«arxiv-2606.23556».geomPMF_maxEntropy_eq`,
  `Papers.«arxiv-2606.23556».geomPMF_maxEntropy_intPoint_eq`,
  `Papers.«arxiv-2606.23556».ncard_polyhedronIntPoints_eq`,
  `Papers.«arxiv-2606.23556».existsUnique_max_entropyG_of_isBounded`,
  `Papers.«arxiv-2606.23556».ncard_polyhedronIntPoints_eq_of_isBounded`,
  `Papers.«arxiv-2606.23556».witness_polyhedron_maxEntropy`: continuity and strict concavity of the
  entropy objective, existence/uniqueness/positivity of the maximum-entropy point, constancy on
  integer points of a polyhedron, end-to-end counting identity, and explicit non-vacuity witness.
* `Papers.«arxiv-2606.23556».quadPenalty`, `Papers.«arxiv-2606.23556».quadPenalty_def`,
  `Papers.«arxiv-2606.23556».quadPenalty_apply`,
  `Papers.«arxiv-2606.23556».quadPenalty_nonneg`,
  `Papers.«arxiv-2606.23556».quadPenalty_eq_zero_iff`,
  `Papers.«arxiv-2606.23556».quadPenalty_pos_iff`,
  `Papers.«arxiv-2606.23556».quadPenalty_smul`: quadratic penalty function and zero/positivity
  characterizations.
* `Papers.«arxiv-2606.23556».partitionPhi`, `Papers.«arxiv-2606.23556».partitionPhi_def`,
  `Papers.«arxiv-2606.23556».partitionPhi_apply`,
  `Papers.«arxiv-2606.23556».partitionPhi_zero_q`,
  `Papers.«arxiv-2606.23556».summable_partitionPhi`,
  `Papers.«arxiv-2606.23556».norm_partitionPhi_le`,
  `Papers.«arxiv-2606.23556».partitionPhi_eq_tsum_geomPMF`,
  `Papers.«arxiv-2606.23556».prob_polyhedronIntPoints_le_partitionPhi`,
  `Papers.«arxiv-2606.23556».tendsto_partitionPhi_smul_atTop`: quadratic-penalty partition
  function, upper bound on integer-point probability, and large-scale convergence.

## Source correspondence

Corresponds to Sections 3.1–3.2 (lines 311–361) of `lipschitz.tex`
(`arXiv:2606.23556v3`):

* Section 3.1 (`(3.1.1)`–`(3.1.4)`, lines 313–340): `Papers.«arxiv-2606.23556».polyhedron`,
  `Papers.«arxiv-2606.23556».convex_polyhedron`, `Papers.«arxiv-2606.23556».polyhedron_smul`,
  `Papers.«arxiv-2606.23556».isClosed_polyhedron`,
  `Papers.«arxiv-2606.23556».isCompact_polyhedron_of_isBounded`,
  `Papers.«arxiv-2606.23556».polyhedronIntPoints`,
  `Papers.«arxiv-2606.23556».finite_polyhedronIntPoints_of_isBounded`,
  `Papers.«arxiv-2606.23556».geomPMF`,
  `Papers.«arxiv-2606.23556».tsum_geomPMF_eq_one`,
  `Papers.«arxiv-2606.23556».tsum_coord_mul_geomPMF`, `Papers.«arxiv-2606.23556».entropyG`,
  `Papers.«arxiv-2606.23556».continuousOn_entropyG`,
  `Papers.«arxiv-2606.23556».strictConcaveOn_entropyG`,
  `Papers.«arxiv-2606.23556».maxEntropyProb`,
  `Papers.«arxiv-2606.23556».tsum_linear_mul_geomPMF_maxEntropy`,
  `Papers.«arxiv-2606.23556».geomPMF_maxEntropy_eq`,
  `Papers.«arxiv-2606.23556».geomPMF_maxEntropy_intPoint_eq`,
  `Papers.«arxiv-2606.23556».ncard_polyhedronIntPoints_eq`,
  `Papers.«arxiv-2606.23556».existsUnique_max_entropyG_of_isBounded`,
  `Papers.«arxiv-2606.23556».ncard_polyhedronIntPoints_eq_of_isBounded`,
  `Papers.«arxiv-2606.23556».witness_polyhedron_maxEntropy`.
* Section 3.2 (`(3.2.1)`, lines 341–361): `Papers.«arxiv-2606.23556».quadPenalty`,
  `Papers.«arxiv-2606.23556».partitionPhi`,
  `Papers.«arxiv-2606.23556».partitionPhi_eq_tsum_geomPMF`,
  `Papers.«arxiv-2606.23556».prob_polyhedronIntPoints_le_partitionPhi`,
  `Papers.«arxiv-2606.23556».tendsto_partitionPhi_smul_atTop`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Section 3.1: Polyhedra, multivariate geometric distribution, and maximum entropy -/

/-- The polyhedron `P = {x : Fin n → ℝ | (∀ i, ∑ j, A i j * x j = b i) ∧ (∀ j, 0 ≤ x j)}`
in standard form, reusing `Matrix.standardPolyhedron`. -/
abbrev polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  A.standardPolyhedron b

theorem polyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedron A b = A.standardPolyhedron b := rfl

@[grind =]
theorem mem_polyhedron_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ polyhedron A b ↔ (∀ i, ∑ j, A i j * x j = b i) ∧ (∀ j, 0 ≤ x j) := by
  rw [polyhedron_def, Matrix.mem_standardPolyhedron_iff, funext_iff, Pi.le_def]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]

/-- Every polyhedron `polyhedron A b` in standard form is convex. -/
theorem convex_polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedron A b) :=
  Matrix.convex_standardPolyhedron A b

/-- Scaling `(A, b)` by any nonzero scalar `s` preserves `polyhedron A b`. -/
theorem polyhedron_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    polyhedron (s • A) (s • b) = polyhedron A b := by
  ext x
  simp only [mem_polyhedron_iff, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  simp [hs]

/-- Canonical embedding of a nonnegative integer vector `x : Fin n → ℕ` into `Fin n → ℝ`. -/
def natCastVec {n : ℕ} (x : Fin n → ℕ) : Fin n → ℝ :=
  fun j ↦ (x j : ℝ)

theorem natCastVec_def {n : ℕ} (x : Fin n → ℕ) :
    natCastVec x = fun j ↦ (x j : ℝ) := rfl

@[simp, grind =]
theorem natCastVec_apply {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    natCastVec x j = (x j : ℝ) := rfl

/-- `natCastVec` is injective. -/
theorem natCastVec_injective (n : ℕ) : Function.Injective (natCastVec (n := n)) := by
  intro x y h
  ext j
  exact Nat.cast_injective (congrFun h j)

/-- The set `P ∩ ℤⁿ₊` of nonnegative integer points in `polyhedron A b`. -/
def polyhedronIntPoints {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℕ) :=
  {x | natCastVec x ∈ polyhedron A b}

theorem polyhedronIntPoints_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronIntPoints A b = {x | natCastVec x ∈ polyhedron A b} := rfl

@[simp, grind =]
theorem mem_polyhedronIntPoints_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℕ) :
    x ∈ polyhedronIntPoints A b ↔ ∀ i, ∑ j, A i j * (x j : ℝ) = b i := by
  rw [polyhedronIntPoints_def, mem_ofPred_eq, mem_polyhedron_iff]
  simp [natCastVec_apply]

/-- Scaling `(A, b)` by any nonzero scalar `s` preserves `polyhedronIntPoints A b`. -/
theorem polyhedronIntPoints_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    polyhedronIntPoints (s • A) (s • b) = polyhedronIntPoints A b := by
  rw [polyhedronIntPoints_def, polyhedronIntPoints_def, polyhedron_smul A b hs]

/-- Every polyhedron `polyhedron A b` in standard form is closed in `Fin n → ℝ`. -/
theorem isClosed_polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedron A b) := by
  have heq : polyhedron A b =
      (⋂ i : Fin m, {x : Fin n → ℝ | ∑ j : Fin n, A i j * x j = b i}) ∩
        (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) := by
    ext x
    rw [mem_polyhedron_iff]
    simp
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun j ↦ ?_)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (continuous_apply j)

/-- Every bounded polyhedron `polyhedron A b` in standard form is compact. -/
theorem isCompact_polyhedron_of_isBounded {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (polyhedron A b)) :
    IsCompact (polyhedron A b) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron A b, hbdd⟩

/-- The set `polyhedronIntPoints A b` of nonnegative integer points in a bounded polyhedron is
finite. -/
theorem finite_polyhedronIntPoints_of_isBounded {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hbdd : Bornology.IsBounded (polyhedron A b)) :
    (polyhedronIntPoints A b).Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin n → ℝ)
  let N : ℕ := Nat.ceil (max R 0)
  have hfin : (Set.pi Set.univ fun _ : Fin n ↦ Set.Iic N).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Iic N
  refine hfin.subset fun x hx ↦ ?_
  intro j _
  have hx_mem : natCastVec x ∈ Metric.closedBall (0 : Fin n → ℝ) R := hR hx
  rw [Metric.mem_closedBall] at hx_mem
  have hj_le : (x j : ℝ) ≤ R := by
    have hdist : dist (natCastVec x j) (0 : ℝ) ≤ dist (natCastVec x) 0 :=
      dist_le_pi_dist (natCastVec x) 0 j
    rw [natCastVec_apply, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hdist
    exact hdist.trans hx_mem
  have hle_max : (x j : ℝ) ≤ (N : ℝ) :=
    hj_le.trans ((le_max_left R 0).trans (Nat.le_ceil (max R 0)))
  exact Nat.cast_le.mp hle_max

/-- Probability mass function of the multivariate geometric distribution on `Fin n → ℕ` with
parameter vector `q : Fin n → ℝ`: `∏ j, (1 - q j) * q j ^ x j`. -/
def geomPMF {n : ℕ} (q : Fin n → ℝ) (x : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, (1 - q j) * q j ^ x j

theorem geomPMF_def {n : ℕ} (q : Fin n → ℝ) (x : Fin n → ℕ) :
    geomPMF q x = ∏ j : Fin n, (1 - q j) * q j ^ x j := rfl

@[grind =]
theorem geomPMF_apply {n : ℕ} (q : Fin n → ℝ) (x : Fin n → ℕ) :
    geomPMF q x = ∏ j : Fin n, (1 - q j) * q j ^ x j := rfl

/-- Nonnegativity of `geomPMF q` when `0 ≤ q j ≤ 1` for all `j`. -/
theorem geomPMF_nonneg {n : ℕ} {q : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (x : Fin n → ℕ) :
    0 ≤ geomPMF q x :=
  Finset.prod_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hq1 j)) (pow_nonneg (hq0 j) (x j))

/-- Multivariate real geometric series `HasSum` identity over `Fin n → ℕ`. -/
theorem hasSum_pi_pow_real :
    ∀ {n : ℕ} {r : Fin n → ℝ}, (∀ j, 0 ≤ r j) → (∀ j, r j < 1) →
      HasSum (fun x : Fin n → ℕ ↦ ∏ j : Fin n, r j ^ x j) (∏ j : Fin n, (1 - r j)⁻¹)
  | 0, r, _, _ => by
      have h0' : (fun x : Fin 0 → ℕ ↦ ∏ j : Fin 0, r j ^ x j) = fun _ ↦ (1 : ℝ) := by
        ext x; simp
      have h1 : (∏ j : Fin 0, (1 - r j)⁻¹) = (1 : ℝ) := Finset.prod_empty
      rw [h0', h1]
      exact hasSum_unique _
  | n + 1, r, hr0, hr1 => by
      have hhead : HasSum (fun k : ℕ ↦ r 0 ^ k) (1 - r 0)⁻¹ :=
        hasSum_geometric_of_lt_one (hr0 0) (hr1 0)
      have htail : HasSum (fun y : Fin n → ℕ ↦ ∏ j : Fin n, r j.succ ^ y j)
          (∏ j : Fin n, (1 - r j.succ)⁻¹) :=
        hasSum_pi_pow_real (fun j ↦ hr0 j.succ) (fun j ↦ hr1 j.succ)
      have hprod_sum : Summable
          (fun p : ℕ × (Fin n → ℕ) ↦ r 0 ^ p.1 * ∏ j : Fin n, r j.succ ^ p.2 j) :=
        hhead.summable.mul_of_nonneg htail.summable
          (fun k ↦ pow_nonneg (hr0 0) k)
          (fun y ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr0 j.succ) (y j))
      have hprod : HasSum
          (fun p : ℕ × (Fin n → ℕ) ↦ r 0 ^ p.1 * ∏ j : Fin n, r j.succ ^ p.2 j)
          ((1 - r 0)⁻¹ * ∏ j : Fin n, (1 - r j.succ)⁻¹) :=
        hhead.mul htail hprod_sum
      let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun x ↦ (x 0, Fin.tail x)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun x ↦ Fin.cons_self_tail x
          right_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (Fin.tail_cons (α := fun _ ↦ ℕ) a f) }
      rw [Fin.prod_univ_succ (f := fun j : Fin (n + 1) ↦ (1 - r j)⁻¹)]
      refine (e.hasSum_iff (f := fun p : ℕ × (Fin n → ℕ) ↦
        r 0 ^ p.1 * ∏ j : Fin n, r j.succ ^ p.2 j)).mpr hprod |>.congr_fun fun x ↦ ?_
      dsimp only [Function.comp_def, e, Fin.tail]
      exact Fin.prod_univ_succ fun j : Fin (n + 1) ↦ r j ^ x j

/-- Multivariate complex geometric series `HasSum` identity over `Fin n → ℕ`. -/
theorem hasSum_pi_pow_complex (n : ℕ) :
    ∀ {q : Fin n → ℂ}, (∀ j, ‖q j‖ < 1) →
      HasSum (fun x : Fin n → ℕ ↦ ∏ j : Fin n, q j ^ x j) (∏ j : Fin n, (1 - q j)⁻¹) := by
  induction n with
  | zero =>
      intro q _
      have h0' : (fun x : Fin 0 → ℕ ↦ ∏ j : Fin 0, q j ^ x j) = fun _ ↦ (1 : ℂ) := by
        ext x; simp
      have h1 : (∏ j : Fin 0, (1 - q j)⁻¹) = (1 : ℂ) := Finset.prod_empty
      rw [h0', h1]
      exact hasSum_unique _
  | succ n ih =>
      intro q hq
      have hhead : HasSum (fun k : ℕ ↦ q 0 ^ k) (1 - q 0)⁻¹ :=
        hasSum_geometric_of_norm_lt_one (hq 0)
      have htail : HasSum (fun y : Fin n → ℕ ↦ ∏ j : Fin n, q j.succ ^ y j)
          (∏ j : Fin n, (1 - q j.succ)⁻¹) :=
        ih (fun j ↦ hq j.succ)
      have hhead_norm : Summable (fun k : ℕ ↦ ‖q 0 ^ k‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _) (hq 0)).congr fun k ↦ (norm_pow _ k).symm
      have htail_norm : Summable (fun y : Fin n → ℕ ↦ ‖∏ j : Fin n, q j.succ ^ y j‖) :=
        (hasSum_pi_pow_real (fun j ↦ norm_nonneg _) (fun j ↦ hq j.succ)).summable.congr
          fun y ↦ by simp_rw [norm_prod, norm_pow]
      have hprod_sum : Summable
          (fun p : ℕ × (Fin n → ℕ) ↦ q 0 ^ p.1 * ∏ j : Fin n, q j.succ ^ p.2 j) :=
        summable_mul_of_summable_norm hhead_norm htail_norm
      have htsum_eq :
          (∑' p : ℕ × (Fin n → ℕ), q 0 ^ p.1 * ∏ j : Fin n, q j.succ ^ p.2 j) =
            (1 - q 0)⁻¹ * ∏ j : Fin n, (1 - q j.succ)⁻¹ := by
        rw [← tsum_mul_tsum_of_summable_norm hhead_norm htail_norm, hhead.tsum_eq, htail.tsum_eq]
      have hprod : HasSum
          (fun p : ℕ × (Fin n → ℕ) ↦ q 0 ^ p.1 * ∏ j : Fin n, q j.succ ^ p.2 j)
          ((1 - q 0)⁻¹ * ∏ j : Fin n, (1 - q j.succ)⁻¹) :=
        htsum_eq ▸ hprod_sum.hasSum
      let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun x ↦ (x 0, Fin.tail x)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun x ↦ Fin.cons_self_tail x
          right_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (Fin.tail_cons (α := fun _ ↦ ℕ) a f) }
      rw [Fin.prod_univ_succ (f := fun j : Fin (n + 1) ↦ (1 - q j)⁻¹)]
      refine (e.hasSum_iff (f := fun p : ℕ × (Fin n → ℕ) ↦
        q 0 ^ p.1 * ∏ j : Fin n, q j.succ ^ p.2 j)).mpr hprod |>.congr_fun fun x ↦ ?_
      have he1 : (e x).1 = x 0 := rfl
      have he2 : (e x).2 = Fin.tail x := rfl
      rw [Function.comp_apply, he1, he2]
      exact Fin.prod_univ_succ fun j : Fin (n + 1) ↦ q j ^ x j

private lemma hasSum_geomPMF {n : ℕ} {q : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) :
    HasSum (geomPMF q) 1 := by
  have hbase := (hasSum_pi_pow_real hq0 hq1).mul_left (∏ j : Fin n, (1 - q j))
  have hone : (∏ j : Fin n, (1 - q j)) * (∏ j : Fin n, (1 - q j)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hq1 j).ne')
  rw [hone] at hbase
  refine hbase.congr_fun fun x ↦ ?_
  rw [geomPMF_def, ← Finset.prod_mul_distrib]

/-- Summability of the multivariate geometric probability mass function `geomPMF q` for
`0 ≤ q j < 1`. -/
theorem summable_geomPMF {n : ℕ} {q : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) :
    Summable (geomPMF q) :=
  (hasSum_geomPMF hq0 hq1).summable

/-- Total probability mass of `geomPMF q` over `Fin n → ℕ` equals `1`. -/
theorem tsum_geomPMF_eq_one {n : ℕ} {q : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) :
    ∑' x : Fin n → ℕ, geomPMF q x = 1 :=
  (hasSum_geomPMF hq0 hq1).tsum_eq

private lemma hasSum_coord_mul_geomPMF {n : ℕ} {q : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) (j₀ : Fin n) :
    HasSum (fun x : Fin n → ℕ ↦ (x j₀ : ℝ) * geomPMF q x) (q j₀ / (1 - q j₀)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j₀).ne'
  have hnorm0 : ‖q j₀‖ < 1 := by rw [Real.norm_of_nonneg (hq0 j₀)]; exact hq1 j₀
  have h1d : HasSum (fun k : ℕ ↦ (k : ℝ) * ((1 - q j₀) * q j₀ ^ k)) (q j₀ / (1 - q j₀)) := by
    have hraw := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm0).mul_left (1 - q j₀)
    have hval : (1 - q j₀) * (q j₀ / (1 - q j₀) ^ 2) = q j₀ / (1 - q j₀) := by
      have hne : 1 - q j₀ ≠ 0 := sub_ne_zero.mpr (hq1 j₀).ne'
      field_simp
    rw [hval] at hraw
    refine hraw.congr_fun fun k ↦ ?_
    ring
  have htail := hasSum_geomPMF (fun i ↦ hq0 (j₀.succAbove i)) (fun i ↦ hq1 (j₀.succAbove i))
  have h1d_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) * ((1 - q j₀) * q j₀ ^ k) := fun k ↦
    mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (sub_nonneg.mpr (hq1 j₀).le) (pow_nonneg (hq0 j₀) k))
  have htail_nn : ∀ y : Fin m → ℕ, 0 ≤ geomPMF (fun i ↦ q (j₀.succAbove i)) y := fun y ↦
    geomPMF_nonneg (fun i ↦ hq0 (j₀.succAbove i)) (fun i ↦ (hq1 (j₀.succAbove i)).le) y
  have hprod_sum : Summable (fun p : ℕ × (Fin m → ℕ) ↦
      ((p.1 : ℝ) * ((1 - q j₀) * q j₀ ^ p.1)) * geomPMF (fun i ↦ q (j₀.succAbove i)) p.2) :=
    h1d.summable.mul_of_nonneg htail.summable h1d_nn htail_nn
  have hprod := h1d.mul htail hprod_sum
  rw [mul_one] at hprod
  let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
    { toFun := fun x ↦ (x j₀, j₀.removeNth x)
      invFun := fun p ↦ j₀.insertNth p.1 p.2
      left_inv := fun x ↦ Fin.insertNth_self_removeNth j₀ x
      right_inv := fun ⟨a, f⟩ ↦ Prod.ext
        (Fin.insertNth_apply_same (α := fun _ ↦ ℕ) j₀ a f)
        (Fin.removeNth_insertNth (α := fun _ ↦ ℕ) j₀ a f) }
  refine (e.hasSum_iff (f := fun p : ℕ × (Fin m → ℕ) ↦
    ((p.1 : ℝ) * ((1 - q j₀) * q j₀ ^ p.1)) *
      geomPMF (fun i ↦ q (j₀.succAbove i)) p.2)).mpr hprod |>.congr_fun fun x ↦ ?_
  have he1 : (e x).1 = x j₀ := rfl
  have he2 : (e x).2 = j₀.removeNth x := rfl
  rw [Function.comp_apply, he1, he2, geomPMF_def, geomPMF_def, Fin.prod_univ_succAbove _ j₀]
  dsimp only [Fin.removeNth]
  ring

/-- Summability of the `j`-th coordinate weighted by `geomPMF q`. -/
theorem summable_coord_mul_geomPMF {n : ℕ} {q : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) (j : Fin n) :
    Summable (fun x : Fin n → ℕ ↦ (x j : ℝ) * geomPMF q x) :=
  (hasSum_coord_mul_geomPMF hq0 hq1 j).summable

/-- Coordinate expectation formula for the multivariate geometric distribution:
`∑' x, (x j : ℝ) * geomPMF q x = q j / (1 - q j)`. -/
theorem tsum_coord_mul_geomPMF {n : ℕ} {q : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) (j : Fin n) :
    ∑' x : Fin n → ℕ, (x j : ℝ) * geomPMF q x = q j / (1 - q j) :=
  (hasSum_coord_mul_geomPMF hq0 hq1 j).tsum_eq

/-- Expectation of a linear functional under `geomPMF q`. -/
theorem tsum_linear_mul_geomPMF {n : ℕ} {q : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) (a : Fin n → ℝ) :
    ∑' x : Fin n → ℕ, (∑ j : Fin n, a j * (x j : ℝ)) * geomPMF q x =
      ∑ j : Fin n, a j * (q j / (1 - q j)) := by
  have heq : (fun x : Fin n → ℕ ↦ (∑ j : Fin n, a j * (x j : ℝ)) * geomPMF q x) =
      fun x : Fin n → ℕ ↦ ∑ j : Fin n, a j * ((x j : ℝ) * geomPMF q x) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq, Summable.tsum_finsetSum (fun j _ ↦ (summable_coord_mul_geomPMF hq0 hq1 j).mul_left _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, tsum_coord_mul_geomPMF hq0 hq1 j]

/-- Strictly concave entropy objective `g(x) = ∑ j, ((x j + 1) * log (x j + 1) - x j * log (x j))`
whose maximizer on `polyhedron A b` defines the maximum-entropy geometric distribution. -/
noncomputable def entropyG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ((x j + 1) * Real.log (x j + 1) - x j * Real.log (x j))

theorem entropyG_def {n : ℕ} (x : Fin n → ℝ) :
    entropyG x = ∑ j : Fin n, ((x j + 1) * Real.log (x j + 1) - x j * Real.log (x j)) := rfl

@[grind =]
theorem entropyG_apply {n : ℕ} (x : Fin n → ℝ) :
    entropyG x = ∑ j : Fin n, ((x j + 1) * Real.log (x j + 1) - x j * Real.log (x j)) := rfl

private noncomputable def coordEntropy (u : ℝ) : ℝ :=
  (u + 1) * Real.log (u + 1) - u * Real.log u

private lemma coordEntropy_zero : coordEntropy 0 = 0 := by
  simp [coordEntropy]

private lemma continuous_coordEntropy : Continuous coordEntropy := by
  have h1 : Continuous fun u : ℝ ↦ (u + 1) * Real.log (u + 1) :=
    Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  exact h1.sub Real.continuous_mul_log

/-- Continuity of `entropyG` on the nonnegative orthant `{x : Fin n → ℝ | ∀ j, 0 ≤ x j}`. -/
theorem continuousOn_entropyG (n : ℕ) :
    ContinuousOn entropyG {x : Fin n → ℝ | ∀ j, 0 ≤ x j} := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous fun x : Fin n → ℝ ↦ ∑ j ∈ s, coordEntropy (x j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        have hstep : (fun x : Fin n → ℝ ↦ ∑ j ∈ insert a s, coordEntropy (x j)) =
            fun x ↦ coordEntropy (x a) + ∑ j ∈ s, coordEntropy (x j) := by
          ext x
          exact Finset.sum_insert ha
        rw [hstep]
        exact (continuous_coordEntropy.comp (continuous_apply a)).add ih
  have heq : (entropyG (n := n)) = fun x : Fin n → ℝ ↦ ∑ j : Fin n, coordEntropy (x j) := rfl
  rw [heq]
  exact (hsum Finset.univ).continuousOn

private lemma strictConcaveOn_coordEntropy : StrictConcaveOn ℝ (Ici (0 : ℝ)) coordEntropy := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) continuous_coordEntropy.continuousOn ?_
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  have hderiv_on : ∀ v ∈ Ioi (0 : ℝ), deriv coordEntropy v = Real.log (v + 1) - Real.log v := by
    intro v hv
    rw [mem_Ioi] at hv
    have hv1 : v + 1 ≠ 0 := by linarith
    have h0 : HasDerivAt Real.negMulLog (-Real.log v - 1) v :=
      Real.hasDerivAt_negMulLog hv.ne'
    have h1 : HasDerivAt (fun w : ℝ ↦ Real.negMulLog (w + 1)) (-Real.log (v + 1) - 1) v :=
      (Real.hasDerivAt_negMulLog hv1).comp_add_const v 1
    have hsub : HasDerivAt coordEntropy (Real.log (v + 1) - Real.log v) v := by
      have heq : coordEntropy = fun w : ℝ ↦ Real.negMulLog w - Real.negMulLog (w + 1) := by
        ext w
        simp only [coordEntropy, Real.negMulLog_def]
        ring
      rw [heq]
      refine (h0.sub h1).congr_deriv ?_
      ring
    exact hsub.deriv
  have hev : deriv coordEntropy =ᶠ[𝓝 u] fun v : ℝ ↦ Real.log (v + 1) - Real.log v :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hu, hderiv_on⟩
  have hderiv2 : deriv^[2] coordEntropy u = (u + 1)⁻¹ - u⁻¹ := by
    change deriv (deriv coordEntropy) u = (u + 1)⁻¹ - u⁻¹
    rw [hev.deriv_eq]
    have hu1 : u + 1 ≠ 0 := by linarith
    have hlog1 : HasDerivAt (fun v : ℝ ↦ Real.log (v + 1)) (u + 1)⁻¹ u :=
      (Real.hasDerivAt_log hu1).comp_add_const u 1
    have hlog0 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
    exact (hlog1.sub hlog0).deriv
  rw [hderiv2]
  have hinv_lt : (u + 1)⁻¹ < u⁻¹ := (inv_lt_inv₀ (by linarith) hu).mpr (by linarith)
  linarith

private lemma concaveOn_coordEntropy : ConcaveOn ℝ (Ici (0 : ℝ)) coordEntropy :=
  strictConcaveOn_coordEntropy.concaveOn

/-- Strict concavity of `entropyG` on the nonnegative orthant `{x : Fin n → ℝ | ∀ j, 0 ≤ x j}`. -/
theorem strictConcaveOn_entropyG (n : ℕ) :
    StrictConcaveOn ℝ {x : Fin n → ℝ | ∀ j, 0 ≤ x j} entropyG := by
  have hconv : Convex ℝ {x : Fin n → ℝ | ∀ j, 0 ≤ x j} := by
    intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x j₀ ≠ y j₀ := Function.ne_iff.mp hxy
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      a * coordEntropy (x j) + b * coordEntropy (y j) ≤
        coordEntropy (a * x j + b * y j) := fun j _ ↦
    concaveOn_coordEntropy.2 (hx j) (hy j) ha.le hb.le hab
  have hlt : ∃ j ∈ (Finset.univ : Finset (Fin n)),
      a * coordEntropy (x j) + b * coordEntropy (y j) <
        coordEntropy (a * x j + b * y j) :=
    ⟨j₀, Finset.mem_univ j₀, strictConcaveOn_coordEntropy.2 (hx j₀) (hy j₀) hj₀ ha hb hab⟩
  have hsum := Finset.sum_lt_sum hle hlt
  have hlhs : ∑ j : Fin n, (a * coordEntropy (x j) + b * coordEntropy (y j)) =
      a • entropyG x + b • entropyG y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [entropyG_def, coordEntropy, smul_eq_mul]
  have hrhs : ∑ j : Fin n, coordEntropy (a * x j + b * y j) = entropyG (a • x + b • y) := by
    simp [entropyG_def, coordEntropy]
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Maximum-entropy geometric parameter `q_j = z_j / (1 + z_j)` associated with `z : Fin n → ℝ`. -/
noncomputable def maxEntropyProb {n : ℕ} (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  z j / (1 + z j)

theorem maxEntropyProb_def {n : ℕ} (z : Fin n → ℝ) :
    maxEntropyProb z = fun j ↦ z j / (1 + z j) := rfl

@[simp, grind =]
theorem maxEntropyProb_apply {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    maxEntropyProb z j = z j / (1 + z j) := rfl

/-- When `0 < z j` for all `j`, every coordinate of `maxEntropyProb z` lies in `(0, 1)`. -/
theorem maxEntropyProb_mem_Ioo {n : ℕ} {z : Fin n → ℝ} (hz : ∀ j, 0 < z j) (j : Fin n) :
    maxEntropyProb z j ∈ Ioo 0 1 := by
  have hzj : 0 < z j := hz j
  rw [maxEntropyProb_apply, mem_Ioo]
  exact ⟨div_pos hzj (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Under `geomPMF (maxEntropyProb z)` for `z ∈ polyhedron A b` with `∀ j, 0 < z j`, the
expected value of each linear row functional `∑ j, A i j * x j` equals `b i`. -/
theorem tsum_linear_mul_geomPMF_maxEntropy {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {z : Fin n → ℝ}
    (hz_mem : z ∈ polyhedron A b) (hz_pos : ∀ j, 0 < z j) (i : Fin m) :
    ∑' x : Fin n → ℕ, (∑ j : Fin n, A i j * (x j : ℝ)) * geomPMF (maxEntropyProb z) x = b i := by
  have hq0 : ∀ j, 0 ≤ maxEntropyProb z j := fun j ↦ (maxEntropyProb_mem_Ioo hz_pos j).1.le
  have hq1 : ∀ j, maxEntropyProb z j < 1 := fun j ↦ (maxEntropyProb_mem_Ioo hz_pos j).2
  rw [tsum_linear_mul_geomPMF hq0 hq1 (A i)]
  have hratio : ∀ j : Fin n, maxEntropyProb z j / (1 - maxEntropyProb z j) = z j := by
    intro j
    have h1z : 1 + z j ≠ 0 := by linarith [hz_pos j]
    rw [maxEntropyProb_apply]
    field_simp
    ring
  simp_rw [hratio]
  exact ((mem_polyhedron_iff A b z).mp hz_mem).1 i

/-- Pointwise log-linear identity for `geomPMF (maxEntropyProb z) x` when `∀ j, 0 < z j`. -/
theorem geomPMF_maxEntropy_eq {n : ℕ} {z : Fin n → ℝ} (hz : ∀ j, 0 < z j) (x : Fin n → ℕ) :
    geomPMF (maxEntropyProb z) x =
      Real.exp (-entropyG z -
        ∑ j : Fin n, ((x j : ℝ) - z j) * Real.log ((z j + 1) / z j)) := by
  have hterm_pos : ∀ j : Fin n,
      0 < (1 - maxEntropyProb z j) * maxEntropyProb z j ^ x j := fun j ↦
    mul_pos (sub_pos.mpr (maxEntropyProb_mem_Ioo hz j).2)
      (pow_pos (maxEntropyProb_mem_Ioo hz j).1 (x j))
  have hprod_pos : 0 < geomPMF (maxEntropyProb z) x :=
    Finset.prod_pos fun j _ ↦ hterm_pos j
  rw [← Real.exp_log hprod_pos]
  congr 1
  rw [geomPMF_def, Real.log_prod (fun j _ ↦ (hterm_pos j).ne'), entropyG_def]
  have hcoord : ∀ j : Fin n,
      Real.log ((1 - maxEntropyProb z j) * maxEntropyProb z j ^ x j) =
        -((z j + 1) * Real.log (z j + 1) - z j * Real.log (z j)) -
          ((x j : ℝ) - z j) * Real.log ((z j + 1) / z j) := by
    intro j
    have hzj : 0 < z j := hz j
    have hz1 : 0 < z j + 1 := by linarith
    have h1q : 1 - maxEntropyProb z j = (z j + 1)⁻¹ := by
      rw [maxEntropyProb_apply]
      field_simp
      ring
    have hq_inv : maxEntropyProb z j = ((z j + 1) / z j)⁻¹ := by
      rw [maxEntropyProb_apply]
      field_simp
      ring
    rw [Real.log_mul (sub_ne_zero.mpr (maxEntropyProb_mem_Ioo hz j).2.ne')
        (pow_ne_zero (x j) (maxEntropyProb_mem_Ioo hz j).1.ne'),
      Real.log_pow, h1q, hq_inv, Real.log_inv, Real.log_inv,
      Real.log_div hz1.ne' hzj.ne']
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- Constancy of the maximum-entropy geometric distribution on integer points of a polyhedron: if
`z ∈ polyhedron A b` with strictly positive coordinates maximizes `entropyG` on `polyhedron A b`,
then `geomPMF (maxEntropyProb z) x = Real.exp (-entropyG z)` for all `x ∈ polyhedronIntPoints A b`.
-/
theorem geomPMF_maxEntropy_intPoint_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {z : Fin n → ℝ}
    (hz_mem : z ∈ polyhedron A b) (hz_pos : ∀ j, 0 < z j)
    (hz_max : ∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z)
    {x : Fin n → ℕ} (hx : x ∈ polyhedronIntPoints A b) :
    geomPMF (maxEntropyProb z) x = Real.exp (-entropyG z) := by
  let v : Fin n → ℝ := fun j ↦ (x j : ℝ) - z j
  let γ : ℝ → Fin n → ℝ := fun t j ↦ z j + t * v j
  let h : ℝ → ℝ := fun t ↦ entropyG (γ t)
  have hpos_nhds : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin n, 0 < γ t j := by
    rw [Filter.eventually_all]
    intro j
    have hcont : ContinuousAt (fun t : ℝ ↦ γ t j) 0 := by
      dsimp only [γ]
      fun_prop
    exact hcont.eventually (Ioi_mem_nhds (by simpa [γ] using hz_pos j))
  have hmax_loc : IsLocalMax h 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [hpos_nhds] with t ht
    have hmem : γ t ∈ polyhedron A b := by
      rw [mem_polyhedron_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ (ht j).le⟩
      have hAx : ∑ j : Fin n, A i j * (x j : ℝ) = b i :=
        (mem_polyhedronIntPoints_iff A b x).mp hx i
      have hAz : ∑ j : Fin n, A i j * z j = b i :=
        ((mem_polyhedron_iff A b z).mp hz_mem).1 i
      have hlin : ∑ j : Fin n, A i j * (z j + t * ((x j : ℝ) - z j)) =
          (∑ j : Fin n, A i j * z j) +
            t * ((∑ j : Fin n, A i j * (x j : ℝ)) - ∑ j : Fin n, A i j * z j) := by
        have hterm : ∀ j : Fin n,
            A i j * (z j + t * ((x j : ℝ) - z j)) =
              A i j * z j + (t * (A i j * (x j : ℝ)) - t * (A i j * z j)) := fun j ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      calc ∑ j : Fin n, A i j * γ t j
          = ∑ j : Fin n, A i j * (z j + t * ((x j : ℝ) - z j)) := rfl
        _ = (∑ j : Fin n, A i j * z j) +
              t * ((∑ j : Fin n, A i j * (x j : ℝ)) - ∑ j : Fin n, A i j * z j) := hlin
        _ = b i + t * (b i - b i) := by rw [hAx, hAz]
        _ = b i := by ring
    simpa [h, γ] using hz_max (γ t) hmem
  have hterm_deriv : ∀ j : Fin n,
      HasDerivAt (fun t : ℝ ↦ (γ t j + 1) * Real.log (γ t j + 1) - γ t j * Real.log (γ t j))
        (v j * Real.log ((z j + 1) / z j)) 0 := by
    intro j
    have hzj : 0 < z j := hz_pos j
    have hz1 : 0 < z j + 1 := by linarith
    have hγ : HasDerivAt (fun t : ℝ ↦ γ t j) (v j) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (z j)
    have hγ1 : HasDerivAt (fun t : ℝ ↦ γ t j + 1) (v j) 0 := by
      simpa using hγ.add_const (1 : ℝ)
    have hlog0 : HasDerivAt (fun t : ℝ ↦ Real.log (γ t j)) (v j / z j) 0 := by
      simpa [γ] using hγ.log (by simpa [γ] using hzj.ne')
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (γ t j + 1)) (v j / (z j + 1)) 0 := by
      simpa [γ] using hγ1.log (by simpa [γ] using hz1.ne')
    have hmul1 : HasDerivAt (fun t : ℝ ↦ (γ t j + 1) * Real.log (γ t j + 1))
        (v j * Real.log (z j + 1) + (z j + 1) * (v j / (z j + 1))) 0 := by
      convert hγ1.mul hlog1 using 1
      simp [γ]
    have hmul0 : HasDerivAt (fun t : ℝ ↦ γ t j * Real.log (γ t j))
        (v j * Real.log (z j) + z j * (v j / z j)) 0 := by
      convert hγ.mul hlog0 using 1
      simp [γ]
    refine (hmul1.sub hmul0).congr_deriv ?_
    have hdiv1 : (z j + 1) * (v j / (z j + 1)) = v j := mul_div_cancel₀ (v j) hz1.ne'
    have hdiv0 : z j * (v j / z j) = v j := mul_div_cancel₀ (v j) hzj.ne'
    rw [hdiv1, hdiv0, Real.log_div hz1.ne' hzj.ne']
    ring
  have hderiv : HasDerivAt h (∑ j : Fin n, v j * Real.log ((z j + 1) / z j)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (fun j _ ↦ hterm_deriv j)
    simpa [h, entropyG_def] using hsum
  have hsum_zero : ∑ j : Fin n, ((x j : ℝ) - z j) * Real.log ((z j + 1) / z j) = 0 :=
    hmax_loc.hasDerivAt_eq_zero hderiv
  rw [geomPMF_maxEntropy_eq hz_pos x, hsum_zero, sub_zero]

/-- Integer-point counting identity via the maximum-entropy geometric distribution:
`((polyhedronIntPoints A b).ncard : ℝ) =`
`Real.exp (entropyG z) * ∑' x : polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x`. -/
theorem ncard_polyhedronIntPoints_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {z : Fin n → ℝ}
    (hz_mem : z ∈ polyhedron A b) (hz_pos : ∀ j, 0 < z j)
    (hz_max : ∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z)
    (hfin : (polyhedronIntPoints A b).Finite) :
    ((polyhedronIntPoints A b).ncard : ℝ) =
      Real.exp (entropyG z) *
        ∑' x : polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x := by
  have hcongr : (fun x : polyhedronIntPoints A b ↦ geomPMF (maxEntropyProb z) x.1) =
      fun _ ↦ Real.exp (-entropyG z) :=
    funext fun x ↦ geomPMF_maxEntropy_intPoint_eq A b hz_mem hz_pos hz_max x.2
  have := hfin.fintype
  rw [hcongr, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← mul_assoc,
    mul_comm (Real.exp (entropyG z)), mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one]

/-- Existence, uniqueness, and strict coordinate positivity of the maximum-entropy point
`z ∈ polyhedron A b` whenever `polyhedron A b` is bounded and has a strictly positive point. -/
theorem existsUnique_max_entropyG_of_isBounded {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (polyhedron A b))
    (hx0 : ∃ x₀ ∈ polyhedron A b, ∀ j, 0 < x₀ j) :
    ∃! z ∈ polyhedron A b, (∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z) ∧ ∀ j, 0 < z j := by
  obtain ⟨x₀, hx0_mem, hx0_pos⟩ := hx0
  have hcompact : IsCompact (polyhedron A b) := isCompact_polyhedron_of_isBounded hbdd
  have hne : (polyhedron A b).Nonempty := ⟨x₀, hx0_mem⟩
  have hcont : ContinuousOn entropyG (polyhedron A b) :=
    (continuousOn_entropyG n).mono fun _ hy ↦ ((mem_polyhedron_iff A b _).mp hy).2
  obtain ⟨z, hz_mem, hz_isMax⟩ := hcompact.exists_isMaxOn hne hcont
  have hz_max : ∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z := fun y hy ↦ hz_isMax hy
  have hz_pos : ∀ j : Fin n, 0 < z j := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, hj₀_le⟩ := hnot
    have hz_nonneg : ∀ j : Fin n, 0 ≤ z j := ((mem_polyhedron_iff A b z).mp hz_mem).2
    have hz_j0 : z j₀ = 0 := le_antisymm hj₀_le (hz_nonneg j₀)
    let a : ℝ := x₀ j₀
    have ha : 0 < a := hx0_pos j₀
    let M : ℝ := ∑ j ∈ Finset.univ.erase j₀, (coordEntropy (x₀ j) - coordEntropy (z j))
    let t : ℝ := min 1 (Real.exp (M / a - 1) / a)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (Real.exp_pos _) ha)
    have ht_le : t ≤ 1 := min_le_left _ _
    let γ : Fin n → ℝ := (1 - t) • z + t • x₀
    have hγ_mem : γ ∈ polyhedron A b :=
      (convex_iff_add_mem.mp (convex_polyhedron A b))
        hz_mem hx0_mem (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
    have hother : ∀ j ∈ Finset.univ.erase j₀,
        t * (coordEntropy (x₀ j) - coordEntropy (z j)) ≤
          coordEntropy (γ j) - coordEntropy (z j) := by
      intro j _
      have hconc := concaveOn_coordEntropy.2 (hz_nonneg j) (hx0_pos j).le
        (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
      simp only [smul_eq_mul] at hconc
      have hγj : γ j = (1 - t) * z j + t * x₀ j := rfl
      rw [hγj]
      linarith
    have hj0_lb : -(t * a) * Real.log (t * a) ≤
        coordEntropy (γ j₀) - coordEntropy (z j₀) := by
      have hγj0 : γ j₀ = t * a := by
        simp [γ, a, hz_j0]
      have hz0 : coordEntropy (z j₀) = 0 := by
        rw [hz_j0, coordEntropy_zero]
      have hta_pos : 0 < t * a := mul_pos ht_pos ha
      have hlog1 : 0 ≤ Real.log (t * a + 1) := Real.log_nonneg (by linarith)
      have hterm1 : 0 ≤ (t * a + 1) * Real.log (t * a + 1) :=
        mul_nonneg (by linarith) hlog1
      rw [hγj0, hz0, sub_zero, coordEntropy]
      linarith
    have hta_le : t * a ≤ Real.exp (M / a - 1) := by
      calc t * a ≤ (Real.exp (M / a - 1) / a) * a :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le
        _ = Real.exp (M / a - 1) := div_mul_cancel₀ _ ha.ne'
    have hlog_ta : Real.log (t * a) ≤ M / a - 1 := by
      calc Real.log (t * a)
          ≤ Real.log (Real.exp (M / a - 1)) := Real.log_le_log (mul_pos ht_pos ha) hta_le
        _ = M / a - 1 := Real.log_exp _
    have hpos_comb : 0 < -(t * a) * Real.log (t * a) + t * M := by
      have ha_log : a * Real.log (t * a) ≤ M - a := by
        calc a * Real.log (t * a)
            ≤ a * (M / a - 1) := mul_le_mul_of_nonneg_left hlog_ta ha.le
          _ = M - a := by field_simp
      have hinner : 0 < M - a * Real.log (t * a) := by linarith
      have hmul : 0 < t * (M - a * Real.log (t * a)) := mul_pos ht_pos hinner
      linarith
    have hdiff_pos : 0 < entropyG γ - entropyG z := by
      have hsum_eq : entropyG γ - entropyG z =
          (coordEntropy (γ j₀) - coordEntropy (z j₀)) +
            ∑ j ∈ Finset.univ.erase j₀, (coordEntropy (γ j) - coordEntropy (z j)) := by
        have he1 : entropyG γ - entropyG z =
            ∑ j : Fin n, (coordEntropy (γ j) - coordEntropy (z j)) := by
          simp only [entropyG_def, coordEntropy, Finset.sum_sub_distrib]
        rw [he1, ← Finset.add_sum_erase Finset.univ
          (fun j ↦ coordEntropy (γ j) - coordEntropy (z j)) (Finset.mem_univ j₀)]
      have hsum_erase : t * M ≤
          ∑ j ∈ Finset.univ.erase j₀, (coordEntropy (γ j) - coordEntropy (z j)) := by
        dsimp only [M]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hother
      linarith
    have hle_z : entropyG γ ≤ entropyG z := hz_max γ hγ_mem
    linarith
  refine ⟨z, ⟨hz_mem, hz_max, hz_pos⟩, ?_⟩
  rintro w ⟨hw_mem, hw_max, -⟩
  by_contra hwz
  have hconv_pt : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z ∈ polyhedron A b :=
    (convex_iff_add_mem.mp (convex_polyhedron A b))
      hw_mem hz_mem (by norm_num) (by norm_num) (by norm_num)
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hstrict := (strictConcaveOn_entropyG n).2
    ((mem_polyhedron_iff A b w).mp hw_mem).2
    ((mem_polyhedron_iff A b z).mp hz_mem).2 hwz h12 h12 (by norm_num)
  have hmid_le : entropyG ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z) ≤ entropyG z :=
    hz_max _ hconv_pt
  have hw_le_z : entropyG w ≤ entropyG z := hz_max w hw_mem
  have hz_le_w : entropyG z ≤ entropyG w := hw_max z hz_mem
  simp only [smul_eq_mul] at hstrict
  linarith

/-- End-to-end Section 3.1 theorem for bounded, interior-nonempty polyhedra: the integer-point set
`polyhedronIntPoints A b` is finite, there exists a unique strictly positive entropy maximizer `z`
in `polyhedron A b`, `geomPMF (maxEntropyProb z)` is constant equal to `Real.exp (-entropyG z)` on
`polyhedronIntPoints A b`, and
`((polyhedronIntPoints A b).ncard : ℝ) =`
`Real.exp (entropyG z) * ∑' x : polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x`. -/
theorem ncard_polyhedronIntPoints_eq_of_isBounded {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (polyhedron A b))
    (hx0 : ∃ x₀ ∈ polyhedron A b, ∀ j, 0 < x₀ j) :
    (polyhedronIntPoints A b).Finite ∧
      ∃! z ∈ polyhedron A b,
        (∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z) ∧
        (∀ j, 0 < z j) ∧
        (∀ x ∈ polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x = Real.exp (-entropyG z)) ∧
        ((polyhedronIntPoints A b).ncard : ℝ) =
          Real.exp (entropyG z) *
            ∑' x : polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x := by
  have hfin : (polyhedronIntPoints A b).Finite := finite_polyhedronIntPoints_of_isBounded hbdd
  obtain ⟨z, ⟨hz_mem, hz_max, hz_pos⟩, huniq⟩ := existsUnique_max_entropyG_of_isBounded hbdd hx0
  refine ⟨hfin, z, ⟨hz_mem, hz_max, hz_pos, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact geomPMF_maxEntropy_intPoint_eq A b hz_mem hz_pos hz_max hx
  · exact ncard_polyhedronIntPoints_eq A b hz_mem hz_pos hz_max hfin
  · rintro w ⟨hw_mem, hw_max, hw_pos, -, -⟩
    exact huniq w ⟨hw_mem, hw_max, hw_pos⟩

/-- Joint non-vacuity witness for Section 3.1 on the bounded, interior-nonempty polyhedron
`{x : Fin 2 → ℝ | x 0 + x 1 = 2 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1}`: establishes boundedness, strict interior
witness `z = ![1, 1]`, `Nontrivial` integer-point set `{![0, 2], ![1, 1], ![2, 0]}` of `ncard = 3`,
instantiation of `ncard_polyhedronIntPoints_eq_of_isBounded` with `z = ![1, 1]`, and explicit
constant geometric probability `1 / 16`. -/
theorem witness_polyhedron_maxEntropy :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : Fin 1 → ℝ := ![2]
    let z : Fin 2 → ℝ := ![1, 1]
    Bornology.IsBounded (polyhedron A b) ∧
      (z ∈ polyhedron A b ∧ ∀ j : Fin 2, 0 < z j) ∧
      (polyhedronIntPoints A b).Nontrivial ∧
      (polyhedronIntPoints A b).ncard = 3 ∧
      (∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z) ∧
      (∀ w ∈ polyhedron A b,
        (∀ y ∈ polyhedron A b, entropyG y ≤ entropyG w) → (∀ j : Fin 2, 0 < w j) → w = z) ∧
      (∀ x ∈ polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x = Real.exp (-entropyG z)) ∧
      geomPMF (maxEntropyProb z) ![1, 1] = 1 / 16 ∧
      ((polyhedronIntPoints A b).ncard : ℝ) =
        Real.exp (entropyG z) * ∑' x : polyhedronIntPoints A b, geomPMF (maxEntropyProb z) x := by
  intro A b z
  have hpoly_iff : ∀ y : Fin 2 → ℝ, y ∈ polyhedron A b ↔ y 0 + y 1 = 2 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 := by
    intro y
    rw [mem_polyhedron_iff]
    simp only [A, b, Fin.forall_fin_one, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Fin.forall_fin_two]
  have hbdd : Bornology.IsBounded (polyhedron A b) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2)).subset fun y hy ↦ ?_
    obtain ⟨hsum, hy0, hy1⟩ := (hpoly_iff y).mp hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
    intro j
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    fin_cases j
    · dsimp; rw [abs_of_nonneg hy0]; linarith
    · dsimp; rw [abs_of_nonneg hy1]; linarith
  have hz_mem : z ∈ polyhedron A b := by
    rw [hpoly_iff]
    norm_num [z]
  have hz_pos : ∀ j : Fin 2, 0 < z j := by
    rw [Fin.forall_fin_two]
    norm_num [z]
  have hint_set :
      polyhedronIntPoints A b = {![0, 2], ![1, 1], ![2, 0]} := by
    ext x
    rw [mem_polyhedronIntPoints_iff]
    simp only [A, b, Fin.forall_fin_one, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hsum_nat : (x 0 : ℝ) + (x 1 : ℝ) = 2 ↔ x 0 + x 1 = 2 := by
      norm_cast
    rw [hsum_nat]
    constructor
    · intro hx
      have h0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
      rcases h0 with h0 | h0 | h0
      · left
        ext j
        rcases j with ⟨_ | _ | _, hj⟩
        · exact h0
        · simp; omega
        · omega
      · right; left
        ext j
        rcases j with ⟨_ | _ | _, hj⟩
        · exact h0
        · simp; omega
        · omega
      · right; right
        ext j
        rcases j with ⟨_ | _ | _, hj⟩
        · exact h0
        · simp; omega
        · omega
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hne01 : (![0, 2] : Fin 2 → ℕ) ≠ ![1, 1] := fun h ↦ by
    have := congrFun h 0
    simp at this
  have hne02 : (![0, 2] : Fin 2 → ℕ) ≠ ![2, 0] := fun h ↦ by
    have := congrFun h 0
    simp at this
  have hne12 : (![1, 1] : Fin 2 → ℕ) ≠ ![2, 0] := fun h ↦ by
    have := congrFun h 0
    simp at this
  have hnontriv : (polyhedronIntPoints A b).Nontrivial := by
    rw [hint_set]
    exact ⟨![0, 2], by simp, ![1, 1], by simp, hne01⟩
  have hncard3 : (polyhedronIntPoints A b).ncard = 3 := by
    rw [hint_set, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  obtain ⟨hfin, z₀, ⟨hz₀_mem, hz₀_max, hz₀_pos, hz₀_const, hz₀_ncard⟩, huniq⟩ :=
    ncard_polyhedronIntPoints_eq_of_isBounded hbdd ⟨z, hz_mem, hz_pos⟩
  let z₀' : Fin 2 → ℝ := ![z₀ 1, z₀ 0]
  have hz₀'_mem : z₀' ∈ polyhedron A b := by
    obtain ⟨hsum, h0, h1⟩ := (hpoly_iff z₀).mp hz₀_mem
    rw [hpoly_iff]
    exact ⟨by simp [z₀', add_comm, hsum], h1, h0⟩
  have hz₀'_pos : ∀ j : Fin 2, 0 < z₀' j := by
    rw [Fin.forall_fin_two]
    exact ⟨hz₀_pos 1, hz₀_pos 0⟩
  have hent_eq : entropyG z₀' = entropyG z₀ := by
    simp only [entropyG_def, Fin.sum_univ_two, z₀', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hz₀'_max : ∀ y ∈ polyhedron A b, entropyG y ≤ entropyG z₀' := fun y hy ↦ by
    rw [hent_eq]
    exact hz₀_max y hy
  have hz₀'_const :
      ∀ x ∈ polyhedronIntPoints A b, geomPMF (maxEntropyProb z₀') x = Real.exp (-entropyG z₀') :=
    fun x hx ↦ geomPMF_maxEntropy_intPoint_eq A b hz₀'_mem hz₀'_pos hz₀'_max hx
  have hz₀'_ncard : ((polyhedronIntPoints A b).ncard : ℝ) =
      Real.exp (entropyG z₀') *
        ∑' x : polyhedronIntPoints A b, geomPMF (maxEntropyProb z₀') x :=
    ncard_polyhedronIntPoints_eq A b hz₀'_mem hz₀'_pos hz₀'_max hfin
  have hz₀'_eq : z₀' = z₀ :=
    huniq z₀' ⟨hz₀'_mem, hz₀'_max, hz₀'_pos, hz₀'_const, hz₀'_ncard⟩
  have hz₀_01 : z₀ 1 = z₀ 0 := congrFun hz₀'_eq 0
  have hz₀_sum : z₀ 0 + z₀ 1 = 2 := ((hpoly_iff z₀).mp hz₀_mem).1
  have hz₀_eq : z₀ = z := by
    ext j
    rcases j with ⟨_ | _ | _, hj⟩
    · simp [z]; linarith
    · simp [z]; linarith
    · omega
  rw [hz₀_eq] at hz₀_max hz₀_const hz₀_ncard
  have huniq_z : ∀ w ∈ polyhedron A b,
      (∀ y ∈ polyhedron A b, entropyG y ≤ entropyG w) → (∀ j : Fin 2, 0 < w j) → w = z := by
    intro w hw_mem hw_max hw_pos
    rw [← hz₀_eq]
    exact huniq w ⟨hw_mem, hw_max, hw_pos,
      fun x hx ↦ geomPMF_maxEntropy_intPoint_eq A b hw_mem hw_pos hw_max hx,
      ncard_polyhedronIntPoints_eq A b hw_mem hw_pos hw_max hfin⟩
  have hpmf_val : geomPMF (maxEntropyProb z) ![1, 1] = 1 / 16 := by
    rw [geomPMF_def, Fin.prod_univ_two]
    simp [z, maxEntropyProb_apply]
    norm_num
  exact ⟨hbdd, ⟨hz_mem, hz_pos⟩, hnontriv, hncard3, hz₀_max, huniq_z, hz₀_const,
    hpmf_val, hz₀_ncard⟩

/-! ### Section 3.2: Quadratic penalty function and partition function `partitionPhi` -/

/-- Quadratic penalty function `F_{A, b}(x) = ∑ i, (-b i + ∑ j, A i j * x j) ^ 2`. -/
def quadPenalty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, (-b i + ∑ j : Fin n, A i j * x j) ^ 2

theorem quadPenalty_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    quadPenalty A b x = ∑ i : Fin m, (-b i + ∑ j : Fin n, A i j * x j) ^ 2 := rfl

@[grind =]
theorem quadPenalty_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    quadPenalty A b x = ∑ i : Fin m, (-b i + ∑ j : Fin n, A i j * x j) ^ 2 := rfl

/-- `quadPenalty A b x` is everywhere nonnegative. -/
theorem quadPenalty_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    0 ≤ quadPenalty A b x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- On `{x | ∀ j, 0 ≤ x j}`, `quadPenalty A b x = 0` if and only if `x ∈ polyhedron A b`. -/
theorem quadPenalty_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    quadPenalty A b x = 0 ↔ x ∈ polyhedron A b := by
  rw [quadPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    mem_polyhedron_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, hx⟩, fun h i _ ↦ ?_⟩
  · have hi : -b i + ∑ j : Fin n, A i j * x j = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · rw [h.1 i, neg_add_cancel, sq_eq_zero_iff]

/-- On `{x | ∀ j, 0 ≤ x j}`, `0 < quadPenalty A b x` if and only if `x ∉ polyhedron A b`. -/
theorem quadPenalty_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 < quadPenalty A b x ↔ x ∉ polyhedron A b := by
  rw [lt_iff_le_and_ne, ne_comm, ← not_iff_not]
  push Not
  exact ⟨fun h ↦ (quadPenalty_eq_zero_iff A b hx).mp (h (quadPenalty_nonneg A b x)),
    fun h _ ↦ (quadPenalty_eq_zero_iff A b hx).mpr h⟩

/-- Scaling `(A, b)` by `s : ℝ` scales `quadPenalty A b x` by `s ^ 2`. -/
theorem quadPenalty_smul {m n : ℕ} (s : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    quadPenalty (s • A) (s • b) x = s ^ 2 * quadPenalty A b x := by
  simp only [quadPenalty_def, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : -(s * b i) + ∑ j : Fin n, s * A i j * x j =
      s * (-b i + ∑ j : Fin n, A i j * x j) := by
    rw [mul_add, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin, mul_pow]

/-- Partition function
`Φ(A, b; q) = ∑' x : Fin n → ℕ, exp(-1/2 * quadPenalty A b x) * ∏ j, q j ^ x j`. -/
noncomputable def partitionPhi {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) : ℂ :=
  ∑' x : Fin n → ℕ,
    (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
      ∏ j : Fin n, q j ^ x j

theorem partitionPhi_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) :
    partitionPhi A b q =
      ∑' x : Fin n → ℕ,
        (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
          ∏ j : Fin n, q j ^ x j := rfl

@[grind =]
theorem partitionPhi_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) :
    partitionPhi A b q =
      ∑' x : Fin n → ℕ,
        (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
          ∏ j : Fin n, q j ^ x j := rfl

/-- Evaluation of `partitionPhi A b` at `q = 0`. -/
theorem partitionPhi_zero_q {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    partitionPhi A b 0 = (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) : ℂ) := by
  rw [partitionPhi_def]
  simp_rw [Pi.zero_apply]
  have hsingle : ∀ x : Fin n → ℕ, x ≠ 0 →
      (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
        ∏ j : Fin n, (0 : ℂ) ^ x j = 0 := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    have hpow : (0 : ℂ) ^ x j = 0 := zero_pow hj
    have hprod : ∏ j' : Fin n, (0 : ℂ) ^ x j' = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hpow
    rw [hprod, mul_zero]
  rw [tsum_eq_single (0 : Fin n → ℕ) hsingle]
  have h0 : quadPenalty A b (natCastVec (0 : Fin n → ℕ)) = ∑ i : Fin m, b i ^ 2 := by
    simp [quadPenalty_def]
  simp [h0]

private lemma norm_partitionPhi_term_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) (x : Fin n → ℕ) :
    ‖(Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
        ∏ j : Fin n, q j ^ x j‖ ≤
      ∏ j : Fin n, ‖q j‖ ^ x j := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_prod]
  simp_rw [norm_pow]
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [quadPenalty_nonneg A b (natCastVec x)])
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) hexp_le

/-- Absolute summability of the series defining `partitionPhi A b q` when `∀ j, ‖q j‖ < 1`. -/
theorem summable_partitionPhi {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {q : Fin n → ℂ} (hq : ∀ j, ‖q j‖ < 1) :
    Summable (fun x : Fin n → ℕ ↦
      (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
        ∏ j : Fin n, q j ^ x j) := by
  have hdom : Summable (fun x : Fin n → ℕ ↦ ∏ j : Fin n, ‖q j‖ ^ x j) :=
    (hasSum_pi_pow_real (fun _ ↦ norm_nonneg _) hq).summable
  exact hdom.of_norm_bounded (norm_partitionPhi_term_le A b q)

/-- Geometric upper bound `‖partitionPhi A b q‖ ≤ ∏ j, (1 - ‖q j‖)⁻¹` for `∀ j, ‖q j‖ < 1`. -/
theorem norm_partitionPhi_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {q : Fin n → ℂ} (hq : ∀ j, ‖q j‖ < 1) :
    ‖partitionPhi A b q‖ ≤ ∏ j : Fin n, (1 - ‖q j‖)⁻¹ := by
  have hsum := summable_partitionPhi A b hq
  have hdom := hasSum_pi_pow_real (fun _ ↦ norm_nonneg _) hq
  rw [partitionPhi_def]
  calc ‖∑' x : Fin n → ℕ,
          (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
            ∏ j : Fin n, q j ^ x j‖
      ≤ ∑' x : Fin n → ℕ,
          ‖(Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
            ∏ j : Fin n, q j ^ x j‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' x : Fin n → ℕ, ∏ j : Fin n, ‖q j‖ ^ x j :=
        hsum.norm.tsum_le_tsum (norm_partitionPhi_term_le A b q) hdom.summable
    _ = ∏ j : Fin n, (1 - ‖q j‖)⁻¹ := hdom.tsum_eq

/-- Expectation identity relating `partitionPhi` to the multivariate geometric distribution:
`∑' x, Real.exp (-(1 / 2) * quadPenalty A b (natCastVec x)) * geomPMF q x =`
`(partitionPhi A b (fun j ↦ (q j : ℂ))).re * ∏ j, (1 - q j)`. -/
theorem partitionPhi_eq_tsum_geomPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℝ) :
    ∑' x : Fin n → ℕ,
        Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) * geomPMF q x =
      (partitionPhi A b (fun j ↦ (q j : ℂ))).re * ∏ j : Fin n, (1 - q j) := by
  have hofReal : partitionPhi A b (fun j ↦ (q j : ℂ)) =
      ((∑' x : Fin n → ℕ,
        Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) *
          ∏ j : Fin n, q j ^ x j : ℝ) : ℂ) := by
    rw [partitionPhi_def, Complex.ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    push_cast
    rfl
  rw [hofReal, Complex.ofReal_re, ← tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  rw [geomPMF_def, Finset.prod_mul_distrib]
  ring

/-- Upper bound on the geometric probability of `polyhedronIntPoints A b` by the quadratic-penalty
partition function: for `0 ≤ q j < 1`,
`∑' x : polyhedronIntPoints A b, geomPMF q x ≤`
`(partitionPhi A b (fun j ↦ (q j : ℂ))).re * ∏ j, (1 - q j)`. -/
theorem prob_polyhedronIntPoints_le_partitionPhi {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {q : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) :
    ∑' x : polyhedronIntPoints A b, geomPMF q x ≤
      (partitionPhi A b (fun j ↦ (q j : ℂ))).re * ∏ j : Fin n, (1 - q j) := by
  rw [← partitionPhi_eq_tsum_geomPMF, tsum_subtype (polyhedronIntPoints A b) (geomPMF q)]
  have hsum_ind : Summable ((polyhedronIntPoints A b).indicator (geomPMF q)) :=
    (summable_geomPMF hq0 hq1).indicator _
  have hsum_pen : Summable (fun x : Fin n → ℕ ↦
      Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) * geomPMF q x) := by
    refine (summable_geomPMF hq0 hq1).of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_)
    · exact mul_nonneg (Real.exp_pos _).le (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x)
    · exact mul_le_of_le_one_left (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x)
        (Real.exp_le_one_iff.mpr (by nlinarith [quadPenalty_nonneg A b (natCastVec x)]))
  refine hsum_ind.tsum_le_tsum (fun x ↦ ?_) hsum_pen
  by_cases hx : x ∈ polyhedronIntPoints A b
  · have hmem : natCastVec x ∈ polyhedron A b := hx
    have hpen0 : quadPenalty A b (natCastVec x) = 0 :=
      (quadPenalty_eq_zero_iff A b (fun j ↦ Nat.cast_nonneg (x j))).mpr hmem
    simp [hx, hpen0]
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (Real.exp_pos _).le (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x)

/-- Large-scale limit of the penalized partition function: as `s → +∞`,
`(partitionPhi (s • A) (s • b) (fun j ↦ (q j : ℂ))).re * ∏ j, (1 - q j)` converges to
`∑' x : polyhedronIntPoints A b, geomPMF q x`. -/
theorem tendsto_partitionPhi_smul_atTop {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {q : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1) :
    Tendsto
      (fun s : ℝ ↦ (partitionPhi (s • A) (s • b) (fun j ↦ (q j : ℂ))).re * ∏ j : Fin n, (1 - q j))
      atTop (𝓝 (∑' x : polyhedronIntPoints A b, geomPMF q x)) := by
  have heq : (fun s : ℝ ↦
      (partitionPhi (s • A) (s • b) (fun j ↦ (q j : ℂ))).re * ∏ j : Fin n, (1 - q j)) =
      fun s : ℝ ↦ ∑' x : Fin n → ℕ,
        Real.exp (-(1 / 2 : ℝ) * quadPenalty (s • A) (s • b) (natCastVec x)) * geomPMF q x := by
    ext s
    exact (partitionPhi_eq_tsum_geomPMF (s • A) (s • b) q).symm
  rw [heq, tsum_subtype (polyhedronIntPoints A b) (geomPMF q)]
  let F : ℝ → (Fin n → ℕ) → ℝ := fun s x ↦
    Real.exp (-(1 / 2 : ℝ) * quadPenalty (s • A) (s • b) (natCastVec x)) * geomPMF q x
  let G : (Fin n → ℕ) → ℝ := (polyhedronIntPoints A b).indicator (geomPMF q)
  have hint_eq : ∀ f : (Fin n → ℕ) → ℝ, Summable f →
      ∫ x, f x ∂Measure.count = ∑' x, f x := by
    intro f hf
    have hnn : Summable (fun x ↦ ‖f x‖₊) :=
      NNReal.summable_coe.mp (by simpa only [coe_nnNorm] using hf.norm)
    have hint : Integrable f Measure.count := by
      refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_count]
      exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn)
    rw [integral_countable hint]
    simp_rw [MeasureTheory.count_real_singleton, one_smul]
  have hF_sum : ∀ s : ℝ, Summable (F s) := fun s ↦
    (summable_geomPMF hq0 hq1).of_nonneg_of_le
      (fun x ↦ mul_nonneg (Real.exp_pos _).le (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x))
      (fun x ↦ mul_le_of_le_one_left (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x)
        (Real.exp_le_one_iff.mpr
          (by nlinarith [quadPenalty_nonneg (s • A) (s • b) (natCastVec x)])))
  have hF_int : ∀ s : ℝ, Integrable (F s) Measure.count := fun s ↦ by
    have hnn : Summable (fun x ↦ ‖F s x‖₊) :=
      NNReal.summable_coe.mp (by simpa only [coe_nnNorm] using (hF_sum s).norm)
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_count]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn)
  have hbound_int : Integrable (geomPMF q) Measure.count := by
    have hnn : Summable (fun x ↦ ‖geomPMF q x‖₊) :=
      NNReal.summable_coe.mp
        (by simpa only [coe_nnNorm] using (summable_geomPMF hq0 hq1).norm)
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_count]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn)
  have hF_eq : (fun s : ℝ ↦ ∑' x, F s x) = fun s : ℝ ↦ ∫ x, F s x ∂Measure.count := by
    ext s
    exact (hint_eq (F s) (hF_sum s)).symm
  have hG_eq : ∑' x, G x = ∫ x, G x ∂Measure.count :=
    (hint_eq G ((summable_geomPMF hq0 hq1).indicator _)).symm
  rw [hF_eq, hG_eq]
  refine tendsto_integral_filter_of_dominated_convergence (geomPMF q)
    (.of_forall fun s ↦ (hF_int s).aestronglyMeasurable)
    (.of_forall fun s ↦ .of_forall fun x ↦ ?_) hbound_int (.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x))]
    exact mul_le_of_le_one_left (geomPMF_nonneg hq0 (fun j ↦ (hq1 j).le) x)
      (Real.exp_le_one_iff.mpr (by nlinarith [quadPenalty_nonneg (s • A) (s • b) (natCastVec x)]))
  · by_cases hx : x ∈ polyhedronIntPoints A b
    · have hmem : natCastVec x ∈ polyhedron A b := hx
      have hpen0 : quadPenalty A b (natCastVec x) = 0 :=
        (quadPenalty_eq_zero_iff A b (fun j ↦ Nat.cast_nonneg (x j))).mpr hmem
      have hconst : ∀ s : ℝ, F s x = G x := fun s ↦ by
        simp [F, G, hx, quadPenalty_smul, hpen0]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · have hnotmem : natCastVec x ∉ polyhedron A b := hx
      have hpen_pos : 0 < quadPenalty A b (natCastVec x) :=
        (quadPenalty_pos_iff A b (fun j ↦ Nat.cast_nonneg (x j))).mpr hnotmem
      have harg : Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) * (s ^ 2 * quadPenalty A b (natCastVec x)))
          atTop atBot := by
        have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num)
        have hpos : Tendsto (fun s : ℝ ↦ s ^ 2 * ((1 / 2 : ℝ) * quadPenalty A b (natCastVec x)))
            atTop atTop :=
          hsq.atTop_mul_const (by positivity)
        have hneg : Tendsto (fun s : ℝ ↦ -(s ^ 2 * ((1 / 2 : ℝ) * quadPenalty A b (natCastVec x))))
            atTop atBot :=
          tendsto_neg_atTop_atBot.comp hpos
        refine hneg.congr fun s ↦ ?_
        ring
      have hexp0 :
          Tendsto (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadPenalty (s • A) (s • b) (natCastVec x)))
            atTop (𝓝 0) := by
        simp_rw [quadPenalty_smul]
        exact Real.tendsto_exp_atBot.comp harg
      have hGx : G x = 0 := indicator_of_notMem hx _
      rw [hGx, ← zero_mul (geomPMF q x)]
      exact hexp0.mul_const (geomPMF q x)

end Papers.arxiv_2606_23556
