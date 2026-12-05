module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
public import PaperLib.Combinatorics.Analytic.SaddlePoint
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Definitions for Lattice Points in High-Dimensional $\ell^q$ Balls

Canonical geometric definitions of the $\ell^q$ spheres $n^{1/q} S^q(d)$ and closed balls
$n^{1/q} B^q(d)$ in `PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)`, integer lattice point sets and
counts, the discrete Hardy–Littlewood averaging operator $\mathcal{M}_t^G$, the univariate
generating series $h_q$ and its holomorphic evaluation, and the uniform two-sided asymptotic
equivalence relation $\Gamma \approx \Delta$.

## Main declarations

- `Papers.arxiv_2608_28249.intLatticePoint`: canonical embedding of `Fin d → ℤ` into `PiLp`.
- `Papers.arxiv_2608_28249.lqSphere`, `Papers.arxiv_2608_28249.lqBall`: geometric $\ell^q$
  sphere and closed ball of radius $n^{1/q}$ in $\mathbb{R}^d$.
- `Papers.arxiv_2608_28249.lqSphereLattice`, `Papers.arxiv_2608_28249.lqBallLattice`,
  `Papers.arxiv_2608_28249.lqSphereCount`, `Papers.arxiv_2608_28249.lqBallCount`: finite sets
  and cardinalities of integer lattice points in $n^{1/q} S^q$ and $n^{1/q} B^q$.
- `Papers.arxiv_2608_28249.dilationLatticeSet`, `Papers.arxiv_2608_28249.discreteAverageSet`,
  `Papers.arxiv_2608_28249.discreteAverageOp`: dilation lattice sets and the discrete
  Hardy–Littlewood averaging operator $\mathcal{M}_t^G$.
- `Papers.arxiv_2608_28249.approxEquiv`: two-sided uniform asymptotic equivalence
  $\Gamma \approx \Delta$.
- `Papers.arxiv_2608_28249.hqSeries`, `Papers.arxiv_2608_28249.hq`: formal generating series
  and holomorphic evaluation $h_q(z) = \sum_{k \in \mathbb{Z}} z^{|k|^q}$ on the open unit disk.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249v1`):
- Section 1 (Notation, lines 134–190): `lqSphere`, `lqBall`, `lqSphereCount`,
  `lqBallCount`, `discreteAverageSet`, `discreteAverageOp`, `approxEquiv`.
- Section 2 (Definition 2.1, lines 200–206): `hqSeries`, `hq`.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators ENNReal Pointwise PowerSeries

namespace Papers.arxiv_2608_28249

/-! ### 1. Geometric $\ell^q$ Spheres, Balls, and Integer Lattice Point Counts -/

section LatticeBalls

/-- Canonical embedding of an integer lattice point `z : Fin d → ℤ` into the $\ell^q$-normed
space `PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def intLatticePoint (d q : ℕ) (z : Fin d → ℤ) :
    PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ) :=
  WithLp.toLp (q : ℝ≥0∞) (fun k ↦ (z k : ℝ))

/-- Definitional unfolding of `intLatticePoint`. -/
theorem intLatticePoint_def (d q : ℕ) (z : Fin d → ℤ) :
    intLatticePoint d q z = WithLp.toLp (q : ℝ≥0∞) (fun k ↦ (z k : ℝ)) := by
  rfl

/-- Coordinate evaluation of `intLatticePoint`. -/
@[simp, grind =]
theorem intLatticePoint_apply (d q : ℕ) (z : Fin d → ℤ) (k : Fin d) :
    intLatticePoint d q z k = (z k : ℝ) := by
  rfl

/-- Injectivity of `intLatticePoint d q`. -/
theorem intLatticePoint_injective (d q : ℕ) :
    Function.Injective (intLatticePoint d q) := by
  intro x y h
  ext k
  exact Int.cast_injective (congrFun (congrArg WithLp.ofLp h) k)

/-- The $\ell^q$ sphere $n^{1/q} S^q(d) = \{x \in \mathbb{R}^d : \sum_{k=1}^d |x_k|^q = n\}$ in
`PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def lqSphere (d q n : ℕ) : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)) :=
  {x | ∑ k : Fin d, |x k| ^ (q : ℝ) = (n : ℝ)}

/-- Definitional unfolding of `lqSphere`. -/
theorem lqSphere_def (d q n : ℕ) :
    lqSphere d q n = {x : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ) |
      ∑ k : Fin d, |x k| ^ (q : ℝ) = (n : ℝ)} := by
  rfl

/-- The closed $\ell^q$ ball
$n^{1/q} B^q(d) = \{x \in \mathbb{R}^d : \sum_{k=1}^d |x_k|^q \le n\}$ in
`PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def lqBall (d q n : ℕ) : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)) :=
  {x | ∑ k : Fin d, |x k| ^ (q : ℝ) ≤ (n : ℝ)}

/-- Definitional unfolding of `lqBall`. -/
theorem lqBall_def (d q n : ℕ) :
    lqBall d q n = {x : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ) |
      ∑ k : Fin d, |x k| ^ (q : ℝ) ≤ (n : ℝ)} := by
  rfl

/-- Membership characterization for `lqSphere d q n`. -/
@[simp, grind =]
theorem mem_lqSphere_iff {d q n : ℕ} {x : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)} :
    x ∈ lqSphere d q n ↔ ∑ k : Fin d, |x k| ^ (q : ℝ) = (n : ℝ) :=
  Iff.rfl

/-- Membership characterization for `lqBall d q n`. -/
@[simp, grind =]
theorem mem_lqBall_iff {d q n : ℕ} {x : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)} :
    x ∈ lqBall d q n ↔ ∑ k : Fin d, |x k| ^ (q : ℝ) ≤ (n : ℝ) :=
  Iff.rfl

private lemma piLp_norm_eq_rpow {d q : ℕ} (hq : 1 ≤ q)
    (x : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)) :
    ‖x‖ = (∑ k : Fin d, |x k| ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have htoReal : ((q : ℝ≥0∞)).toReal = (q : ℝ) := by simp
  have hp_pos : 0 < ((q : ℝ≥0∞)).toReal := by rw [htoReal]; exact hq0
  rw [PiLp.norm_eq_sum hp_pos, htoReal]
  simp [Real.norm_eq_abs]

/-- Agreement of `lqSphere d q n` with the `PiLp` metric sphere of radius `n ^ (1 / q)`
whenever `1 ≤ q`. -/
theorem lqSphere_eq_metric_sphere {d q n : ℕ} (hq : 1 ≤ q) [Fact (1 ≤ (q : ℝ≥0∞))] :
    lqSphere d q n = Metric.sphere (0 : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))
      ((n : ℝ) ^ (1 / (q : ℝ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have h1q : (1 / (q : ℝ)) ≠ 0 := (div_pos one_pos hq0).ne'
  ext x
  rw [mem_lqSphere_iff, Metric.mem_sphere, dist_zero_right, piLp_norm_eq_rpow hq]
  have hsum_nonneg : 0 ≤ ∑ k : Fin d, |x k| ^ (q : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  exact (Real.rpow_left_inj hsum_nonneg (Nat.cast_nonneg n) h1q).symm

/-- Agreement of `lqBall d q n` with the `PiLp` closed metric ball of radius `n ^ (1 / q)`
whenever `1 ≤ q`. -/
theorem lqBall_eq_metric_closedBall {d q n : ℕ} (hq : 1 ≤ q) [Fact (1 ≤ (q : ℝ≥0∞))] :
    lqBall d q n = Metric.closedBall (0 : PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))
      ((n : ℝ) ^ (1 / (q : ℝ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have h1q : 0 < 1 / (q : ℝ) := div_pos one_pos hq0
  ext x
  rw [mem_lqBall_iff, Metric.mem_closedBall, dist_zero_right, piLp_norm_eq_rpow hq]
  have hsum_nonneg : 0 ≤ ∑ k : Fin d, |x k| ^ (q : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  exact (Real.rpow_le_rpow_iff hsum_nonneg (Nat.cast_nonneg n) h1q).symm

private lemma int_abs_rpow_natCast (q : ℕ) (m : ℤ) :
    |(m : ℝ)| ^ (q : ℝ) = ((m.natAbs ^ q : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_pow]

/-- Finite set of integer coordinates in the $\ell^q$ ball $n^{1/q} B^q(d)$. -/
def lqBallLattice (d q n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun z ↦
    ∑ k : Fin d, (z k).natAbs ^ q ≤ n

/-- Definitional unfolding of `lqBallLattice`. -/
theorem lqBallLattice_def (d q n : ℕ) :
    lqBallLattice d q n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun z ↦
        ∑ k : Fin d, (z k).natAbs ^ q ≤ n := by
  rfl

/-- Finite set of integer coordinates on the $\ell^q$ sphere $n^{1/q} S^q(d)$. -/
def lqSphereLattice (d q n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun z ↦
    ∑ k : Fin d, (z k).natAbs ^ q = n

/-- Definitional unfolding of `lqSphereLattice`. -/
theorem lqSphereLattice_def (d q n : ℕ) :
    lqSphereLattice d q n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun z ↦
        ∑ k : Fin d, (z k).natAbs ^ q = n := by
  rfl

private lemma natAbs_le_of_sum_pow_le {d q n : ℕ} (hq : 1 ≤ q) {z : Fin d → ℤ}
    (hz : ∑ k : Fin d, (z k).natAbs ^ q ≤ n) (k : Fin d) :
    (z k).natAbs ≤ n := by
  have hk_le_pow : (z k).natAbs ≤ (z k).natAbs ^ q := by
    rcases Nat.eq_zero_or_pos (z k).natAbs with h0 | hpos
    · simp [h0]
    · exact Nat.le_self_pow (by omega) _
  have hpow_le_sum : (z k).natAbs ^ q ≤ ∑ j : Fin d, (z j).natAbs ^ q :=
    Finset.single_le_sum (f := fun j : Fin d ↦ (z j).natAbs ^ q)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  exact hk_le_pow.trans (hpow_le_sum.trans hz)

/-- Membership in `lqBallLattice d q n` for `1 ≤ q`. -/
@[simp, grind =]
theorem mem_lqBallLattice_iff {d q n : ℕ} (hq : 1 ≤ q) {z : Fin d → ℤ} :
    z ∈ lqBallLattice d q n ↔ ∑ k : Fin d, (z k).natAbs ^ q ≤ n := by
  rw [lqBallLattice_def, Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro hz k
  have hnat : (z k).natAbs ≤ n := natAbs_le_of_sum_pow_le hq hz k
  have habs : |z k| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs (z k)]
    exact Int.ofNat_le.mpr hnat
  exact Finset.mem_Icc.mpr (abs_le.mp habs)

/-- Membership in `lqSphereLattice d q n` for `1 ≤ q`. -/
@[simp, grind =]
theorem mem_lqSphereLattice_iff {d q n : ℕ} (hq : 1 ≤ q) {z : Fin d → ℤ} :
    z ∈ lqSphereLattice d q n ↔ ∑ k : Fin d, (z k).natAbs ^ q = n := by
  rw [lqSphereLattice_def, Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro hz k
  have hnat : (z k).natAbs ≤ n := natAbs_le_of_sum_pow_le hq hz.le k
  have habs : |z k| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs (z k)]
    exact Int.ofNat_le.mpr hnat
  exact Finset.mem_Icc.mpr (abs_le.mp habs)

/-- Geometric membership equivalence for `lqBallLattice`: for `1 ≤ q`, `z ∈ lqBallLattice d q n`
iff `intLatticePoint d q z ∈ lqBall d q n`. -/
theorem intLatticePoint_mem_lqBall_iff {d q n : ℕ} (hq : 1 ≤ q) {z : Fin d → ℤ} :
    intLatticePoint d q z ∈ lqBall d q n ↔ z ∈ lqBallLattice d q n := by
  rw [mem_lqBall_iff, mem_lqBallLattice_iff hq]
  simp only [intLatticePoint_apply, int_abs_rpow_natCast]
  exact_mod_cast Iff.rfl

/-- Geometric membership equivalence for `lqSphereLattice`: for `1 ≤ q`,
`z ∈ lqSphereLattice d q n` iff `intLatticePoint d q z ∈ lqSphere d q n`. -/
theorem intLatticePoint_mem_lqSphere_iff {d q n : ℕ} (hq : 1 ≤ q) {z : Fin d → ℤ} :
    intLatticePoint d q z ∈ lqSphere d q n ↔ z ∈ lqSphereLattice d q n := by
  rw [mem_lqSphere_iff, mem_lqSphereLattice_iff hq]
  simp only [intLatticePoint_apply, int_abs_rpow_natCast]
  exact_mod_cast Iff.rfl

/-- Number of integer lattice points in the $\ell^q$ ball $n^{1/q} B^q(d)$, denoted
$|n^{1/q} B^q|$ in the paper. -/
def lqBallCount (d q n : ℕ) : ℕ :=
  (lqBallLattice d q n).card

/-- Definitional unfolding of `lqBallCount`. -/
theorem lqBallCount_def (d q n : ℕ) :
    lqBallCount d q n = (lqBallLattice d q n).card := by
  rfl

/-- Number of integer lattice points on the $\ell^q$ sphere $n^{1/q} S^q(d)$, denoted
$|n^{1/q} S^q|$ in the paper. -/
def lqSphereCount (d q n : ℕ) : ℕ :=
  (lqSphereLattice d q n).card

/-- Definitional unfolding of `lqSphereCount`. -/
theorem lqSphereCount_def (d q n : ℕ) :
    lqSphereCount d q n = (lqSphereLattice d q n).card := by
  rfl

/-- Geometric cardinality bridge: for `1 ≤ q`, `lqBallCount d q n` equals the `Set.ncard` of
integer lattice points lying in the `PiLp` ball `lqBall d q n`. -/
theorem lqBallCount_eq_ncard {d q n : ℕ} (hq : 1 ≤ q) :
    lqBallCount d q n = (lqBall d q n ∩ Set.range (intLatticePoint d q)).ncard := by
  have heq : (intLatticePoint d q '' (lqBallLattice d q n : Set (Fin d → ℤ))) =
      lqBall d q n ∩ Set.range (intLatticePoint d q) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(intLatticePoint_mem_lqBall_iff hq).mpr hz, z, rfl⟩
    · rintro ⟨hx, z, rfl⟩
      exact ⟨z, (intLatticePoint_mem_lqBall_iff hq).mp hx, rfl⟩
  rw [← heq, Set.ncard_image_of_injective _ (intLatticePoint_injective d q), Set.ncard_coe_finset,
    lqBallCount_def]

/-- Geometric cardinality bridge: for `1 ≤ q`, `lqSphereCount d q n` equals the `Set.ncard` of
integer lattice points lying on the `PiLp` sphere `lqSphere d q n`. -/
theorem lqSphereCount_eq_ncard {d q n : ℕ} (hq : 1 ≤ q) :
    lqSphereCount d q n = (lqSphere d q n ∩ Set.range (intLatticePoint d q)).ncard := by
  have heq : (intLatticePoint d q '' (lqSphereLattice d q n : Set (Fin d → ℤ))) =
      lqSphere d q n ∩ Set.range (intLatticePoint d q) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(intLatticePoint_mem_lqSphere_iff hq).mpr hz, z, rfl⟩
    · rintro ⟨hx, z, rfl⟩
      exact ⟨z, (intLatticePoint_mem_lqSphere_iff hq).mp hx, rfl⟩
  rw [← heq, Set.ncard_image_of_injective _ (intLatticePoint_injective d q), Set.ncard_coe_finset,
    lqSphereCount_def]

/-- Every lattice point on `lqSphereLattice d q n` lies in `lqBallLattice d q n`. -/
theorem lqSphereLattice_subset_lqBallLattice {d q n : ℕ} (hq : 1 ≤ q) :
    lqSphereLattice d q n ⊆ lqBallLattice d q n := by
  intro z hz
  rw [mem_lqBallLattice_iff hq]
  exact ((mem_lqSphereLattice_iff hq).mp hz).le

/-- Lattice count monotonicity: `lqSphereCount d q n ≤ lqBallCount d q n` for `1 ≤ q`. -/
theorem lqSphereCount_le_lqBallCount {d q n : ℕ} (hq : 1 ≤ q) :
    lqSphereCount d q n ≤ lqBallCount d q n :=
  Finset.card_le_card (lqSphereLattice_subset_lqBallLattice hq)

/-- Partition of `lqBallLattice d q n` into spheres `lqSphereLattice d q k` for `k ≤ n`. -/
theorem lqBallLattice_eq_biUnion_lqSphereLattice {d q n : ℕ} (hq : 1 ≤ q) :
    lqBallLattice d q n = (Finset.range (n + 1)).biUnion (lqSphereLattice d q) := by
  ext z
  simp only [mem_lqBallLattice_iff hq, Finset.mem_biUnion, Finset.mem_range,
    mem_lqSphereLattice_iff hq]
  constructor
  · intro hz
    exact ⟨∑ k : Fin d, (z k).natAbs ^ q, Nat.lt_succ_of_le hz, rfl⟩
  · rintro ⟨k, _, hsum⟩
    omega

/-- Sphere-sum identity for ball counts: for `1 ≤ q`,
`|n^{1/q} B^q| = ∑_{k=0}^n |k^{1/q} S^q|`. -/
theorem lqBallCount_eq_sum_lqSphereCount {d q n : ℕ} (hq : 1 ≤ q) :
    lqBallCount d q n = ∑ k ∈ Finset.range (n + 1), lqSphereCount d q k := by
  rw [lqBallCount_def, lqBallLattice_eq_biUnion_lqSphereLattice hq, Finset.card_biUnion]
  · simp only [lqSphereCount_def]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    have hi : ∑ k : Fin d, (z k).natAbs ^ q = i := (mem_lqSphereLattice_iff hq).mp hz1
    have hj : ∑ k : Fin d, (z k).natAbs ^ q = j := (mem_lqSphereLattice_iff hq).mp hz2
    exact hij (hi.symm.trans hj)

/-- Lattice count at radius `0` equals `1` for the $\ell^q$ sphere when `1 ≤ q`. -/
@[simp, grind =]
theorem lqSphereCount_zero {d q : ℕ} (hq : 1 ≤ q) : lqSphereCount d q 0 = 1 := by
  have heq : lqSphereLattice d q 0 = {0} := by
    ext z
    rw [mem_lqSphereLattice_iff hq, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      ext k
      have hk := h k (Finset.mem_univ k)
      have hpow0 : (z k).natAbs = 0 := by
        by_contra hnz
        have hpos : 0 < (z k).natAbs ^ q := pow_pos (Nat.pos_of_ne_zero hnz) q
        omega
      exact Int.natAbs_eq_zero.mp hpow0
    · rintro rfl k _
      simp [Nat.zero_pow (by omega : 0 < q)]
  rw [lqSphereCount_def, heq, Finset.card_singleton]

/-- Lattice count of `lqBallCount d q 0` equals `1` when `1 ≤ q`. -/
@[simp, grind =]
theorem lqBallCount_zero {d q : ℕ} (hq : 1 ≤ q) : lqBallCount d q 0 = 1 := by
  rw [lqBallCount_eq_sum_lqSphereCount hq, Finset.sum_range_one, lqSphereCount_zero hq]

/-- Positive count for the $\ell^q$ ball when `1 ≤ q`. -/
theorem lqBallCount_pos {d q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 0 < lqBallCount d q n := by
  have h0 : (0 : Fin d → ℤ) ∈ lqBallLattice d q n := by
    rw [mem_lqBallLattice_iff hq]
    simp [Nat.zero_pow (by omega : 0 < q)]
  exact Finset.card_pos.mpr ⟨0, h0⟩

end LatticeBalls

/-! ### 2. Discrete Hardy–Littlewood Averaging Operator and Asymptotic Equivalence -/

section DiscreteAveraging

/-- The set of integer lattice vectors lying in the dilation $tG$ of a subset
$G \subseteq \mathbb{R}^d$. -/
def dilationLatticeSet (d q : ℕ) (G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)))
    (t : ℝ) : Set (Fin d → ℤ) :=
  {y : Fin d → ℤ | intLatticePoint d q y ∈ t • G}

/-- Definitional unfolding of `dilationLatticeSet`. -/
theorem dilationLatticeSet_def (d q : ℕ) (G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ)))
    (t : ℝ) :
    dilationLatticeSet d q G t = {y : Fin d → ℤ | intLatticePoint d q y ∈ t • G} := by
  rfl

/-- Membership characterization for `dilationLatticeSet`. -/
@[simp, grind =]
theorem mem_dilationLatticeSet_iff {d q : ℕ}
    {G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))} {t : ℝ} {y : Fin d → ℤ} :
    y ∈ dilationLatticeSet d q G t ↔ intLatticePoint d q y ∈ t • G :=
  Iff.rfl

/-- The set $\mathbb{G} \subset [0, \infty)$ of nonnegative radii $t$ for which
$tG \cap \mathbb{Z}^d$ is nonempty. -/
def discreteAverageSet (d q : ℕ)
    (G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (dilationLatticeSet d q G t).Nonempty}

/-- Definitional unfolding of `discreteAverageSet`. -/
theorem discreteAverageSet_def (d q : ℕ)
    (G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))) :
    discreteAverageSet d q G = {t : ℝ | 0 ≤ t ∧ (dilationLatticeSet d q G t).Nonempty} := by
  rfl

/-- The discrete Hardy–Littlewood averaging operator
$\mathcal{M}_t^G f(x) = \frac{1}{|tG \cap \mathbb{Z}^d|} \sum_{y \in tG \cap \mathbb{Z}^d} f(x - y)$
for $x \in \mathbb{Z}^d$. When $|tG \cap \mathbb{Z}^d| = 0$ (e.g. $t \notin \mathbb{G}$) or the sum
does not converge, Lean's totalized values default to `0`. -/
noncomputable def discreteAverageOp (d q : ℕ)
    (G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))) (t : ℝ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ℝ :=
  ((dilationLatticeSet d q G t).ncard : ℝ)⁻¹ * ∑' y : dilationLatticeSet d q G t, f (x - y.1)

/-- Definitional unfolding of `discreteAverageOp`. -/
theorem discreteAverageOp_def (d q : ℕ)
    (G : Set (PiLp (q : ℝ≥0∞) (fun _ : Fin d ↦ ℝ))) (t : ℝ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    discreteAverageOp d q G t f x =
      ((dilationLatticeSet d q G t).ncard : ℝ)⁻¹ *
        ∑' y : dilationLatticeSet d q G t, f (x - y.1) := by
  rfl

private lemma smul_unitBall_eq_lqBall {d q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ((n : ℝ) ^ (1 / (q : ℝ))) • lqBall d q 1 = lqBall d q n := by
  have hr : 0 < (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
  have hrq : ((n : ℝ) ^ (1 / (q : ℝ))) ^ (q : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel (by positivity : (q : ℝ) ≠ 0),
      Real.rpow_one]
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_lqBall_iff, mem_lqBall_iff]
  have hsum : ∑ k : Fin d, |((((n : ℝ) ^ (1 / (q : ℝ)))⁻¹ • x) k)| ^ (q : ℝ) =
      (n : ℝ)⁻¹ * ∑ k : Fin d, |x k| ^ (q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |((n : ℝ) ^ (1 / (q : ℝ)))⁻¹ * x k| ^ (q : ℝ) = _
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_pos (inv_pos.mpr hr), Real.inv_rpow hr.le, hrq]
  rw [hsum, Nat.cast_one, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n), mul_one]

/-- When $t = n^{1/q}$ with $1 \le n$ and $1 \le q$, the dilation lattice set of the unit ball
$B^q$ equals `lqBallLattice d q n`. -/
theorem dilationLatticeSet_lqBall_one {d q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    dilationLatticeSet d q (lqBall d q 1) ((n : ℝ) ^ (1 / (q : ℝ))) =
      (lqBallLattice d q n : Set (Fin d → ℤ)) := by
  ext y
  rw [mem_dilationLatticeSet_iff, smul_unitBall_eq_lqBall hq hn, Finset.mem_coe]
  exact intLatticePoint_mem_lqBall_iff hq

/-- On the dilated unit ball $n^{1/q} B^q$ ($1 \le n$, $1 \le q$), `discreteAverageOp` reduces to
the finite average over `lqBallLattice d q n`. -/
theorem discreteAverageOp_lqBall_one {d q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    discreteAverageOp d q (lqBall d q 1) ((n : ℝ) ^ (1 / (q : ℝ))) f x =
      (lqBallCount d q n : ℝ)⁻¹ * ∑ y ∈ lqBallLattice d q n, f (x - y) := by
  rw [discreteAverageOp_def, dilationLatticeSet_lqBall_one hq hn, Set.ncard_coe_finset,
    lqBallCount_def]
  congr 1
  have hs : HasSum (fun y : (lqBallLattice d q n : Set (Fin d → ℤ)) ↦ f (x - y.1))
      (∑ y ∈ lqBallLattice d q n, f (x - y)) := by
    convert hasSum_fintype (fun y : (lqBallLattice d q n) ↦ f (x - y.1))
    exact (Finset.sum_coe_sort (lqBallLattice d q n) fun y ↦ f (x - y)).symm
  exact hs.tsum_eq

/-- Uniform two-sided asymptotic equivalence $\Gamma \approx \Delta$ on a predicate `P`:
there exists a uniform constant `C ≥ 1` such that `C⁻¹ * Γ a ≤ Δ a ≤ C * Γ a` whenever `P a`. -/
def approxEquiv {α : Type*} (P : α → Prop) (Γ Δ : α → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ a, P a → C⁻¹ * Γ a ≤ Δ a ∧ Δ a ≤ C * Γ a

/-- Definitional unfolding of `approxEquiv`. -/
theorem approxEquiv_def {α : Type*} (P : α → Prop) (Γ Δ : α → ℝ) :
    approxEquiv P Γ Δ ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ a, P a → C⁻¹ * Γ a ≤ Δ a ∧ Δ a ≤ C * Γ a :=
  Iff.rfl

/-- Reflexivity of `approxEquiv`. -/
theorem approxEquiv_refl {α : Type*} (P : α → Prop) (Γ : α → ℝ) :
    approxEquiv P Γ Γ :=
  ⟨1, le_rfl, fun a _ ↦ by simp⟩

/-- Symmetry of `approxEquiv`. -/
theorem approxEquiv_symm {α : Type*} {P : α → Prop} {Γ Δ : α → ℝ}
    (h : approxEquiv P Γ Δ) : approxEquiv P Δ Γ := by
  obtain ⟨C, hC, hbd⟩ := h
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd a ha
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ hC0]
    linarith
  · calc
      Γ a = C * (C⁻¹ * Γ a) := by field_simp
      _ ≤ C * Δ a := mul_le_mul_of_nonneg_left h1 hC0.le

/-- Transitivity of `approxEquiv`. -/
theorem approxEquiv_trans {α : Type*} {P : α → Prop} {Γ₁ Γ₂ Γ₃ : α → ℝ}
    (h₁₂ : approxEquiv P Γ₁ Γ₂) (h₂₃ : approxEquiv P Γ₂ Γ₃) : approxEquiv P Γ₁ Γ₃ := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := h₁₂
  obtain ⟨C₂, hC₂, hbd₂⟩ := h₂₃
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₁ * C₂, ?_, fun a ha ↦ ?_⟩
  · nlinarith
  · obtain ⟨h1, h2⟩ := hbd₁ a ha
    obtain ⟨h3, h4⟩ := hbd₂ a ha
    refine ⟨?_, ?_⟩
    · calc
        (C₁ * C₂)⁻¹ * Γ₁ a = C₂⁻¹ * (C₁⁻¹ * Γ₁ a) := by ring
        _ ≤ C₂⁻¹ * Γ₂ a := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC₂0.le)
        _ ≤ Γ₃ a := h3
    · calc
        Γ₃ a ≤ C₂ * Γ₂ a := h4
        _ ≤ C₂ * (C₁ * Γ₁ a) := mul_le_mul_of_nonneg_left h2 hC₂0.le
        _ = (C₁ * C₂) * Γ₁ a := by ring

end DiscreteAveraging

/-! ### 3. The Univariate Generating Series $h_q$ -/

section GeneratingSeries

/-- The coefficient of $z^n$ in $h_q(z) = 1 + 2 \sum_{k=1}^\infty z^{k^q}$. -/
def hqCoeff (q n : ℕ) : ℝ :=
  if n = 0 then 1
  else if ((Finset.Icc 1 n).filter fun k ↦ k ^ q = n).Nonempty then 2 else 0

/-- Definitional unfolding of `hqCoeff`. -/
theorem hqCoeff_def (q n : ℕ) :
    hqCoeff q n =
      if n = 0 then 1
      else if ((Finset.Icc 1 n).filter fun k ↦ k ^ q = n).Nonempty then 2 else 0 := by
  rfl

/-- Constant coefficient `hqCoeff q 0 = 1`. -/
@[simp, grind =]
theorem hqCoeff_zero (q : ℕ) : hqCoeff q 0 = 1 := by simp [hqCoeff_def]

/-- Evaluation of `hqCoeff q (k ^ q)` for `1 ≤ q`. -/
theorem hqCoeff_pow (q k : ℕ) (hq : 1 ≤ q) :
    hqCoeff q (k ^ q) = if k = 0 then 1 else 2 := by
  have hq0 : 0 < q := by omega
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Nat.zero_pow hq0]
  · have hpow0 : k ^ q ≠ 0 := pow_ne_zero q hk
    have hkle : k ≤ k ^ q := Nat.le_self_pow (by omega : q ≠ 0) k
    have hmem : k ∈ (Finset.Icc 1 (k ^ q)).filter fun j ↦ j ^ q = k ^ q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk, hkle⟩, rfl⟩
    rw [hqCoeff_def]
    split_ifs with h1 h2
    · exact absurd h1 hpow0
    · simp
    · exact absurd ⟨k, hmem⟩ h2

/-- Vanishing of `hqCoeff q n` when `n` is not of the form `k ^ q` (`1 ≤ q`). -/
theorem hqCoeff_eq_zero_of_not_pow {q n : ℕ} (hq : 1 ≤ q)
    (h : ¬∃ k : ℕ, k ^ q = n) : hqCoeff q n = 0 := by
  have hq0 : 0 < q := by omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h ⟨0, Nat.zero_pow hq0⟩
  have hne : ¬((Finset.Icc 1 n).filter fun k ↦ k ^ q = n).Nonempty := by
    rintro ⟨k, hk⟩
    rw [Finset.mem_filter] at hk
    exact h ⟨k, hk.2⟩
  rw [hqCoeff_def]
  split_ifs <;> simp_all

/-- Bounds `0 ≤ hqCoeff q n` for every `q, n : ℕ`. -/
theorem hqCoeff_nonneg (q n : ℕ) : 0 ≤ hqCoeff q n := by
  rw [hqCoeff_def]
  split_ifs <;> norm_num

/-- Upper bound `hqCoeff q n ≤ 2`. -/
theorem hqCoeff_le_two (q n : ℕ) : hqCoeff q n ≤ 2 := by
  rw [hqCoeff_def]
  split_ifs <;> norm_num

/-- Formal generating series
$h_q(X) = 1 + 2 \sum_{k=1}^\infty X^{k^q} \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def hqSeries (q : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk (hqCoeff q)

/-- Definitional unfolding of `hqSeries`. -/
theorem hqSeries_def (q : ℕ) : hqSeries q = PowerSeries.mk (hqCoeff q) := by
  rfl

/-- Coefficient extraction for `hqSeries`. -/
@[simp, grind =]
theorem coeff_hqSeries (q n : ℕ) : PowerSeries.coeff n (hqSeries q) = hqCoeff q n := by
  rw [hqSeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `hqSeries q` is `1`. -/
@[simp, grind =]
theorem constantCoeff_hqSeries (q : ℕ) : PowerSeries.constantCoeff (hqSeries q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hqSeries, hqCoeff_zero]

/-- Evaluation `hqCoeff q 1 = 2` whenever `1 ≤ q`. -/
@[simp, grind =]
theorem hqCoeff_one {q : ℕ} (hq : 1 ≤ q) : hqCoeff q 1 = 2 := by
  have h1 : hqCoeff q 1 = hqCoeff q (1 ^ q) := by simp
  rw [h1, hqCoeff_pow q 1 hq]
  simp

/-- Linear coefficient of `hqSeries q` is `2` whenever `1 ≤ q`. -/
theorem coeff_one_hqSeries {q : ℕ} (hq : 1 ≤ q) :
    PowerSeries.coeff 1 (hqSeries q) = 2 := by
  rw [coeff_hqSeries, hqCoeff_one hq]

/-- `hqSeries q` has nonnegative coefficients for every `q`. -/
instance instHasNonnegCoeffsHqSeries (q : ℕ) : PowerSeries.HasNonnegCoeffs (hqSeries q) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr (hqCoeff_nonneg q)

/-- `hqSeries q` has at least two positive coefficients whenever `1 ≤ q`. -/
theorem hasTwoPosCoeffs_hqSeries {q : ℕ} (hq : 1 ≤ q) :
    PowerSeries.HasTwoPosCoeffs (hqSeries q) := by
  rw [PowerSeries.hasTwoPosCoeffs_iff]
  refine ⟨inferInstance, 0, 1, Nat.zero_ne_one, ?_, ?_⟩
  · simp
  · simp [coeff_one_hqSeries hq]

/-- `hqSeries q` converges on the open unit disk `R₀ = 1`. -/
theorem hqSeries_onOpenDisc (q : ℕ) : (hqSeries q).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hr1
  rw [PowerSeries.isRestricted_iff']
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr0])).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ by positivity) (fun n ↦ ?_)
  rw [coeff_hqSeries, Real.norm_of_nonneg (hqCoeff_nonneg q n)]
  exact mul_le_mul_of_nonneg_right (hqCoeff_le_two q n) (pow_nonneg hr0.le n)

/-- The radius of convergence of `hqSeries q` is at least `1`. -/
theorem one_le_radius_hqSeries (q : ℕ) : 1 ≤ (hqSeries q).radius := by
  rw [← ENNReal.ofReal_one]
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by
    rw [ENNReal.ofReal_one, ENNReal.coe_lt_one_iff] at hr
    exact hr
  simpa [Real.eNorm_eq_ofReal (NNReal.coe_nonneg r)] using PowerSeries.le_radius_of_isRestricted
    ((hqSeries_onOpenDisc q).isRestricted (r := (r : ℝ))
      (by rw [abs_of_nonneg (NNReal.coe_nonneg r)]; exact hr1))

/-- The univariate generating function $h_q : \mathbb{C} \to \mathbb{C}$ given by evaluating
`hqSeries q` via `PowerSeries.evalAt` (convergent on the open unit disk `|z| < 1`). -/
noncomputable def hq (q : ℕ) (z : ℂ) : ℂ :=
  (hqSeries q).evalAt z

/-- Definitional unfolding of `hq`. -/
theorem hq_def (q : ℕ) (z : ℂ) : hq q z = (hqSeries q).evalAt z := by
  rfl

/-- Evaluation at zero: `hq q 0 = 1`. -/
@[simp, grind =]
theorem hq_zero (q : ℕ) : hq q 0 = 1 := by
  rw [hq_def, PowerSeries.evalAt_at_zero, constantCoeff_hqSeries, Complex.coe_algebraMap,
    Complex.ofReal_one]

/-- Real evaluation compatibility: `hq q (r : ℂ) = ((hqSeries q).evalAt r : ℂ)`. -/
@[simp, grind =]
theorem hq_ofReal (q : ℕ) (r : ℝ) : hq q (r : ℂ) = ((hqSeries q).evalAt r : ℂ) := by
  rw [hq_def, PowerSeries.evalAt_complex_ofReal]

/-- On the open unit disk `‖z‖ < 1`, `(hq q z)` equals the evaluation of the complexified series. -/
theorem hq_eq_map_evalAt (q : ℕ) (z : ℂ) :
    hq q z = ((hqSeries q).map (algebraMap ℝ ℂ)).evalAt z := by
  rw [hq_def, PowerSeries.evalAt_map_algebraMap]

/-- `hq q` is complex-analytic on the open unit disk `Metric.ball 0 1`. -/
theorem hq_analyticOnNhd (q : ℕ) : AnalyticOnNhd ℂ (hq q) (Metric.ball (0 : ℂ) 1) := by
  have hfps : HasFPowerSeriesOnBall (hq q)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        ((PowerSeries.coeff n (hqSeries q) : ℝ) : ℂ)) 0 (ENNReal.ofReal 1) := by
    convert PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc one_pos
      (hqSeries_onOpenDisc q).map_ofReal using 1
    · ext z; exact hq_eq_map_evalAt q z
    · simp
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal 1) := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact hz
  exact hfps.analyticAt_of_mem hz'

/-- Termwise complex differentiation of `f.evalAt` on an open disk for any `f : ℝ⟦X⟧`. -/
theorem hasDerivAt_evalAt_complex {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    {z : ℂ} (hz : ‖z‖ < R₀) :
    HasDerivAt (fun w : ℂ ↦ f.evalAt w) ((PowerSeries.derivative f).evalAt z) z := by
  obtain ⟨s, hzs, hsR⟩ := exists_between hz
  have hs0 : 0 < s := (norm_nonneg z).trans_lt hzs
  let t : Set ℂ := Metric.ball 0 s
  have ht_open : IsOpen t := Metric.isOpen_ball
  have ht_pre : IsPreconnected t := (convex_ball (0 : ℂ) s).isPreconnected
  have hz_mem : z ∈ t := by rwa [Metric.mem_ball, dist_zero_right]
  let g : ℕ → ℂ → ℂ := fun n w ↦ ((PowerSeries.coeff n f : ℝ) : ℂ) * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦ ((PowerSeries.coeff n f : ℝ) : ℂ) * ((n : ℂ) * w ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ ‖PowerSeries.coeff n f‖ * ((n : ℝ) * s ^ (n - 1))
  have hs_abs : |s| < R₀ := by rwa [abs_of_pos hs0]
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hdf := hf.derivative.summable_norm_coeff_mul_pow hs_abs
    refine hdf.congr fun n ↦ ?_
    simp only [u, PowerSeries.coeff_derivative, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [norm_mul, show ‖(n : ℝ) + 1‖ = (n : ℝ) + 1 from Real.norm_of_nonneg (by positivity)]
    ring
  have hg_deriv : ∀ n, ∀ w ∈ t, HasDerivAt (g n) (g' n w) w := fun n w _ ↦
    (hasDerivAt_pow n w).const_mul ((PowerSeries.coeff n f : ℝ) : ℂ)
  have hg'_le : ∀ n, ∀ w ∈ t, ‖g' n w‖ ≤ u n := by
    intro n w hw
    have hw_le : ‖w‖ ≤ s := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw.le
    simp only [g', u, norm_mul, norm_pow, Complex.norm_real, RCLike.norm_natCast]
    gcongr
  have hg0 : Summable (fun n ↦ g n z) := by
    simpa only [g, Algebra.smul_def, Complex.coe_algebraMap] using (hf.hasSum_evalAt hz).summable
  have htsum := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_pre hg_deriv hg'_le hz_mem hg0
    hz_mem
  have heq_f : (fun w : ℂ ↦ ∑' n : ℕ, g n w) = fun w : ℂ ↦ f.evalAt w := by
    ext w
    simp [PowerSeries.evalAt_def, g, Algebra.smul_def, Complex.coe_algebraMap]
  have heq_df : (∑' n : ℕ, g' n z) = (PowerSeries.derivative f).evalAt z := by
    have hsum_g' : Summable (fun n ↦ g' n z) := .of_norm_bounded hu fun n ↦ hg'_le n z hz_mem
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    rw [PowerSeries.evalAt_def]
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_derivative, Algebra.smul_def, Complex.coe_algebraMap]
    push_cast
    ring
  rwa [heq_f, heq_df] at htsum

/-- For `‖z‖ < 1`, `hq q` has complex derivative `(d⁄dX (hqSeries q)).evalAt z` at `z`. -/
theorem hasDerivAt_hq (q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (hq q) ((PowerSeries.derivative (hqSeries q)).evalAt z) z := by
  have heq : hq q = fun w ↦ (hqSeries q).evalAt w := funext (hq_def q)
  rw [heq]
  exact hasDerivAt_evalAt_complex (hqSeries_onOpenDisc q) hz

private lemma pow_injOn_nat {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (fun k : ℕ ↦ k ^ q) :=
  fun _ _ hab ↦ Nat.pow_left_injective (by omega : q ≠ 0) hab

/-- `HasSum` over `k : ℕ` for `hq q z = ∑_{k=0}^∞ c_k z^{k^q}` where `c_0 = 1`, `c_k = 2`
(`k ≥ 1`). -/
theorem hasSum_hq_nat {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 2) * z ^ (k ^ q)) (hq q z) := by
  have hsum : HasSum (fun n : ℕ ↦ (hqCoeff q n : ℂ) * z ^ n) (hq q z) := by
    have hs := (hqSeries_onOpenDisc q).hasSum_evalAt hz
    refine hs.congr_fun fun n ↦ ?_
    rw [coeff_hqSeries, Algebra.smul_def, Complex.coe_algebraMap]
  have hpull : HasSum (fun k : ℕ ↦ (hqCoeff q (k ^ q) : ℂ) * z ^ (k ^ q)) (hq q z) := by
    refine ((pow_injOn_nat hq1).hasSum_iff fun n hn ↦ ?_).mpr hsum
    have h0 : hqCoeff q n = 0 := hqCoeff_eq_zero_of_not_pow hq1 (by simpa using hn)
    simp [h0]
  refine hpull.congr_fun fun k ↦ ?_
  rw [hqCoeff_pow q k hq1]
  split_ifs <;> simp

private lemma hasSum_hq_tail {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ ((k + 1) ^ q)) ((hq q z - 1) / 2) := by
  have hnat := hasSum_hq_nat hq1 hz
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hnat
  have h0 : (0 : ℕ) ^ q = 0 := Nat.zero_pow (by omega : 0 < q)
  simp only [↓reduceIte, h0, pow_zero, mul_one] at hnat
  have h2 : HasSum (fun k : ℕ ↦ 2 * z ^ ((k + 1) ^ q)) (hq q z - 1) :=
    hnat.congr_fun fun k ↦ by simp
  have hmul := h2.mul_left (2⁻¹ : ℂ)
  have hmul' : HasSum (fun k : ℕ ↦ z ^ ((k + 1) ^ q)) (2⁻¹ * (hq q z - 1)) :=
    hmul.congr_fun fun k ↦ by ring
  rwa [show (2⁻¹ : ℂ) * (hq q z - 1) = (hq q z - 1) / 2 by ring] at hmul'

/-- `HasSum` over `k : ℤ` for `hq q z = ∑_{k ∈ ℤ} z^{|k|^q}` (`1 ≤ q`, `‖z‖ < 1`). -/
theorem hasSum_hq_int {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℤ ↦ z ^ (k.natAbs ^ q)) (hq q z) := by
  have hpos := hasSum_hq_tail hq1 hz
  have h0 : (0 : ℕ) ^ q = 0 := Nat.zero_pow (by omega : 0 < q)
  have hf1 : HasSum (fun k : ℕ ↦ z ^ ((k : ℤ).natAbs ^ q)) (1 + (hq q z - 1) / 2) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, Int.natAbs_zero, h0, pow_zero, add_sub_cancel_left]
    refine hpos.congr_fun fun k ↦ ?_
    rw [show ((k + 1 : ℕ) : ℤ).natAbs = k + 1 from Int.natAbs_natCast (k + 1)]
  have hf2 : HasSum (fun k : ℕ ↦ z ^ ((-((k : ℤ) + 1)).natAbs ^ q)) ((hq q z - 1) / 2) := by
    refine hpos.congr_fun fun k ↦ ?_
    have hna : (-((k : ℤ) + 1)).natAbs = k + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hna]
  have hall := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ z ^ (k.natAbs ^ q)) hf1 hf2
  rwa [show 1 + (hq q z - 1) / 2 + (hq q z - 1) / 2 = hq q z by ring] at hall

/-- Series identity `hq q z = 1 + 2 * ∑' k : ℕ, z ^ ((k + 1) ^ q)` for `1 ≤ q` and `‖z‖ < 1`. -/
theorem hq_eq_one_add_two_tsum {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    hq q z = 1 + 2 * ∑' k : ℕ, z ^ ((k + 1) ^ q) := by
  have hpos := hasSum_hq_tail hq1 hz
  rw [hpos.tsum_eq]
  ring

end GeneratingSeries

end Papers.arxiv_2608_28249
