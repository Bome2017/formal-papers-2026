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

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.FixedPoint.TrianglePerimeter
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries: Nadler, Petrov, Generalized Kannan Contractions, and Multivalued Periodicity

Formalization of Section 1 and the multivalued periodicity definitions of Section 2 of Sahin,
Aslantas, and Altun, *Petrov type extension for multivalued contraction mappings*
(`arXiv:2605.13358`).

## Main declarations

- `Papers.arxiv_2605_13358.nadler_fixed_point`: Nadler's multivalued fixed-point theorem via
  `Metric.IsMultivaluedContraction.exists_fixedPt`.
- `Papers.arxiv_2605_13358.petrov_fixed_point`: Petrov's fixed-point theorem for single-valued
  mappings contracting triangle perimeters via `IsTrianglePerimeterContraction.exists_isFixedPt`
  and `IsTrianglePerimeterContraction.encard_fixedPoints_le_two`.
- `Papers.arxiv_2605_13358.IsGenKannanContractionWith`,
  `Papers.arxiv_2605_13358.IsGenKannanContraction`,
  `Papers.arxiv_2605_13358.IsGenKannanContractionWith.of_isKannanContraction`,
  `Papers.arxiv_2605_13358.petrov_bisht_fixed_point`: generalized Kannan type mappings
  (Petrov--Bisht) with contraction parameter $\lambda \in [0, 2/3)$, the Kannan bridge for
  $a \in [0, 1/3)$, fixed-point existence in the absence of prime-period-2 points, and the
  cardinality bound of at most two fixed points.
- `Papers.arxiv_2605_13358.multivaluedIterate`,
  `Papers.arxiv_2605_13358.IsMultivaluedPeriodicPt`,
  `Papers.arxiv_2605_13358.HasMultivaluedPrimePeriod`,
  `Papers.arxiv_2605_13358.hasMultivaluedPrimePeriod_two_iff`: multivalued iterates $T^n(x)$,
  periodic points of period $n$, and prime period $2$ characterization.
-/

@[expose] public section

namespace Papers.arxiv_2605_13358

open Filter Function Set
open scoped Topology

section BackgroundTheorems

/-- **Nadler's fixed-point theorem**: every multivalued contraction $T : X \to CB(X)$ on a
nonempty complete metric space admits at least one fixed point $x \in T(x)$. -/
theorem nadler_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → Set X} (hT : Metric.IsMultivaluedContraction T) :
    ∃ x : X, IsMultivaluedFixedPt T x :=
  hT.exists_fixedPt

/-- **Petrov's fixed-point theorem**: on a complete metric space $X$ with $|X| \ge 3$, if
$T : X \to X$ contracts triangle perimeters and has no periodic points of prime period $2$, then
$T$ admits at least one fixed point and at most two fixed points (`encard ≤ 2`). -/
theorem petrov_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcard : 3 ≤ ENat.card X) {T : X → X} (hT : IsTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    (∃ x : X, IsFixedPt T x) ∧ (fixedPoints T).encard ≤ 2 := by
  have _ : Nonempty X :=
    (ENat.one_le_card_iff_nonempty X).mp ((by decide : (1 : ℕ∞) ≤ 3).trans hcard)
  exact ⟨hT.exists_isFixedPt hper, hT.encard_fixedPoints_le_two⟩

end BackgroundTheorems

section GeneralizedKannan

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Kannan type mapping*
with parameter $\lambda \in [0, 2/3)$ (Petrov--Bisht) if for all pairwise distinct $x, y, z \in X$,
$d(Tx, Ty) + d(Ty, Tz) + d(Tx, Tz) \le \lambda \bigl(d(x, Tx) + d(y, Ty) + d(z, Tz)\bigr)$. -/
def IsGenKannanContractionWith {X : Type*} [PseudoMetricSpace X] (lambda : ℝ) (T : X → X) :
    Prop :=
  0 ≤ lambda ∧ lambda < 2 / 3 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      trianglePerimeter (T x) (T y) (T z) ≤
        lambda * (dist x (T x) + dist y (T y) + dist z (T z))

/-- Definitional unfolding of `IsGenKannanContractionWith`. -/
lemma isGenKannanContractionWith_def {X : Type*} [PseudoMetricSpace X] (lambda : ℝ)
    (T : X → X) :
    IsGenKannanContractionWith lambda T =
      (0 ≤ lambda ∧ lambda < 2 / 3 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) ≤
            lambda * (dist x (T x) + dist y (T y) + dist z (T z))) :=
  rfl

/-- Unfolding characterization of `IsGenKannanContractionWith`. -/
@[simp, grind =]
lemma isGenKannanContractionWith_iff {X : Type*} [PseudoMetricSpace X] {lambda : ℝ}
    {T : X → X} :
    IsGenKannanContractionWith lambda T ↔
      0 ≤ lambda ∧ lambda < 2 / 3 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) ≤
            lambda * (dist x (T x) + dist y (T y) + dist z (T z)) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Kannan type mapping* if
it satisfies `IsGenKannanContractionWith lambda T` for some $\lambda \in [0, 2/3)$. -/
def IsGenKannanContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lambda, IsGenKannanContractionWith lambda T

/-- Definitional unfolding of `IsGenKannanContraction`. -/
lemma isGenKannanContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsGenKannanContraction T = (∃ lambda, IsGenKannanContractionWith lambda T) :=
  rfl

/-- Unfolding characterization of `IsGenKannanContraction`. -/
@[simp, grind =]
lemma isGenKannanContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGenKannanContraction T ↔ ∃ lambda, IsGenKannanContractionWith lambda T :=
  Iff.rfl

/-- Every Kannan contraction with constant $a \in [0, 1/3)$ is a generalized Kannan type mapping
with constant $\lambda = 2 a \in [0, 2/3)$. -/
theorem IsGenKannanContractionWith.of_isKannanContraction {X : Type*} [PseudoMetricSpace X]
    {a : ℝ} {T : X → X} (hT : IsKannanContraction a T) (ha : a < 1 / 3) :
    IsGenKannanContractionWith (2 * a) T := by
  refine ⟨by linarith [hT.1], by linarith, fun x y z _ _ _ ↦ ?_⟩
  rw [trianglePerimeter_def]
  have h1 := hT.2.2 x y
  have h2 := hT.2.2 y z
  have h3 := hT.2.2 x z
  linarith

/-- Every Kannan contraction with constant $a < 1/3$ satisfies `IsGenKannanContraction`. -/
theorem IsGenKannanContraction.of_isKannanContraction {X : Type*} [PseudoMetricSpace X]
    {a : ℝ} {T : X → X} (hT : IsKannanContraction a T) (ha : a < 1 / 3) :
    IsGenKannanContraction T :=
  ⟨2 * a, IsGenKannanContractionWith.of_isKannanContraction hT ha⟩

private lemma two_step_max_decay {d : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd0 : ∀ n, 0 ≤ d n) (hstep : ∀ n, d (n + 2) ≤ (r / 2) * (d n + d (n + 1))) (k : ℕ) :
    max (d (2 * k)) (d (2 * k + 1)) ≤ r ^ k * max (d 0) (d 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set M := max (d (2 * k)) (d (2 * k + 1))
    have hm0 : 0 ≤ M := le_max_of_le_left (hd0 (2 * k))
    have h2k2 : d (2 * k + 2) ≤ r * M := by
      have hs : d (2 * k) + d (2 * k + 1) ≤ 2 * M := by
        linarith [le_max_left (d (2 * k)) (d (2 * k + 1)),
          le_max_right (d (2 * k)) (d (2 * k + 1))]
      exact (hstep (2 * k)).trans
        ((mul_le_mul_of_nonneg_left hs (by linarith)).trans (by ring_nf; rfl))
    have h2k2_le_M : d (2 * k + 2) ≤ M :=
      h2k2.trans (mul_le_of_le_one_left hm0 hr1)
    have h2k3 : d (2 * k + 3) ≤ r * M := by
      have hs : d (2 * k + 1) + d (2 * k + 2) ≤ 2 * M := by
        linarith [le_max_right (d (2 * k)) (d (2 * k + 1)), h2k2_le_M]
      exact (hstep (2 * k + 1)).trans
        ((mul_le_mul_of_nonneg_left hs (by linarith)).trans (by ring_nf; rfl))
    have hmax : max (d (2 * (k + 1))) (d (2 * (k + 1) + 1)) ≤ r * M := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 + 1 = 2 * k + 3 by ring]
      exact max_le h2k2 h2k3
    exact hmax.trans ((mul_le_mul_of_nonneg_left ih hr0).trans (by rw [pow_succ']; ring_nf; rfl))

private lemma sum_range_two_mul_le {d : ℕ → ℝ} (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), d i = ∑ k ∈ Finset.range N, (d (2 * k) + d (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma summable_of_two_step_decay {d : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hd0 : ∀ n, 0 ≤ d n) (hstep : ∀ n, d (n + 2) ≤ (r / 2) * (d n + d (n + 1))) :
    Summable d := by
  set M0 := max (d 0) (d 1)
  have hM0 : 0 ≤ M0 := le_max_of_le_left (hd0 0)
  refine summable_of_sum_range_le hd0 (c := 2 * M0 / (1 - r)) fun n ↦ ?_
  have hn_le : ∑ i ∈ Finset.range n, d i ≤ ∑ i ∈ Finset.range (2 * n), d i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hd0 _
  have hbound : ∑ k ∈ Finset.range n, (d (2 * k) + d (2 * k + 1)) ≤
      ∑ k ∈ Finset.range n, 2 * M0 * r ^ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := two_step_max_decay hr0 hr1.le hd0 hstep k
    have h1 : d (2 * k) ≤ r ^ k * M0 := (le_max_left _ _).trans hk
    have h2 : d (2 * k + 1) ≤ r ^ k * M0 := (le_max_right _ _).trans hk
    linarith
  have hgeom : ∑ k ∈ Finset.range n, 2 * M0 * r ^ k ≤ 2 * M0 / (1 - r) := by
    rw [← Finset.mul_sum]
    have hsum_le : ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
      have hid := geom_sum_mul r n
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hpos : 0 ≤ r ^ n := pow_nonneg hr0 n
      rw [← one_div, le_div_iff₀ h1r]
      have hmul : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
        linarith [hid]
      linarith
    calc 2 * M0 * ∑ k ∈ Finset.range n, r ^ k
        ≤ 2 * M0 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hsum_le (by linarith)
      _ = 2 * M0 / (1 - r) := by rw [div_eq_mul_inv]
  rw [sum_range_two_mul_le] at hn_le
  exact hn_le.trans (hbound.trans hgeom)

/-- Among any three fixed points of a generalized Kannan type mapping, at least two coincide. -/
theorem IsGenKannanContractionWith.eq_or_eq_or_eq_of_isFixedPt {X : Type*} [MetricSpace X]
    {lambda : ℝ} {T : X → X} (hT : IsGenKannanContractionWith lambda T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hle := hT.2.2 hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq, dist_self, dist_self, dist_self] at hle
  have hpos : 0 < trianglePerimeter x y z := trianglePerimeter_pos_of_ne_left (z := z) hxy
  linarith

/-- Unconditional fixed-point cardinality bound for generalized Kannan type mappings:
`(fixedPoints T).encard ≤ 2`. -/
theorem IsGenKannanContractionWith.encard_fixedPoints_le_two {X : Type*} [MetricSpace X]
    {lambda : ℝ} {T : X → X} (hT : IsGenKannanContractionWith lambda T) :
    (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- **Petrov--Bisht fixed-point theorem**: on a complete metric space $X$ with $|X| \ge 3$, if
$T : X \to X$ is a generalized Kannan type mapping without periodic points of prime period $2$,
then $T$ admits at least one fixed point and at most two fixed points (`encard ≤ 2`). -/
theorem petrov_bisht_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcard : 3 ≤ ENat.card X) {T : X → X} (hT : IsGenKannanContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    (∃ x : X, IsFixedPt T x) ∧ (fixedPoints T).encard ≤ 2 := by
  obtain ⟨lambda, hlam0, hlam1, hbound⟩ := hT
  have hle2 : (fixedPoints T).encard ≤ 2 :=
    IsGenKannanContractionWith.encard_fixedPoints_le_two ⟨hlam0, hlam1, hbound⟩
  refine ⟨?_, hle2⟩
  have hne : Nonempty X :=
    (ENat.one_le_card_iff_nonempty X).mp ((by decide : (1 : ℕ∞) ≤ 3).trans hcard)
  obtain ⟨x₀⟩ := hne
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    exact ⟨T^[n] x₀, hn⟩
  · push Not at hfix
    let d : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)
    have hr_den : 0 < 2 - lambda := by linarith
    let r : ℝ := 2 * lambda / (2 - lambda)
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hr_den.le
    have hr1 : r < 1 := by
      rw [div_lt_one hr_den]
      linarith
    have hstep : ∀ n : ℕ, d (n + 2) ≤ (r / 2) * (d n + d (n + 1)) := by
      intro n
      have h01 : T^[n] x₀ ≠ T^[n + 1] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
      have h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀ :=
        iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
      have h02 : T^[n] x₀ ≠ T^[n + 2] x₀ :=
        iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two
          (hfix n) (hper (T^[n] x₀))
      have htri := hbound h01 h12 h02
      have htwo : 2 * d (n + 2) ≤ trianglePerimeter (T (T^[n] x₀)) (T (T^[n + 1] x₀))
          (T (T^[n + 2] x₀)) := by
        have h := two_mul_dist_le_trianglePerimeter (T (T^[n + 1] x₀)) (T (T^[n + 2] x₀))
          (T (T^[n] x₀))
        rw [trianglePerimeter_rotate] at h
        simpa only [d, ← iterate_succ_apply'] using h
      have hdn : dist (T^[n] x₀) (T (T^[n] x₀)) = d n := by
        simp [d, ← iterate_succ_apply']
      have hdn1 : dist (T^[n + 1] x₀) (T (T^[n + 1] x₀)) = d (n + 1) := by
        simp [d, ← iterate_succ_apply']
      have hdn2 : dist (T^[n + 2] x₀) (T (T^[n + 2] x₀)) = d (n + 2) := by
        simp [d, ← iterate_succ_apply']
      rw [hdn, hdn1, hdn2] at htri
      have hmain : (2 - lambda) * d (n + 2) ≤ lambda * (d n + d (n + 1)) := by linarith
      have hr_half : r / 2 = lambda / (2 - lambda) := by dsimp [r]; ring
      rw [hr_half, div_mul_eq_mul_div, le_div_iff₀ hr_den]
      linarith
    have hsum : Summable d := summable_of_two_step_decay hr0 hr1 (fun _ ↦ dist_nonneg) hstep
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
    refine ⟨p, ?_⟩
    by_cases hinf : ∃ᶠ n in atTop, T^[n] x₀ = p
    · have hp_sub : ∃ᶠ n in atTop, T^[n + 1] x₀ = T p :=
        hinf.mono fun n hn ↦ by rw [iterate_succ_apply', hn]
      have hp1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 p) :=
        (tendsto_add_atTop_iff_nat 1).mpr hp
      exact (tendsto_nhds_unique_of_frequently_eq hp1 tendsto_const_nhds hp_sub).symm
    · rw [not_frequently, eventually_atTop] at hinf
      obtain ⟨N, hN⟩ := hinf
      have hp_dist : Tendsto (fun n ↦ dist (T^[n] x₀) p) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hp
      have hp_dist2 : Tendsto (fun n ↦ 2 * dist (T^[n + 2] x₀) (T p)) atTop
          (𝓝 (2 * dist p (T p))) := by
        have hcomp : Tendsto (fun n ↦ T^[n + 2] x₀) atTop (𝓝 p) :=
          (tendsto_add_atTop_iff_nat 2).mpr hp
        exact ((continuous_id.dist continuous_const).tendsto p |>.comp hcomp).const_mul 2
      have hd_zero : Tendsto d atTop (𝓝 0) := hsum.tendsto_atTop_zero
      have hd1_zero : Tendsto (fun n ↦ d (n + 1)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr hd_zero
      have hrhs_tend :
          Tendsto (fun n ↦ lambda * (d n + d (n + 1) + dist p (T p))) atTop
            (𝓝 (lambda * dist p (T p))) := by
        simpa using ((hd_zero.add hd1_zero).add tendsto_const_nhds).const_mul lambda
      have hle_ev : ∀ n ≥ N, 2 * dist (T^[n + 2] x₀) (T p) ≤
          lambda * (d n + d (n + 1) + dist p (T p)) := by
        intro n hn
        have h01 : T^[n] x₀ ≠ T^[n + 1] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
        have h1p : T^[n + 1] x₀ ≠ p := hN (n + 1) (by omega)
        have h0p : T^[n] x₀ ≠ p := hN n hn
        have htri := hbound h01 h1p h0p
        have htwo : 2 * dist (T^[n + 2] x₀) (T p) ≤
            trianglePerimeter (T (T^[n] x₀)) (T (T^[n + 1] x₀)) (T p) := by
          have h := two_mul_dist_le_trianglePerimeter (T (T^[n + 1] x₀)) (T p) (T (T^[n] x₀))
          rw [trianglePerimeter_rotate] at h
          simpa only [← iterate_succ_apply'] using h
        have hdn : dist (T^[n] x₀) (T (T^[n] x₀)) = d n := by
          simp [d, ← iterate_succ_apply']
        have hdn1 : dist (T^[n + 1] x₀) (T (T^[n + 1] x₀)) = d (n + 1) := by
          simp [d, ← iterate_succ_apply']
        rw [hdn, hdn1] at htri
        exact htwo.trans htri
      have hlim_le : 2 * dist p (T p) ≤ lambda * dist p (T p) :=
        le_of_tendsto_of_tendsto hp_dist2 hrhs_tend (eventually_atTop.mpr ⟨N, hle_ev⟩)
      have hzero : dist p (T p) = 0 := le_antisymm (by nlinarith) dist_nonneg
      exact (dist_eq_zero.mp hzero).symm

end GeneralizedKannan

section MultivaluedPeriodicity

/-- The $n$-th multivalued iterate $T^n(x)$ of a set-valued map $T : X \to \mathcal{P}(X)$, defined
by $T^0(x) = \{x\}$ and $T^{n+1}(x) = \bigcup_{y \in T^n(x)} T(y)$. -/
def multivaluedIterate {X : Type*} (T : X → Set X) : ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => ⋃ y ∈ multivaluedIterate T n x, T y

/-- Definitional unfolding of `multivaluedIterate` at $0$. -/
@[simp, grind =]
lemma multivaluedIterate_zero {X : Type*} (T : X → Set X) (x : X) :
    multivaluedIterate T 0 x = {x} := rfl

/-- Definitional unfolding of `multivaluedIterate` at $n + 1$. -/
lemma multivaluedIterate_succ_def {X : Type*} (T : X → Set X) (n : ℕ) (x : X) :
    multivaluedIterate T (n + 1) x = ⋃ y ∈ multivaluedIterate T n x, T y := rfl

/-- Membership characterization for `multivaluedIterate T (n + 1) x`. -/
@[simp, grind =]
lemma mem_multivaluedIterate_succ {X : Type*} {T : X → Set X} {n : ℕ} {x z : X} :
    z ∈ multivaluedIterate T (n + 1) x ↔ ∃ y ∈ multivaluedIterate T n x, z ∈ T y := by
  simp [multivaluedIterate]

/-- The first multivalued iterate equals $T(x)$. -/
@[simp, grind =]
lemma multivaluedIterate_one {X : Type*} (T : X → Set X) (x : X) :
    multivaluedIterate T 1 x = T x := by
  ext z
  simp

/-- Membership characterization for the second multivalued iterate $T^2(x)$. -/
lemma mem_multivaluedIterate_two {X : Type*} {T : X → Set X} {x z : X} :
    z ∈ multivaluedIterate T 2 x ↔ ∃ y ∈ T x, z ∈ T y := by
  simp [show (2 : ℕ) = 1 + 1 from rfl]

/-- Additivity of multivalued iterates: $T^{m+n}(x) = \bigcup_{y \in T^n(x)} T^m(y)$. -/
lemma multivaluedIterate_add {X : Type*} (T : X → Set X) (m n : ℕ) (x : X) :
    multivaluedIterate T (m + n) x = ⋃ y ∈ multivaluedIterate T n x, multivaluedIterate T m y := by
  induction m with
  | zero =>
    ext z
    simp
  | succ m ih =>
    ext z
    rw [Nat.succ_add, mem_multivaluedIterate_succ, ih]
    simp only [mem_iUnion, exists_prop, mem_multivaluedIterate_succ]
    constructor
    · rintro ⟨w, ⟨y, hy, hw⟩, hz⟩
      exact ⟨y, hy, w, hw, hz⟩
    · rintro ⟨y, hy, w, hw, hz⟩
      exact ⟨w, ⟨y, hy, hw⟩, hz⟩

/-- A point $x \in X$ is a *periodic point of period $n$* for a multivalued mapping
$T : X \to \mathcal{P}(X)$ if $x \in T^n(x)$. -/
def IsMultivaluedPeriodicPt {X : Type*} (T : X → Set X) (n : ℕ) (x : X) : Prop :=
  x ∈ multivaluedIterate T n x

/-- Definitional unfolding of `IsMultivaluedPeriodicPt`. -/
lemma isMultivaluedPeriodicPt_def {X : Type*} (T : X → Set X) (n : ℕ) (x : X) :
    IsMultivaluedPeriodicPt T n x = (x ∈ multivaluedIterate T n x) := rfl

/-- Characterization of `IsMultivaluedPeriodicPt`. -/
@[simp, grind =]
lemma isMultivaluedPeriodicPt_iff {X : Type*} {T : X → Set X} {n : ℕ} {x : X} :
    IsMultivaluedPeriodicPt T n x ↔ x ∈ multivaluedIterate T n x := Iff.rfl

/-- Period-$1$ points coincide with multivalued fixed points. -/
lemma isMultivaluedPeriodicPt_one_iff {X : Type*} {T : X → Set X} {x : X} :
    IsMultivaluedPeriodicPt T 1 x ↔ IsMultivaluedFixedPt T x := by
  simp only [isMultivaluedPeriodicPt_iff, multivaluedIterate_one, isMultivaluedFixedPt_iff]

/-- A point $x \in X$ has *prime period $n$* under a multivalued mapping $T : X \to \mathcal{P}(X)$
if $n \ge 1$ is the smallest positive integer with $x \in T^n(x)$. -/
def HasMultivaluedPrimePeriod {X : Type*} (T : X → Set X) (n : ℕ) (x : X) : Prop :=
  0 < n ∧ IsMultivaluedPeriodicPt T n x ∧
    ∀ m : ℕ, 0 < m → m < n → ¬ IsMultivaluedPeriodicPt T m x

/-- Definitional unfolding of `HasMultivaluedPrimePeriod`. -/
lemma hasMultivaluedPrimePeriod_def {X : Type*} (T : X → Set X) (n : ℕ) (x : X) :
    HasMultivaluedPrimePeriod T n x =
      (0 < n ∧ IsMultivaluedPeriodicPt T n x ∧
        ∀ m : ℕ, 0 < m → m < n → ¬ IsMultivaluedPeriodicPt T m x) := rfl

/-- Characterization of `HasMultivaluedPrimePeriod`. -/
@[grind =]
lemma hasMultivaluedPrimePeriod_iff {X : Type*} {T : X → Set X} {n : ℕ} {x : X} :
    HasMultivaluedPrimePeriod T n x ↔
      0 < n ∧ IsMultivaluedPeriodicPt T n x ∧
        ∀ m : ℕ, 0 < m → m < n → ¬ IsMultivaluedPeriodicPt T m x := Iff.rfl

/-- A point $x$ has prime period $2$ under $T$ if and only if $x \in T^2(x)$ and $x \notin T(x)$. -/
@[simp, grind =]
theorem hasMultivaluedPrimePeriod_two_iff {X : Type*} {T : X → Set X} {x : X} :
    HasMultivaluedPrimePeriod T 2 x ↔ x ∈ multivaluedIterate T 2 x ∧ x ∉ T x := by
  constructor
  · rintro ⟨_, hx2, hmin⟩
    refine ⟨hx2, ?_⟩
    simpa using hmin 1 Nat.one_pos (by decide)
  · rintro ⟨hx2, hx1⟩
    refine ⟨by decide, hx2, fun m hm0 hm2 ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    simpa using hx1

/-- A multivalued map $T$ has no periodic points of prime period $2$ if and only if every $x$ with
$x \in T^2(x)$ is already a fixed point $x \in T(x)$. -/
theorem forall_not_hasMultivaluedPrimePeriod_two_iff {X : Type*} {T : X → Set X} :
    (∀ x : X, ¬ HasMultivaluedPrimePeriod T 2 x) ↔
      ∀ x : X, x ∈ multivaluedIterate T 2 x → x ∈ T x := by
  simp [hasMultivaluedPrimePeriod_two_iff]

end MultivaluedPeriodicity

end Papers.arxiv_2605_13358
