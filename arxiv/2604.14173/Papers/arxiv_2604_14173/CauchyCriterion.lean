module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "A criterion for Cauchy
   sequences in db-metric spaces", arXiv:2604.14173v1, https://arxiv.org/abs/2604.14173v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_14173/README.md.
-/

public import PaperLib.Topology.BMetricSpace.Contraction
public import Papers.arxiv_2604_14173.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Pasicki's Criterion for Cauchy Sequences and the Banach Contraction Corollary

This module formalizes the main zero-Cauchy criterion, its intermediate proof estimates, the
sharpness counterexample for the adjacent-step condition, the Banach contraction fixed-point
derivation, and a non-degenerate strictly dislocated contraction witness for Lech Pasicki,
*"A criterion for Cauchy sequences in db-metric spaces"* (`arXiv:2604.14173v1`), proved in
standard Lean axioms:

1. **Pasicki's shift conditions**:
   - `PasickiSmallShiftCondition`: for all sufficiently small $\delta > 0$, there exist
     $n_0 \in \mathbb{N}$, $p \in \mathbb{N}_{>0}$, and $\lambda \in (0, 1)$ such that
     $0 < \varrho(x_n, x_m) < \delta \implies \varrho(x_{n+p}, x_{m+p}) < \delta \lambda / s$ for
     all $m, n > n_0$, together with its right-neighborhood filter characterization
     `pasickiSmallShiftCondition_iff_eventually` along `nhdsWithin 0 (Set.Ioi 0)`.
   - `PasickiShiftCondition`: the global $\forall \delta > 0$ strengthening, implying
     `PasickiSmallShiftCondition` (`PasickiShiftCondition.pasickiSmallShiftCondition`).
2. **Intermediate estimates and the Cauchy criterion**:
   - Bounded-lag convergence $\lim_{n \to \infty} \varrho(x_{n+q}, x_n) = 0$ for every
     $q \in \mathbb{N}$ (`IsSymmetricRelaxedTriangle.tendsto_add_const_of_tendsto_succ`), uniform
     finite-lag control $\varrho(x_{n+q}, x_n) < \delta (1 - \lambda) / s$ for $q \le p$
     (`IsSymmetricRelaxedTriangle.exists_uniform_bounded_lag_lt`), inductive multi-period control
     $\varrho(x_{n+kp}, x_n) < \delta$
     (`IsSymmetricRelaxedTriangle.mul_period_lt_of_pasicki`), and the Euclidean-division bound
     $\varrho(x_m, x_n) < \delta (1 - \lambda) + s \delta$
     (`IsSymmetricRelaxedTriangle.lt_add_mul_of_pasicki`).
   - Equivalence between $\lim_{m, n \to \infty} \varrho(x_n, x_m) = 0$ (and
     `BMetric.IsCauchySeq ϱ x`), adjacent-step convergence plus `PasickiSmallShiftCondition`, and
     adjacent-step convergence plus `PasickiShiftCondition`, proved both localized solely to
     $\mathrm{range}(x)$ (`tendsto_prod_atTop_nhds_zero_iff_pasicki_on_range`) and on ambient
     carriers (`tendsto_prod_atTop_nhds_zero_iff_pasicki`,
     `tendsto_prod_atTop_nhds_zero_iff_pasickiShiftCondition`, `isCauchySeq_iff_pasicki`,
     `IsDbMetric.tendsto_prod_atTop_nhds_zero_iff_pasicki`, `IsDbMetric.isCauchySeq_iff_pasicki`).
3. **Sharpness of the adjacent-step hypothesis**:
   - For $x_n = n$ in $\mathbb{R}$, $0 < |n - m| < \delta$ never occurs when $\delta \le 1$
     (`not_pos_and_lt_dist_natCast_of_le_one`), so `PasickiSmallShiftCondition` (and even global
     `PasickiShiftCondition` at $s = 1$) holds while $(x_n)$ fails adjacent-step convergence and is
     not Cauchy (`pasickiSmallShiftCondition_natCast_dist`, `pasickiShiftCondition_natCast_dist`,
     `not_tendsto_succ_natCast_dist`, `not_isCauchySeq_natCast_dist`).
   - On $(\mathbb{R}, \mathrm{sqDist})$ with $s = 2$, $x_n = n$ satisfies
     `PasickiSmallShiftCondition` (`pasickiSmallShiftCondition_natCast_sqDist`) while failing
     global `PasickiShiftCondition` (`not_pasickiShiftCondition_natCast_sqDist`).
4. **Banach fixed-point theorem on $db$-metric spaces via the Cauchy criterion**:
   - Iterate contraction bound $\varrho(f^p x, f^p y) \le c^p \varrho(x, y)$ for arbitrary $c < 1$
     without assuming $0 \le c$ (`iterate_le_pow_mul_of_le_mul`,
     `iterate_add_le_pow_mul_of_le_mul`), verification of the shift implication whenever
     $c^p < \lambda / s$ (`iterate_shift_lt_of_pow_lt`), zero-Cauchyness of Picard orbits deduced
     directly from the Cauchy criterion (`IsDbMetric.isCauchySeq_iterate_of_le_mul`), and unique
     fixed-point existence with vanishing fixed-point self-distance and global Picard convergence on
     nonempty complete $db$-metric spaces (`IsDbMetric.existsUnique_fixedPt_of_le_mul`,
     `IsDbMetric.exists_fixedPt_and_convergesTo_iterate_of_le_mul`, and `BMetric.IsContraction`
     bridges).
5. **Non-degenerate strictly dislocated $s = 2$ contraction witness**:
   - `dislocatedContractionMap` on $(\mathbb{R} \times \mathbb{R}, \mathrm{dislocatedSqDist})$
     defined by $f(p_1, p_2) = (p_1 / 2 + 1, p_2 / 3)$ with contraction factor $c = 1/4$, strictly
     dislocated initial point $p_0 = (0, 3)$ ($\varrho(p_0, p_0) = 9 > 0$), zero-Cauchy Picard
     orbit, and convergence to the unique fixed point $(2, 0)$.

## Main declarations

- `Papers.arxiv_2604_14173.PasickiSmallShiftCondition`,
  `Papers.arxiv_2604_14173.PasickiShiftCondition`,
  `Papers.arxiv_2604_14173.pasickiSmallShiftCondition_iff_eventually`,
  `Papers.arxiv_2604_14173.PasickiShiftCondition.pasickiSmallShiftCondition`.
- `Papers.arxiv_2604_14173.IsSymmetricRelaxedTriangle.tendsto_add_const_of_tendsto_succ`,
  `Papers.arxiv_2604_14173.IsSymmetricRelaxedTriangle.exists_uniform_bounded_lag_lt`,
  `Papers.arxiv_2604_14173.IsSymmetricRelaxedTriangle.mul_period_lt_of_pasicki`,
  `Papers.arxiv_2604_14173.IsSymmetricRelaxedTriangle.lt_add_mul_of_pasicki`.
- `Papers.arxiv_2604_14173.tendsto_prod_atTop_nhds_zero_iff_pasicki_on_range`,
  `Papers.arxiv_2604_14173.tendsto_prod_atTop_nhds_zero_iff_pasicki`,
  `Papers.arxiv_2604_14173.tendsto_prod_atTop_nhds_zero_iff_pasickiShiftCondition`,
  `Papers.arxiv_2604_14173.isCauchySeq_iff_pasicki`,
  `Papers.arxiv_2604_14173.IsDbMetric.tendsto_prod_atTop_nhds_zero_iff_pasicki`,
  `Papers.arxiv_2604_14173.IsDbMetric.isCauchySeq_iff_pasicki`.
- `Papers.arxiv_2604_14173.not_pos_and_lt_dist_natCast_of_le_one`,
  `Papers.arxiv_2604_14173.pasickiSmallShiftCondition_natCast_dist`,
  `Papers.arxiv_2604_14173.pasickiShiftCondition_natCast_dist`,
  `Papers.arxiv_2604_14173.pasickiSmallShiftCondition_natCast_sqDist`,
  `Papers.arxiv_2604_14173.not_pasickiShiftCondition_natCast_sqDist`,
  `Papers.arxiv_2604_14173.not_tendsto_succ_natCast_dist`,
  `Papers.arxiv_2604_14173.not_isCauchySeq_natCast_dist`.
- `Papers.arxiv_2604_14173.iterate_le_pow_mul_of_le_mul`,
  `Papers.arxiv_2604_14173.iterate_add_le_pow_mul_of_le_mul`,
  `Papers.arxiv_2604_14173.iterate_shift_lt_of_pow_lt`,
  `Papers.arxiv_2604_14173.IsDbMetric.isCauchySeq_iterate_of_le_mul`,
  `Papers.arxiv_2604_14173.IsDbMetric.existsUnique_fixedPt_of_le_mul`,
  `Papers.arxiv_2604_14173.IsDbMetric.exists_fixedPt_and_convergesTo_iterate_of_le_mul`,
  `Papers.arxiv_2604_14173.IsDbMetric.existsUnique_fixedPt_of_isContraction`.
- `Papers.arxiv_2604_14173.dislocatedContractionMap`,
  `Papers.arxiv_2604_14173.isContraction_dislocatedSqDist_dislocatedContractionMap`,
  `Papers.arxiv_2604_14173.convergesTo_dislocatedContractionMap_iterate`.

## Source correspondence

- Lemma 2 and conditions (2a)–(2b): `PasickiSmallShiftCondition`, `PasickiShiftCondition`,
  `pasickiSmallShiftCondition_iff_eventually`,
  `tendsto_prod_atTop_nhds_zero_iff_pasicki_on_range`,
  `tendsto_prod_atTop_nhds_zero_iff_pasicki`,
  `tendsto_prod_atTop_nhds_zero_iff_pasickiShiftCondition`, `isCauchySeq_iff_pasicki`,
  `IsDbMetric.tendsto_prod_atTop_nhds_zero_iff_pasicki`, `IsDbMetric.isCauchySeq_iff_pasicki`.
- Proof of Lemma 2 (bounded-lag convergence, estimate (3), inductive step and estimate (4), and
  the Euclidean-division estimate $\varrho(x_m, x_n) < \delta (1 - \lambda) + s \delta$):
  `IsSymmetricRelaxedTriangle.tendsto_add_const_of_tendsto_succ`,
  `IsSymmetricRelaxedTriangle.exists_uniform_bounded_lag_lt`,
  `IsSymmetricRelaxedTriangle.mul_period_lt_of_pasicki`,
  `IsSymmetricRelaxedTriangle.lt_add_mul_of_pasicki`.
- Sharpness remark for condition (2a) ($x_n = n$):
  `not_pos_and_lt_dist_natCast_of_le_one`, `pasickiSmallShiftCondition_natCast_dist`,
  `pasickiShiftCondition_natCast_dist`, `pasickiSmallShiftCondition_natCast_sqDist`,
  `not_pasickiShiftCondition_natCast_sqDist`, `not_tendsto_succ_natCast_dist`,
  `not_isCauchySeq_natCast_dist`, `not_tendsto_prod_natCast_dist`.
- Banach contraction derivation via Lemma 2:
  `iterate_le_pow_mul_of_le_mul`, `iterate_add_le_pow_mul_of_le_mul`,
  `iterate_shift_lt_of_pow_lt`, `exists_pos_pow_lt_div`,
  `pasickiShiftCondition_iterate_of_le_mul`, `IsDbMetric.isCauchySeq_iterate_of_le_mul`,
  `IsDbMetric.existsUnique_fixedPt_of_le_mul`,
  `IsDbMetric.exists_fixedPt_and_convergesTo_iterate_of_le_mul`,
  `IsDbMetric.existsUnique_fixedPt_of_isContraction`, and `dislocatedContractionMap`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_14173

/-! ### Pasicki's Shift Conditions -/

section ShiftConditions

variable {X : Type*}

/-- Pasicki's local shift condition for a sequence $x : \mathbb{N} \to X$ with respect to a
relaxed-triangle constant $s$ and mapping $\varrho : X \times X \to \mathbb{R}$: there exists a
threshold $\delta_0 > 0$ such that for every $\delta \in (0, \delta_0)$ there exist
$n_0 \in \mathbb{N}$, $p \in \mathbb{N}_{>0}$, and $\lambda \in (0, 1)$ satisfying
$0 < \varrho(x_n, x_m) < \delta \implies \varrho(x_{n+p}, x_{m+p}) < \delta \lambda / s$ for all
$m, n > n_0$. -/
def PasickiSmallShiftCondition (s : ℝ) (ϱ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
        ϱ (x (n + p)) (x (m + p)) < δ * lam / s

/-- Definitional unfolding of `PasickiSmallShiftCondition`. -/
lemma pasickiSmallShiftCondition_def (s : ℝ) (ϱ : X → X → ℝ) (x : ℕ → X) :
    PasickiSmallShiftCondition s ϱ x =
      (∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
        ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
            ϱ (x (n + p)) (x (m + p)) < δ * lam / s) := rfl

/-- Unfolding characterization of `PasickiSmallShiftCondition`. -/
@[grind =]
lemma pasickiSmallShiftCondition_iff {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X} :
    PasickiSmallShiftCondition s ϱ x ↔
      ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
        ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
            ϱ (x (n + p)) (x (m + p)) < δ * lam / s := Iff.rfl

/-- Pasicki's global shift condition for all $\delta > 0$: for every $\delta > 0$ there exist
$n_0 \in \mathbb{N}$, $p \in \mathbb{N}_{>0}$, and $\lambda \in (0, 1)$ such that
$0 < \varrho(x_n, x_m) < \delta \implies \varrho(x_{n+p}, x_{m+p}) < \delta \lambda / s$ for all
$m, n > n_0$. -/
def PasickiShiftCondition (s : ℝ) (ϱ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ δ > 0, ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
    ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
      ϱ (x (n + p)) (x (m + p)) < δ * lam / s

/-- Definitional unfolding of `PasickiShiftCondition`. -/
lemma pasickiShiftCondition_def (s : ℝ) (ϱ : X → X → ℝ) (x : ℕ → X) :
    PasickiShiftCondition s ϱ x =
      (∀ δ > 0, ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
          ϱ (x (n + p)) (x (m + p)) < δ * lam / s) := rfl

/-- Unfolding characterization of `PasickiShiftCondition`. -/
@[grind =]
lemma pasickiShiftCondition_iff {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X} :
    PasickiShiftCondition s ϱ x ↔
      ∀ δ > 0, ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
          ϱ (x (n + p)) (x (m + p)) < δ * lam / s := Iff.rfl

/-- Right-neighborhood filter characterization of `PasickiSmallShiftCondition` along
`nhdsWithin 0 (Set.Ioi 0)`. -/
theorem pasickiSmallShiftCondition_iff_eventually {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X} :
    PasickiSmallShiftCondition s ϱ x ↔
      ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∃ n₀ p : ℕ, 0 < p ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          ∀ m > n₀, ∀ n > n₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
            ϱ (x (n + p)) (x (m + p)) < δ * lam / s := by
  constructor
  · rintro ⟨δ₀, hδ₀, h⟩
    have hmem : Set.Ioo (0 : ℝ) δ₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio δ₀, Iio_mem_nhds hδ₀, fun δ hδ ↦ ⟨hδ.2, hδ.1⟩⟩
    exact Filter.mem_of_superset hmem fun δ hδ ↦ h δ hδ.1 hδ.2
  · intro hev
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ₀, hδ₀, hsub⟩
    refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt ↦ hsub ⟨?_, hδ_pos⟩⟩
    simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt

/-- The global shift condition `PasickiShiftCondition` implies the local small-$\delta$ condition
`PasickiSmallShiftCondition`. -/
theorem PasickiShiftCondition.pasickiSmallShiftCondition {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (h : PasickiShiftCondition s ϱ x) : PasickiSmallShiftCondition s ϱ x :=
  ⟨1, zero_lt_one, fun δ hδ _ ↦ h δ hδ⟩

/-- Restricting a sequence $x : \mathbb{N} \to X$ to its range `Set.range x` preserves
`PasickiSmallShiftCondition` definitionally. -/
lemma pasickiSmallShiftCondition_range_iff {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X} :
    PasickiSmallShiftCondition s (fun a b : Set.range x ↦ ϱ a.1 b.1)
      (fun n ↦ ⟨x n, Set.mem_range_self n⟩) ↔ PasickiSmallShiftCondition s ϱ x :=
  Iff.rfl

/-- Restricting a sequence $x : \mathbb{N} \to X$ to its range `Set.range x` preserves
`PasickiShiftCondition` definitionally. -/
lemma pasickiShiftCondition_range_iff {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X} :
    PasickiShiftCondition s (fun a b : Set.range x ↦ ϱ a.1 b.1)
      (fun n ↦ ⟨x n, Set.mem_range_self n⟩) ↔ PasickiShiftCondition s ϱ x :=
  Iff.rfl

end ShiftConditions

/-! ### Intermediate Proof Estimates and Pasicki's Cauchy Criterion -/

section CauchyCriterion

variable {X : Type*}

/-- Under `IsSymmetricRelaxedTriangle`, if consecutive distances $\varrho(x_{n+1}, x_n)$ tend to
$0$, then for every fixed lag $q \in \mathbb{N}$ (including $q = 0$) the distances
$\varrho(x_{n+q}, x_n)$ tend to $0$. -/
theorem IsSymmetricRelaxedTriangle.tendsto_add_const_of_tendsto_succ {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X}
    (hsucc : Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0)) (q : ℕ) :
    Tendsto (fun n ↦ ϱ (x (n + q)) (x n)) atTop (nhds 0) := by
  induction q with
  | zero =>
    have hupper : Tendsto (fun n ↦ 2 * s * ϱ (x (n + 1)) (x n)) atTop (nhds 0) := by
      simpa using hsucc.const_mul (2 * s)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hϱ.nonneg (x n) (x n))
      (fun n ↦ hϱ.self_le_two_mul_right (x n) (x (n + 1)))
  | succ q ih =>
    have hshift : Tendsto (fun n ↦ ϱ (x (n + q + 1)) (x (n + q))) atTop (nhds 0) :=
      hsucc.comp (tendsto_add_atTop_nat q)
    have hupper :
        Tendsto (fun n ↦ s * (ϱ (x (n + q + 1)) (x (n + q)) + ϱ (x (n + q)) (x n)))
          atTop (nhds 0) := by
      simpa using (hshift.add ih).const_mul s
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hϱ.nonneg _ _) (fun n ↦ ?_)
    simpa [Nat.add_assoc] using hϱ.triangle (x (n + q + 1)) (x (n + q)) (x n)

/-- Uniform bounded-lag estimate: if $\lim_{n \to \infty} \varrho(x_{n+1}, x_n) = 0$ under
`IsSymmetricRelaxedTriangle`, then for any $\delta > 0$, $\lambda < 1$, and $n_0, p \in \mathbb{N}$
there exists $m_0 \ge n_0$ such that $\varrho(x_{n+q}, x_n) < \delta (1 - \lambda) / s$ for all
$n > m_0$ and all $q \in \{0, \dots, p\}$. -/
theorem IsSymmetricRelaxedTriangle.exists_uniform_bounded_lag_lt {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X}
    (hsucc : Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0))
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : lam < 1) (n₀ p : ℕ) :
    ∃ m₀ ≥ n₀, ∀ n > m₀, ∀ q ≤ p, ϱ (x (n + q)) (x n) < δ * (1 - lam) / s := by
  have hη : 0 < δ * (1 - lam) / s :=
    div_pos (mul_pos hδ (sub_pos.mpr hlam)) hϱ.pos
  have hmem :
      (⋂ q ∈ Finset.range (p + 1),
        {n : ℕ | ϱ (x (n + q)) (x n) < δ * (1 - lam) / s}) ∈ atTop := by
    refine (Filter.biInter_finset_mem (Finset.range (p + 1))).mpr fun q _ ↦ ?_
    exact (hϱ.tendsto_add_const_of_tendsto_succ hsucc q).eventually (Iio_mem_nhds hη)
  rcases mem_atTop_sets.mp hmem with ⟨N, hN⟩
  refine ⟨max n₀ N, le_max_left n₀ N, fun n hn q hqp ↦ ?_⟩
  have hnN : N ≤ n := (le_max_right n₀ N).trans hn.le
  have hmem_n := hN n hnN
  rw [Set.mem_iInter₂] at hmem_n
  exact hmem_n q (Finset.mem_range.mpr (Nat.lt_succ_of_le hqp))

/-- Inductive multi-period estimate: if $m_0$ witnesses both the uniform bounded-lag bound
$\varrho(x_{n+q}, x_n) < \delta (1 - \lambda) / s$ ($q \le p$) and the shift implication
$0 < \varrho(x_n, x_m) < \delta \implies \varrho(x_{n+p}, x_{m+p}) < \delta \lambda / s$ for
$m, n > m_0$, then $\varrho(x_{n+kp}, x_n) < \delta$ for all $n > m_0$ and $k \in \mathbb{N}$. -/
theorem IsSymmetricRelaxedTriangle.mul_period_lt_of_pasicki {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X}
    {δ lam : ℝ} (hδ : 0 < δ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) {m₀ p : ℕ}
    (hlag : ∀ n > m₀, ∀ q ≤ p, ϱ (x (n + q)) (x n) < δ * (1 - lam) / s)
    (hshift : ∀ m > m₀, ∀ n > m₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
      ϱ (x (n + p)) (x (m + p)) < δ * lam / s)
    {n : ℕ} (hn : m₀ < n) (k : ℕ) :
    ϱ (x (n + k * p)) (x n) < δ := by
  have hs_pos : 0 < s := hϱ.pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  induction k with
  | zero =>
    have h0 : ϱ (x (n + 0)) (x n) < δ * (1 - lam) / s := hlag n hn 0 (Nat.zero_le p)
    have hdiv : δ * (1 - lam) / s ≤ δ * (1 - lam) :=
      div_le_self (mul_nonneg hδ.le (sub_nonneg.mpr hlam₁.le)) hϱ.one_le
    have hlt : δ * (1 - lam) < δ := by nlinarith
    simpa using h0.trans_le hdiv |>.trans hlt
  | succ k ih =>
    have hrew : n + (k + 1) * p = n + k * p + p := by ring
    rw [hrew]
    have hnk_gt : m₀ < n + k * p := Nat.lt_of_lt_of_le hn (Nat.le_add_right n (k * p))
    rcases eq_or_lt_of_le (hϱ.nonneg (x (n + k * p)) (x n)) with hzero | hpos
    · have htri :
          ϱ (x (n + k * p + p)) (x n) ≤
            s * (ϱ (x (n + k * p + p)) (x (n + k * p)) + ϱ (x (n + k * p)) (x n)) :=
        hϱ.triangle _ _ _
      rw [← hzero, add_zero] at htri
      have hstep : ϱ (x (n + k * p + p)) (x (n + k * p)) < δ * (1 - lam) / s :=
        hlag (n + k * p) hnk_gt p le_rfl
      have hmul : s * ϱ (x (n + k * p + p)) (x (n + k * p)) < s * (δ * (1 - lam) / s) :=
        mul_lt_mul_of_pos_left hstep hs_pos
      have hcancel : s * (δ * (1 - lam) / s) = δ * (1 - lam) := by field_simp [hs_ne]
      have hlt : δ * (1 - lam) < δ := by nlinarith
      linarith
    · have htri :
          ϱ (x (n + k * p + p)) (x n) ≤
            s * (ϱ (x (n + k * p + p)) (x (n + p)) + ϱ (x (n + p)) (x n)) :=
        hϱ.triangle _ _ _
      have h1 : ϱ (x (n + k * p + p)) (x (n + p)) < δ * lam / s :=
        hshift n hn (n + k * p) hnk_gt hpos ih
      have h2 : ϱ (x (n + p)) (x n) < δ * (1 - lam) / s := hlag n hn p le_rfl
      have hmul :
          s * (ϱ (x (n + k * p + p)) (x (n + p)) + ϱ (x (n + p)) (x n)) <
            s * (δ * lam / s + δ * (1 - lam) / s) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) hs_pos
      have hcancel : s * (δ * lam / s + δ * (1 - lam) / s) = δ := by
        field_simp [hs_ne]
        ring
      linarith

/-- Euclidean-division tail bound: writing $|m - n| = k p + q$ with $q \in \{0, \dots, p - 1\}$
combines the bounded-lag and multi-period estimates to yield
$\varrho(x_m, x_n) < \delta (1 - \lambda) + s \delta$ for all $m, n > m_0$. -/
theorem IsSymmetricRelaxedTriangle.lt_add_mul_of_pasicki {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) {x : ℕ → X}
    {δ lam : ℝ} (hδ : 0 < δ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) {m₀ p : ℕ} (hp : 0 < p)
    (hlag : ∀ n > m₀, ∀ q ≤ p, ϱ (x (n + q)) (x n) < δ * (1 - lam) / s)
    (hshift : ∀ m > m₀, ∀ n > m₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
      ϱ (x (n + p)) (x (m + p)) < δ * lam / s)
    {m n : ℕ} (hm : m₀ < m) (hn : m₀ < n) :
    ϱ (x m) (x n) < δ * (1 - lam) + s * δ := by
  have hs_pos : 0 < s := hϱ.pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hordered : ∀ {a b : ℕ}, m₀ < a → a ≤ b → ϱ (x b) (x a) < δ * (1 - lam) + s * δ := by
    intro a b ha hab
    let k : ℕ := (b - a) / p
    let q : ℕ := (b - a) % p
    have hdiv : p * k + q = b - a := Nat.div_add_mod (b - a) p
    have hdecomp : b = a + k * p + q := by
      have hmul : p * k = k * p := Nat.mul_comm p k
      omega
    have hqp : q ≤ p := (Nat.mod_lt (b - a) hp).le
    have hak_gt : m₀ < a + k * p := Nat.lt_of_lt_of_le ha (Nat.le_add_right a (k * p))
    have hq_lt : ϱ (x (a + k * p + q)) (x (a + k * p)) < δ * (1 - lam) / s :=
      hlag (a + k * p) hak_gt q hqp
    have hk_lt : ϱ (x (a + k * p)) (x a) < δ :=
      hϱ.mul_period_lt_of_pasicki hδ hlam₀ hlam₁ hlag hshift ha k
    have htri :
        ϱ (x (a + k * p + q)) (x a) ≤
          s * (ϱ (x (a + k * p + q)) (x (a + k * p)) + ϱ (x (a + k * p)) (x a)) :=
      hϱ.triangle _ _ _
    have hmul :
        s * (ϱ (x (a + k * p + q)) (x (a + k * p)) + ϱ (x (a + k * p)) (x a)) <
          s * (δ * (1 - lam) / s + δ) :=
      mul_lt_mul_of_pos_left (add_lt_add hq_lt hk_lt) hs_pos
    have hcancel : s * (δ * (1 - lam) / s + δ) = δ * (1 - lam) + s * δ := by
      field_simp [hs_ne]
    rw [hdecomp]
    linarith
  rcases le_total n m with hnm | hmn
  · exact hordered hn hnm
  · rw [hϱ.symm (x m) (x n)]
    exact hordered hm hmn

/-- Every zero-Cauchy sequence satisfies the global shift condition `PasickiShiftCondition`
whenever `0 < s`. -/
theorem PasickiShiftCondition.of_isCauchySeq {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hs : 0 < s) (hc : BMetric.IsCauchySeq ϱ x) :
    PasickiShiftCondition s ϱ x := by
  intro δ hδ
  have hη : 0 < δ * (1 / 2) / s := div_pos (mul_pos hδ (by norm_num)) hs
  rcases hc (δ * (1 / 2) / s) hη with ⟨N, hN⟩
  refine ⟨0, N + 1, Nat.succ_pos N, 1 / 2, by norm_num, by norm_num,
    fun m _ n _ _ _ ↦ hN (n + (N + 1)) (by omega) (m + (N + 1)) (by omega)⟩

/-- Characterization of `BMetric.IsCauchySeq ϱ x` under `IsSymmetricRelaxedTriangle` via
consecutive-step convergence $\lim_{n \to \infty} \varrho(x_{n+1}, x_n) = 0$ and
`PasickiSmallShiftCondition`. -/
theorem isCauchySeq_iff_pasicki {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) :
    BMetric.IsCauchySeq ϱ x ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiSmallShiftCondition s ϱ x := by
  constructor
  · intro hc
    exact ⟨hϱ.tendsto_succ_of_isCauchySeq hc,
      (PasickiShiftCondition.of_isCauchySeq hϱ.pos hc).pasickiSmallShiftCondition⟩
  · rintro ⟨hsucc, ⟨δ₀, hδ₀, hsmall⟩⟩
    rw [isCauchySeq_iff_gt]
    intro ε hε
    have h1s : 0 < 1 + s := by linarith [hϱ.one_le]
    let δ : ℝ := min (δ₀ / 2) (ε / (1 + s))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos hε h1s)
    have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    rcases hsmall δ hδ_pos hδ_lt with ⟨n₀, p, hp, lam, hlam₀, hlam₁, hshift₀⟩
    rcases hϱ.exists_uniform_bounded_lag_lt hsucc hδ_pos hlam₁ n₀ p with ⟨m₀, hm₀, hlag⟩
    have hshift :
        ∀ m > m₀, ∀ n > m₀, 0 < ϱ (x n) (x m) → ϱ (x n) (x m) < δ →
          ϱ (x (n + p)) (x (m + p)) < δ * lam / s :=
      fun m hm n hn ↦ hshift₀ m (lt_of_le_of_lt hm₀ hm) n (lt_of_le_of_lt hm₀ hn)
    refine ⟨m₀, fun m hm n hn ↦ ?_⟩
    have hbound := hϱ.lt_add_mul_of_pasicki hδ_pos hlam₀ hlam₁ hp hlag hshift hn hm
    have hδ_eps : δ ≤ ε / (1 + s) := min_le_right _ _
    have hmul_eps : (1 + s) * δ ≤ ε := by
      have h := mul_le_mul_of_nonneg_left hδ_eps h1s.le
      have hcancel : (1 + s) * (ε / (1 + s)) = ε := by field_simp [h1s.ne']
      linarith
    have hstrict : δ * (1 - lam) + s * δ < (1 + s) * δ := by nlinarith
    exact hbound.trans (hstrict.trans_le hmul_eps)

/-- Characterization of `BMetric.IsCauchySeq ϱ x` under `IsSymmetricRelaxedTriangle` using the
global shift condition `PasickiShiftCondition`. -/
theorem isCauchySeq_iff_pasickiShiftCondition {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) :
    BMetric.IsCauchySeq ϱ x ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiShiftCondition s ϱ x := by
  constructor
  · intro hc
    exact ⟨hϱ.tendsto_succ_of_isCauchySeq hc, PasickiShiftCondition.of_isCauchySeq hϱ.pos hc⟩
  · rintro ⟨hsucc, hshift⟩
    exact (isCauchySeq_iff_pasicki hϱ).mpr ⟨hsucc, hshift.pasickiSmallShiftCondition⟩

/-- Pasicki's Cauchy criterion on an ambient carrier satisfying `IsSymmetricRelaxedTriangle`:
$\lim_{m, n \to \infty} \varrho(x_m, x_n) = 0$ if and only if
$\lim_{n \to \infty} \varrho(x_{n+1}, x_n) = 0$ and `PasickiSmallShiftCondition s ϱ x` hold. -/
theorem tendsto_prod_atTop_nhds_zero_iff_pasicki {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiSmallShiftCondition s ϱ x :=
  (tendsto_prod_atTop_nhds_zero_iff_isCauchySeq (fun m n ↦ hϱ.nonneg (x n) (x m))).trans
    (isCauchySeq_iff_pasicki hϱ)

/-- Range-localized Pasicki Cauchy criterion requiring nonnegativity, symmetry, and the relaxed
triangle inequality solely on `Set.range x` ($X = \{x_n : n \in \mathbb{N}\}$). -/
theorem tendsto_prod_atTop_nhds_zero_iff_pasicki_on_range {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsSymmetricRelaxedTriangle s (fun a b : Set.range x ↦ ϱ a.1 b.1)) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiSmallShiftCondition s ϱ x :=
  tendsto_prod_atTop_nhds_zero_iff_pasicki
    (X := Set.range x) (x := fun n ↦ ⟨x n, Set.mem_range_self n⟩) hϱ

/-- Swapped-index range-localized Pasicki Cauchy criterion matching the index order
$(m, n) \mapsto \varrho(x_n, x_m)$ on `Set.range x`. -/
theorem tendsto_prod_atTop_nhds_zero_swap_iff_pasicki_on_range {s : ℝ} {ϱ : X → X → ℝ}
    {x : ℕ → X} (hϱ : IsSymmetricRelaxedTriangle s (fun a b : Set.range x ↦ ϱ a.1 b.1)) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.2) (x p.1)) (atTop ×ˢ atTop) (nhds 0) ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiSmallShiftCondition s ϱ x :=
  (tendsto_prod_atTop_nhds_zero_swap_iff_isCauchySeq
      (fun m n ↦ hϱ.nonneg ⟨x n, Set.mem_range_self n⟩ ⟨x m, Set.mem_range_self m⟩)).trans
    ((isCauchySeq_range_iff.symm).trans (isCauchySeq_iff_pasicki hϱ))

/-- Global-$\delta$ variant of Pasicki's Cauchy criterion under `IsSymmetricRelaxedTriangle`. -/
theorem tendsto_prod_atTop_nhds_zero_iff_pasickiShiftCondition {s : ℝ} {ϱ : X → X → ℝ}
    {x : ℕ → X} (hϱ : IsSymmetricRelaxedTriangle s ϱ) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiShiftCondition s ϱ x :=
  (tendsto_prod_atTop_nhds_zero_iff_isCauchySeq (fun m n ↦ hϱ.nonneg (x n) (x m))).trans
    (isCauchySeq_iff_pasickiShiftCondition hϱ)

/-- Pasicki's double-limit Cauchy criterion in a $db$-metric space. -/
theorem IsDbMetric.tendsto_prod_atTop_nhds_zero_iff_pasicki {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsDbMetric s ϱ) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiSmallShiftCondition s ϱ x :=
  Papers.arxiv_2604_14173.tendsto_prod_atTop_nhds_zero_iff_pasicki hϱ.isSymmetricRelaxedTriangle

/-- Pasicki's `BMetric.IsCauchySeq` criterion in a $db$-metric space. -/
theorem IsDbMetric.isCauchySeq_iff_pasicki {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsDbMetric s ϱ) :
    BMetric.IsCauchySeq ϱ x ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiSmallShiftCondition s ϱ x :=
  Papers.arxiv_2604_14173.isCauchySeq_iff_pasicki hϱ.isSymmetricRelaxedTriangle

/-- Global-$\delta$ `BMetric.IsCauchySeq` criterion in a $db$-metric space. -/
theorem IsDbMetric.isCauchySeq_iff_pasickiShiftCondition {s : ℝ} {ϱ : X → X → ℝ} {x : ℕ → X}
    (hϱ : IsDbMetric s ϱ) :
    BMetric.IsCauchySeq ϱ x ↔
      Tendsto (fun n ↦ ϱ (x (n + 1)) (x n)) atTop (nhds 0) ∧
        PasickiShiftCondition s ϱ x :=
  Papers.arxiv_2604_14173.isCauchySeq_iff_pasickiShiftCondition hϱ.isSymmetricRelaxedTriangle

end CauchyCriterion

/-! ### Sharpness of the Consecutive-Step Convergence Condition -/

section Sharpness

/-- Helper: Euclidean distance between natural numbers cast to $\mathbb{R}$ is at least $1$
whenever the numbers are distinct. -/
private lemma one_le_dist_natCast_of_ne {n m : ℕ} (hnm : n ≠ m) :
    1 ≤ dist (n : ℝ) (m : ℝ) := by
  rw [Real.dist_eq]
  rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
  · have hcast : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- For every $\delta \le 1$ and all $n, m \in \mathbb{N}$, the strict inequalities
$0 < |n - m| < \delta$ cannot hold simultaneously. -/
theorem not_pos_and_lt_dist_natCast_of_le_one {δ : ℝ} (hδ : δ ≤ 1) (n m : ℕ) :
    ¬ (0 < dist (n : ℝ) (m : ℝ) ∧ dist (n : ℝ) (m : ℝ) < δ) := by
  rintro ⟨hpos, hlt⟩
  have hne_real : (n : ℝ) ≠ (m : ℝ) := dist_pos.mp hpos
  have hne : n ≠ m := fun h ↦ hne_real (congrArg Nat.cast h)
  linarith [one_le_dist_natCast_of_ne hne]

/-- The sequence $x_n = n$ in $(\mathbb{R}, \mathrm{dist})$ ($s = 1$) satisfies
`PasickiSmallShiftCondition` vacuously on $(0, 1)$. -/
theorem pasickiSmallShiftCondition_natCast_dist :
    PasickiSmallShiftCondition 1 (dist : ℝ → ℝ → ℝ) (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨1, zero_lt_one, fun δ _ hδ₁ ↦ ⟨0, 1, Nat.one_pos, 1 / 2, by norm_num, by norm_num,
    fun m _ n _ hpos hlt ↦ ?_⟩⟩
  exact False.elim (not_pos_and_lt_dist_natCast_of_le_one hδ₁.le n m ⟨hpos, hlt⟩)

/-- The sequence $x_n = n$ in $(\mathbb{R}, \mathrm{dist})$ ($s = 1$) even satisfies the global
condition `PasickiShiftCondition` for all $\delta > 0$. -/
theorem pasickiShiftCondition_natCast_dist :
    PasickiShiftCondition 1 (dist : ℝ → ℝ → ℝ) (fun n : ℕ ↦ (n : ℝ)) := by
  intro δ hδ
  by_cases hδ1 : δ ≤ 1
  · refine ⟨0, 1, Nat.one_pos, 1 / 2, by norm_num, by norm_num, fun m _ n _ hpos hlt ↦ ?_⟩
    exact False.elim (not_pos_and_lt_dist_natCast_of_le_one hδ1 n m ⟨hpos, hlt⟩)
  · have h1δ : 1 < δ := lt_of_not_ge hδ1
    have h1ceil : 1 < ⌈δ⌉₊ := by
      by_contra hle
      have hcast : (⌈δ⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_not_lt hle
      linarith [Nat.le_ceil δ]
    let k : ℕ := ⌈δ⌉₊ - 1
    have hk_pos : 0 < (k : ℝ) := by
      have hk1 : 1 ≤ k := by omega
      exact_mod_cast hk1
    have hk_lt : (k : ℝ) < δ := by
      by_contra hge
      have hceil_le : ⌈δ⌉₊ ≤ k := Nat.ceil_le.mpr (le_of_not_gt hge)
      omega
    refine ⟨0, 1, Nat.one_pos, ((k : ℝ) + δ) / (2 * δ), by positivity, ?_,
      fun m _ n _ _ hlt ↦ ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · let d : ℕ := max n m - min n m
      have hdist_eq : dist (n : ℝ) (m : ℝ) = (d : ℝ) := by
        rw [Real.dist_eq]
        rcases le_total n m with hnm | hmn
        · have hd : d = m - n := by simp [d, hnm]
          have hsub : (m : ℝ) - (n : ℝ) = ((m - n : ℕ) : ℝ) := (Nat.cast_sub hnm).symm
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnm)), hd, hsub]
        · have hd : d = n - m := by simp [d, hmn]
          have hsub : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub hmn).symm
          rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmn)), hd, hsub]
      have hd_lt_ceil : d < ⌈δ⌉₊ := by
        have hcast_lt : (d : ℝ) < (⌈δ⌉₊ : ℝ) :=
          (hdist_eq ▸ hlt).trans_le (Nat.le_ceil δ)
        exact_mod_cast hcast_lt
      have hd_le_k : (d : ℝ) ≤ (k : ℝ) := by
        have hnat : d ≤ k := by omega
        exact_mod_cast hnat
      have hshift_eq : dist ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) = dist (n : ℝ) (m : ℝ) := by
        simp [Real.dist_eq]
      have hrhs : δ * (((k : ℝ) + δ) / (2 * δ)) / 1 = ((k : ℝ) + δ) / 2 := by
        field_simp [hδ.ne']
      rw [hshift_eq, hdist_eq, hrhs]
      linarith

/-- On $(\mathbb{R}, \mathrm{sqDist})$ with $s = 2$, the sequence $x_n = n$ satisfies
`PasickiSmallShiftCondition` vacuously on $(0, 1)$. -/
theorem pasickiSmallShiftCondition_natCast_sqDist :
    PasickiSmallShiftCondition 2 BMetric.sqDist (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨1, zero_lt_one, fun δ _ hδ₁ ↦ ⟨0, 1, Nat.one_pos, 1 / 2, by norm_num, by norm_num,
    fun m _ n _ hpos hlt ↦ ?_⟩⟩
  simp only [BMetric.sqDist_apply] at hpos hlt
  have hne : n ≠ m := by
    intro h
    subst h
    norm_num at hpos
  have h1 : 1 ≤ dist (n : ℝ) (m : ℝ) := one_le_dist_natCast_of_ne hne
  rw [Real.dist_eq] at h1
  have hsq : 1 ≤ ((n : ℝ) - (m : ℝ)) ^ 2 := by
    have habs : 1 ^ 2 ≤ |(n : ℝ) - (m : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
    simpa [sq_abs] using habs
  linarith

/-- On $(\mathbb{R}, \mathrm{sqDist})$ with $s = 2$, the non-Cauchy sequence $x_n = n$ fails the
global condition `PasickiShiftCondition` (witnessed at $\delta = 3/2$), separating
`PasickiSmallShiftCondition` from `PasickiShiftCondition` in the absence of adjacent-step
convergence. -/
theorem not_pasickiShiftCondition_natCast_sqDist :
    ¬ PasickiShiftCondition 2 BMetric.sqDist (fun n : ℕ ↦ (n : ℝ)) := by
  intro h
  rcases h (3 / 2) (by norm_num) with ⟨n₀, p, _, lam, _, hlam₁, himp⟩
  have hpos : 0 < BMetric.sqDist ((n₀ + 1 : ℕ) : ℝ) ((n₀ + 2 : ℕ) : ℝ) := by
    simp only [BMetric.sqDist_apply]
    push_cast
    norm_num
  have hlt : BMetric.sqDist ((n₀ + 1 : ℕ) : ℝ) ((n₀ + 2 : ℕ) : ℝ) < 3 / 2 := by
    simp only [BMetric.sqDist_apply]
    push_cast
    norm_num
  have hconcl := himp (n₀ + 2) (by omega) (n₀ + 1) (by omega) hpos hlt
  have hshift_one :
      BMetric.sqDist ((n₀ + 1 + p : ℕ) : ℝ) ((n₀ + 2 + p : ℕ) : ℝ) = 1 := by
    simp only [BMetric.sqDist_apply]
    push_cast
    ring
  rw [hshift_one] at hconcl
  linarith

/-- Consecutive distances $|(n + 1) - n| = 1$ of $x_n = n$ do not tend to $0$. -/
theorem not_tendsto_succ_natCast_dist :
    ¬ Tendsto (fun n : ℕ ↦ dist ((n + 1 : ℕ) : ℝ) (n : ℝ)) atTop (nhds 0) := by
  intro h
  have h1 : (fun n : ℕ ↦ dist ((n + 1 : ℕ) : ℝ) (n : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext n
    simp
  rw [h1] at h
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at heq

/-- The sequence $x_n = n$ in $(\mathbb{R}, \mathrm{dist})$ is not Cauchy (`BMetric.IsCauchySeq`),
establishing that consecutive-step convergence cannot be omitted from Pasicki's criterion. -/
theorem not_isCauchySeq_natCast_dist :
    ¬ BMetric.IsCauchySeq (dist : ℝ → ℝ → ℝ) (fun n : ℕ ↦ (n : ℝ)) :=
  mt isDbMetric_dist.tendsto_succ_of_isCauchySeq not_tendsto_succ_natCast_dist

/-- The double limit $\lim_{m, n \to \infty} |n - m| = 0$ fails for $x_n = n$. -/
theorem not_tendsto_prod_natCast_dist :
    ¬ Tendsto (fun p : ℕ × ℕ ↦ dist (p.1 : ℝ) (p.2 : ℝ)) (atTop ×ˢ atTop) (nhds 0) :=
  mt (tendsto_prod_atTop_nhds_zero_iff_isCauchySeq (fun _ _ ↦ dist_nonneg)).mp
    not_isCauchySeq_natCast_dist

end Sharpness

/-! ### Banach Fixed-Point Theorem on $db$-Metric Spaces via Pasicki's Criterion -/

section BanachContraction

variable {X : Type*}

/-- Iterate bound for a Lipschitz-like self-mapping on any nonnegative distance-like carrier:
if $\varrho(f x, f y) \le c \varrho(x, y)$ for all $x, y \in X$ (without assuming $0 \le c$), then
$\varrho(f^p x, f^p y) \le c^p \varrho(x, y)$ for every $p \in \mathbb{N}$ and $x, y \in X$. -/
theorem iterate_le_pow_mul_of_le_mul {ϱ : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ ϱ x y)
    {f : X → X} {c : ℝ} (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (p : ℕ) (x y : X) :
    ϱ (f^[p] x) (f^[p] y) ≤ c ^ p * ϱ x y := by
  by_cases hc : 0 ≤ c
  · induction p with
    | zero => simp
    | succ p ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        ϱ (f (f^[p] x)) (f (f^[p] y)) ≤ c * ϱ (f^[p] x) (f^[p] y) := hf _ _
        _ ≤ c * (c ^ p * ϱ x y) := mul_le_mul_of_nonneg_left ih hc
        _ = c ^ (p + 1) * ϱ x y := by ring
  · have hc_neg : c < 0 := lt_of_not_ge hc
    have hzero : ∀ u v : X, ϱ u v = 0 := by
      intro u v
      have hfu := hnonneg (f u) (f v)
      have hle := hf u v
      have huv := hnonneg u v
      nlinarith
    simp [hzero]

/-- Orbit shift inequality $\varrho(x_{n+p}, x_{m+p}) \le c^p \varrho(x_n, x_m)$ for Picard
iterates $x_k = f^k x_0$. -/
theorem iterate_add_le_pow_mul_of_le_mul {ϱ : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ ϱ x y)
    {f : X → X} {c : ℝ} (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X) (n m p : ℕ) :
    ϱ (f^[n + p] x₀) (f^[m + p] x₀) ≤ c ^ p * ϱ (f^[n] x₀) (f^[m] x₀) := by
  rw [Nat.add_comm n p, Nat.add_comm m p, Function.iterate_add_apply, Function.iterate_add_apply]
  exact iterate_le_pow_mul_of_le_mul hnonneg hf p (f^[n] x₀) (f^[m] x₀)

/-- Whenever $c^p < \lambda / s$, $\lambda > 0$, and $s > 0$, any pair of Picard iterates
$x_k = f^k x_0$ satisfying $0 < \varrho(x_n, x_m) < \delta$ satisfies the shifted bound
$\varrho(x_{n+p}, x_{m+p}) < \delta \lambda / s$. -/
theorem iterate_shift_lt_of_pow_lt {ϱ : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ ϱ x y)
    {f : X → X} {c : ℝ} (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X)
    {s δ lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) {p : ℕ} (hp : c ^ p < lam / s) {n m : ℕ}
    (hpos : 0 < ϱ (f^[n] x₀) (f^[m] x₀)) (hlt : ϱ (f^[n] x₀) (f^[m] x₀) < δ) :
    ϱ (f^[n + p] x₀) (f^[m + p] x₀) < δ * lam / s := by
  have h1 : ϱ (f^[n + p] x₀) (f^[m + p] x₀) ≤ c ^ p * ϱ (f^[n] x₀) (f^[m] x₀) :=
    iterate_add_le_pow_mul_of_le_mul hnonneg hf x₀ n m p
  have h2 : c ^ p * ϱ (f^[n] x₀) (f^[m] x₀) < (lam / s) * ϱ (f^[n] x₀) (f^[m] x₀) :=
    mul_lt_mul_of_pos_right hp hpos
  have h3 : (lam / s) * ϱ (f^[n] x₀) (f^[m] x₀) < (lam / s) * δ :=
    mul_lt_mul_of_pos_left hlt (div_pos hlam hs)
  have heq : (lam / s) * δ = δ * lam / s := by ring
  linarith

/-- For any $c < 1$, $\lambda > 0$, and $s > 0$, there exists a positive integer $p \ge 1$ such
that $c^p < \lambda / s$. -/
theorem exists_pos_pow_lt_div {c lam s : ℝ} (hc : c < 1) (hlam : 0 < lam) (hs : 0 < s) :
    ∃ p : ℕ, 0 < p ∧ c ^ p < lam / s := by
  have hdiv : 0 < lam / s := div_pos hlam hs
  by_cases hc0 : 0 ≤ c
  · have htend : Tendsto (fun p : ℕ ↦ c ^ p) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc
    rcases mem_atTop_sets.mp (htend.eventually (Iio_mem_nhds hdiv)) with ⟨N, hN⟩
    exact ⟨N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩
  · refine ⟨1, Nat.one_pos, ?_⟩
    have hc_neg : c < 0 := lt_of_not_ge hc0
    simpa using hc_neg.trans hdiv

/-- Every Picard orbit $x_n = f^n x_0$ of a map satisfying $\varrho(f x, f y) \le c \varrho(x, y)$
with $c < 1$ satisfies `PasickiShiftCondition` whenever $\varrho \ge 0$ and $s > 0$. -/
theorem pasickiShiftCondition_iterate_of_le_mul {s : ℝ} {ϱ : X → X → ℝ} (hs : 0 < s)
    (hnonneg : ∀ x y, 0 ≤ ϱ x y) {f : X → X} {c : ℝ} (hc : c < 1)
    (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X) :
    PasickiShiftCondition s ϱ (fun n ↦ f^[n] x₀) := by
  intro δ _
  rcases exists_pos_pow_lt_div hc (by norm_num : (0 : ℝ) < 1 / 2) hs with ⟨p, hp_pos, hp_lt⟩
  exact ⟨0, p, hp_pos, 1 / 2, by norm_num, by norm_num,
    fun m _ n _ hpos hlt ↦
      iterate_shift_lt_of_pow_lt hnonneg hf x₀ hs (by norm_num) hp_lt hpos hlt⟩

/-- Consecutive distances $\varrho(f^{n+1} x_0, f^n x_0)$ along any Picard orbit with $c < 1$ tend
to $0$ whenever $\varrho$ is nonnegative. -/
theorem tendsto_succ_iterate_of_le_mul {ϱ : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ ϱ x y)
    {f : X → X} {c : ℝ} (hc : c < 1) (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X) :
    Tendsto (fun n ↦ ϱ (f^[n + 1] x₀) (f^[n] x₀)) atTop (nhds 0) := by
  let c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'1 : c' < 1 := max_lt hc zero_lt_one
  have hf' : ∀ x y, ϱ (f x) (f y) ≤ c' * ϱ x y := fun x y ↦
    (hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (hnonneg x y))
  have hupper : Tendsto (fun n : ℕ ↦ c' ^ n * ϱ (f x₀) x₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc'0 hc'1).mul_const (ϱ (f x₀) x₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ hnonneg _ _) (fun n ↦ ?_)
  rw [Function.iterate_succ_apply]
  exact iterate_le_pow_mul_of_le_mul hnonneg hf' n (f x₀) x₀

/-- Every Picard orbit of a contraction $\varrho(f x, f y) \le c \varrho(x, y)$ ($c < 1$) under
`IsSymmetricRelaxedTriangle` is zero-Cauchy, proved directly as an immediate consequence of
Pasicki's Cauchy criterion. -/
theorem IsSymmetricRelaxedTriangle.isCauchySeq_iterate_of_le_mul {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsSymmetricRelaxedTriangle s ϱ) {f : X → X} {c : ℝ} (hc : c < 1)
    (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X) :
    BMetric.IsCauchySeq ϱ (fun n ↦ f^[n] x₀) :=
  (isCauchySeq_iff_pasicki hϱ).mpr
    ⟨tendsto_succ_iterate_of_le_mul hϱ.nonneg hc hf x₀,
      (pasickiShiftCondition_iterate_of_le_mul hϱ.pos hϱ.nonneg hc hf
        x₀).pasickiSmallShiftCondition⟩

/-- Every Picard orbit of a contraction $\varrho(f x, f y) \le c \varrho(x, y)$ ($c < 1$) in a
$db$-metric space is zero-Cauchy via Pasicki's Cauchy criterion. -/
theorem IsDbMetric.isCauchySeq_iterate_of_le_mul {s : ℝ} {ϱ : X → X → ℝ} (hϱ : IsDbMetric s ϱ)
    {f : X → X} {c : ℝ} (hc : c < 1) (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X) :
    BMetric.IsCauchySeq ϱ (fun n ↦ f^[n] x₀) :=
  (hϱ.isCauchySeq_iff_pasicki).mpr
    ⟨tendsto_succ_iterate_of_le_mul hϱ.nonneg hc hf x₀,
      (pasickiShiftCondition_iterate_of_le_mul hϱ.pos hϱ.nonneg hc hf
        x₀).pasickiSmallShiftCondition⟩

/-- Double-limit formulation $\lim_{m, n \to \infty} \varrho(f^m x_0, f^n x_0) = 0$ for Picard
orbits of a contraction in a $db$-metric space via Pasicki's Cauchy criterion. -/
theorem IsDbMetric.tendsto_prod_iterate_of_le_mul {s : ℝ} {ϱ : X → X → ℝ} (hϱ : IsDbMetric s ϱ)
    {f : X → X} {c : ℝ} (hc : c < 1) (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) (x₀ : X) :
    Tendsto (fun p : ℕ × ℕ ↦ ϱ (f^[p.1] x₀) (f^[p.2] x₀)) (atTop ×ˢ atTop) (nhds 0) :=
  (hϱ.tendsto_prod_atTop_nhds_zero_iff_pasicki).mpr
    ⟨tendsto_succ_iterate_of_le_mul hϱ.nonneg hc hf x₀,
      (pasickiShiftCondition_iterate_of_le_mul hϱ.pos hϱ.nonneg hc hf
        x₀).pasickiSmallShiftCondition⟩

/-- Any two fixed points of a mapping satisfying $\varrho(f x, f y) \le c \varrho(x, y)$ with
$c < 1$ in a $db$-metric space coincide. -/
theorem IsDbMetric.eq_of_isFixedPt_of_le_mul {s : ℝ} {ϱ : X → X → ℝ} (hϱ : IsDbMetric s ϱ)
    {f : X → X} {c : ℝ} (hc : c < 1) (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y)
    {p q : X} (hp : Function.IsFixedPt f p) (hq : Function.IsFixedPt f q) : p = q := by
  have hle : ϱ p q ≤ c * ϱ p q := by simpa [hp.eq, hq.eq] using hf p q
  have hzero : ϱ p q = 0 := by nlinarith [hϱ.nonneg p q]
  exact hϱ.eq_of_eq_zero hzero

/-- Every fixed point $p$ of a contraction $\varrho(f x, f y) \le c \varrho(x, y)$ ($c < 1$) on a
nonnegative carrier has vanishing self-distance $\varrho(p, p) = 0$. -/
theorem IsDbMetric.self_eq_zero_of_isFixedPt_of_le_mul {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) {f : X → X} {c : ℝ} (hc : c < 1)
    (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) {p : X} (hp : Function.IsFixedPt f p) :
    ϱ p p = 0 := by
  have hle : ϱ p p ≤ c * ϱ p p := by simpa [hp.eq] using hf p p
  nlinarith [hϱ.nonneg p p]

/-- Any sequential limit $l$ of a Picard orbit $x_n = f^n x_0$ of a contraction
$\varrho(f x, f y) \le c \varrho(x, y)$ ($c < 1$) in a $db$-metric space is a fixed point of $f$. -/
theorem IsDbMetric.isFixedPt_of_convergesTo_iterate_of_le_mul {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) {f : X → X} {c : ℝ}
    (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) {x₀ l : X}
    (hl : BMetric.ConvergesTo ϱ (fun n ↦ f^[n] x₀) l) :
    Function.IsFixedPt f l := by
  let c' : ℝ := max c 0
  have hf' : ∀ x y, ϱ (f x) (f y) ≤ c' * ϱ x y := fun x y ↦
    (hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (hϱ.nonneg x y))
  have ht0 : Tendsto (fun n ↦ ϱ (f^[n] x₀) l) atTop (nhds 0) := BMetric.convergesTo_iff.mp hl
  have ht1 : Tendsto (fun n ↦ ϱ (f^[n + 1] x₀) l) atTop (nhds 0) :=
    BMetric.convergesTo_iff.mp (hl.shift 1)
  have hupper :
      Tendsto (fun n ↦ s * (c' * ϱ (f^[n] x₀) l + ϱ (f^[n + 1] x₀) l)) atTop (nhds 0) := by
    simpa using ((ht0.const_mul c').add ht1).const_mul s
  have hbound : ∀ n : ℕ, ϱ (f l) l ≤ s * (c' * ϱ (f^[n] x₀) l + ϱ (f^[n + 1] x₀) l) := by
    intro n
    have htri : ϱ (f l) l ≤ s * (ϱ (f l) (f^[n + 1] x₀) + ϱ (f^[n + 1] x₀) l) :=
      hϱ.triangle (f l) (f^[n + 1] x₀) l
    have hstep : ϱ (f l) (f^[n + 1] x₀) ≤ c' * ϱ (f^[n] x₀) l := by
      rw [Function.iterate_succ_apply', ← hϱ.symm l (f^[n] x₀)]
      exact hf' l (f^[n] x₀)
    exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add_left hstep _) hϱ.s_nonneg)
  have hconst : Tendsto (fun _ : ℕ ↦ ϱ (f l) l) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ hϱ.nonneg (f l) l) hbound
  exact hϱ.eq_of_eq_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Once a fixed point $p$ of $f$ exists under $\varrho(f x, f y) \le c \varrho(x, y)$ with $c < 1$
and $\varrho \ge 0$, every Picard orbit $n \mapsto f^n x_0$ converges to $p$. -/
theorem IsDbMetric.convergesTo_iterate_of_isFixedPt_of_le_mul {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) {f : X → X} {c : ℝ} (hc : c < 1)
    (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) {p : X} (hp : Function.IsFixedPt f p) (x₀ : X) :
    BMetric.ConvergesTo ϱ (fun n ↦ f^[n] x₀) p := by
  rw [BMetric.convergesTo_iff]
  let c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'1 : c' < 1 := max_lt hc zero_lt_one
  have hf' : ∀ x y, ϱ (f x) (f y) ≤ c' * ϱ x y := fun x y ↦
    (hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (hϱ.nonneg x y))
  have hupper : Tendsto (fun n : ℕ ↦ c' ^ n * ϱ x₀ p) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc'0 hc'1).mul_const (ϱ x₀ p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ hϱ.nonneg _ _) (fun n ↦ ?_)
  have hp_iter : f^[n] p = p := hp.iterate n
  simpa [hp_iter] using iterate_le_pow_mul_of_le_mul hϱ.nonneg hf' n x₀ p

/-- Banach fixed-point theorem on nonempty complete $db$-metric spaces deduced from Pasicki's
Cauchy criterion: if $c < 1$ and $\varrho(f x, f y) \le c \varrho(x, y)$ for all $x, y \in X$,
then $f$ admits a unique fixed point in $X$. -/
theorem IsDbMetric.existsUnique_fixedPt_of_le_mul [Nonempty X] {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) (hcomp : BMetric.IsComplete ϱ) {f : X → X} {c : ℝ} (hc : c < 1)
    (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) :
    ∃! p : X, Function.IsFixedPt f p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases hcomp (fun n ↦ f^[n] x₀) (hϱ.isCauchySeq_iterate_of_le_mul hc hf x₀) with ⟨p, hp⟩
  have hfix : Function.IsFixedPt f p := hϱ.isFixedPt_of_convergesTo_iterate_of_le_mul hf hp
  exact ⟨p, hfix, fun q hq ↦ hϱ.eq_of_isFixedPt_of_le_mul hc hf hq hfix⟩

/-- Full Banach fixed-point package on nonempty complete $db$-metric spaces: existence and
uniqueness of the fixed point $p$, vanishing self-distance $\varrho(p, p) = 0$, and convergence of
every Picard orbit $f^n x_0 \to p$. -/
theorem IsDbMetric.exists_fixedPt_and_convergesTo_iterate_of_le_mul [Nonempty X] {s : ℝ}
    {ϱ : X → X → ℝ} (hϱ : IsDbMetric s ϱ) (hcomp : BMetric.IsComplete ϱ)
    {f : X → X} {c : ℝ} (hc : c < 1) (hf : ∀ x y, ϱ (f x) (f y) ≤ c * ϱ x y) :
    ∃ p : X, Function.IsFixedPt f p ∧ (∀ q : X, Function.IsFixedPt f q → q = p) ∧
      ϱ p p = 0 ∧ ∀ x₀ : X, BMetric.ConvergesTo ϱ (fun n ↦ f^[n] x₀) p := by
  rcases hϱ.existsUnique_fixedPt_of_le_mul hcomp hc hf with ⟨p, hp, huniq⟩
  exact ⟨p, hp, huniq, hϱ.self_eq_zero_of_isFixedPt_of_le_mul hc hf hp,
    hϱ.convergesTo_iterate_of_isFixedPt_of_le_mul hc hf hp⟩

/-- Interoperability bridge: every Picard orbit of a `BMetric.IsContraction ϱ c f` in a $db$-metric
space is zero-Cauchy. -/
theorem IsDbMetric.isCauchySeq_iterate_of_isContraction {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) {f : X → X} {c : ℝ} (hf : BMetric.IsContraction ϱ c f) (x₀ : X) :
    BMetric.IsCauchySeq ϱ (fun n ↦ f^[n] x₀) :=
  hϱ.isCauchySeq_iterate_of_le_mul hf.2.1 hf.2.2 x₀

/-- Interoperability bridge: every `BMetric.IsContraction ϱ c f` on a nonempty complete $db$-metric
space admits a unique fixed point. -/
theorem IsDbMetric.existsUnique_fixedPt_of_isContraction [Nonempty X] {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) (hcomp : BMetric.IsComplete ϱ)
    {f : X → X} {c : ℝ} (hf : BMetric.IsContraction ϱ c f) :
    ∃! p : X, Function.IsFixedPt f p :=
  hϱ.existsUnique_fixedPt_of_le_mul hcomp hf.2.1 hf.2.2

/-- Interoperability bridge: once $p$ is a fixed point of a `BMetric.IsContraction ϱ c f` in a
$db$-metric space, every Picard orbit $n \mapsto f^n x_0$ converges to $p$. -/
theorem IsDbMetric.convergesTo_iterate_of_isContraction {s : ℝ} {ϱ : X → X → ℝ}
    (hϱ : IsDbMetric s ϱ) {f : X → X} {c : ℝ} (hf : BMetric.IsContraction ϱ c f)
    {p : X} (hp : Function.IsFixedPt f p) (x₀ : X) :
    BMetric.ConvergesTo ϱ (fun n ↦ f^[n] x₀) p :=
  hϱ.convergesTo_iterate_of_isFixedPt_of_le_mul hf.2.1 hf.2.2 hp x₀

end BanachContraction

/-! ### Non-Degenerate Strictly Dislocated $s = 2$ Contraction Witness -/

section DislocatedContractionWitness

/-- Canonical contraction $f(p_1, p_2) = (p_1 / 2 + 1, p_2 / 3)$ on the complete strictly
dislocated $s = 2$ $db$-metric space $(\mathbb{R} \times \mathbb{R}, \mathrm{dislocatedSqDist})$. -/
noncomputable def dislocatedContractionMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / 2 + 1, p.2 / 3)

/-- Definitional unfolding of `dislocatedContractionMap`. -/
lemma dislocatedContractionMap_def (p : ℝ × ℝ) :
    dislocatedContractionMap p = (p.1 / 2 + 1, p.2 / 3) := rfl

/-- Pointwise evaluation formula for `dislocatedContractionMap`. -/
@[simp, grind =]
lemma dislocatedContractionMap_apply (p : ℝ × ℝ) :
    dislocatedContractionMap p = (p.1 / 2 + 1, p.2 / 3) := rfl

/-- `dislocatedContractionMap` contracts `dislocatedSqDist` by the factor $c = 1/4 < 1$. -/
theorem dislocatedSqDist_dislocatedContractionMap_le (p q : ℝ × ℝ) :
    dislocatedSqDist (dislocatedContractionMap p) (dislocatedContractionMap q) ≤
      (1 / 4) * dislocatedSqDist p q := by
  simp only [dislocatedSqDist_apply, dislocatedContractionMap_apply]
  have h1 : (p.1 / 2 + 1 - (q.1 / 2 + 1)) ^ 2 = (1 / 4) * (p.1 - q.1) ^ 2 := by ring
  have h2 : (max |p.2 / 3| |q.2 / 3|) ^ 2 ≤ (1 / 4) * (max |p.2| |q.2|) ^ 2 := by
    rcases le_total |p.2 / 3| |q.2 / 3| with hpq | hqp
    · rw [max_eq_right hpq, sq_abs]
      have hsq : (q.2 / 3) ^ 2 = (1 / 9) * |q.2| ^ 2 := by
        rw [sq_abs]
        ring
      have hmax : |q.2| ^ 2 ≤ (max |p.2| |q.2|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right |p.2| |q.2|) 2
      linarith [sq_nonneg (max |p.2| |q.2|)]
    · rw [max_eq_left hqp, sq_abs]
      have hsq : (p.2 / 3) ^ 2 = (1 / 9) * |p.2| ^ 2 := by
        rw [sq_abs]
        ring
      have hmax : |p.2| ^ 2 ≤ (max |p.2| |q.2|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_left |p.2| |q.2|) 2
      linarith [sq_nonneg (max |p.2| |q.2|)]
  linarith

/-- `dislocatedContractionMap` satisfies `BMetric.IsContraction` on
$(\mathbb{R} \times \mathbb{R}, \mathrm{dislocatedSqDist})$ with constant $c = 1/4$. -/
theorem isContraction_dislocatedSqDist_dislocatedContractionMap :
    BMetric.IsContraction dislocatedSqDist (1 / 4) dislocatedContractionMap :=
  ⟨by norm_num, by norm_num, dislocatedSqDist_dislocatedContractionMap_le⟩

/-- The initial point $p_0 = (0, 3)$ has strictly positive self-distance
$\mathrm{dislocatedSqDist}((0, 3), (0, 3)) = 9 > 0$. -/
theorem dislocatedSqDist_zero_three_self :
    dislocatedSqDist (0, 3) (0, 3) = 9 := by
  norm_num [dislocatedSqDist_apply]

/-- Starting from the strictly dislocated point $p_0 = (0, 3)$, the Picard orbit of
`dislocatedContractionMap` satisfies both consecutive-step convergence and
`PasickiSmallShiftCondition` with $s = 2$, and is zero-Cauchy under `dislocatedSqDist`. -/
theorem isCauchySeq_dislocatedContractionMap_zero_three :
    Tendsto (fun n ↦ dislocatedSqDist (dislocatedContractionMap^[n + 1] (0, 3))
        (dislocatedContractionMap^[n] (0, 3))) atTop (nhds 0) ∧
      PasickiSmallShiftCondition 2 dislocatedSqDist
        (fun n ↦ dislocatedContractionMap^[n] (0, 3)) ∧
      BMetric.IsCauchySeq dislocatedSqDist (fun n ↦ dislocatedContractionMap^[n] (0, 3)) := by
  have hc : BMetric.IsCauchySeq dislocatedSqDist (fun n ↦ dislocatedContractionMap^[n] (0, 3)) :=
    isDbMetric_two_dislocatedSqDist.isCauchySeq_iterate_of_isContraction
      isContraction_dislocatedSqDist_dislocatedContractionMap (0, 3)
  rcases (isDbMetric_two_dislocatedSqDist.isCauchySeq_iff_pasicki).mp hc with ⟨hsucc, hsmall⟩
  exact ⟨hsucc, hsmall, hc⟩

/-- Characterization of fixed points of `dislocatedContractionMap`: $(2, 0)$ is its unique fixed
point. -/
theorem isFixedPt_dislocatedContractionMap_iff (p : ℝ × ℝ) :
    Function.IsFixedPt dislocatedContractionMap p ↔ p = (2, 0) := by
  constructor
  · intro hp
    have heq : (p.1 / 2 + 1, p.2 / 3) = (p.1, p.2) := hp.eq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    ext <;> linarith
  · rintro rfl
    ext <;> norm_num [dislocatedContractionMap_apply]

/-- Every Picard orbit of `dislocatedContractionMap` (in particular from the strictly dislocated
initial point $(0, 3)$) converges under `dislocatedSqDist` to the unique fixed point $(2, 0)$. -/
theorem convergesTo_dislocatedContractionMap_iterate (p₀ : ℝ × ℝ) :
    BMetric.ConvergesTo dislocatedSqDist (fun n ↦ dislocatedContractionMap^[n] p₀) (2, 0) :=
  isDbMetric_two_dislocatedSqDist.convergesTo_iterate_of_isFixedPt_of_le_mul
    (by norm_num : (1 / 4 : ℝ) < 1) dislocatedSqDist_dislocatedContractionMap_le
    ((isFixedPt_dislocatedContractionMap_iff (2, 0)).mpr rfl) p₀

end DislocatedContractionWitness

end Papers.arxiv_2604_14173
