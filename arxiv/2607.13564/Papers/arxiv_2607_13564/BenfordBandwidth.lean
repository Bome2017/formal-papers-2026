module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Roy
Cerqueti, Marco Ventura, "Manipulation testing based on Benford's Law for discrete scores",
arXiv:2607.13564 (v1), https://arxiv.org/abs/2607.13564. Original paper copyright (c) 2026
Roy Cerqueti, Marco Ventura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and counterexamples formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2607_13564.BenfordDistribution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Score Distributions, Cutoff Support Partition, and Optimal Benford Bandwidth

Formalization of Section 3 of Cerqueti and Ventura, *"Manipulation testing based on
Benford's Law for discrete scores"* (`arXiv:2607.13564v1`), building on
`Papers.arxiv_2607_13564.BenfordDistribution`:

- `Papers.arxiv_2607_13564.DiscreteScoreDist`: finite-support discrete probability distributions
  $f : \mathbb{R} \to \mathbb{R}$ on $g(R_i) \subseteq \mathbb{R}$, with half-open interval
  probabilities `intervalProb`, Borel measure embedding `toMeasure`, empirical sample construction
  `ofSample` bridged to the empirical Dirac average measure (`toMeasure_ofSample`), cutoff support
  partitions `supportLe` ($g^{(-)}(R_i)$) / `supportGt` ($g^{(+)}(R_i)$) and half-open cutoff
  masses `leftHalfMass` / `rightHalfMass`, and cutoff reflection symmetry `IsSymmetricAt`.
- `Papers.arxiv_2607_13564.rightGridPoint`, `Papers.arxiv_2607_13564.leftGridPoint`,
  `Papers.arxiv_2607_13564.IsRightBenfordThresholds`,
  `Papers.arxiv_2607_13564.IsLeftBenfordThresholds`,
  `Papers.arxiv_2607_13564.BenfordBandwidthHierarchy`: the nested $9$-bin Benford quantile
  threshold construction (Eqs. (2)--(6)), proving strict window shrinking
  (`rightWindow_strictAnti`, `leftWindow_strictMono`) and exact geometric decay
  $\gamma_{n+1}^{(\pm)} = B_1^n \gamma_1^{(\pm)}$ (`rightWindow_mass_eq_pow`,
  `leftWindow_mass_eq_pow`).
- `Papers.arxiv_2607_13564.rightSideBinShares`, `Papers.arxiv_2607_13564.leftSideBinShares`,
  `Papers.arxiv_2607_13564.optimalBandwidthIndex`: normalized $9$-bin side histograms (Eq. (8)
  with unit observation counts), simplex validity, zero-MAD consistency at theoretical Benford
  thresholds, and the $\alpha$-optimal bandwidth selection rule $n_\alpha^\star$ (Eq. (11)).

## Source correspondence

- `main_V9.tex` (`arXiv:2607.13564v1`):
  - Section 3.1 (`sec:BW`, lines 137--167, Eqs. (2) and (3)):
    `Papers.arxiv_2607_13564.DiscreteScoreDist`,
    `Papers.arxiv_2607_13564.DiscreteScoreDist.supportLe`,
    `Papers.arxiv_2607_13564.DiscreteScoreDist.supportGt`,
    `Papers.arxiv_2607_13564.DiscreteScoreDist.leftHalfMass`,
    `Papers.arxiv_2607_13564.DiscreteScoreDist.rightHalfMass`,
    `Papers.arxiv_2607_13564.IsRightBenfordThresholds`,
    `Papers.arxiv_2607_13564.IsLeftBenfordThresholds`
  - Section 3.1 (lines 174--225, Eqs. (4)--(7), Notation 1, Figure 1):
    `Papers.arxiv_2607_13564.BenfordBandwidthHierarchy`
  - Section 3.1 (lines 229--277, Eq. (8), `MAD_n^{(\pm)}`, Eq. (11)):
    `Papers.arxiv_2607_13564.DiscreteScoreDist.ofSample`,
    `Papers.arxiv_2607_13564.rightSideBinShares`,
    `Papers.arxiv_2607_13564.leftSideBinShares`,
    `Papers.arxiv_2607_13564.optimalBandwidthIndex`
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2607_13564

/-! ### Discrete Score Distributions and Measure / Empirical Sample Bridges -/

/-- A discrete real-valued score distribution with finite support `support : Finset ℝ` and
probability mass function `pmf : ℝ → ℝ`, corresponding to `g(R_i)` and `f` in Section 3.1. -/
@[ext]
structure DiscreteScoreDist where
  /-- Finite support $g(R_i) \subseteq \mathbb{R}$ of the discrete running variable. -/
  support : Finset ℝ
  /-- Probability mass function $f : \mathbb{R} \to \mathbb{R}$ of the discrete score. -/
  pmf : ℝ → ℝ
  /-- Nonnegativity of point masses. -/
  nonneg : ∀ x : ℝ, 0 ≤ pmf x
  /-- Unit total probability mass over the finite support. -/
  sum_eq_one : ∑ x ∈ support, pmf x = 1
  /-- Vanishing of the probability mass function outside `support`. -/
  eq_zero_of_notMem : ∀ x : ℝ, x ∉ support → pmf x = 0

namespace DiscreteScoreDist

/-- Every point mass of a `DiscreteScoreDist` is at most $1$. -/
theorem le_one (d : DiscreteScoreDist) (x : ℝ) : d.pmf x ≤ 1 := by
  by_cases hx : x ∈ d.support
  · rw [← d.sum_eq_one]
    exact Finset.single_le_sum (fun y _ ↦ d.nonneg y) hx
  · rw [d.eq_zero_of_notMem x hx]
    exact zero_le_one

/-- The finite support of a `DiscreteScoreDist` is nonempty. -/
theorem support_nonempty (d : DiscreteScoreDist) : d.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := d.sum_eq_one
  rw [h, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- Probability mass $\sum_{x \in g(R_i)} f(x) \mathbf{1}(x \in [a, b))$ assigned by `d` to the
half-open interval $[a, b)$. -/
noncomputable def intervalProb (d : DiscreteScoreDist) (a b : ℝ) : ℝ :=
  ∑ x ∈ d.support, if a ≤ x ∧ x < b then d.pmf x else 0

theorem intervalProb_def (d : DiscreteScoreDist) (a b : ℝ) :
    d.intervalProb a b = ∑ x ∈ d.support, if a ≤ x ∧ x < b then d.pmf x else 0 :=
  rfl

@[simp, grind =]
theorem intervalProb_apply (d : DiscreteScoreDist) (a b : ℝ) :
    d.intervalProb a b = ∑ x ∈ d.support, if a ≤ x ∧ x < b then d.pmf x else 0 :=
  rfl

/-- Nonnegativity of half-open interval probability. -/
theorem intervalProb_nonneg (d : DiscreteScoreDist) (a b : ℝ) : 0 ≤ d.intervalProb a b := by
  rw [intervalProb_apply]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact d.nonneg x
  · exact le_rfl

/-- Upper bound `d.intervalProb a b ≤ 1`. -/
theorem intervalProb_le_one (d : DiscreteScoreDist) (a b : ℝ) : d.intervalProb a b ≤ 1 := by
  rw [intervalProb_apply, ← d.sum_eq_one]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact d.nonneg x

/-- Empty half-open interval $[a, b)$ with $b \le a$ carries zero probability mass. -/
theorem intervalProb_eq_zero_of_le (d : DiscreteScoreDist) {a b : ℝ} (hab : b ≤ a) :
    d.intervalProb a b = 0 := by
  rw [intervalProb_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with h
  · exact absurd (h.1.trans_lt h.2) (not_lt.mpr hab)
  · rfl

/-- Additivity of half-open interval mass across adjacent intervals $[a, b)$ and $[b, c)$
whenever $a \le b \le c$. -/
theorem intervalProb_add_intervalProb (d : DiscreteScoreDist) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    d.intervalProb a b + d.intervalProb b c = d.intervalProb a c := by
  simp_rw [intervalProb_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxb : x < b
  · have h1 : a ≤ x ∧ x < b ↔ a ≤ x := ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxb⟩⟩
    have h2 : ¬ (b ≤ x ∧ x < c) := fun h ↦ (not_le.mpr hxb) h.1
    have h3 : a ≤ x ∧ x < c ↔ a ≤ x := ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxb.trans_le hbc⟩⟩
    simp [h1, h2, h3]
  · have hbx : b ≤ x := not_lt.mp hxb
    have h1 : ¬ (a ≤ x ∧ x < b) := fun h ↦ hxb h.2
    have h2 : b ≤ x ∧ x < c ↔ x < c := ⟨fun h ↦ h.2, fun h ↦ ⟨hbx, h⟩⟩
    have h3 : a ≤ x ∧ x < c ↔ x < c := ⟨fun h ↦ h.2, fun h ↦ ⟨hab.trans hbx, h⟩⟩
    simp [h1, h2, h3]

/-- Monotonicity of half-open interval mass under interval inclusion. -/
theorem intervalProb_mono (d : DiscreteScoreDist) {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    d.intervalProb a₁ b₁ ≤ d.intervalProb a₂ b₂ := by
  simp_rw [intervalProb_apply]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨ha.trans h1.1, h1.2.trans_le hb⟩ h2
  · exact d.nonneg x
  · exact le_rfl

/-- Equivalence with the left half-line sum when `a` lower-bounds `d.support`. -/
theorem intervalProb_eq_sum_support_lt (d : DiscreteScoreDist) {a C : ℝ}
    (ha : ∀ x ∈ d.support, a ≤ x) :
    d.intervalProb a C = ∑ x ∈ d.support, if x < C then d.pmf x else 0 := by
  rw [intervalProb_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp [ha x hx]

/-- Equivalence with the right half-line sum when `b` strictly upper-bounds `d.support`. -/
theorem intervalProb_eq_sum_support_ge (d : DiscreteScoreDist) {C b : ℝ}
    (hb : ∀ x ∈ d.support, x < b) :
    d.intervalProb C b = ∑ x ∈ d.support, if C ≤ x then d.pmf x else 0 := by
  rw [intervalProb_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp [hb x hx]

/-- Filtered-finset representation of `intervalProb`. -/
theorem intervalProb_eq_sum_filter (d : DiscreteScoreDist) (a b : ℝ) :
    d.intervalProb a b = ∑ x ∈ d.support.filter (fun x ↦ a ≤ x ∧ x < b), d.pmf x := by
  rw [intervalProb_apply, Finset.sum_filter]

/-- Borel probability measure on $\mathbb{R}$ associated to a discrete score distribution `d`. -/
noncomputable def toMeasure (d : DiscreteScoreDist) : Measure ℝ :=
  ∑ x ∈ d.support, ENNReal.ofReal (d.pmf x) • Measure.dirac x

theorem toMeasure_def (d : DiscreteScoreDist) :
    d.toMeasure = ∑ x ∈ d.support, ENNReal.ofReal (d.pmf x) • Measure.dirac x :=
  rfl

@[simp, grind =]
theorem toMeasure_apply (d : DiscreteScoreDist) (s : Set ℝ) :
    d.toMeasure s = ∑ x ∈ d.support, ENNReal.ofReal (d.pmf x) * Measure.dirac x s := by
  simp [toMeasure_def]

/-- `d.toMeasure` is a Borel probability measure on $\mathbb{R}$. -/
@[instance]
theorem isProbabilityMeasure_toMeasure (d : DiscreteScoreDist) :
    IsProbabilityMeasure d.toMeasure where
  measure_univ := by
    rw [toMeasure_apply]
    simp_rw [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ d.nonneg x), d.sum_eq_one, ENNReal.ofReal_one]

/-- Exact bridge between `d.intervalProb a b` and the Borel measure `d.toMeasure.real [a, b)`. -/
theorem toMeasure_real_Ico (d : DiscreteScoreDist) (a b : ℝ) :
    d.toMeasure.real (Set.Ico a b) = d.intervalProb a b := by
  classical
  rw [Measure.real, toMeasure_apply]
  have hterm :
      ∑ x ∈ d.support, ENNReal.ofReal (d.pmf x) * Measure.dirac x (Set.Ico a b) =
        ∑ x ∈ d.support, ENNReal.ofReal (if a ≤ x ∧ x < b then d.pmf x else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Ico]
    by_cases hx : x ∈ Set.Ico a b
    · rw [Set.mem_Ico] at hx
      simp [hx]
    · rw [Set.mem_Ico] at hx
      simp [hx]
  have hnonneg : ∀ x ∈ d.support, 0 ≤ if a ≤ x ∧ x < b then d.pmf x else 0 := fun x _ ↦ by
    split_ifs
    · exact d.nonneg x
    · exact le_rfl
  rw [hterm, ← ENNReal.ofReal_sum_of_nonneg hnonneg,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hnonneg), intervalProb_apply]

/-- Empirical discrete score distribution induced by a nonempty finite sample
$r : \iota \to \mathbb{R}$ (`\mathcal{R} = \{r_1, \dots, r_K\}` in Section 3.1). -/
noncomputable def ofSample {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    DiscreteScoreDist where
  support := by
    classical
    exact Finset.univ.image r
  pmf x := by
    classical
    exact (((Finset.univ.filter fun k : ι ↦ r k = x).card : ℝ) / (Fintype.card ι : ℝ))
  nonneg x := by
    classical
    positivity
  sum_eq_one := by
    classical
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hfiber :
        ∑ x ∈ Finset.univ.image r, (Finset.univ.filter fun k : ι ↦ r k = x).card =
          (Finset.univ : Finset ι).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ)
        (t := Finset.univ.image r) (fun k _ ↦ Finset.mem_image_of_mem r (Finset.mem_univ k))).symm
    rw [hfiber, Finset.card_univ, div_self hcard_pos.ne']
  eq_zero_of_notMem x hx := by
    classical
    have hempty : (Finset.univ.filter fun k : ι ↦ r k = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hkx
      exact hx (hkx ▸ Finset.mem_image_of_mem r (Finset.mem_univ k))
    simp [hempty]

/-- Pointwise mass formula for `DiscreteScoreDist.ofSample`. -/
@[simp, grind =]
theorem ofSample_pmf {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (x : ℝ) :
    (ofSample r).pmf x = by
      classical
      exact (((Finset.univ.filter fun k : ι ↦ r k = x).card : ℝ) / (Fintype.card ι : ℝ)) := by
  classical
  simp [ofSample]

/-- Support formula for `DiscreteScoreDist.ofSample`. -/
@[simp, grind =]
theorem ofSample_support {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    (ofSample r).support = by classical exact Finset.univ.image r := by
  classical
  simp [ofSample]

/-- Interval probability of `DiscreteScoreDist.ofSample r` equals the empirical fraction of
sample points falling into $[a, b)$. -/
theorem intervalProb_ofSample {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (a b : ℝ) :
    (ofSample r).intervalProb a b = by
      classical
      exact (((Finset.univ.filter fun k : ι ↦ a ≤ r k ∧ r k < b).card : ℝ) /
        (Fintype.card ι : ℝ)) := by
  classical
  rw [intervalProb_apply]
  have hsum :
      ∑ x ∈ (ofSample r).support,
        (if a ≤ x ∧ x < b then (ofSample r).pmf x else 0) =
        ∑ x ∈ Finset.univ.image r,
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
            if a ≤ r k ∧ r k < b then (1 : ℝ) / (Fintype.card ι : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ofSample_pmf]
    by_cases hx : a ≤ x ∧ x < b
    · have hinner :
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
            (if a ≤ r k ∧ r k < b then (1 : ℝ) / (Fintype.card ι : ℝ) else 0) =
            ∑ _k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
              ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(Finset.mem_filter.mp hk).2]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hinner, Finset.sum_const, nsmul_eq_mul,
        mul_one_div]
    · have hinner :
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
            (if a ≤ r k ∧ r k < b then (1 : ℝ) / (Fintype.card ι : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [(Finset.mem_filter.mp hk).2]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), hinner]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (fun k (_ : k ∈ Finset.univ) ↦ Finset.mem_image_of_mem r (Finset.mem_univ k))
    (fun k ↦ if a ≤ r k ∧ r k < b then (1 : ℝ) / (Fintype.card ι : ℝ) else 0)
  rw [hsum, hfib]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    div_eq_mul_inv, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp

/-- Measure bridge identifying `(DiscreteScoreDist.ofSample r).toMeasure` with the empirical
probability measure `∑ k : ι, ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (r k)`. -/
theorem toMeasure_ofSample {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    (ofSample r).toMeasure =
      ∑ k : ι, ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (r k) := by
  classical
  rw [toMeasure_def]
  have hsmul : ∀ (n : ℕ) (c : ℝ≥0∞) (μ : Measure ℝ),
      n • (c • μ) = ((n : ℝ≥0∞) * c) • μ := fun n c μ ↦ by
    rw [← smul_eq_mul, smul_assoc, Nat.cast_smul_eq_nsmul]
  have hterm :
      ∑ x ∈ (ofSample r).support, ENNReal.ofReal ((ofSample r).pmf x) • Measure.dirac x =
        ∑ x ∈ Finset.univ.image r,
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
            ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (r k) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ofSample_pmf]
    have hdir :
        ∑ k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
          ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (r k) =
          ∑ _k ∈ Finset.univ.filter (fun k : ι ↦ r k = x),
            ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac x := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
    have hcoeff :
        ENNReal.ofReal
            (((Finset.univ.filter fun k : ι ↦ r k = x).card : ℝ) / (Fintype.card ι : ℝ)) =
          ((Finset.univ.filter fun k : ι ↦ r k = x).card : ℝ≥0∞) *
            ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
    rw [hdir, Finset.sum_const, hsmul, ← hcoeff]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (fun k (_ : k ∈ Finset.univ) ↦ Finset.mem_image_of_mem r (Finset.mem_univ k))
    (fun k ↦ ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (r k))
  rw [hterm, hfib]

/-! ### Cutoff Support Split and Reflection Symmetry -/

/-- Left-of-cutoff support $g^{(-)}(R_i) = \{x \in g(R_i) \mid x \le C\}$. -/
noncomputable def supportLe (d : DiscreteScoreDist) (C : ℝ) : Finset ℝ :=
  d.support.filter (· ≤ C)

/-- Right-of-cutoff support $g^{(+)}(R_i) = \{x \in g(R_i) \mid x > C\}$. -/
noncomputable def supportGt (d : DiscreteScoreDist) (C : ℝ) : Finset ℝ :=
  d.support.filter (C < ·)

@[simp, grind =]
theorem supportLe_apply (d : DiscreteScoreDist) (C : ℝ) :
    d.supportLe C = d.support.filter (· ≤ C) :=
  rfl

@[simp, grind =]
theorem supportGt_apply (d : DiscreteScoreDist) (C : ℝ) :
    d.supportGt C = d.support.filter (C < ·) :=
  rfl

/-- Disjointness $g^{(-)}(R_i) \cap g^{(+)}(R_i) = \emptyset$. -/
theorem disjoint_supportLe_supportGt (d : DiscreteScoreDist) (C : ℝ) :
    Disjoint (d.supportLe C) (d.supportGt C) := by
  rw [supportLe_apply, supportGt_apply, Finset.disjoint_filter]
  intro x _ hx1 hx2
  exact (not_lt.mpr hx1) hx2

/-- Exhaustive partition $g^{(-)}(R_i) \cup g^{(+)}(R_i) = g(R_i)$. -/
theorem supportLe_union_supportGt (d : DiscreteScoreDist) (C : ℝ) :
    d.supportLe C ∪ d.supportGt C = d.support := by
  ext x
  simp only [supportLe_apply, supportGt_apply, Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (le_or_gt x C).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩

/-- Total mass decomposition across $g^{(-)}(R_i)$ and $g^{(+)}(R_i)$. -/
theorem sum_supportLe_add_sum_supportGt (d : DiscreteScoreDist) (C : ℝ) :
    ∑ x ∈ d.supportLe C, d.pmf x + ∑ x ∈ d.supportGt C, d.pmf x = 1 := by
  rw [← Finset.sum_union (d.disjoint_supportLe_supportGt C), d.supportLe_union_supportGt C,
    d.sum_eq_one]

/-- Strict left half-line mass $\sum_{x \in g(R_i)} f(x) \mathbf{1}(x < C)$ matching
$(-\infty, C)$ in `\eqref{eq:prop1}`. -/
noncomputable def leftHalfMass (d : DiscreteScoreDist) (C : ℝ) : ℝ :=
  ∑ x ∈ d.support, if x < C then d.pmf x else 0

/-- Weak right half-line mass $\sum_{x \in g(R_i)} f(x) \mathbf{1}(x \ge C)$ matching
$[C, +\infty)$ in `\eqref{eq:prop1}`. -/
noncomputable def rightHalfMass (d : DiscreteScoreDist) (C : ℝ) : ℝ :=
  ∑ x ∈ d.support, if C ≤ x then d.pmf x else 0

theorem leftHalfMass_def (d : DiscreteScoreDist) (C : ℝ) :
    d.leftHalfMass C = ∑ x ∈ d.support, if x < C then d.pmf x else 0 :=
  rfl

theorem rightHalfMass_def (d : DiscreteScoreDist) (C : ℝ) :
    d.rightHalfMass C = ∑ x ∈ d.support, if C ≤ x then d.pmf x else 0 :=
  rfl

@[simp, grind =]
theorem leftHalfMass_apply (d : DiscreteScoreDist) (C : ℝ) :
    d.leftHalfMass C = ∑ x ∈ d.support, if x < C then d.pmf x else 0 :=
  rfl

@[simp, grind =]
theorem rightHalfMass_apply (d : DiscreteScoreDist) (C : ℝ) :
    d.rightHalfMass C = ∑ x ∈ d.support, if C ≤ x then d.pmf x else 0 :=
  rfl

/-- Partition of total probability mass across $(-\infty, C)$ and $[C, +\infty)$. -/
theorem leftHalfMass_add_rightHalfMass (d : DiscreteScoreDist) (C : ℝ) :
    d.leftHalfMass C + d.rightHalfMass C = 1 := by
  simp_rw [leftHalfMass_apply, rightHalfMass_apply, ← Finset.sum_add_distrib]
  rw [← d.sum_eq_one]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x < C
  · simp [hx, not_le.mpr hx]
  · simp [hx, not_lt.mp hx]

/-- Relation between `leftHalfMass` and `supportLe` mass when an atom is present at $C$. -/
theorem leftHalfMass_eq_sum_supportLe_sub (d : DiscreteScoreDist) (C : ℝ) :
    d.leftHalfMass C = (∑ x ∈ d.supportLe C, d.pmf x) - d.pmf C := by
  rw [leftHalfMass_apply, supportLe_apply, Finset.sum_filter]
  by_cases hC : C ∈ d.support
  · rw [← Finset.add_sum_erase d.support (fun x ↦ if x < C then d.pmf x else 0) hC,
      ← Finset.add_sum_erase d.support (fun x ↦ if x ≤ C then d.pmf x else 0) hC]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, le_refl]
    have hrest :
        ∑ x ∈ d.support.erase C, (if x < C then d.pmf x else 0) =
          ∑ x ∈ d.support.erase C, (if x ≤ C then d.pmf x else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ C := Finset.ne_of_mem_erase hx
      simp [lt_iff_le_and_ne, hne]
    rw [hrest]
    ring
  · have hpmfC : d.pmf C = 0 := d.eq_zero_of_notMem C hC
    have hsum :
        ∑ x ∈ d.support, (if x < C then d.pmf x else 0) =
          ∑ x ∈ d.support, (if x ≤ C then d.pmf x else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ C := fun h ↦ hC (h ▸ hx)
      simp [lt_iff_le_and_ne, hne]
    rw [hsum, hpmfC, sub_zero]

/-- Relation between `rightHalfMass` and `supportGt` mass when an atom is present at $C$. -/
theorem rightHalfMass_eq_sum_supportGt_add (d : DiscreteScoreDist) (C : ℝ) :
    d.rightHalfMass C = (∑ x ∈ d.supportGt C, d.pmf x) + d.pmf C := by
  linarith [d.leftHalfMass_add_rightHalfMass C, d.sum_supportLe_add_sum_supportGt C,
    d.leftHalfMass_eq_sum_supportLe_sub C]

/-- Pointwise symmetry of a discrete score distribution around cutoff $C \in \mathbb{R}$:
$f(2C - x) = f(x)$ for all $x \in \mathbb{R}$. -/
def IsSymmetricAt (d : DiscreteScoreDist) (C : ℝ) : Prop :=
  ∀ x : ℝ, d.pmf (2 * C - x) = d.pmf x

theorem isSymmetricAt_def (d : DiscreteScoreDist) (C : ℝ) :
    d.IsSymmetricAt C = (∀ x : ℝ, d.pmf (2 * C - x) = d.pmf x) :=
  rfl

@[simp, grind =]
theorem isSymmetricAt_iff {d : DiscreteScoreDist} {C : ℝ} :
    d.IsSymmetricAt C ↔ ∀ x : ℝ, d.pmf (2 * C - x) = d.pmf x :=
  Iff.rfl

/-- Exact reflection identity for half-open intervals under `d.IsSymmetricAt C`:
for $a \le b$, $\mu([2C - b, 2C - a)) + f(a) = \mu([a, b)) + f(b)$. -/
theorem intervalProb_reflect_eq {d : DiscreteScoreDist} {C : ℝ} (hsym : d.IsSymmetricAt C)
    {a b : ℝ} (hab : a ≤ b) :
    d.intervalProb (2 * C - b) (2 * C - a) + d.pmf a = d.intervalProb a b + d.pmf b := by
  classical
  let s₀ : Finset ℝ := insert a (insert b d.support)
  let s : Finset ℝ := s₀ ∪ s₀.image (fun x ↦ 2 * C - x)
  have has : a ∈ s := Finset.mem_union_left _ (Finset.mem_insert_self a _)
  have hbs : b ∈ s :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
  have hs_sub : d.support ⊆ s := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have hs_refl : ∀ x ∈ s, 2 * C - x ∈ s := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx0)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx1
      have hy' : 2 * C - (2 * C - y) = y := by ring
      rw [hy']
      exact Finset.mem_union_left _ hy
  have hs_orig : ∀ {f : ℝ → ℝ}, (∀ x : ℝ, x ∉ d.support → f x = 0) →
      ∑ x ∈ d.support, f x = ∑ x ∈ s, f x :=
    fun hf ↦ Finset.sum_subset hs_sub fun x _ hx ↦ hf x hx
  have hL :
      d.intervalProb (2 * C - b) (2 * C - a) =
        ∑ x ∈ s, if 2 * C - b ≤ x ∧ x < 2 * C - a then d.pmf x else 0 := by
    rw [intervalProb_apply]
    exact hs_orig fun x hx ↦ by split_ifs <;> simp [d.eq_zero_of_notMem x hx]
  have hR :
      d.intervalProb a b = ∑ x ∈ s, if a ≤ x ∧ x < b then d.pmf x else 0 := by
    rw [intervalProb_apply]
    exact hs_orig fun x hx ↦ by split_ifs <;> simp [d.eq_zero_of_notMem x hx]
  have hbij :
      ∑ x ∈ s, (if 2 * C - b ≤ x ∧ x < 2 * C - a then d.pmf x else 0) =
        ∑ y ∈ s, (if a < y ∧ y ≤ b then d.pmf y else 0) := by
    refine Finset.sum_bij (fun x _ ↦ 2 * C - x) hs_refl (fun x₁ _ x₂ _ h ↦ by linarith)
      (fun y hy ↦ ⟨2 * C - y, hs_refl y hy, by ring⟩) fun x _ ↦ ?_
    rw [hsym x]
    have hcond : (2 * C - b ≤ x ∧ x < 2 * C - a) ↔ (a < 2 * C - x ∧ 2 * C - x ≤ b) :=
      ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
       fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rfl
  have heq_IccL :
      (∑ y ∈ s, if a < y ∧ y ≤ b then d.pmf y else 0) + d.pmf a =
        ∑ y ∈ s, if a ≤ y ∧ y ≤ b then d.pmf y else 0 := by
    rw [← Finset.add_sum_erase s (fun y ↦ if a < y ∧ y ≤ b then d.pmf y else 0) has,
      ← Finset.add_sum_erase s (fun y ↦ if a ≤ y ∧ y ≤ b then d.pmf y else 0) has]
    simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add, le_refl, hab, and_self]
    have herase :
        ∑ y ∈ s.erase a, (if a < y ∧ y ≤ b then d.pmf y else 0) =
          ∑ y ∈ s.erase a, (if a ≤ y ∧ y ≤ b then d.pmf y else 0) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : y ≠ a := Finset.ne_of_mem_erase hy
      simp [lt_iff_le_and_ne, hne.symm]
    rw [herase, add_comm]
  have heq_IccR :
      (∑ y ∈ s, if a ≤ y ∧ y < b then d.pmf y else 0) + d.pmf b =
        ∑ y ∈ s, if a ≤ y ∧ y ≤ b then d.pmf y else 0 := by
    rw [← Finset.add_sum_erase s (fun y ↦ if a ≤ y ∧ y < b then d.pmf y else 0) hbs,
      ← Finset.add_sum_erase s (fun y ↦ if a ≤ y ∧ y ≤ b then d.pmf y else 0) hbs]
    simp only [hab, lt_self_iff_false, and_false, ↓reduceIte, zero_add, le_refl, and_true]
    have herase :
        ∑ y ∈ s.erase b, (if a ≤ y ∧ y < b then d.pmf y else 0) =
          ∑ y ∈ s.erase b, (if a ≤ y ∧ y ≤ b then d.pmf y else 0) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : y ≠ b := Finset.ne_of_mem_erase hy
      simp [lt_iff_le_and_ne, hne]
    rw [herase, add_comm]
  rw [hL, hR, hbij]
  exact heq_IccL.trans heq_IccR.symm

/-- When boundary atoms at $a$ and $b$ vanish, reflection around $C$ preserves `intervalProb`. -/
theorem intervalProb_reflect {d : DiscreteScoreDist} {C : ℝ} (hsym : d.IsSymmetricAt C)
    {a b : ℝ} (hab : a ≤ b) (ha : d.pmf a = 0) (hb : d.pmf b = 0) :
    d.intervalProb (2 * C - b) (2 * C - a) = d.intervalProb a b := by
  have h := d.intervalProb_reflect_eq hsym hab
  rw [ha, hb, add_zero, add_zero] at h
  exact h

end DiscreteScoreDist

/-! ### 9-Bin Benford Grids and Iterative Bandwidth Hierarchy -/

section GridAndHierarchy

/-- Right-side $10$-point grid $C = X_0^{(+)} < X_1^{(+)} < \dots < X_8^{(+)} < X_9^{(+)} = U$
defining the $9$ Benford intervals $[X_j^{(+)}, X_{j+1}^{(+)})$ for $j \in \mathrm{Fin}\,9$. -/
def rightGridPoint (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) (k : Fin 10) : ℝ :=
  if h0 : k.1 = 0 then C
  else if h9 : k.1 = 9 then U
  else x ⟨k.1 - 1, by omega⟩

/-- Left-side $10$-point grid $C = X_0^{(-)} > X_1^{(-)} > \dots > X_8^{(-)} > X_9^{(-)} = L$
defining the $9$ Benford intervals $[X_{j+1}^{(-)}, X_j^{(-)})$ for $j \in \mathrm{Fin}\,9$. -/
def leftGridPoint (L : ℝ) (x : Fin 8 → ℝ) (C : ℝ) (k : Fin 10) : ℝ :=
  if h0 : k.1 = 0 then C
  else if h9 : k.1 = 9 then L
  else x ⟨k.1 - 1, by omega⟩

@[simp, grind =]
theorem rightGridPoint_zero (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) :
    rightGridPoint C x U 0 = C :=
  rfl

@[simp, grind =]
theorem rightGridPoint_last (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) :
    rightGridPoint C x U 9 = U :=
  rfl

@[simp, grind =]
theorem rightGridPoint_mid (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) (i : Fin 8) :
    rightGridPoint C x U ⟨i.1 + 1, by omega⟩ = x i := by
  have h9 : i.1 + 1 ≠ 9 := by omega
  simp [rightGridPoint, h9]

@[simp, grind =]
theorem leftGridPoint_zero (L : ℝ) (x : Fin 8 → ℝ) (C : ℝ) :
    leftGridPoint L x C 0 = C :=
  rfl

@[simp, grind =]
theorem leftGridPoint_last (L : ℝ) (x : Fin 8 → ℝ) (C : ℝ) :
    leftGridPoint L x C 9 = L :=
  rfl

@[simp, grind =]
theorem leftGridPoint_mid (L : ℝ) (x : Fin 8 → ℝ) (C : ℝ) (i : Fin 8) :
    leftGridPoint L x C ⟨i.1 + 1, by omega⟩ = x i := by
  have h9 : i.1 + 1 ≠ 9 := by omega
  simp [leftGridPoint, h9]

theorem rightGridPoint_eq (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) (k : Fin 10) :
    rightGridPoint C x U k =
      if h0 : k.1 = 0 then C
      else if h9 : k.1 = 9 then U
      else x ⟨k.1 - 1, by omega⟩ :=
  rfl

theorem leftGridPoint_eq (L : ℝ) (x : Fin 8 → ℝ) (C : ℝ) (k : Fin 10) :
    leftGridPoint L x C k =
      if h0 : k.1 = 0 then C
      else if h9 : k.1 = 9 then L
      else x ⟨k.1 - 1, by omega⟩ :=
  rfl

/-- Reflection duality between `leftGridPoint` and `rightGridPoint`. -/
theorem leftGridPoint_reflect (C : ℝ) (x : Fin 8 → ℝ) (U : ℝ) (k : Fin 10) :
    leftGridPoint (2 * C - U) (fun i ↦ 2 * C - x i) C k = 2 * C - rightGridPoint C x U k := by
  fin_cases k <;> simp [leftGridPoint, rightGridPoint]
  ring

private lemma strictMono_fin10_iff {f : Fin 10 → ℝ} :
    StrictMono f ↔ ∀ k : Fin 9, f k.castSucc < f k.succ := by
  constructor
  · intro h k
    exact h k.castSucc_lt_succ
  · intro h ⟨a, ha⟩ ⟨b, hb⟩ hab
    change a < b at hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => exact h ⟨a, by omega⟩
    | succ d ih =>
      have had : a + d + 1 < 10 := by omega
      exact (ih had (by omega)).trans (h ⟨a + d + 1, by omega⟩)

/-- Strict monotonicity characterization of `rightGridPoint C x U`. -/
theorem strictMono_rightGridPoint_iff {C : ℝ} {x : Fin 8 → ℝ} {U : ℝ} :
    StrictMono (rightGridPoint C x U) ↔
      C < x 0 ∧ StrictMono x ∧ x 7 < U := by
  rw [strictMono_fin10_iff]
  constructor
  · intro h
    refine ⟨h 0, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, h 8⟩
    fin_cases i
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
    · exact h 7
  · rintro ⟨h0, hx, h9⟩ k
    fin_cases k
    · exact h0
    · exact hx (by decide : (0 : Fin 8) < 1)
    · exact hx (by decide : (1 : Fin 8) < 2)
    · exact hx (by decide : (2 : Fin 8) < 3)
    · exact hx (by decide : (3 : Fin 8) < 4)
    · exact hx (by decide : (4 : Fin 8) < 5)
    · exact hx (by decide : (5 : Fin 8) < 6)
    · exact hx (by decide : (6 : Fin 8) < 7)
    · exact h9

/-- Strict antitonicity characterization of `leftGridPoint L x C`. -/
theorem strictAnti_leftGridPoint_iff {L : ℝ} {x : Fin 8 → ℝ} {C : ℝ} :
    StrictAnti (leftGridPoint L x C) ↔
      L < x 7 ∧ StrictAnti x ∧ x 0 < C := by
  have hrefl :
      leftGridPoint L x C =
        fun k ↦ 2 * C - rightGridPoint C (fun i ↦ 2 * C - x i) (2 * C - L) k := by
    ext k
    have h := leftGridPoint_reflect C (fun i ↦ 2 * C - x i) (2 * C - L) k
    simpa [sub_sub_cancel] using h
  rw [hrefl]
  have hanti :
      StrictAnti (fun k ↦ 2 * C - rightGridPoint C (fun i ↦ 2 * C - x i) (2 * C - L) k) ↔
        StrictMono (rightGridPoint C (fun i ↦ 2 * C - x i) (2 * C - L)) := by
    constructor <;> intro h a b hab
    · have h1 := h hab
      linarith
    · have h1 := h hab
      linarith
  rw [hanti, strictMono_rightGridPoint_iff]
  constructor
  · rintro ⟨h0, hx, h9⟩
    refine ⟨by linarith, fun i j hij ↦ by have := hx hij; linarith, by linarith⟩
  · rintro ⟨h9, hx, h0⟩
    refine ⟨by linarith, fun i j hij ↦ by have := hx hij; linarith, by linarith⟩

private lemma sum_range_intervalProb_mono (d : DiscreteScoreDist) (f : ℕ → ℝ)
    (hf : Monotone f) (n : ℕ) :
    ∑ j ∈ Finset.range n, d.intervalProb (f j) (f (j + 1)) = d.intervalProb (f 0) (f n) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, d.intervalProb_eq_zero_of_le le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      d.intervalProb_add_intervalProb (hf (Nat.zero_le n)) (hf (Nat.le_succ n))]

private lemma sum_intervalProb_mono_fin10 (d : DiscreteScoreDist) (g : Fin 10 → ℝ)
    (hg : Monotone g) :
    ∑ j : Fin 9, d.intervalProb (g j.castSucc) (g j.succ) = d.intervalProb (g 0) (g 9) := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < 10 then g ⟨k, hk⟩ else g 9
  have hf : Monotone f := by
    intro a b hab
    by_cases ha : a < 10 <;> by_cases hb : b < 10
    · simp only [f, ha, hb, ↓reduceDIte]
      exact hg (Fin.mk_le_mk.mpr hab)
    · have ha9 : a ≤ 9 := by omega
      simp only [f, ha, hb, ↓reduceDIte]
      exact hg (Fin.mk_le_mk.mpr ha9)
    · omega
    · simp [f, ha, hb]
  have hsum :
      ∑ j : Fin 9, d.intervalProb (g j.castSucc) (g j.succ) =
        ∑ j ∈ Finset.range 9, d.intervalProb (f j) (f (j + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ d.intervalProb (f j) (f (j + 1))) 9]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj10 : j.1 < 10 := by omega
    have hj1_10 : j.1 + 1 < 10 := by omega
    have hcast : g j.castSucc = f j.1 := by
      simp [f, hj10]
      rfl
    have hsucc : g j.succ = f (j.1 + 1) := by
      simp [f, hj1_10]
      rfl
    rw [hcast, hsucc]
  rw [hsum, sum_range_intervalProb_mono d f hf 9]
  simp [f]

/-- Telescoping sum of right-side $9$-bin probabilities equals `d.intervalProb C U`. -/
theorem sum_intervalProb_rightGridPoint (d : DiscreteScoreDist) {C : ℝ} {x : Fin 8 → ℝ} {U : ℝ}
    (hmono : StrictMono (rightGridPoint C x U)) :
    ∑ j : Fin 9,
      d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) =
      d.intervalProb C U := by
  simpa using sum_intervalProb_mono_fin10 d (rightGridPoint C x U) hmono.monotone

/-- Telescoping sum of left-side $9$-bin probabilities equals `d.intervalProb L C`. -/
theorem sum_intervalProb_leftGridPoint (d : DiscreteScoreDist) {L : ℝ} {x : Fin 8 → ℝ} {C : ℝ}
    (hanti : StrictAnti (leftGridPoint L x C)) :
    ∑ j : Fin 9,
      d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) =
      d.intervalProb L C := by
  let g : Fin 10 → ℝ := fun k ↦ leftGridPoint L x C k.rev
  have hg : Monotone g := fun a b hab ↦ hanti.antitone (Fin.rev_le_rev.mpr hab)
  have htel := sum_intervalProb_mono_fin10 d g hg
  have hbij :
      ∑ j : Fin 9,
        d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) =
        ∑ j : Fin 9, d.intervalProb (g j.castSucc) (g j.succ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp [g, Fin.rev_castSucc, Fin.rev_succ]
  rw [hbij, htel]
  simp [g]

/-- Right-side $9$-bin Benford quantile threshold condition (`\eqref{eq:prop1}`, `\eqref{eq:propn}`)
on $[C, U)$: `C < x 0 < ... < x 7 < U` with each bin carrying mass $\gamma^{(+)} B_{j+1}$. -/
def IsRightBenfordThresholds (d : DiscreteScoreDist) (C U : ℝ) (x : Fin 8 → ℝ) : Prop :=
  StrictMono (rightGridPoint C x U) ∧
    ∀ j : Fin 9,
      d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) =
        d.intervalProb C U * benfordFirstDigit j

/-- Left-side $9$-bin Benford quantile threshold condition (`\eqref{eq:prop1}`, `\eqref{eq:propn}`)
on $[L, C)$: `L < x 7 < ... < x 0 < C` with each bin carrying mass $\gamma^{(-)} B_{j+1}$. -/
def IsLeftBenfordThresholds (d : DiscreteScoreDist) (L C : ℝ) (x : Fin 8 → ℝ) : Prop :=
  StrictAnti (leftGridPoint L x C) ∧
    ∀ j : Fin 9,
      d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) =
        d.intervalProb L C * benfordFirstDigit j

theorem isRightBenfordThresholds_def (d : DiscreteScoreDist) (C U : ℝ) (x : Fin 8 → ℝ) :
    IsRightBenfordThresholds d C U x =
      (StrictMono (rightGridPoint C x U) ∧
        ∀ j : Fin 9,
          d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) =
            d.intervalProb C U * benfordFirstDigit j) :=
  rfl

theorem isLeftBenfordThresholds_def (d : DiscreteScoreDist) (L C : ℝ) (x : Fin 8 → ℝ) :
    IsLeftBenfordThresholds d L C x =
      (StrictAnti (leftGridPoint L x C) ∧
        ∀ j : Fin 9,
          d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) =
            d.intervalProb L C * benfordFirstDigit j) :=
  rfl

@[simp, grind =]
theorem isRightBenfordThresholds_iff {d : DiscreteScoreDist} {C U : ℝ} {x : Fin 8 → ℝ} :
    IsRightBenfordThresholds d C U x ↔
      StrictMono (rightGridPoint C x U) ∧
        ∀ j : Fin 9,
          d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) =
            d.intervalProb C U * benfordFirstDigit j :=
  Iff.rfl

@[simp, grind =]
theorem isLeftBenfordThresholds_iff {d : DiscreteScoreDist} {L C : ℝ} {x : Fin 8 → ℝ} :
    IsLeftBenfordThresholds d L C x ↔
      StrictAnti (leftGridPoint L x C) ∧
        ∀ j : Fin 9,
          d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) =
            d.intervalProb L C * benfordFirstDigit j :=
  Iff.rfl

/-- Symmetry correspondence between right and left $9$-bin Benford thresholds when `d` is
symmetric about $C$ with zero boundary atoms at the grid points. -/
theorem isLeftBenfordThresholds_reflect_of_isRight {d : DiscreteScoreDist} {C U : ℝ}
    {x : Fin 8 → ℝ} (hsym : d.IsSymmetricAt C)
    (hnoatom : ∀ k : Fin 10, d.pmf (rightGridPoint C x U k) = 0)
    (hright : IsRightBenfordThresholds d C U x) :
    IsLeftBenfordThresholds d (2 * C - U) C (fun i ↦ 2 * C - x i) := by
  rw [isLeftBenfordThresholds_iff]
  have hgrid :
      leftGridPoint (2 * C - U) (fun i ↦ 2 * C - x i) C =
        fun k ↦ 2 * C - rightGridPoint C x U k :=
    funext (leftGridPoint_reflect C x U)
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hgrid]
    intro a b hab
    linarith [hright.1 hab]
  · rw [hgrid]
    have hwin :
        d.intervalProb (2 * C - rightGridPoint C x U 9) (2 * C - rightGridPoint C x U 0) =
          d.intervalProb (rightGridPoint C x U 0) (rightGridPoint C x U 9) :=
      d.intervalProb_reflect hsym (hright.1.monotone (Fin.zero_le 9)) (hnoatom 0) (hnoatom 9)
    have hbin :
        d.intervalProb (2 * C - rightGridPoint C x U j.succ)
            (2 * C - rightGridPoint C x U j.castSucc) =
          d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) :=
      d.intervalProb_reflect hsym (hright.1 j.castSucc_lt_succ).le
        (hnoatom j.castSucc) (hnoatom j.succ)
    simp only [rightGridPoint_zero, rightGridPoint_last, show 2 * C - C = C by ring] at hwin ⊢
    rw [hwin, hbin]
    exact hright.2 j

/-- Iterative $N$-step nested Benford threshold hierarchy (`\eqref{eq:prop1}`--`\eqref{eq:propn}`)
around cutoff $C$ with initial outer bounds $L_1 < C < U_1$. Index $k \in \mathrm{Fin}\,N$
represents step $n = k + 1$. -/
@[ext]
structure BenfordBandwidthHierarchy (d : DiscreteScoreDist) (C L₁ U₁ : ℝ) (N : ℕ) where
  /-- Left-side $8$-threshold tuples $X_{k+1, 1}^{(-)}, \dots, X_{k+1, 8}^{(-)}$ at step
  $k + 1$. -/
  leftThresh : Fin N → Fin 8 → ℝ
  /-- Right-side $8$-threshold tuples $X_{k+1, 1}^{(+)}, \dots, X_{k+1, 8}^{(+)}$ at step
  $k + 1$. -/
  rightThresh : Fin N → Fin 8 → ℝ
  /-- Base step $n = 1$ left Benford partition on $[L_1, C)$. -/
  left_zero : ∀ h0 : 0 < N, IsLeftBenfordThresholds d L₁ C (leftThresh ⟨0, h0⟩)
  /-- Base step $n = 1$ right Benford partition on $[C, U_1)$. -/
  right_zero : ∀ h0 : 0 < N, IsRightBenfordThresholds d C U₁ (rightThresh ⟨0, h0⟩)
  /-- Inductive step $n = k + 2$ left Benford partition on $[X_{k+1, 1}^{(-)}, C)$. -/
  left_succ : ∀ (k : ℕ) (hk : k + 1 < N),
    IsLeftBenfordThresholds d (leftThresh ⟨k, by omega⟩ 0) C (leftThresh ⟨k + 1, hk⟩)
  /-- Inductive step $n = k + 2$ right Benford partition on $[C, X_{k+1, 1}^{(+)})$. -/
  right_succ : ∀ (k : ℕ) (hk : k + 1 < N),
    IsRightBenfordThresholds d C (rightThresh ⟨k, by omega⟩ 0) (rightThresh ⟨k + 1, hk⟩)

namespace BenfordBandwidthHierarchy

variable {d : DiscreteScoreDist} {C L₁ U₁ : ℝ} {N : ℕ}

/-- Active right-window upper endpoint $U_{k+1}$ at step $k + 1$ ($U_1$ at $k = 0$, and
$X_{k, 1}^{(+)}$ for $k \ge 1$). -/
def rightWindow (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (k : Fin N) : ℝ :=
  match k with
  | ⟨0, _⟩ => U₁
  | ⟨m + 1, _⟩ => h.rightThresh ⟨m, by omega⟩ 0

/-- Active left-window lower endpoint $L_{k+1}$ at step $k + 1$ ($L_1$ at $k = 0$, and
$X_{k, 1}^{(-)}$ for $k \ge 1$). -/
def leftWindow (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (k : Fin N) : ℝ :=
  match k with
  | ⟨0, _⟩ => L₁
  | ⟨m + 1, _⟩ => h.leftThresh ⟨m, by omega⟩ 0

@[simp, grind =]
theorem rightWindow_zero (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (h0 : 0 < N) :
    h.rightWindow ⟨0, h0⟩ = U₁ :=
  rfl

@[simp, grind =]
theorem rightWindow_succ (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (m : ℕ)
    (hm : m + 1 < N) :
    h.rightWindow ⟨m + 1, hm⟩ = h.rightThresh ⟨m, by omega⟩ 0 :=
  rfl

@[simp, grind =]
theorem leftWindow_zero (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (h0 : 0 < N) :
    h.leftWindow ⟨0, h0⟩ = L₁ :=
  rfl

@[simp, grind =]
theorem leftWindow_succ (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (m : ℕ)
    (hm : m + 1 < N) :
    h.leftWindow ⟨m + 1, hm⟩ = h.leftThresh ⟨m, by omega⟩ 0 :=
  rfl

/-- Every step $k \in \mathrm{Fin}\,N$ satisfies `IsRightBenfordThresholds` on
$[C, \mathrm{rightWindow}\,k)$. -/
theorem isRightBenfordThresholds (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (k : Fin N) :
    IsRightBenfordThresholds d C (h.rightWindow k) (h.rightThresh k) := by
  rcases k with ⟨_ | m, hk⟩
  · exact h.right_zero hk
  · exact h.right_succ m hk

/-- Every step $k \in \mathrm{Fin}\,N$ satisfies `IsLeftBenfordThresholds` on
$[\mathrm{leftWindow}\,k, C)$. -/
theorem isLeftBenfordThresholds (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (k : Fin N) :
    IsLeftBenfordThresholds d (h.leftWindow k) C (h.leftThresh k) := by
  rcases k with ⟨_ | m, hk⟩
  · exact h.left_zero hk
  · exact h.left_succ m hk

/-- Every right-side threshold $X_{k+1, i}^{(+)}$ lies strictly above $C$. -/
theorem cutoff_lt_rightThresh (h : BenfordBandwidthHierarchy d C L₁ U₁ N)
    (k : Fin N) (i : Fin 8) :
    C < h.rightThresh k i := by
  have hmono := (h.isRightBenfordThresholds k).1
  have hlt : (0 : Fin 10) < ⟨i.1 + 1, by omega⟩ := Fin.mk_lt_mk.mpr (Nat.succ_pos i.1)
  simpa using hmono hlt

/-- Every left-side threshold $X_{k+1, i}^{(-)}$ lies strictly below $C$. -/
theorem leftThresh_lt_cutoff (h : BenfordBandwidthHierarchy d C L₁ U₁ N)
    (k : Fin N) (i : Fin 8) :
    h.leftThresh k i < C := by
  have hanti := (h.isLeftBenfordThresholds k).1
  have hlt : (0 : Fin 10) < ⟨i.1 + 1, by omega⟩ := Fin.mk_lt_mk.mpr (Nat.succ_pos i.1)
  simpa using hanti hlt

private lemma strictAnti_fin_of_succ {N : ℕ} (f : Fin N → ℝ)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < N), f ⟨m + 1, hm⟩ < f ⟨m, by omega⟩) :
    StrictAnti f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a hb
  | succ d ih =>
    have had : a + d + 1 < N := by omega
    exact (hstep (a + d + 1) hb).trans (ih had (by omega))

private lemma strictMono_fin_of_succ {N : ℕ} (f : Fin N → ℝ)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < N), f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩) :
    StrictMono f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a hb
  | succ d ih =>
    have had : a + d + 1 < N := by omega
    exact (ih had (by omega)).trans (hstep (a + d + 1) hb)

/-- Right-side active windows shrink strictly closer to $C$ at every iteration (Figure
`\ref{fig:graph_BW}`). -/
theorem rightWindow_strictAnti (h : BenfordBandwidthHierarchy d C L₁ U₁ N) :
    StrictAnti h.rightWindow := by
  refine strictAnti_fin_of_succ h.rightWindow fun m hm ↦ ?_
  have hmono := (h.isRightBenfordThresholds ⟨m, by omega⟩).1
  have h19 : rightGridPoint C (h.rightThresh ⟨m, by omega⟩)
      (h.rightWindow ⟨m, by omega⟩) 1 <
      rightGridPoint C (h.rightThresh ⟨m, by omega⟩)
      (h.rightWindow ⟨m, by omega⟩) 9 :=
    hmono (by decide : (1 : Fin 10) < 9)
  have h1 : rightGridPoint C (h.rightThresh ⟨m, by omega⟩)
      (h.rightWindow ⟨m, by omega⟩) 1 = h.rightWindow ⟨m + 1, hm⟩ := by
    simpa [rightWindow_succ] using
      rightGridPoint_mid C (h.rightThresh ⟨m, by omega⟩) (h.rightWindow ⟨m, by omega⟩) 0
  rw [h1, rightGridPoint_last] at h19
  exact h19

/-- Left-side active windows shrink strictly closer to $C$ at every iteration. -/
theorem leftWindow_strictMono (h : BenfordBandwidthHierarchy d C L₁ U₁ N) :
    StrictMono h.leftWindow := by
  refine strictMono_fin_of_succ h.leftWindow fun m hm ↦ ?_
  have hanti := (h.isLeftBenfordThresholds ⟨m, by omega⟩).1
  have h19 : leftGridPoint (h.leftWindow ⟨m, by omega⟩)
      (h.leftThresh ⟨m, by omega⟩) C 9 <
      leftGridPoint (h.leftWindow ⟨m, by omega⟩)
      (h.leftThresh ⟨m, by omega⟩) C 1 :=
    hanti (by decide : (1 : Fin 10) < 9)
  have h1 : leftGridPoint (h.leftWindow ⟨m, by omega⟩)
      (h.leftThresh ⟨m, by omega⟩) C 1 = h.leftWindow ⟨m + 1, hm⟩ := by
    simpa [leftWindow_succ] using
      leftGridPoint_mid (h.leftWindow ⟨m, by omega⟩) (h.leftThresh ⟨m, by omega⟩) C 0
  rw [h1, leftGridPoint_last] at h19
  exact h19

/-- Exact geometric decay $\gamma_{k+1}^{(+)} = B_1^k \gamma_1^{(+)}$ of right-window probability
mass across iterations. -/
theorem rightWindow_mass_eq_pow (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (k : Fin N) :
    d.intervalProb C (h.rightWindow k) =
      d.intervalProb C U₁ * (benfordFirstDigit 0) ^ k.1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp [rightWindow]
  | succ m ih =>
    have hm : m < N := by omega
    have hbin0 := (h.isRightBenfordThresholds ⟨m, hm⟩).2 0
    have hbin0_eq :
        d.intervalProb C (h.rightWindow ⟨m + 1, hk⟩) =
          d.intervalProb C (h.rightWindow ⟨m, hm⟩) * benfordFirstDigit 0 := by
      simpa [rightWindow, rightGridPoint] using hbin0
    rw [hbin0_eq, ih hm, pow_succ, mul_assoc]

/-- Exact geometric decay $\gamma_{k+1}^{(-)} = B_1^k \gamma_1^{(-)}$ of left-window probability
mass across iterations. -/
theorem leftWindow_mass_eq_pow (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (k : Fin N) :
    d.intervalProb (h.leftWindow k) C =
      d.intervalProb L₁ C * (benfordFirstDigit 0) ^ k.1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp [leftWindow]
  | succ m ih =>
    have hm : m < N := by omega
    have hbin0 := (h.isLeftBenfordThresholds ⟨m, hm⟩).2 0
    have hbin0_eq :
        d.intervalProb (h.leftWindow ⟨m + 1, hk⟩) C =
          d.intervalProb (h.leftWindow ⟨m, hm⟩) C * benfordFirstDigit 0 := by
      simpa [leftWindow, leftGridPoint] using hbin0
    rw [hbin0_eq, ih hm, pow_succ, mul_assoc]

end BenfordBandwidthHierarchy

end GridAndHierarchy

/-! ### Normalized Side Histograms and Optimal Bandwidth Selection -/

section HistogramsAndBandwidthSelection

/-- Normalized $9$-bin empirical probability histogram $\tilde{B}_{n,j}^{(+)}$ on the right-side
window $[C, U)$ with thresholds $x_1 < \dots < x_8$ (`\eqref{eq:Btilde}` with unit observation
counts). -/
noncomputable def rightSideBinShares (d : DiscreteScoreDist) (C U : ℝ) (x : Fin 8 → ℝ)
    (j : Fin 9) : ℝ :=
  d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) /
    d.intervalProb C U

/-- Normalized $9$-bin empirical probability histogram $\tilde{B}_{n,j}^{(-)}$ on the left-side
window $[L, C)$ with thresholds $x_8 < \dots < x_1$ (`\eqref{eq:Btilde}` with unit observation
counts). -/
noncomputable def leftSideBinShares (d : DiscreteScoreDist) (L C : ℝ) (x : Fin 8 → ℝ)
    (j : Fin 9) : ℝ :=
  d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) /
    d.intervalProb L C

theorem rightSideBinShares_def (d : DiscreteScoreDist) (C U : ℝ) (x : Fin 8 → ℝ) (j : Fin 9) :
    rightSideBinShares d C U x j =
      d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) /
        d.intervalProb C U :=
  rfl

theorem leftSideBinShares_def (d : DiscreteScoreDist) (L C : ℝ) (x : Fin 8 → ℝ) (j : Fin 9) :
    leftSideBinShares d L C x j =
      d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) /
        d.intervalProb L C :=
  rfl

@[simp, grind =]
theorem rightSideBinShares_apply (d : DiscreteScoreDist) (C U : ℝ) (x : Fin 8 → ℝ) (j : Fin 9) :
    rightSideBinShares d C U x j =
      d.intervalProb (rightGridPoint C x U j.castSucc) (rightGridPoint C x U j.succ) /
        d.intervalProb C U :=
  rfl

@[simp, grind =]
theorem leftSideBinShares_apply (d : DiscreteScoreDist) (L C : ℝ) (x : Fin 8 → ℝ) (j : Fin 9) :
    leftSideBinShares d L C x j =
      d.intervalProb (leftGridPoint L x C j.succ) (leftGridPoint L x C j.castSucc) /
        d.intervalProb L C :=
  rfl

/-- Whenever the right-side window $[C, U)$ carries positive probability mass and the thresholds
are strictly increasing, `rightSideBinShares d C U x` is a valid probability distribution on
$\mathrm{Fin}\,9$. -/
theorem isProbDist_rightSideBinShares (d : DiscreteScoreDist) {C U : ℝ} {x : Fin 8 → ℝ}
    (hmono : StrictMono (rightGridPoint C x U)) (hpos : 0 < d.intervalProb C U) :
    IsProbDist (rightSideBinShares d C U x) := by
  refine ⟨fun j ↦ div_nonneg (d.intervalProb_nonneg _ _) hpos.le, ?_⟩
  simp_rw [rightSideBinShares_apply]
  rw [← Finset.sum_div, sum_intervalProb_rightGridPoint d hmono, div_self hpos.ne']

/-- Whenever the left-side window $[L, C)$ carries positive probability mass and the thresholds
are strictly decreasing away from $C$, `leftSideBinShares d L C x` is a valid probability
distribution on $\mathrm{Fin}\,9$. -/
theorem isProbDist_leftSideBinShares (d : DiscreteScoreDist) {L C : ℝ} {x : Fin 8 → ℝ}
    (hanti : StrictAnti (leftGridPoint L x C)) (hpos : 0 < d.intervalProb L C) :
    IsProbDist (leftSideBinShares d L C x) := by
  refine ⟨fun j ↦ div_nonneg (d.intervalProb_nonneg _ _) hpos.le, ?_⟩
  simp_rw [leftSideBinShares_apply]
  rw [← Finset.sum_div, sum_intervalProb_leftGridPoint d hanti, div_self hpos.ne']

/-- Consistency: at theoretical right-side Benford thresholds with positive window mass, the
normalized side bin shares agree identically with `benfordFirstDigit` and have zero MAD. -/
theorem rightSideBinShares_eq_benfordFirstDigit {d : DiscreteScoreDist} {C U : ℝ}
    {x : Fin 8 → ℝ} (hright : IsRightBenfordThresholds d C U x)
    (hpos : 0 < d.intervalProb C U) :
    rightSideBinShares d C U x = benfordFirstDigit := by
  ext j
  rw [rightSideBinShares_apply, hright.2 j, mul_div_cancel_left₀ _ hpos.ne']

/-- Consistency: at theoretical left-side Benford thresholds with positive window mass, the
normalized side bin shares agree identically with `benfordFirstDigit` and have zero MAD. -/
theorem leftSideBinShares_eq_benfordFirstDigit {d : DiscreteScoreDist} {L C : ℝ}
    {x : Fin 8 → ℝ} (hleft : IsLeftBenfordThresholds d L C x)
    (hpos : 0 < d.intervalProb L C) :
    leftSideBinShares d L C x = benfordFirstDigit := by
  ext j
  rw [leftSideBinShares_apply, hleft.2 j, mul_div_cancel_left₀ _ hpos.ne']

/-- Zero-MAD theorem at theoretical right-side Benford thresholds. -/
theorem benfordMAD_rightSideBinShares_eq_zero {d : DiscreteScoreDist} {C U : ℝ}
    {x : Fin 8 → ℝ} (hright : IsRightBenfordThresholds d C U x)
    (hpos : 0 < d.intervalProb C U) :
    benfordMAD (rightSideBinShares d C U x) = 0 := by
  rw [rightSideBinShares_eq_benfordFirstDigit hright hpos, (benfordMAD_eq_zero_iff _).mpr rfl]

/-- Zero-MAD theorem at theoretical left-side Benford thresholds. -/
theorem benfordMAD_leftSideBinShares_eq_zero {d : DiscreteScoreDist} {L C : ℝ}
    {x : Fin 8 → ℝ} (hleft : IsLeftBenfordThresholds d L C x)
    (hpos : 0 < d.intervalProb L C) :
    benfordMAD (leftSideBinShares d L C x) = 0 := by
  rw [leftSideBinShares_eq_benfordFirstDigit hleft hpos, (benfordMAD_eq_zero_iff _).mpr rfl]

/-- The $\alpha$-optimal bandwidth iteration index $n_\alpha^\star \in \{1, \dots, N\}$
(`\eqref{nstar}` with iterate-$n$ indexing matching Section 6), defined as the largest
$n \in \{1, \dots, N\}$ with $\mathrm{MAD}_n^{(-)} < \alpha$ and
$\mathrm{MAD}_n^{(+)} < \alpha$, or `none` if no iterate satisfies both strict
inequalities. -/
noncomputable def optimalBandwidthIndex (N : ℕ) (madMinus madPlus : ℕ → ℝ) (α : ℝ) : Option ℕ :=
  let s : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ madMinus n < α ∧ madPlus n < α
  if hs : s.Nonempty then some (s.max' hs) else none

theorem optimalBandwidthIndex_def (N : ℕ) (madMinus madPlus : ℕ → ℝ) (α : ℝ) :
    optimalBandwidthIndex N madMinus madPlus α =
      let s : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ madMinus n < α ∧ madPlus n < α
      if hs : s.Nonempty then some (s.max' hs) else none :=
  rfl

/-- Exact characterization of `optimalBandwidthIndex N madMinus madPlus α = some n`. -/
theorem optimalBandwidthIndex_eq_some_iff {N : ℕ} {madMinus madPlus : ℕ → ℝ} {α : ℝ} {n : ℕ} :
    optimalBandwidthIndex N madMinus madPlus α = some n ↔
      1 ≤ n ∧ n ≤ N ∧ madMinus n < α ∧ madPlus n < α ∧
        ∀ m : ℕ, n < m → m ≤ N → ¬ (madMinus m < α ∧ madPlus m < α) := by
  let s : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ madMinus k < α ∧ madPlus k < α
  change (if hs : s.Nonempty then some (s.max' hs) else none) = some n ↔ _
  constructor
  · intro h
    split_ifs at h with hs
    · injection h with hmax
      subst hmax
      have hmem := Finset.mem_filter.mp (Finset.max'_mem s hs)
      rw [Finset.mem_Icc] at hmem
      refine ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2, fun m hlt hmN hm ↦ ?_⟩
      have hm_mem : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmN⟩, hm⟩
      exact (not_le.mpr hlt) (Finset.le_max' s m hm_mem)
  · rintro ⟨hn1, hnN, hmin, hplus, hmax⟩
    have hn_mem : n ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, hmin, hplus⟩
    split_ifs with hs
    · congr 1
      refine le_antisymm (Finset.max'_le s hs n fun m hm ↦ ?_) (Finset.le_max' s n hn_mem)
      by_contra! hgt
      have hm' := Finset.mem_filter.mp hm
      exact hmax m hgt (Finset.mem_Icc.mp hm'.1).2 hm'.2
    · exact absurd ⟨n, hn_mem⟩ hs

/-- Existence characterization for `optimalBandwidthIndex`: an optimal iterate exists iff some
$n \in \{1, \dots, N\}$ satisfies $\mathrm{MAD}_n^{(-)} < \alpha$ and
$\mathrm{MAD}_n^{(+)} < \alpha$. -/
theorem exists_optimalBandwidthIndex_iff {N : ℕ} {madMinus madPlus : ℕ → ℝ} {α : ℝ} :
    (∃ n : ℕ, optimalBandwidthIndex N madMinus madPlus α = some n) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ madMinus n < α ∧ madPlus n < α := by
  let s : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ madMinus k < α ∧ madPlus k < α
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨h1, hN, hm, hp, _⟩ := optimalBandwidthIndex_eq_some_iff.mp hn
    exact ⟨n, h1, hN, hm, hp⟩
  · rintro ⟨n, hn1, hnN, hm, hp⟩
    have hn_mem : n ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, hm, hp⟩
    have hs : s.Nonempty := ⟨n, hn_mem⟩
    refine ⟨s.max' hs, ?_⟩
    change (if hs' : s.Nonempty then some (s.max' hs') else none) = some (s.max' hs)
    split_ifs
    rfl

/-- Characterization of `optimalBandwidthIndex N madMinus madPlus α = none` (the empty-set case
noted in Section 3.1 when no iterate meets the MAD acceptance threshold). -/
theorem optimalBandwidthIndex_eq_none_iff {N : ℕ} {madMinus madPlus : ℕ → ℝ} {α : ℝ} :
    optimalBandwidthIndex N madMinus madPlus α = none ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ N → ¬ (madMinus n < α ∧ madPlus n < α) := by
  cases h : optimalBandwidthIndex N madMinus madPlus α with
  | none =>
    simp only [true_iff]
    intro n hn1 hnN hlt
    obtain ⟨m, hm⟩ := exists_optimalBandwidthIndex_iff.mpr ⟨n, hn1, hnN, hlt.1, hlt.2⟩
    rw [h] at hm
    cases hm
  | some m =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨h1, hN, hm, hp, _⟩ := optimalBandwidthIndex_eq_some_iff.mp h
    exact ⟨m, h1, hN, hm, hp⟩

/-- Monotonicity of `optimalBandwidthIndex` in the acceptance threshold $\alpha$: raising $\alpha$
permits deeper iterations (narrower bandwidths). -/
theorem optimalBandwidthIndex_mono_alpha {N : ℕ} {madMinus madPlus : ℕ → ℝ} {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) {n₁ n₂ : ℕ}
    (h1 : optimalBandwidthIndex N madMinus madPlus α₁ = some n₁)
    (h2 : optimalBandwidthIndex N madMinus madPlus α₂ = some n₂) :
    n₁ ≤ n₂ := by
  obtain ⟨_, hn₁N, hm₁, hp₁, _⟩ := optimalBandwidthIndex_eq_some_iff.mp h1
  obtain ⟨_, _, _, _, hmax₂⟩ := optimalBandwidthIndex_eq_some_iff.mp h2
  by_contra! hlt
  exact hmax₂ n₁ hlt hn₁N ⟨hm₁.trans_le hα, hp₁.trans_le hα⟩

/-- Step-$n$ left-side MAD (`1 ≤ n ≤ N`, iterate index `k = n - 1`) induced by a
`BenfordBandwidthHierarchy`. -/
noncomputable def BenfordBandwidthHierarchy.stepMadMinus {d : DiscreteScoreDist} {C L₁ U₁ : ℝ}
    {N : ℕ} (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n ∧ n ≤ N then
    let k : Fin N := ⟨n - 1, by omega⟩
    benfordMAD (leftSideBinShares d (h.leftWindow k) C (h.leftThresh k))
  else 1

/-- Step-$n$ right-side MAD (`1 ≤ n ≤ N`, iterate index `k = n - 1`) induced by a
`BenfordBandwidthHierarchy`. -/
noncomputable def BenfordBandwidthHierarchy.stepMadPlus {d : DiscreteScoreDist} {C L₁ U₁ : ℝ}
    {N : ℕ} (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n ∧ n ≤ N then
    let k : Fin N := ⟨n - 1, by omega⟩
    benfordMAD (rightSideBinShares d C (h.rightWindow k) (h.rightThresh k))
  else 1

@[simp, grind =]
theorem BenfordBandwidthHierarchy.stepMadMinus_apply_of_mem {d : DiscreteScoreDist} {C L₁ U₁ : ℝ}
    {N : ℕ} (h : BenfordBandwidthHierarchy d C L₁ U₁ N) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    h.stepMadMinus n =
      benfordMAD (leftSideBinShares d (h.leftWindow ⟨n - 1, by omega⟩) C
        (h.leftThresh ⟨n - 1, by omega⟩)) :=
  dite_eq_left ⟨hn1, hnN⟩

@[simp, grind =]
theorem BenfordBandwidthHierarchy.stepMadPlus_apply_of_mem {d : DiscreteScoreDist} {C L₁ U₁ : ℝ}
    {N : ℕ} (h : BenfordBandwidthHierarchy d C L₁ U₁ N) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    h.stepMadPlus n =
      benfordMAD (rightSideBinShares d C (h.rightWindow ⟨n - 1, by omega⟩)
        (h.rightThresh ⟨n - 1, by omega⟩)) :=
  dite_eq_left ⟨hn1, hnN⟩

/-- Whenever every iterate $n \in \{1, \dots, N\}$ ($N \ge 1$) has zero left and right MAD,
`optimalBandwidthIndex N madMinus madPlus α` selects `some N` for every $\alpha > 0$. -/
theorem optimalBandwidthIndex_eq_of_zero {N : ℕ} {madMinus madPlus : ℕ → ℝ} {α : ℝ}
    (hN : 0 < N) (hα : 0 < α)
    (hzero : ∀ n : ℕ, 1 ≤ n → n ≤ N → madMinus n = 0 ∧ madPlus n = 0) :
    optimalBandwidthIndex N madMinus madPlus α = some N := by
  rw [optimalBandwidthIndex_eq_some_iff]
  obtain ⟨hN_minus, hN_plus⟩ := hzero N hN le_rfl
  refine ⟨hN, le_rfl, hN_minus ▸ hα, hN_plus ▸ hα, fun m hm hmN _ ↦ ?_⟩
  omega

/-- Bridge between `BenfordBandwidthHierarchy` and `optimalBandwidthIndex`: for any
$N$-step nested Benford hierarchy ($N \ge 1$) with positive initial left and right window masses,
every step $k \in \mathrm{Fin}\,N$ has zero left and right MAD and
`optimalBandwidthIndex N h.stepMadMinus h.stepMadPlus α = some N` for every $\alpha > 0$. -/
theorem optimalBandwidthIndex_eq_of_hierarchy {d : DiscreteScoreDist} {C L₁ U₁ : ℝ} {N : ℕ}
    (h : BenfordBandwidthHierarchy d C L₁ U₁ N) (hN : 0 < N)
    (hL : 0 < d.intervalProb L₁ C) (hR : 0 < d.intervalProb C U₁)
    {α : ℝ} (hα : 0 < α) :
    (∀ k : Fin N,
      benfordMAD (leftSideBinShares d (h.leftWindow k) C (h.leftThresh k)) = 0 ∧
        benfordMAD (rightSideBinShares d C (h.rightWindow k) (h.rightThresh k)) = 0) ∧
      optimalBandwidthIndex N h.stepMadMinus h.stepMadPlus α = some N := by
  have hmad : ∀ k : Fin N,
      benfordMAD (leftSideBinShares d (h.leftWindow k) C (h.leftThresh k)) = 0 ∧
        benfordMAD (rightSideBinShares d C (h.rightWindow k) (h.rightThresh k)) = 0 := by
    intro k
    have hb_pos : 0 < (benfordFirstDigit 0) ^ k.1 := pow_pos (benfordFirstDigit_pos 0) k.1
    have hL_pos : 0 < d.intervalProb (h.leftWindow k) C := by
      rw [h.leftWindow_mass_eq_pow k]
      exact mul_pos hL hb_pos
    have hR_pos : 0 < d.intervalProb C (h.rightWindow k) := by
      rw [h.rightWindow_mass_eq_pow k]
      exact mul_pos hR hb_pos
    exact ⟨benfordMAD_leftSideBinShares_eq_zero (h.isLeftBenfordThresholds k) hL_pos,
      benfordMAD_rightSideBinShares_eq_zero (h.isRightBenfordThresholds k) hR_pos⟩
  refine ⟨hmad, optimalBandwidthIndex_eq_of_zero hN hα fun n hn1 hnN ↦ ?_⟩
  rw [h.stepMadMinus_apply_of_mem hn1 hnN, h.stepMadPlus_apply_of_mem hn1 hnN]
  exact hmad ⟨n - 1, by omega⟩

end HistogramsAndBandwidthSelection

end Papers.arxiv_2607_13564
