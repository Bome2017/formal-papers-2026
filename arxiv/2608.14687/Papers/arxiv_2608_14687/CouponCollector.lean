module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Pawel Pralat,
   "Triangle-Saturated Graphs in the Semi-Random Graph Process", arXiv:2608.14687,
   https://arxiv.org/abs/2608.14687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.CouponCollector
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.UniformOn

/-!
# Sample Space, Presentation Counts, and Coupon Collector Estimates

This module specializes the canonical finite coupon-sampling space
`ProbabilityTheory.couponSampleMeasure (Fin n) m` from
`PaperLib.Probability.Combinatorics.CouponCollector` as `semiRandomMeasure n m` on
presentation trajectories `Fin m → Fin n` for the semi-random graph process on `n` vertices over
`m` rounds, together with prefix restrictions, trajectory splitting identities, vertex presentation
counts, unpresented vertex sets, exact moment and negative-correlation variance bounds, and
asymptotic coupon collector and single-vertex concentration estimates proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2608_14687.semiRandomMeasure`,
  `Papers.arxiv_2608_14687.semiRandomMeasure_def`,
  `Papers.arxiv_2608_14687.isProbabilityMeasure_semiRandomMeasure`,
  `Papers.arxiv_2608_14687.semiRandomMeasure_singleton`,
  `Papers.arxiv_2608_14687.semiRandomMeasure_real_singleton`,
  `Papers.arxiv_2608_14687.semiRandomMeasure_real_apply`,
  `Papers.arxiv_2608_14687.integral_semiRandomMeasure`: uniform product measure on
  `Fin m → Fin n` (abbreviating `ProbabilityTheory.couponSampleMeasure (Fin n) m`) and finite
  counting / expectation formulas.
- `Papers.arxiv_2608_14687.restrictPrefix`, `Papers.arxiv_2608_14687.concatTraj`,
  `Papers.arxiv_2608_14687.concatTrajEquiv`, `Papers.arxiv_2608_14687.splitTrajEquiv`,
  `Papers.arxiv_2608_14687.integral_semiRandomMeasure_add`,
  `Papers.arxiv_2608_14687.integral_semiRandomMeasure_split`,
  `Papers.arxiv_2608_14687.integral_semiRandomMeasure_step`: trajectory prefix restrictions,
  concatenation bijections, iterated product expectation, and step-`t` conditional expectation.
- `Papers.arxiv_2608_14687.presentationCount`,
  `Papers.arxiv_2608_14687.presentationCountPrefix`,
  `Papers.arxiv_2608_14687.unpresentedSet`,
  `Papers.arxiv_2608_14687.unpresentedSetPrefix`,
  `Papers.arxiv_2608_14687.unpresentedCount`: vertex presentation multiplicities and unpresented
  vertex sets on full trajectories and prefixes.
- `Papers.arxiv_2608_14687.prob_mem_unpresentedSet`,
  `Papers.arxiv_2608_14687.expect_unpresentedCount`,
  `Papers.arxiv_2608_14687.var_unpresentedCount_le_expect`,
  `Papers.arxiv_2608_14687.expect_card_unpresentedSet_inter_prefix`: single-vertex survival
  probability (delegating to `ProbabilityTheory.couponSampleMeasure_real_notMem_range`), expected
  unpresented count, negative-correlation variance upper bound, and two-phase survival expectation.
- `Papers.arxiv_2608_14687.coupon_collector_unpresented_tendsto_atTop`,
  `Papers.arxiv_2608_14687.coupon_collector_unpresented_whp`,
  `Papers.arxiv_2608_14687.coupon_collector_all_presented_whp`,
  `Papers.arxiv_2608_14687.coupon_collector_max_presentation_whp`,
  `Papers.arxiv_2608_14687.presentationCount_concentration_whp`: asymptotic coupon collector
  estimates (with `coupon_collector_all_presented_whp` delegating to
  `ProbabilityTheory.couponSampleMeasure_real_not_surjective_le_exp`) and single-vertex binomial
  concentration.

## Source correspondence

- `main.tex`, Section 2.2 (, Parts
  (a), (b), and (c)), Section 3 (binomial concentration of presentations of vertex `1`), and
  Section 4 (prefix multiplicities `M_s(v)`, two-phase survival expectation for `J \ I'`, and
  one-step conditional expectation in ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_14687

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Canonical Sample Space and Uniform Product Measure -/

/-- The canonical uniform product measure on `m`-step vertex presentation trajectories
`Fin m → Fin n`, abbreviating `ProbabilityTheory.couponSampleMeasure (Fin n) m`. -/
noncomputable abbrev semiRandomMeasure (n m : ℕ) :
    MeasureTheory.Measure (Fin m → Fin n) :=
  ProbabilityTheory.couponSampleMeasure (Fin n) m

/-- Definitional unfolding of `semiRandomMeasure`. -/
theorem semiRandomMeasure_def (n m : ℕ) :
    semiRandomMeasure n m = ProbabilityTheory.couponSampleMeasure (Fin n) m := by
  rfl

/-- For nonempty vertex set (`[NeZero n]`), `semiRandomMeasure n m` is a probability measure. -/
theorem isProbabilityMeasure_semiRandomMeasure (n m : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (semiRandomMeasure n m) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  infer_instance

private theorem semiRandomMeasure_eq_uniformOn_univ (n m : ℕ) :
    semiRandomMeasure n m = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m → Fin n)) := by
  rw [semiRandomMeasure_def, ProbabilityTheory.couponSampleMeasure_def,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]

/-- Every trajectory `u : Fin m → Fin n` has extended-real singleton mass `(n ^ m)⁻¹` under
`semiRandomMeasure n m`. -/
theorem semiRandomMeasure_singleton {n m : ℕ} (u : Fin m → Fin n) :
    semiRandomMeasure n m {u} = ((n : ℝ≥0∞) ^ m)⁻¹ := by
  rw [semiRandomMeasure_eq_uniformOn_univ, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp [Finset.mem_univ, Fintype.card_fin]

/-- Every trajectory `u : Fin m → Fin n` has real singleton probability `((n : ℝ) ^ m)⁻¹` under
`semiRandomMeasure n m`. -/
theorem semiRandomMeasure_real_singleton {n m : ℕ} (u : Fin m → Fin n) :
    (semiRandomMeasure n m).real {u} = ((n : ℝ) ^ m)⁻¹ := by
  rw [Measure.real_def, semiRandomMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- The real probability of an event `E ⊆ (Fin m → Fin n)` under `semiRandomMeasure n m` equals the
number of trajectories in `E` divided by `(n : ℝ) ^ m`. -/
theorem semiRandomMeasure_real_apply {n m : ℕ} (E : Set (Fin m → Fin n))
    [DecidablePred (· ∈ E)] :
    (semiRandomMeasure n m).real E = #(Finset.univ.filter (· ∈ E)) / ((n : ℝ) ^ m) := by
  have hE :
      E = ((Finset.univ.filter (· ∈ E) : Finset (Fin m → Fin n)) : Set (Fin m → Fin n)) := by
    ext; simp
  conv_lhs =>
    rw [semiRandomMeasure_eq_uniformOn_univ, hE, Finset.uniformOn_univ_real_finset]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

/-- Expectation of any real-valued observable `f : (Fin m → Fin n) → ℝ` under
`semiRandomMeasure n m` is the average of `f` over all `n ^ m` trajectories. -/
theorem integral_semiRandomMeasure {n m : ℕ} [NeZero n] (f : (Fin m → Fin n) → ℝ) :
    ∫ u, f u ∂(semiRandomMeasure n m) = (∑ u : Fin m → Fin n, f u) / ((n : ℝ) ^ m) := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [semiRandomMeasure_real_singleton, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]

private theorem integral_add_semiRandomMeasure {n m : ℕ} [NeZero n]
    (f g : (Fin m → Fin n) → ℝ) :
    ∫ u, (f u + g u) ∂(semiRandomMeasure n m) =
      ∫ u, f u ∂(semiRandomMeasure n m) + ∫ u, g u ∂(semiRandomMeasure n m) := by
  simp only [integral_semiRandomMeasure, Finset.sum_add_distrib, add_div]

private theorem sum_boole_div_eq_real {n m : ℕ} (P : (Fin m → Fin n) → Prop)
    [DecidablePred P] :
    (∑ u : Fin m → Fin n, if P u then (1 : ℝ) else 0) / ((n : ℝ) ^ m) =
      (semiRandomMeasure n m).real {u | P u} := by
  classical
  have hsum : (∑ u : Fin m → Fin n, if P u then (1 : ℝ) else 0) =
      #(Finset.univ.filter (· ∈ ({u : Fin m → Fin n | P u} : Set _))) := by simp [sum_boole]
  rw [hsum, ← semiRandomMeasure_real_apply {u | P u}]

private theorem semiRandomMeasure_real_le_one {n m : ℕ} [NeZero n]
    (E : Set (Fin m → Fin n)) :
    (semiRandomMeasure n m).real E ≤ 1 :=
  (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ

private theorem markov_semiRandomMeasure_le {n m : ℕ} [NeZero n]
    {f : (Fin m → Fin n) → ℝ} (hf : ∀ u, 0 ≤ f u) {a : ℝ} (ha : 0 < a) :
    (semiRandomMeasure n m).real {u | a ≤ f u} ≤
      (∫ u, f u ∂(semiRandomMeasure n m)) / a := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) m
  rw [semiRandomMeasure_real_apply, integral_semiRandomMeasure, div_div, mul_comm ((n : ℝ) ^ m) a,
    ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ ha).mpr ?_) hnpos.le
  calc
    (#(Finset.univ.filter (fun u ↦ a ≤ f u)) : ℝ) * a
        = ∑ _u ∈ Finset.univ.filter (fun u ↦ a ≤ f u), a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u ↦ a ≤ f u), f u :=
          sum_le_sum fun u hu ↦ (mem_filter.mp hu).2
    _ ≤ ∑ u : Fin m → Fin n, f u := sum_le_univ_sum_of_nonneg fun u ↦ hf u

private theorem markov_semiRandomMeasure_lt {n m : ℕ} [NeZero n]
    {f : (Fin m → Fin n) → ℝ} (hf : ∀ u, 0 ≤ f u) {a : ℝ} (ha : 0 < a) :
    (semiRandomMeasure n m).real {u | a < f u} ≤
      (∫ u, f u ∂(semiRandomMeasure n m)) / a := by
  refine (measureReal_mono fun u hu ↦ ?_).trans (markov_semiRandomMeasure_le hf ha)
  simp only [Set.mem_ofPred_eq] at hu ⊢
  exact le_of_lt hu

private theorem chebyshev_semiRandomMeasure_compl_le {n m : ℕ} [NeZero n]
    (f : (Fin m → Fin n) → ℝ) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    1 - (∫ u, (f u - μ) ^ 2 ∂(semiRandomMeasure n m)) / t ^ 2 ≤
      (semiRandomMeasure n m).real {u | |f u - μ| ≤ t} := by
  have hcompl : {u : Fin m → Fin n | |f u - μ| ≤ t} =
      {u : Fin m → Fin n | t ^ 2 < (f u - μ) ^ 2}ᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [← abs_of_pos ht, sq_le_sq, abs_abs]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith [markov_semiRandomMeasure_lt (f := fun u ↦ (f u - μ) ^ 2)
    (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ht)]

private theorem union_bound_semiRandomMeasure {n m k : ℕ} [NeZero n]
    (P : Fin k → (Fin m → Fin n) → Prop) :
    (semiRandomMeasure n m).real {u | ∃ i : Fin k, P i u} ≤
      ∑ i : Fin k, (semiRandomMeasure n m).real {u | P i u} := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) m
  simp only [semiRandomMeasure_real_apply, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hnpos.le
  have hbi : Finset.univ.filter (fun u : Fin m → Fin n ↦ ∃ i : Fin k, P i u) =
      Finset.univ.biUnion (fun i : Fin k ↦ Finset.univ.filter (fun u ↦ P i u)) := by ext; simp
  exact_mod_cast hbi ▸ card_biUnion_le

/-! ### Prefix Restriction, Concatenation, and Product-Splitting Expectations -/

/-- Restriction of a trajectory `u : Fin m → Fin n` to its first `m₁` rounds when `m₁ ≤ m`. -/
def restrictPrefix {n m₁ m : ℕ} (hm : m₁ ≤ m) (u : Fin m → Fin n) : Fin m₁ → Fin n :=
  fun t ↦ u ⟨t.val, t.isLt.trans_le hm⟩

/-- Definitional unfolding of `restrictPrefix`. -/
theorem restrictPrefix_def {n m₁ m : ℕ} (hm : m₁ ≤ m) (u : Fin m → Fin n) :
    restrictPrefix hm u = fun t ↦ u ⟨t.val, t.isLt.trans_le hm⟩ := by
  rfl

@[simp, grind =]
theorem restrictPrefix_apply {n m₁ m : ℕ} (hm : m₁ ≤ m) (u : Fin m → Fin n) (t : Fin m₁) :
    restrictPrefix hm u t = u ⟨t.val, t.isLt.trans_le hm⟩ := by
  rfl

@[simp]
theorem restrictPrefix_rfl {n m : ℕ} (u : Fin m → Fin n) :
    restrictPrefix (le_refl m) u = u := by ext; rfl

@[simp]
theorem restrictPrefix_restrictPrefix {n m₁ m₂ m : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m)
    (u : Fin m → Fin n) :
    restrictPrefix h₁₂ (restrictPrefix h₂ u) = restrictPrefix (h₁₂.trans h₂) u := by ext; rfl

/-- Concatenation of an `m₁`-round trajectory `u₁` and an `m₂`-round trajectory `u₂` into an
`(m₁ + m₂)`-round trajectory. -/
def concatTraj {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n) :
    Fin (m₁ + m₂) → Fin n :=
  fun t ↦ if h : t.val < m₁ then u₁ ⟨t.val, h⟩ else u₂ ⟨t.val - m₁, by omega⟩

/-- Definitional unfolding of `concatTraj`. -/
theorem concatTraj_def {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n) :
    concatTraj u₁ u₂ =
      fun t ↦ if h : t.val < m₁ then u₁ ⟨t.val, h⟩ else u₂ ⟨t.val - m₁, by omega⟩ := by
  rfl

@[simp]
theorem concatTraj_apply_of_lt {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n)
    {t : Fin (m₁ + m₂)} (ht : t.val < m₁) :
    concatTraj u₁ u₂ t = u₁ ⟨t.val, ht⟩ := by simp [concatTraj_def, ht]

@[simp]
theorem concatTraj_apply_of_ge {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n)
    {t : Fin (m₁ + m₂)} (ht : m₁ ≤ t.val) :
    concatTraj u₁ u₂ t = u₂ ⟨t.val - m₁, by omega⟩ := by
  simp [concatTraj_def, not_lt.mpr ht]

/-- Evaluating `concatTraj u₁ u₂` on a left-injected index `Fin.castAdd m₂ t` yields `u₁ t`. -/
theorem concatTraj_castAdd {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n)
    (t : Fin m₁) :
    concatTraj u₁ u₂ (Fin.castAdd m₂ t) = u₁ t := by simp [t.isLt]

/-- Evaluating `concatTraj u₁ u₂` on a right-shifted index `Fin.natAdd m₁ t` yields `u₂ t`. -/
theorem concatTraj_natAdd {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n)
    (t : Fin m₂) :
    concatTraj u₁ u₂ (Fin.natAdd m₁ t) = u₂ t := by simp

@[simp]
theorem restrictPrefix_concatTraj {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n) :
    restrictPrefix (Nat.le_add_right m₁ m₂) (concatTraj u₁ u₂) = u₁ := by ext t; simp [t.isLt]

/-- Equivalence between pairs of trajectories `(u₁, u₂)` of lengths `m₁` and `m₂` and combined
trajectories of length `m₁ + m₂`. -/
def concatTrajEquiv (n m₁ m₂ : ℕ) :
    (Fin m₁ → Fin n) × (Fin m₂ → Fin n) ≃ (Fin (m₁ + m₂) → Fin n) where
  toFun p := concatTraj p.1 p.2
  invFun u := (fun t ↦ u (Fin.castAdd m₂ t), fun t ↦ u (Fin.natAdd m₁ t))
  left_inv := by rintro ⟨u₁, u₂⟩; ext t <;> simp
  right_inv u := by
    funext t
    by_cases ht : t.val < m₁
    · simp only [concatTraj_apply_of_lt _ _ ht]; rfl
    · have hge : m₁ ≤ t.val := le_of_not_gt ht
      simp only [concatTraj_apply_of_ge _ _ hge]
      refine congrArg u (Fin.ext ?_)
      simp [Nat.add_sub_of_le hge]

/-- Equivalence splitting an `m`-round trajectory into its first `m₁` rounds and remaining
`m - m₁` rounds when `m₁ ≤ m`. -/
def splitTrajEquiv {n m₁ m : ℕ} (hm : m₁ ≤ m) :
    (Fin m₁ → Fin n) × (Fin (m - m₁) → Fin n) ≃ (Fin m → Fin n) where
  toFun p := fun t ↦ concatTraj p.1 p.2 (Fin.cast (Nat.add_sub_of_le hm).symm t)
  invFun u := (restrictPrefix hm u, fun s ↦ u ⟨m₁ + s.val, by omega⟩)
  left_inv := by
    rintro ⟨u₁, u₂⟩
    ext t
    · simp [t.isLt]
    · simp [Nat.le_add_right m₁ t.val]
  right_inv u := by
    funext t
    by_cases ht : t.val < m₁
    · simp [restrictPrefix_def, ht]
    · have hge : m₁ ≤ t.val := le_of_not_gt ht
      have hge' : m₁ ≤ (Fin.cast (Nat.add_sub_of_le hm).symm t).val := hge
      simp only [concatTraj_apply_of_ge _ _ hge', Fin.val_cast]
      refine congrArg u (Fin.ext ?_)
      simp [Nat.add_sub_of_le hge]

@[simp]
theorem splitTrajEquiv_apply_of_lt {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (u₁ : Fin m₁ → Fin n) (u₂ : Fin (m - m₁) → Fin n) {t : Fin m} (ht : t.val < m₁) :
    splitTrajEquiv hm (u₁, u₂) t = u₁ ⟨t.val, ht⟩ := by
  change concatTraj u₁ u₂ (Fin.cast (Nat.add_sub_of_le hm).symm t) = u₁ ⟨t.val, ht⟩
  rw [concatTraj_apply_of_lt u₁ u₂ (ht : (Fin.cast (Nat.add_sub_of_le hm).symm t).val < m₁)]
  rfl

@[simp]
theorem splitTrajEquiv_apply_of_ge {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (u₁ : Fin m₁ → Fin n) (u₂ : Fin (m - m₁) → Fin n) {t : Fin m} (ht : m₁ ≤ t.val) :
    splitTrajEquiv hm (u₁, u₂) t = u₂ ⟨t.val - m₁, by omega⟩ := by
  change concatTraj u₁ u₂ (Fin.cast (Nat.add_sub_of_le hm).symm t) = u₂ ⟨t.val - m₁, by omega⟩
  rw [concatTraj_apply_of_ge u₁ u₂ (ht : m₁ ≤ (Fin.cast (Nat.add_sub_of_le hm).symm t).val)]
  rfl

@[simp]
theorem restrictPrefix_splitTrajEquiv {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (u₁ : Fin m₁ → Fin n) (u₂ : Fin (m - m₁) → Fin n) :
    restrictPrefix hm (splitTrajEquiv hm (u₁, u₂)) = u₁ := by ext t; simp [t.isLt]

@[simp]
theorem splitTrajEquiv_symm_fst {n m₁ m : ℕ} (hm : m₁ ≤ m) (u : Fin m → Fin n) :
    ((splitTrajEquiv hm).symm u).1 = restrictPrefix hm u := by
  rfl

/-- Product-splitting Fubini identity on `Fin (m₁ + m₂) → Fin n` under `semiRandomMeasure`. -/
theorem integral_semiRandomMeasure_add {n m₁ m₂ : ℕ} [NeZero n]
    (f : (Fin (m₁ + m₂) → Fin n) → ℝ) :
    ∫ u, f u ∂(semiRandomMeasure n (m₁ + m₂)) =
      ∫ u₁, (∫ u₂, f (concatTraj u₁ u₂) ∂(semiRandomMeasure n m₂))
        ∂(semiRandomMeasure n m₁) := by
  simp only [integral_semiRandomMeasure]
  have hpow : (n : ℝ) ^ (m₁ + m₂) = (n : ℝ) ^ m₂ * (n : ℝ) ^ m₁ := by rw [pow_add, mul_comm]
  rw [← (concatTrajEquiv n m₁ m₂).sum_comp f, Fintype.sum_prod_type, hpow, ← div_div,
    Finset.sum_div]
  rfl

/-- Product-splitting Fubini identity on `Fin m → Fin n` at any prefix length `m₁ ≤ m`,
expressing expectation over `m` rounds as iterated expectation over the first `m₁` rounds and the
remaining `m - m₁` rounds. -/
theorem integral_semiRandomMeasure_split {n : ℕ} [NeZero n] {m₁ m : ℕ} (hm : m₁ ≤ m)
    (f : (Fin m → Fin n) → ℝ) :
    ∫ u, f u ∂(semiRandomMeasure n m) =
      ∫ u₁, (∫ u₂, f (splitTrajEquiv hm (u₁, u₂)) ∂(semiRandomMeasure n (m - m₁)))
        ∂(semiRandomMeasure n m₁) := by
  simp only [integral_semiRandomMeasure]
  have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - m₁) * (n : ℝ) ^ m₁ := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [← (splitTrajEquiv hm).sum_comp f, Fintype.sum_prod_type, hpow, ← div_div, Finset.sum_div]

private theorem integral_semiRandomMeasure_one {n : ℕ} [NeZero n]
    (g : (Fin 1 → Fin n) → ℝ) :
    ∫ u, g u ∂(semiRandomMeasure n 1) = (∑ x : Fin n, g (fun _ ↦ x)) / (n : ℝ) := by
  rw [integral_semiRandomMeasure, pow_one]
  exact congrArg (· / (n : ℝ)) ((Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp g).symm

/-- Step-`t` conditional expectation identity: for any round `t : Fin m` and function `g` of the
initial prefix before round `t` and the round-`t` vertex `u t`, integrating `g` over
`semiRandomMeasure` averages `u t` uniformly over `Fin n` independently of history before `t`. -/
theorem integral_semiRandomMeasure_step {n : ℕ} [NeZero n] {m : ℕ} (t : Fin m)
    (g : (Fin t.val → Fin n) → Fin n → ℝ) :
    ∫ u, g (restrictPrefix t.isLt.le u) (u t) ∂(semiRandomMeasure n m) =
      ∫ u₀, ((∑ x : Fin n, g u₀ x) / (n : ℝ)) ∂(semiRandomMeasure n t.val) := by
  have hk : 1 ≤ m - t.val := Nat.sub_pos_of_lt t.isLt
  rw [integral_semiRandomMeasure_split t.isLt.le]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ ?_)
  dsimp only
  have hinner :
      (fun u₂ : Fin (m - t.val) → Fin n ↦
          g (restrictPrefix t.isLt.le (splitTrajEquiv t.isLt.le (u₀, u₂)))
            (splitTrajEquiv t.isLt.le (u₀, u₂) t)) =
        fun u₂ ↦ g u₀ (u₂ ⟨0, hk⟩) := by
    ext u₂
    rw [restrictPrefix_splitTrajEquiv, splitTrajEquiv_apply_of_ge t.isLt.le u₀ u₂ (le_refl t.val)]
    simp
  rw [hinner, integral_semiRandomMeasure_split hk]
  have hconst : ∀ u₁ : Fin 1 → Fin n,
      ∫ u₃, g u₀ (splitTrajEquiv hk (u₁, u₃) ⟨0, hk⟩) ∂(semiRandomMeasure n (m - t.val - 1)) =
        g u₀ (u₁ 0) := by
    intro u₁
    have heval : (fun u₃ : Fin (m - t.val - 1) → Fin n ↦
        g u₀ (splitTrajEquiv hk (u₁, u₃) ⟨0, hk⟩)) = fun _ ↦ g u₀ (u₁ 0) := by
      ext u₃; rw [splitTrajEquiv_apply_of_lt hk u₁ u₃ (by simp)]; rfl
    rw [heval, integral_const, probReal_univ, one_smul]
  simp only [hconst, integral_semiRandomMeasure_one]

/-! ### Presentation Counts and Unpresented Vertex Sets -/

/-- Number of times vertex `i : Fin n` is presented in trajectory `u : Fin m → Fin n`. -/
def presentationCount {n m : ℕ} (u : Fin m → Fin n) (i : Fin n) : ℕ :=
  #{t : Fin m | u t = i}

/-- Definitional unfolding of `presentationCount`. -/
theorem presentationCount_def {n m : ℕ} (u : Fin m → Fin n) (i : Fin n) :
    presentationCount u i = #{t : Fin m | u t = i} := by
  rfl

@[simp]
theorem presentationCount_zero {n : ℕ} (u : Fin 0 → Fin n) (i : Fin n) :
    presentationCount u i = 0 := by simp [presentationCount_def]

/-- Indicator-sum representation of `presentationCount`. -/
theorem presentationCount_eq_sum_boole {n m : ℕ} (u : Fin m → Fin n) (i : Fin n) :
    presentationCount u i = ∑ t : Fin m, if u t = i then 1 else 0 := by
  simp [presentationCount_def]

/-- No vertex is presented more than `m` times during `m` rounds. -/
theorem presentationCount_le {n m : ℕ} (u : Fin m → Fin n) (i : Fin n) :
    presentationCount u i ≤ m := by
  rw [presentationCount_def]; exact (card_le_univ _).trans (by simp)

/-- The presentation counts across all vertices sum to the total number of rounds `m`. -/
theorem sum_presentationCount_eq {n m : ℕ} (u : Fin m → Fin n) :
    ∑ i : Fin n, presentationCount u i = m := by
  simp only [presentationCount_eq_sum_boole]; rw [Finset.sum_comm]; simp

/-- Presentation count is additive under trajectory concatenation `concatTraj`. -/
theorem presentationCount_concatTraj {n m₁ m₂ : ℕ} (u₁ : Fin m₁ → Fin n) (u₂ : Fin m₂ → Fin n)
    (i : Fin n) :
    presentationCount (concatTraj u₁ u₂) i =
      presentationCount u₁ i + presentationCount u₂ i := by
  simp only [presentationCount_eq_sum_boole]; rw [Fin.sum_univ_add]; simp

/-- Number of times vertex `i : Fin n` is presented during the first `s` rounds (`t.val < s`) of
trajectory `u : Fin m → Fin n`. -/
def presentationCountPrefix {n m : ℕ} (u : Fin m → Fin n) (s : ℕ) (i : Fin n) : ℕ :=
  #{t : Fin m | t.val < s ∧ u t = i}

/-- Definitional unfolding of `presentationCountPrefix`. -/
theorem presentationCountPrefix_def {n m : ℕ} (u : Fin m → Fin n) (s : ℕ) (i : Fin n) :
    presentationCountPrefix u s i = #{t : Fin m | t.val < s ∧ u t = i} := by
  rfl

@[simp]
theorem presentationCountPrefix_zero {n m : ℕ} (u : Fin m → Fin n) (i : Fin n) :
    presentationCountPrefix u 0 i = 0 := by simp [presentationCountPrefix_def]

/-- Monotonicity of `presentationCountPrefix` in the prefix length `s`. -/
theorem presentationCountPrefix_mono {n m : ℕ} (u : Fin m → Fin n) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (i : Fin n) :
    presentationCountPrefix u s₁ i ≤ presentationCountPrefix u s₂ i := by
  rw [presentationCountPrefix_def, presentationCountPrefix_def]
  refine card_le_card fun t ht ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨ht.1.trans_le hs, ht.2⟩

@[simp]
theorem presentationCountPrefix_self {n m : ℕ} (u : Fin m → Fin n) (i : Fin n) :
    presentationCountPrefix u m i = presentationCount u i := by
  rw [presentationCountPrefix_def, presentationCount_def]; congr 1; ext; simp

/-- When `m ≤ s`, the prefix presentation count up to `s` coincides with the full `m`-round
presentation count. -/
theorem presentationCountPrefix_of_ge {n m : ℕ} (u : Fin m → Fin n) {s : ℕ} (hs : m ≤ s)
    (i : Fin n) :
    presentationCountPrefix u s i = presentationCount u i := by
  rw [presentationCountPrefix_def, presentationCount_def]; congr 1; ext t; simp [t.isLt.trans_le hs]

/-- For `s ≤ m`, the prefix presentation count up to `s` equals `presentationCount` on the
restricted trajectory `restrictPrefix hs u`. -/
theorem presentationCountPrefix_eq_presentationCount_restrictPrefix {n m : ℕ} (u : Fin m → Fin n)
    {s : ℕ} (hs : s ≤ m) (i : Fin n) :
    presentationCountPrefix u s i = presentationCount (restrictPrefix hs u) i := by
  rw [presentationCountPrefix_def, presentationCount_def]
  refine Finset.card_bij (fun t ht ↦ ⟨t.val, (mem_filter.mp ht).2.1⟩) ?_ ?_ ?_
  · intro t ht; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.2⟩
  · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val (n := s)) h)
  · intro r hr
    exact ⟨⟨r.val, r.isLt.trans_le hs⟩,
      mem_filter.mpr ⟨mem_univ _, r.isLt, (mem_filter.mp hr).2⟩, Fin.ext rfl⟩

/-- One-step recursion for `presentationCountPrefix` at round `t : Fin m`. -/
theorem presentationCountPrefix_succ {n m : ℕ} (u : Fin m → Fin n) (t : Fin m) (i : Fin n) :
    presentationCountPrefix u (t.val + 1) i =
      presentationCountPrefix u t.val i + if u t = i then 1 else 0 := by
  rw [presentationCountPrefix_def, presentationCountPrefix_def]
  split_ifs with h
  · have hins : Finset.univ.filter (fun r : Fin m ↦ r.val < t.val + 1 ∧ u r = i) =
        insert t (Finset.univ.filter (fun r : Fin m ↦ r.val < t.val ∧ u r = i)) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hr, hur⟩
        exact (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
          (fun hlt ↦ Or.inr ⟨hlt, hur⟩) (fun heq ↦ Or.inl (Fin.ext heq))
      · rintro (rfl | ⟨hlt, hur⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hur⟩
    rw [hins, card_insert_of_notMem (by simp)]
  · rw [add_zero]
    congr 1; ext r
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hr, hur⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hr).resolve_right
      (fun heq ↦ h (Fin.ext heq ▸ hur)), hur⟩,
      fun ⟨hlt, hur⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hur⟩⟩

/-- The set of vertices in `Fin n` not presented during any of the `m` rounds of trajectory `u`. -/
def unpresentedSet {n m : ℕ} (u : Fin m → Fin n) : Finset (Fin n) :=
  {i : Fin n | presentationCount u i = 0}

/-- Definitional unfolding of `unpresentedSet`. -/
theorem unpresentedSet_def {n m : ℕ} (u : Fin m → Fin n) :
    unpresentedSet u = ({i : Fin n | presentationCount u i = 0} : Finset (Fin n)) := by
  rfl

@[simp, grind =]
theorem mem_unpresentedSet_iff {n m : ℕ} {u : Fin m → Fin n} {i : Fin n} :
    i ∈ unpresentedSet u ↔ ∀ t : Fin m, u t ≠ i := by
  rw [unpresentedSet_def]; simp [presentationCount_def]

@[simp]
theorem unpresentedSet_zero {n : ℕ} (u : Fin 0 → Fin n) :
    unpresentedSet u = Finset.univ := by ext; simp

/-- The vertex `u t` presented in round `t` cannot belong to `unpresentedSet u`. -/
theorem notMem_unpresentedSet_apply {n m : ℕ} (u : Fin m → Fin n) (t : Fin m) :
    u t ∉ unpresentedSet u := by
  rw [mem_unpresentedSet_iff]; push Not; exact ⟨t, rfl⟩

/-- Unpresented vertices of a split trajectory `splitTrajEquiv hm (u₁, u₂)` are those unpresented in
both `u₁` and `u₂`. -/
theorem unpresentedSet_splitTrajEquiv {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (u₁ : Fin m₁ → Fin n) (u₂ : Fin (m - m₁) → Fin n) :
    unpresentedSet (splitTrajEquiv hm (u₁, u₂)) = unpresentedSet u₁ ∩ unpresentedSet u₂ := by
  ext i
  simp only [mem_inter, mem_unpresentedSet_iff]
  refine ⟨fun h ↦ ⟨fun t₁ ↦ ?_, fun t₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ t ↦ ?_⟩
  · have ht := h ⟨t₁.val, t₁.isLt.trans_le hm⟩
    rwa [splitTrajEquiv_apply_of_lt hm u₁ u₂ t₁.isLt] at ht
  · have ht := h ⟨m₁ + t₂.val, by omega⟩
    have hge : m₁ ≤ (⟨m₁ + t₂.val, by omega⟩ : Fin m).val := Nat.le_add_right m₁ t₂.val
    rw [splitTrajEquiv_apply_of_ge hm u₁ u₂ hge] at ht
    simpa using ht
  · by_cases ht : t.val < m₁
    · rw [splitTrajEquiv_apply_of_lt hm u₁ u₂ ht]; exact h₁ ⟨t.val, ht⟩
    · rw [splitTrajEquiv_apply_of_ge hm u₁ u₂ (le_of_not_gt ht)]; exact h₂ ⟨t.val - m₁, by omega⟩

/-- Every vertex unpresented over `m` rounds is also unpresented over the first `m₁ ≤ m` rounds. -/
theorem unpresentedSet_subset_unpresentedSet_restrictPrefix {n m₁ m : ℕ} (hm : m₁ ≤ m)
    (u : Fin m → Fin n) :
    unpresentedSet u ⊆ unpresentedSet (restrictPrefix hm u) := by
  intro i hi; rw [mem_unpresentedSet_iff] at hi ⊢; exact fun t ↦ hi ⟨t.val, t.isLt.trans_le hm⟩

/-- The set of vertices in `Fin n` not presented during the first `s` rounds (`t.val < s`) of
trajectory `u`. -/
def unpresentedSetPrefix {n m : ℕ} (u : Fin m → Fin n) (s : ℕ) : Finset (Fin n) :=
  {i : Fin n | presentationCountPrefix u s i = 0}

/-- Definitional unfolding of `unpresentedSetPrefix`. -/
theorem unpresentedSetPrefix_def {n m : ℕ} (u : Fin m → Fin n) (s : ℕ) :
    unpresentedSetPrefix u s =
      ({i : Fin n | presentationCountPrefix u s i = 0} : Finset (Fin n)) := by
  rfl

@[simp, grind =]
theorem mem_unpresentedSetPrefix_iff {n m : ℕ} {u : Fin m → Fin n} {s : ℕ} {i : Fin n} :
    i ∈ unpresentedSetPrefix u s ↔ ∀ t : Fin m, t.val < s → u t ≠ i := by
  rw [unpresentedSetPrefix_def]; simp [presentationCountPrefix_def]

/-- Antitonicity of `unpresentedSetPrefix` in the prefix length `s`. -/
theorem unpresentedSetPrefix_anti {n m : ℕ} (u : Fin m → Fin n) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    unpresentedSetPrefix u s₂ ⊆ unpresentedSetPrefix u s₁ := by
  intro i hi; rw [mem_unpresentedSetPrefix_iff] at hi ⊢; exact fun t ht ↦ hi t (ht.trans_le hs)

@[simp]
theorem unpresentedSetPrefix_zero {n m : ℕ} (u : Fin m → Fin n) :
    unpresentedSetPrefix u 0 = Finset.univ := by ext; simp

@[simp]
theorem unpresentedSetPrefix_self {n m : ℕ} (u : Fin m → Fin n) :
    unpresentedSetPrefix u m = unpresentedSet u := by ext; simp

/-- For `s ≤ m`, `unpresentedSetPrefix u s` coincides with `unpresentedSet` on the
restricted prefix trajectory `restrictPrefix hs u`. -/
theorem unpresentedSetPrefix_eq_unpresentedSet_restrictPrefix {n m : ℕ} (u : Fin m → Fin n)
    {s : ℕ} (hs : s ≤ m) :
    unpresentedSetPrefix u s = unpresentedSet (restrictPrefix hs u) := by
  rw [unpresentedSetPrefix_def, unpresentedSet_def]
  ext i; simp [presentationCountPrefix_eq_presentationCount_restrictPrefix u hs i]

/-- Number of vertices in `Fin n` not presented during any of the `m` rounds of `u`. -/
def unpresentedCount {n m : ℕ} (u : Fin m → Fin n) : ℕ :=
  #(unpresentedSet u)

/-- Definitional unfolding of `unpresentedCount`. -/
theorem unpresentedCount_def {n m : ℕ} (u : Fin m → Fin n) :
    unpresentedCount u = #(unpresentedSet u) := by
  rfl

@[simp]
theorem unpresentedCount_zero {n : ℕ} (u : Fin 0 → Fin n) :
    unpresentedCount u = n := by simp [unpresentedCount_def]

/-- The number of unpresented vertices never exceeds `n`. -/
theorem unpresentedCount_le {n m : ℕ} (u : Fin m → Fin n) :
    unpresentedCount u ≤ n := by
  rw [unpresentedCount_def]; exact (card_le_univ _).trans (by simp)

/-- All vertices are presented at least once (`unpresentedCount u = 0`) if and only if every vertex
`i : Fin n` occurs as `u t` for some round `t : Fin m`. -/
theorem unpresentedCount_eq_zero_iff {n m : ℕ} {u : Fin m → Fin n} :
    unpresentedCount u = 0 ↔ ∀ i : Fin n, ∃ t : Fin m, u t = i := by
  rw [unpresentedCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
  simp [mem_unpresentedSet_iff]

/-! ### Moments, Negative Correlation, and Phase-2 Survival Expectation -/

/-- Exact probability that a fixed vertex `i : Fin n` is not presented during `m` rounds:
`ℙ(i ∈ unpresentedSet u) = (1 - 1 / n) ^ m`. -/
theorem prob_mem_unpresentedSet {n m : ℕ} [NeZero n] (i : Fin n) :
    (semiRandomMeasure n m).real {u | i ∈ unpresentedSet u} = (1 - 1 / (n : ℝ)) ^ m := by
  have hset : {u : Fin m → Fin n | i ∈ unpresentedSet u} =
      {u : Fin m → Fin n | i ∉ Set.range u} := by
    ext u; simp [mem_unpresentedSet_iff, Set.mem_range]
  simpa [semiRandomMeasure_def, hset, Fintype.card_fin] using
    ProbabilityTheory.couponSampleMeasure_real_notMem_range (α := Fin n) m i

private theorem prob_mem_unpresentedSet_pair {n m : ℕ} [NeZero n]
    {i j : Fin n} (hij : i ≠ j) :
    (semiRandomMeasure n m).real {u | i ∈ unpresentedSet u ∧ j ∈ unpresentedSet u} =
      (1 - 2 / (n : ℝ)) ^ m := by
  have hset : {u : Fin m → Fin n | i ∈ unpresentedSet u ∧ j ∈ unpresentedSet u} =
      {u : Fin m → Fin n | ∀ t : Fin m, u t ∉ ({i, j} : Finset (Fin n))} := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_unpresentedSet_iff, mem_insert, mem_singleton, not_or]
    exact ⟨fun ⟨hi, hj⟩ t ↦ ⟨hi t, hj t⟩, fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩⟩
  rw [hset]
  simpa [semiRandomMeasure_def, Finset.card_pair hij, Fintype.card_fin] using
    ProbabilityTheory.couponSampleMeasure_real_forall_notMem m ({i, j} : Finset (Fin n))

/-- Exact expected number of unpresented vertices after `m` rounds:
`𝔼[unpresentedCount] = n * (1 - 1 / n) ^ m`. -/
theorem expect_unpresentedCount {n m : ℕ} [NeZero n] :
    ∫ u, (unpresentedCount u : ℝ) ∂(semiRandomMeasure n m) =
      (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m := by
  have hind : ∀ u : Fin m → Fin n,
      (unpresentedCount u : ℝ) = ∑ i : Fin n, if i ∈ unpresentedSet u then (1 : ℝ) else 0 := by
    intro u; rw [unpresentedCount_def, sum_boole, filter_univ_mem]
  simp_rw [integral_semiRandomMeasure, hind]
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [sum_boole_div_eq_real, prob_mem_unpresentedSet, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Negative-correlation variance upper bound for `unpresentedCount`: when `2 ≤ n`, pairwise
survival probabilities satisfy `(1 - 2 / n) ^ m ≤ (1 - 1 / n) ^ (2 * m)`, yielding
`Var(unpresentedCount) ≤ 𝔼[unpresentedCount]`. -/
theorem var_unpresentedCount_le_expect {n m : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∫ u, ((unpresentedCount u : ℝ) -
        ∫ u', (unpresentedCount u' : ℝ) ∂(semiRandomMeasure n m)) ^ 2 ∂(semiRandomMeasure n m) ≤
      ∫ u, (unpresentedCount u : ℝ) ∂(semiRandomMeasure n m) := by
  classical
  set μ : ℝ := ∫ u', (unpresentedCount u' : ℝ) ∂(semiRandomMeasure n m)
  have hμ : μ = (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m := expect_unpresentedCount
  have hfact_point : ∀ u : Fin m → Fin n,
      (unpresentedCount u : ℝ) * ((unpresentedCount u : ℝ) - 1) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          if i ∈ unpresentedSet u ∧ j ∈ unpresentedSet u then (1 : ℝ) else 0 := by
    intro u
    have hinner : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i,
            if i ∈ unpresentedSet u ∧ j ∈ unpresentedSet u then (1 : ℝ) else 0) =
          if i ∈ unpresentedSet u then ((unpresentedCount u : ℝ) - 1) else 0 := by
      intro i
      by_cases hi : i ∈ unpresentedSet u
      · simp only [hi, true_and, ↓reduceIte, sum_boole]
        have hfilt : (Finset.univ.erase i).filter (· ∈ unpresentedSet u) =
            (unpresentedSet u).erase i := by ext; simp [and_comm]
        have hpos : 1 ≤ unpresentedCount u := Nat.succ_le_of_lt (card_pos.mpr ⟨i, hi⟩)
        rw [hfilt, card_erase_of_mem hi, ← unpresentedCount_def, Nat.cast_sub hpos, Nat.cast_one]
      · simp [hi]
    simp only [hinner, ← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, unpresentedCount_def]
  have hfact_int :
      ∫ u, (unpresentedCount u : ℝ) * ((unpresentedCount u : ℝ) - 1) ∂(semiRandomMeasure n m) =
        (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ m := by
    simp_rw [integral_semiRandomMeasure, hfact_point]
    rw [Finset.sum_comm, Finset.sum_div]
    have houter : ∀ i : Fin n,
        (∑ x : Fin m → Fin n, ∑ j ∈ Finset.univ.erase i,
            if i ∈ unpresentedSet x ∧ j ∈ unpresentedSet x then (1 : ℝ) else 0) / ((n : ℝ) ^ m) =
          ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ m := by
      intro i
      rw [Finset.sum_comm, Finset.sum_div]
      have hpair : ∀ j ∈ Finset.univ.erase i,
          (∑ x : Fin m → Fin n,
              if i ∈ unpresentedSet x ∧ j ∈ unpresentedSet x then (1 : ℝ) else 0) / ((n : ℝ) ^ m) =
            (1 - 2 / (n : ℝ)) ^ m := fun j hj ↦ by
        rw [sum_boole_div_eq_real, prob_mem_unpresentedSet_pair (ne_of_mem_erase hj).symm]
      rw [sum_congr rfl hpair, sum_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos n), Nat.cast_one]
    simp only [houter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hneg_corr : (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ m ≤ μ ^ 2 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hbase_nn : 0 ≤ 1 - 2 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnpos).mpr hnR)
    have hbase_le : 1 - 2 / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ 2 := by
      linarith [sq_nonneg (1 / (n : ℝ)),
        show (1 - 1 / (n : ℝ)) ^ 2 = 1 - 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 by ring]
    have hpow_le : (1 - 2 / (n : ℝ)) ^ m ≤ ((1 - 1 / (n : ℝ)) ^ m) ^ 2 := by
      calc
        (1 - 2 / (n : ℝ)) ^ m ≤ ((1 - 1 / (n : ℝ)) ^ 2) ^ m := pow_le_pow_left₀ hbase_nn hbase_le m
        _ = ((1 - 1 / (n : ℝ)) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hμ, mul_pow]
    exact mul_le_mul (by nlinarith) hpow_le (pow_nonneg hbase_nn m) (by positivity)
  have hvar_expand :
      ∫ u, ((unpresentedCount u : ℝ) - μ) ^ 2 ∂(semiRandomMeasure n m) =
        ∫ u, (unpresentedCount u : ℝ) * ((unpresentedCount u : ℝ) - 1) ∂(semiRandomMeasure n m) +
          μ - μ ^ 2 := by
    have halg : ∀ u : Fin m → Fin n, ((unpresentedCount u : ℝ) - μ) ^ 2 =
        (unpresentedCount u : ℝ) * ((unpresentedCount u : ℝ) - 1) +
          ((1 - 2 * μ) * (unpresentedCount u : ℝ) + μ ^ 2) := fun _ ↦ by ring
    simp_rw [halg]
    rw [integral_add_semiRandomMeasure, integral_add_semiRandomMeasure, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change ∫ u, (unpresentedCount u : ℝ) * ((unpresentedCount u : ℝ) - 1)
        ∂(semiRandomMeasure n m) + ((1 - 2 * μ) * μ + μ ^ 2) = _
    ring
  change ∫ u, ((unpresentedCount u : ℝ) - μ) ^ 2 ∂(semiRandomMeasure n m) ≤ μ
  linarith [hvar_expand, hfact_int]

/-- Two-phase survival expectation: for `m₁ ≤ m` and any subset `S u₁ ⊆ unpresentedSet u₁`
determined by the first `m₁` rounds, each vertex of `S u₁` survives the remaining `m - m₁` rounds
with conditional probability `(1 - 1 / n) ^ (m - m₁)`, giving
`𝔼[#(unpresentedSet u ∩ S (restrictPrefix hm u))] = (1 - 1 / n) ^ (m - m₁) * 𝔼[#(S u₁)]`. -/
theorem expect_card_unpresentedSet_inter_prefix {n : ℕ} [NeZero n] {m₁ m : ℕ} (hm : m₁ ≤ m)
    (S : (Fin m₁ → Fin n) → Finset (Fin n)) (hS : ∀ u₁, S u₁ ⊆ unpresentedSet u₁) :
    ∫ u, (#(unpresentedSet u ∩ S (restrictPrefix hm u)) : ℝ) ∂(semiRandomMeasure n m) =
      (1 - 1 / (n : ℝ)) ^ (m - m₁) * ∫ u₁, (#(S u₁) : ℝ) ∂(semiRandomMeasure n m₁) := by
  rw [integral_semiRandomMeasure_split hm, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ ↦ ?_)
  have hinter : ∀ u₂ : Fin (m - m₁) → Fin n,
      unpresentedSet (splitTrajEquiv hm (u₁, u₂)) ∩
          S (restrictPrefix hm (splitTrajEquiv hm (u₁, u₂))) =
        unpresentedSet u₂ ∩ S u₁ := by
    intro u₂
    rw [restrictPrefix_splitTrajEquiv, unpresentedSet_splitTrajEquiv]
    ext i; simp only [mem_inter]
    exact ⟨fun ⟨⟨_, h₂⟩, hs⟩ ↦ ⟨h₂, hs⟩, fun ⟨h₂, hs⟩ ↦ ⟨⟨hS u₁ hs, h₂⟩, hs⟩⟩
  have hboole : ∀ u₂ : Fin (m - m₁) → Fin n,
      (#(unpresentedSet u₂ ∩ S u₁) : ℝ) =
        ∑ i ∈ S u₁, if i ∈ unpresentedSet u₂ then (1 : ℝ) else 0 := fun u₂ ↦ by
    rw [inter_comm, ← filter_mem_eq_inter, sum_boole]
  simp_rw [hinter, integral_semiRandomMeasure, hboole]
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [sum_boole_div_eq_real, prob_mem_unpresentedSet, sum_const, nsmul_eq_mul, mul_comm]

/-- Exact expected presentation count of a vertex `i : Fin n` over `m` rounds:
`𝔼[presentationCount u i] = m / n`. -/
theorem expect_presentationCount {n m : ℕ} [NeZero n] (i : Fin n) :
    ∫ u, (presentationCount u i : ℝ) ∂(semiRandomMeasure n m) = (m : ℝ) / (n : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ∫ u : Fin 1 → Fin n, (presentationCount u i : ℝ) ∂(semiRandomMeasure n 1) =
        1 / (n : ℝ) := by
      rw [integral_semiRandomMeasure_one]; simp [presentationCount_eq_sum_boole]
    rw [integral_semiRandomMeasure_add (m₁ := m) (m₂ := 1)]
    have hadd : ∀ u₁ : Fin m → Fin n,
        ∫ u₂ : Fin 1 → Fin n, (presentationCount (concatTraj u₁ u₂) i : ℝ)
            ∂(semiRandomMeasure n 1) = (presentationCount u₁ i : ℝ) + 1 / (n : ℝ) := fun u₁ ↦ by
      simp_rw [presentationCount_concatTraj, Nat.cast_add]
      rw [integral_add_semiRandomMeasure, integral_const, probReal_univ, one_smul, hstep]
    simp_rw [hadd]
    rw [integral_add_semiRandomMeasure, ih, integral_const, probReal_univ, one_smul,
      Nat.cast_add, Nat.cast_one, add_div]

/-- Exact binomial variance of `presentationCount u i` over `m` rounds:
`Var(presentationCount u i) = (m / n) * (1 - 1 / n)`. -/
theorem var_presentationCount_eq {n m : ℕ} [NeZero n] (i : Fin n) :
    ∫ u, ((presentationCount u i : ℝ) - (m : ℝ) / (n : ℝ)) ^ 2 ∂(semiRandomMeasure n m) =
      ((m : ℝ) / (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1_mean : ∫ u₂ : Fin 1 → Fin n, ((presentationCount u₂ i : ℝ) - 1 / (n : ℝ))
        ∂(semiRandomMeasure n 1) = 0 := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite,
        expect_presentationCount (m := 1) i, integral_const, probReal_univ, one_smul]; simp
    have h1_var : ∫ u₂ : Fin 1 → Fin n, ((presentationCount u₂ i : ℝ) - 1 / (n : ℝ)) ^ 2
        ∂(semiRandomMeasure n 1) = (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) := by
      have hsq : ∀ u₂ : Fin 1 → Fin n, ((presentationCount u₂ i : ℝ) - 1 / (n : ℝ)) ^ 2 =
          (1 - 2 / (n : ℝ)) * (presentationCount u₂ i : ℝ) + (1 / (n : ℝ)) ^ 2 := fun u₂ ↦ by
        have hb : presentationCount u₂ i = 0 ∨ presentationCount u₂ i = 1 := by
          have := presentationCount_le u₂ i; omega
        rcases hb with h0 | h1 <;> [rw [h0]; rw [h1]] <;> push_cast <;> ring
      simp_rw [hsq]
      rw [integral_add_semiRandomMeasure, integral_const_mul, expect_presentationCount (m := 1) i,
        integral_const, probReal_univ, one_smul]; push_cast; ring
    rw [integral_semiRandomMeasure_add (m₁ := m) (m₂ := 1)]
    have hinner : ∀ u₁ : Fin m → Fin n,
        ∫ u₂ : Fin 1 → Fin n,
            ((presentationCount (concatTraj u₁ u₂) i : ℝ) - ((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2
              ∂(semiRandomMeasure n 1) =
          ((presentationCount u₁ i : ℝ) - (m : ℝ) / (n : ℝ)) ^ 2 +
            (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) := fun u₁ ↦ by
      have hdecomp : ∀ u₂ : Fin 1 → Fin n,
          ((presentationCount (concatTraj u₁ u₂) i : ℝ) - ((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 =
            ((presentationCount u₁ i : ℝ) - (m : ℝ) / (n : ℝ)) ^ 2 +
              ((2 * ((presentationCount u₁ i : ℝ) - (m : ℝ) / (n : ℝ))) *
                ((presentationCount u₂ i : ℝ) - 1 / (n : ℝ)) +
                ((presentationCount u₂ i : ℝ) - 1 / (n : ℝ)) ^ 2) := fun u₂ ↦ by
        rw [presentationCount_concatTraj, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_div]; ring
      simp_rw [hdecomp]
      rw [integral_add_semiRandomMeasure, integral_add_semiRandomMeasure, integral_const,
        probReal_univ, one_smul, integral_const_mul, h1_mean, mul_zero, zero_add, h1_var]
    simp_rw [hinner]
    rw [integral_add_semiRandomMeasure, ih, integral_const, probReal_univ, one_smul,
      Nat.cast_add, Nat.cast_one, add_div]; ring

/-- Exact moment generating function at tilt `λ = 1` for `presentationCount u i`:
`𝔼[exp(presentationCount u i)] = (1 + (exp 1 - 1) / n) ^ m`. -/
theorem expect_exp_presentationCount {n m : ℕ} [NeZero n] (i : Fin n) :
    ∫ u, Real.exp (presentationCount u i : ℝ) ∂(semiRandomMeasure n m) =
      (1 + (Real.exp 1 - 1) / (n : ℝ)) ^ m := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  induction m with
  | zero => simp [integral_const]
  | succ m ih =>
    have hstep : ∫ u₂ : Fin 1 → Fin n, Real.exp (presentationCount u₂ i : ℝ)
        ∂(semiRandomMeasure n 1) = 1 + (Real.exp 1 - 1) / (n : ℝ) := by
      rw [integral_semiRandomMeasure_one]
      have h1 : ∀ x : Fin n, Real.exp (presentationCount (fun _ : Fin 1 ↦ x) i : ℝ) =
          if x = i then Real.exp 1 else 1 := fun x ↦ by
        by_cases hx : x = i <;> simp [presentationCount_eq_sum_boole, hx]
      simp only [h1, ← add_sum_erase univ _ (mem_univ i), ↓reduceIte]
      have herase : ∑ x ∈ univ.erase i, (if x = i then Real.exp 1 else (1 : ℝ)) = (n : ℝ) - 1 := by
        have hcongr : ∀ x ∈ univ.erase i, (if x = i then Real.exp 1 else (1 : ℝ)) = 1 :=
          fun x hx ↦ by simp [ne_of_mem_erase hx]
        rw [sum_congr rfl hcongr, sum_const, card_erase_of_mem (mem_univ i), card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (NeZero.pos n), Nat.cast_one]
      rw [herase]; field_simp [hne]; ring
    rw [integral_semiRandomMeasure_add (m₁ := m) (m₂ := 1)]
    have hinner : ∀ u₁ : Fin m → Fin n,
        ∫ u₂ : Fin 1 → Fin n, Real.exp (presentationCount (concatTraj u₁ u₂) i : ℝ)
            ∂(semiRandomMeasure n 1) =
          Real.exp (presentationCount u₁ i : ℝ) * (1 + (Real.exp 1 - 1) / (n : ℝ)) := fun u₁ ↦ by
      simp_rw [presentationCount_concatTraj, Nat.cast_add, Real.exp_add]
      rw [integral_const_mul, hstep]
    simp_rw [hinner]
    rw [integral_mul_const, ih, pow_succ]

/-! ### Coupon Collector Estimates and Single-Vertex Concentration -/

private theorem exp_neg_le_one_sub_inv_pow_div_exp {n m : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(m : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      (1 - 1 / (n : ℝ)) ^ m / Real.exp (-(m : ℝ) / (n : ℝ)) ∧
      (1 - 1 / (n : ℝ)) ^ m / Real.exp (-(m : ℝ) / (n : ℝ)) ≤ 1 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnpos).mpr (by linarith))
  have hup : (1 - 1 / (n : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (n : ℝ)) := by
    calc
      (1 - 1 / (n : ℝ)) ^ m ≤ (Real.exp (-(1 / (n : ℝ)))) ^ m :=
        pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) m
      _ = Real.exp ((m : ℝ) * (-(1 / (n : ℝ)))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / (n : ℝ)) := by ring_nf
  have hlo_inv : (n : ℝ) / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
    have hsplit : (n : ℝ) / ((n : ℝ) - 1) = 1 / ((n : ℝ) - 1) + 1 := by
      field_simp [hn1pos.ne']; ring
    exact hsplit ▸ Real.add_one_le_exp (1 / ((n : ℝ) - 1))
  have hlo_base : Real.exp (-(1 / ((n : ℝ) - 1))) ≤ 1 - 1 / (n : ℝ) := by
    have hsub : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hnpos.ne']
    rw [Real.exp_neg, hsub, ← inv_div ((n : ℝ)) ((n : ℝ) - 1)]
    exact inv_anti₀ (div_pos hnpos hn1pos) hlo_inv
  have hlo : Real.exp (-(m : ℝ) / ((n : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ m := by
    calc
      Real.exp (-(m : ℝ) / ((n : ℝ) - 1))
          = (Real.exp (-(1 / ((n : ℝ) - 1)))) ^ m := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 1 / (n : ℝ)) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hlo_base m
  refine ⟨?_, (div_le_one (Real.exp_pos _)).mpr hup⟩
  rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
  have hexp_eq : -(m : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) + -(m : ℝ) / (n : ℝ) =
      -(m : ℝ) / ((n : ℝ) - 1) := by field_simp [hnpos.ne', hn1pos.ne']; ring
  rwa [hexp_eq]

/-- Under the sub-threshold regime `T n / n - log n → -∞`, the asymptotic unpresented-vertex scale
`n * exp (-T n / n)` tends to `+∞`. -/
theorem coupon_collector_unpresented_tendsto_atTop (T : ℕ → ℕ)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ)))
      Filter.atTop Filter.atTop := by
  refine (Real.tendsto_exp_atTop.comp (Filter.tendsto_neg_atBot_atTop.comp hT)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    Real.exp (-((T n : ℝ) / (n : ℝ) - Real.log (n : ℝ)))
        = Real.exp (Real.log (n : ℝ)) * Real.exp (-(T n : ℝ) / (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ = (n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ)) := by rw [Real.exp_log hnpos]

/-- Sub-threshold coupon collector concentration: if `T n / n - log n → -∞`, then for every
`ε > 0`, the unpresented vertex count `unpresentedCount u` concentrates within relative error `ε`
around `n * exp (-T n / n)` with probability tending to `1`. -/
theorem coupon_collector_unpresented_whp (T : ℕ → ℕ)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot)
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (T n)).real
        {u | |(unpresentedCount u : ℝ) - (n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ))| ≤
          ε * ((n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ)))})
      Filter.atTop (nhds 1) := by
  set M : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ))
  have hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop :=
    coupon_collector_unpresented_tendsto_atTop T hT
  have hlog_div :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) - 1)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, sub_eq_add_neg] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have herr_zero :
      Filter.Tendsto (fun n : ℕ ↦ (T n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (Nat.cast_nonneg _) (by nlinarith)
    · filter_upwards [eventually_ge_atTop (2 : ℕ), hT.eventually (eventually_le_atBot 0)]
        with n hn hle
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← div_div]
      exact div_le_div_of_nonneg_right (sub_nonpos.mp hle) (by linarith)
  have hratio :
      Filter.Tendsto
        (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ T n / Real.exp (-(T n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
    have herr_neg : Filter.Tendsto (fun n : ℕ ↦ -((T n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))))
        Filter.atTop (nhds 0) := by simpa using herr_zero.neg
    have hexp_lim : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-((T n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))))
        Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp herr_neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      simpa [neg_div] using (exp_neg_le_one_sub_inv_pow_div_exp (m := T n) hn).1
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      exact (exp_neg_le_one_sub_inv_pow_div_exp (m := T n) hn).2
  have hrat_close : ∀ᶠ n : ℕ in Filter.atTop,
      |(1 - 1 / (n : ℝ)) ^ T n / Real.exp (-(T n : ℝ) / (n : ℝ)) - 1| ≤ ε / 2 :=
    hratio.eventually (Metric.closedBall_mem_nhds 1 (half_pos hε))
  have hlow_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - 4 / (ε ^ 2 * M n)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (ε ^ 2 * M n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hε) hM_atTop)
    have hfrac : Filter.Tendsto (fun n : ℕ ↦ 4 / (ε ^ 2 * M n)) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
    simpa using tendsto_const_nhds.sub hfrac
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hrat_close] with n hn hclose
    let _ : NeZero n := ⟨by omega⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : 0 < M n := mul_pos hnpos (Real.exp_pos _)
    set μ : ℝ := ∫ u, (unpresentedCount u : ℝ) ∂(semiRandomMeasure n (T n))
    have hμ_eq : μ = (n : ℝ) * (1 - 1 / (n : ℝ)) ^ T n := expect_unpresentedCount
    have hμ_le_M : μ ≤ M n := by
      rw [hμ_eq]
      exact mul_le_mul_of_nonneg_left
        ((div_le_one (Real.exp_pos _)).mp (exp_neg_le_one_sub_inv_pow_div_exp (m := T n) hn).2)
        hnpos.le
    have hdiff_μ_M : |μ - M n| ≤ (ε / 2) * M n := by
      have hdiv_eq : (1 - 1 / (n : ℝ)) ^ T n / Real.exp (-(T n : ℝ) / (n : ℝ)) - 1 =
          (μ - M n) / M n := by rw [hμ_eq]; dsimp [M]; field_simp [hnpos.ne', (Real.exp_pos _).ne']
      rwa [hdiv_eq, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos] at hclose
    have hsub : {u : Fin (T n) → Fin n | |(unpresentedCount u : ℝ) - μ| ≤ (ε / 2) * M n} ⊆
        {u : Fin (T n) → Fin n | |(unpresentedCount u : ℝ) - M n| ≤ ε * M n} := by
      intro u hu; simp only [Set.mem_ofPred_eq] at hu ⊢
      calc
        |(unpresentedCount u : ℝ) - M n|
            ≤ |(unpresentedCount u : ℝ) - μ| + |μ - M n| := by
              simpa [sub_add_sub_cancel] using abs_add_le ((unpresentedCount u : ℝ) - μ) (μ - M n)
        _ ≤ (ε / 2) * M n + (ε / 2) * M n := add_le_add hu hdiff_μ_M
        _ = ε * M n := by ring
    have hcheb := chebyshev_semiRandomMeasure_compl_le
      (fun u : Fin (T n) → Fin n ↦ (unpresentedCount u : ℝ)) μ (mul_pos (half_pos hε) hMpos)
    have hvar :
        (∫ u, ((unpresentedCount u : ℝ) - μ) ^ 2 ∂(semiRandomMeasure n (T n))) /
            ((ε / 2) * M n) ^ 2 ≤ 4 / (ε ^ 2 * M n) := by
      calc
        (∫ u, ((unpresentedCount u : ℝ) - μ) ^ 2 ∂(semiRandomMeasure n (T n))) /
              ((ε / 2) * M n) ^ 2
            ≤ M n / ((ε / 2) * M n) ^ 2 :=
          div_le_div_of_nonneg_right ((var_unpresentedCount_le_expect hn).trans hμ_le_M)
            (sq_nonneg _)
        _ = 4 / (ε ^ 2 * M n) := by field_simp [hε.ne', hMpos.ne']; ring
    exact (by linarith : 1 - 4 / (ε ^ 2 * M n) ≤ _).trans (hcheb.trans (measureReal_mono hsub))
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩; exact semiRandomMeasure_real_le_one _

/-- Super-threshold coupon collector theorem: if `T n / n - log n → +∞`, then with probability
tending to `1` every vertex is presented at least once (`unpresentedCount u = 0`). -/
theorem coupon_collector_all_presented_whp (T : ℕ → ℕ)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (T n)).real {u | unpresentedCount u = 0})
      Filter.atTop (nhds 1) := by
  have hlow_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.exp (-((T n : ℝ) / (n : ℝ) - Real.log (n : ℝ))))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hT))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcompl : {u : Fin (T n) → Fin n | unpresentedCount u = 0} =
        {u : Fin (T n) → Fin n | ¬ Function.Surjective u}ᶜ := by
      ext u; simp [unpresentedCount_eq_zero_iff, Function.Surjective]
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have hsurj :=
      ProbabilityTheory.couponSampleMeasure_real_not_surjective_le_exp (α := Fin n) (T n)
    rw [Fintype.card_fin] at hsurj
    have hexp : (n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ)) =
        Real.exp (-((T n : ℝ) / (n : ℝ) - Real.log (n : ℝ))) := by
      calc
        (n : ℝ) * Real.exp (-(T n : ℝ) / (n : ℝ))
            = Real.exp (Real.log (n : ℝ)) * Real.exp (-(T n : ℝ) / (n : ℝ)) := by
              rw [Real.exp_log hnpos]
        _ = Real.exp (-((T n : ℝ) / (n : ℝ) - Real.log (n : ℝ))) := by
              rw [← Real.exp_add]; ring_nf
    rw [← hexp]
    exact sub_le_sub_left hsurj 1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩; exact semiRandomMeasure_real_le_one _

/-- Maximum presentation multiplicity bound: if `T n / (n * log n) → 1`, then with probability
tending to `1` no vertex is presented more than `3 * log n` times. -/
theorem coupon_collector_max_presentation_whp (T : ℕ → ℕ)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (T n)).real
        {u | ∀ i : Fin n, (presentationCount u i : ℝ) ≤ 3 * Real.log (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have hlow_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(1 / 10 : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hpos : Filter.Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) * Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hneg_bot : Filter.Tendsto (fun n : ℕ ↦ -(1 / 10 : ℝ) * Real.log (n : ℝ))
        Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hpos
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg_bot)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
        hT.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 11 / 10))]
      with n hn hratio
    let _ : NeZero n := ⟨by omega⟩
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hTn_div : (T n : ℝ) / (n : ℝ) ≤ (11 / 10 : ℝ) * Real.log (n : ℝ) := by
      have hmul := (div_lt_iff₀ (mul_pos hnpos hlogpos)).mp hratio
      rw [div_le_iff₀ hnpos]; linarith
    have hcompl :
        {u : Fin (T n) → Fin n |
            ∀ i : Fin n, (presentationCount u i : ℝ) ≤ 3 * Real.log (n : ℝ)} =
          {u : Fin (T n) → Fin n |
            ∃ i : Fin n, 3 * Real.log (n : ℝ) < (presentationCount u i : ℝ)}ᶜ := by
      ext u; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    have hunion := union_bound_semiRandomMeasure (n := n) (m := T n)
      (fun i u ↦ 3 * Real.log (n : ℝ) < (presentationCount u i : ℝ))
    have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_zero]
    have hsingle : ∀ i : Fin n,
        (semiRandomMeasure n (T n)).real
            {u | 3 * Real.log (n : ℝ) < (presentationCount u i : ℝ)} ≤
          Real.exp ((Real.exp 1 - 1) * ((T n : ℝ) / (n : ℝ)) - 3 * Real.log (n : ℝ)) := by
      intro i
      have hexp_set :
          {u : Fin (T n) → Fin n | 3 * Real.log (n : ℝ) < (presentationCount u i : ℝ)} =
            {u : Fin (T n) → Fin n |
              Real.exp (3 * Real.log (n : ℝ)) < Real.exp (presentationCount u i : ℝ)} := by
        ext u; simp [Real.exp_lt_exp]
      rw [hexp_set]
      have hm := markov_semiRandomMeasure_lt
        (n := n) (m := T n) (f := fun u ↦ Real.exp (presentationCount u i : ℝ))
        (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos (3 * Real.log (n : ℝ)))
      rw [expect_exp_presentationCount i] at hm
      have hmgf_le : (1 + (Real.exp 1 - 1) / (n : ℝ)) ^ T n ≤
          Real.exp ((Real.exp 1 - 1) * ((T n : ℝ) / (n : ℝ))) := by
        calc
          (1 + (Real.exp 1 - 1) / (n : ℝ)) ^ T n
              ≤ (Real.exp ((Real.exp 1 - 1) / (n : ℝ))) ^ T n :=
            pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg he1 hnpos.le))
              (by linarith [Real.add_one_le_exp ((Real.exp 1 - 1) / (n : ℝ))]) (T n)
          _ = Real.exp ((Real.exp 1 - 1) * ((T n : ℝ) / (n : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      exact hm.trans ((div_le_div_of_nonneg_right hmgf_le (Real.exp_pos _).le).trans_eq
        (Real.exp_sub _ _).symm)
    have hsum_le :
        (∑ i : Fin n, (semiRandomMeasure n (T n)).real
            {u | 3 * Real.log (n : ℝ) < (presentationCount u i : ℝ)}) ≤
          Real.exp (-(1 / 10 : ℝ) * Real.log (n : ℝ)) := by
      calc
        (∑ i : Fin n, (semiRandomMeasure n (T n)).real
              {u | 3 * Real.log (n : ℝ) < (presentationCount u i : ℝ)})
            ≤ ∑ _i : Fin n,
                Real.exp ((Real.exp 1 - 1) * ((T n : ℝ) / (n : ℝ)) - 3 * Real.log (n : ℝ)) :=
          sum_le_sum fun i _ ↦ hsingle i
        _ = Real.exp (Real.log (n : ℝ)) *
              Real.exp ((Real.exp 1 - 1) * ((T n : ℝ) / (n : ℝ)) - 3 * Real.log (n : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_log hnpos]
        _ = Real.exp (Real.log (n : ℝ) +
              ((Real.exp 1 - 1) * ((T n : ℝ) / (n : ℝ)) - 3 * Real.log (n : ℝ))) :=
          (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(1 / 10 : ℝ) * Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
          have hprod := mul_le_mul_of_nonneg_left hTn_div he1
          nlinarith
    linarith [hunion.trans hsum_le]
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩; exact semiRandomMeasure_real_le_one _

/-- Single-vertex binomial concentration: whenever the expected multiplicity `T n / n → +∞`, for
every `ε > 0` the presentation count of vertex `0` concentrates within relative error `ε` of
`T n / n` with probability tending to `1`. -/
theorem presentationCount_concentration_whp (T : ℕ → ℕ)
    (hT : Filter.Tendsto (fun n ↦ (T n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (T n)).real
        {u | ∀ h : 0 < n,
          |(presentationCount u ⟨0, h⟩ : ℝ) - (T n : ℝ) / (n : ℝ)| ≤
            ε * ((T n : ℝ) / (n : ℝ))})
      Filter.atTop (nhds 1) := by
  have hlow_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / (ε ^ 2 * ((T n : ℝ) / (n : ℝ))))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (ε ^ 2 * ((T n : ℝ) / (n : ℝ)))⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hε) hT)
    have hfrac : Filter.Tendsto (fun n : ℕ ↦ 1 / (ε ^ 2 * ((T n : ℝ) / (n : ℝ))))
        Filter.atTop (nhds 0) := by simpa only [one_div] using hinv
    simpa using tendsto_const_nhds.sub hfrac
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hT.eventually (eventually_ge_atTop 1)]
      with n hn hμ1
    have hnpos_nat : 0 < n := hn
    let _ : NeZero n := ⟨hnpos_nat.ne'⟩
    set μ : ℝ := (T n : ℝ) / (n : ℝ)
    have hμpos : 0 < μ := by linarith
    have hset : {u : Fin (T n) → Fin n | ∀ h : 0 < n,
        |(presentationCount u ⟨0, h⟩ : ℝ) - μ| ≤ ε * μ} =
      {u : Fin (T n) → Fin n | |(presentationCount u ⟨0, hnpos_nat⟩ : ℝ) - μ| ≤ ε * μ} := by
      ext u; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ h hnpos_nat, fun h _ ↦ h⟩
    rw [hset]
    have hcheb := chebyshev_semiRandomMeasure_compl_le
      (fun u : Fin (T n) → Fin n ↦ (presentationCount u ⟨0, hnpos_nat⟩ : ℝ)) μ (mul_pos hε hμpos)
    have hvar_le :
        (∫ u, ((presentationCount u ⟨0, hnpos_nat⟩ : ℝ) - μ) ^ 2
            ∂(semiRandomMeasure n (T n))) / (ε * μ) ^ 2 ≤ 1 / (ε ^ 2 * μ) := by
      rw [var_presentationCount_eq ⟨0, hnpos_nat⟩]
      have h1sub : (1 : ℝ) - 1 / (n : ℝ) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      calc
        (μ * (1 - 1 / (n : ℝ))) / (ε * μ) ^ 2
            ≤ (μ * 1) / (ε * μ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1sub hμpos.le) (sq_nonneg _)
        _ = 1 / (ε ^ 2 * μ) := by field_simp [hε.ne', hμpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩; exact semiRandomMeasure_real_le_one _

end Papers.arxiv_2608_14687
