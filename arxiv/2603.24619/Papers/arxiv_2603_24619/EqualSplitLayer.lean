module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24619.IntervalLayer
public import Papers.arxiv_2603_24619.ScopeAndLimits

import Mathlib.MeasureTheory.Measure.Real

/-!
# Dyadic Equal-Split Counterexample Layer and Dyadic Dense-Saturation Witness

This module constructs the concrete record-layer counterexample `equalSplitRecordLayer` on
$L^2([0, 1))$ for Remark 7 in Section 4.2 (`\label{rem:equal-split-counterexample}`) and the
concrete dyadic dense-saturation witness `dyadic_dense_realizedSplitNorms` for Proposition 3 in
Section 6.9 (`\label{prop:local-dense-saturation-criterion}`) of `arXiv:2603.24619v1`, verified
under standard Lean axioms.

## Main declarations

- `dyadicInterval`, `dyadicSector`, `equalSplitBundle`, and `equalSplitRecordLayer`: Admissible
  Hilbert record layer on `L2Unit` whose robust record sectors are `⊥` and dyadic intervals
  `[k / 2 ^ n, (k + 1) / 2 ^ n)` (`k < 2 ^ n`), whose admissible splits are dyadic midpoint equal
  splits, and whose extensive bundle valuation induces `equalSplitWeight (1 / 2)`.
- `equalSplitRecordLayer_inducedWeight_eq`, `equalSplitRecordLayer_hasInternalEquivalence`,
  `equalSplitRecordLayer_isRefinementStable`, `equalSplitRecordLayer_equalSplit_saturated`,
  `equalSplitRecordLayer_equalSplit_of_ne_bot`, `equalSplitRecordLayer_not_quadratic`, and
  `equalSplitRecordLayer_not_isBinarySaturated`: Proofs that `equalSplitRecordLayer` satisfies
  internal equivalence, refinement stability, and equal-split saturation while failing both
  quadratic representation and admissible binary saturation.
- `dyadic_dense_realizedSplitNorms`: Concrete dyadic witness on `intervalRecordLayer` instantiating
  `RecordLayer.dense_realizedSplitNorms`.

## Source correspondence

- `\label{rem:equal-split-counterexample}`: `dyadicInterval`, `dyadicSector`, `equalSplitBundle`,
  `equalSplitRecordLayer`, `equalSplitRecordLayer_inducedWeight_eq`,
  `equalSplitRecordLayer_hasInternalEquivalence`, `equalSplitRecordLayer_isRefinementStable`,
  `equalSplitRecordLayer_equalSplit_saturated`, `equalSplitRecordLayer_equalSplit_of_ne_bot`,
  `equalSplitRecordLayer_not_quadratic`, and `equalSplitRecordLayer_not_isBinarySaturated`
- `\label{prop:local-dense-saturation-criterion}`: `dyadic_dense_realizedSplitNorms`
-/

public section

namespace Papers.arxiv_2603_24619

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

section EqualSplitAndDyadic

/-- Dyadic half-open subinterval `[k / 2 ^ n, (k + 1) / 2 ^ n)` of `[0, 1)`. -/
noncomputable def dyadicInterval (n k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)

/-- Closed subspace of `L2Unit` supported on `dyadicInterval n k`. -/
noncomputable def dyadicSector (n k : ℕ) : ClosedSubmodule ℂ L2Unit :=
  sectorOfSet (dyadicInterval n k)

private lemma measurableSet_dyadicInterval (n k : ℕ) : MeasurableSet (dyadicInterval n k) :=
  measurableSet_Ico

private lemma dyadicInterval_subset_Ico {n k : ℕ} (hk : k < 2 ^ n) :
    dyadicInterval n k ⊆ Set.Ico 0 1 := by
  intro x hx; refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  rw [div_le_one (by positivity)]; exact_mod_cast hk

private lemma isFiniteHalfOpenUnion_dyadicInterval {n k : ℕ} (hk : k < 2 ^ n) :
    IsFiniteHalfOpenUnion (dyadicInterval n k) := by
  refine isFiniteHalfOpenUnion_Ico (by positivity) ?_
  rw [div_le_one (by positivity)]; exact_mod_cast hk

private lemma canonicalSupport_dyadicSector {n k : ℕ} (hk : k < 2 ^ n) :
    canonicalSupport (dyadicSector n k) = dyadicInterval n k :=
  canonicalSupport_sectorOfSet (isFiniteHalfOpenUnion_dyadicInterval hk)

private lemma unitIntervalMeasure_real_dyadicInterval {n k : ℕ} (hk : k < 2 ^ n) :
    unitIntervalMeasure.real (dyadicInterval n k) = (1 / 2 : ℝ) ^ n := by
  have hLe : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity)
  have hUb : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  rw [dyadicInterval, unitIntervalMeasure_real_Ico (by positivity) hLe hUb, one_div, inv_pow]
  push_cast; ring

private lemma disjoint_dyadicInterval_of_ne {n j k : ℕ} (hjk : j ≠ k) :
    Disjoint (dyadicInterval n j) (dyadicInterval n k) := by
  rw [Set.disjoint_left]; rintro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have hPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : j < k + 1 := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hPos).mp (hj1.trans_lt hk2))
  have h2 : k < j + 1 := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hPos).mp (hk1.trans_lt hj2))
  omega

private lemma dyadicInterval_split (n k : ℕ) :
    Disjoint (dyadicInterval (n + 1) (2 * k)) (dyadicInterval (n + 1) (2 * k + 1)) ∧
      dyadicInterval (n + 1) (2 * k) ∪ dyadicInterval (n + 1) (2 * k + 1) =
        dyadicInterval n k := by
  refine ⟨disjoint_dyadicInterval_of_ne (by omega), ?_⟩
  have hLeft : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by push_cast; ring
  have hRight : (((2 * k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) =
      ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by push_cast; ring
  have h1 : (k : ℝ) / (2 : ℝ) ^ n ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    rw [← hLeft]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  have h2 : ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [← hRight]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  rw [dyadicInterval, dyadicInterval, dyadicInterval, hLeft, hRight,
    Set.Ico_union_Ico_eq_Ico h1 h2]

private lemma dyadicSector_split (n k : ℕ) :
    (dyadicSector (n + 1) (2 * k) : Submodule ℂ L2Unit) ⟂
        (dyadicSector (n + 1) (2 * k + 1) : Submodule ℂ L2Unit) ∧
      dyadicSector (n + 1) (2 * k) ⊔ dyadicSector (n + 1) (2 * k + 1) = dyadicSector n k := by
  obtain ⟨hDisj, hUnion⟩ := dyadicInterval_split n k
  refine ⟨sectorOfSet_isOrtho_of_disjoint (measurableSet_dyadicInterval _ _)
    (measurableSet_dyadicInterval _ _) hDisj, ?_⟩
  rw [dyadicSector, dyadicSector, dyadicSector,
    sectorOfSet_union_of_disjoint (measurableSet_dyadicInterval _ _)
      (measurableSet_dyadicInterval _ _) hDisj, hUnion]

private lemma norm_projectedComponent_dyadicSector_const (c : ℂ) {n k : ℕ} (hk : k < 2 ^ n) :
    ‖projectedComponent (dyadicSector n k) (Lp.const 2 unitIntervalMeasure c)‖ =
      ‖Lp.const 2 unitIntervalMeasure c‖ / (√2) ^ n := by
  have hSq : ‖projectedComponent (dyadicSector n k) (Lp.const 2 unitIntervalMeasure c)‖ ^ 2 =
      (‖Lp.const 2 unitIntervalMeasure c‖ / (√2) ^ n) ^ 2 := by
    rw [dyadicSector, norm_sq_projectedComponent_sectorOfSet (measurableSet_dyadicInterval n k)]
    have hAe : ∀ᵐ x ∂unitIntervalMeasure.restrict (dyadicInterval n k),
        ‖(Lp.const 2 unitIntervalMeasure c : ℝ → ℂ) x‖ ^ 2 = ‖c‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_const 2 unitIntervalMeasure c)] with x hx
      rw [hx]; simp
    have hHalf : (1 / 2 : ℝ) ^ n = (1 / (√2 ^ n)) ^ 2 := by
      rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt zero_le_two]
    rw [integral_congr_ae hAe, setIntegral_const, smul_eq_mul,
      unitIntervalMeasure_real_dyadicInterval hk, norm_Lp_const_unit, hHalf]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hSq

private lemma equalSplitWeight_eq_two_pow_mul (ε : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    equalSplitWeight ε s = (2 : ℝ) ^ n * equalSplitWeight ε (s / (√2) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs' : 0 ≤ s / (√2) ^ n := by positivity
    rw [ih, equalSplitWeight_self_eq_two_mul ε hs', div_div, ← pow_succ, pow_succ (2 : ℝ) n]; ring

/-- Continuation bundle for `equalSplitRecordLayer` given by `rectBundle (canonicalSupport R)`
with constant height profile `equalSplitWeight (1 / 2) ‖Ψ‖`. -/
noncomputable def equalSplitBundle (Ψ : L2Unit) (R : ClosedSubmodule ℂ L2Unit) :
    Set (Set.Ico (0 : ℝ) 1 × ℝ) :=
  rectBundle (canonicalSupport R) (fun _ ↦ equalSplitWeight (1 / 2) ‖Ψ‖)

/-- Membership characterization for `equalSplitBundle`. -/
@[simp]
theorem mem_equalSplitBundle_iff (Ψ : L2Unit) (R : ClosedSubmodule ℂ L2Unit)
    (p : Set.Ico (0 : ℝ) 1 × ℝ) :
    p ∈ equalSplitBundle Ψ R ↔
      (p.1 : ℝ) ∈ canonicalSupport R ∧ 0 ≤ p.2 ∧ p.2 < equalSplitWeight (1 / 2) ‖Ψ‖ := by
  rw [equalSplitBundle, mem_rectBundle_iff]

private lemma intervalProdMeasure_equalSplitBundle (Ψ : L2Unit) (R : ClosedSubmodule ℂ L2Unit) :
    intervalProdMeasure (equalSplitBundle Ψ R) =
      unitIntervalMeasure (canonicalSupport R) * ENNReal.ofReal (equalSplitWeight (1 / 2) ‖Ψ‖) := by
  rw [equalSplitBundle, intervalProdMeasure_rectBundle (measurableSet_canonicalSupport R)
    measurable_const, setLIntegral_const, mul_comm]

/-- Concrete admissible Hilbert record layer on `L2Unit` whose states are scalar multiples of `1`,
whose robust record sectors are `⊥` and dyadic sectors `dyadicSector n k` (`k < 2 ^ n`), whose
admissible splits are dyadic midpoint equal splits, and whose bundle valuation yields the
non-quadratic log-periodic profile `equalSplitWeight (1 / 2)`. -/
noncomputable def equalSplitRecordLayer :
    RecordLayer ℂ L2Unit (Set.Ico (0 : ℝ) 1 × ℝ) where
  states := { Ψ : L2Unit | ∃ c : ℂ, Ψ = Lp.const 2 unitIntervalMeasure c }
  smul_mem_states := by
    rintro Ψ ⟨c, rfl⟩ r _; refine ⟨(r : ℂ) * c, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul (RCLike.ofReal r : ℂ) (Lp.const 2 unitIntervalMeasure c),
      Lp.coeFn_const 2 unitIntervalMeasure c,
      Lp.coeFn_const 2 unitIntervalMeasure ((r : ℂ) * c)] with x hSmul hc hrc
    rw [hSmul, Pi.smul_apply, hc, hrc]; simp
  IsRobustSector R := R = ⊥ ∨ ∃ n k : ℕ, k < 2 ^ n ∧ R = dyadicSector n k
  admissibleBundles :=
    { B : Set (Set.Ico (0 : ℝ) 1 × ℝ) | MeasurableSet B ∧ intervalProdMeasure B ≠ ⊤ }
  bundle := equalSplitBundle
  bundle_mem := by
    intro Ψ _ R _
    refine ⟨measurableSet_rectBundle (measurableSet_canonicalSupport R) measurable_const, ?_⟩
    rw [intervalProdMeasure_equalSplitBundle]
    exact ENNReal.mul_ne_top (measure_ne_top unitIntervalMeasure _) ENNReal.ofReal_ne_top
  valuation B := intervalProdMeasure.real B
  valuation_nonneg := by intro B _; exact ENNReal.toReal_nonneg
  valuation_union := by
    intro B₁ B₂ hB₁ hB₂ _ hDisj; exact measureReal_union hDisj hB₂.1 hB₁.2 hB₂.2
  IsAdmissibleSplit _ R R₁ R₂ :=
    ∃ n k : ℕ, k < 2 ^ n ∧ R = dyadicSector n k ∧
      R₁ = dyadicSector (n + 1) (2 * k) ∧ R₂ = dyadicSector (n + 1) (2 * k + 1)
  bundle_subset_of_le := by
    intro Ψ _ R₁ R hR₁ hR hLe p hp
    rw [mem_equalSplitBundle_iff] at hp ⊢
    have hRob₁ : ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R₁ = sectorOfSet s := by
      rcases hR₁ with rfl | ⟨n, k, hk, rfl⟩
      · exact ⟨∅, isFiniteHalfOpenUnion_empty, sectorOfSet_empty.symm⟩
      · exact ⟨dyadicInterval n k, isFiniteHalfOpenUnion_dyadicInterval hk, rfl⟩
    have hRob : ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ R = sectorOfSet s := by
      rcases hR with rfl | ⟨n, k, hk, rfl⟩
      · exact ⟨∅, isFiniteHalfOpenUnion_empty, sectorOfSet_empty.symm⟩
      · exact ⟨dyadicInterval n k, isFiniteHalfOpenUnion_dyadicInterval hk, rfl⟩
    have hSub : canonicalSupport R₁ ⊆ canonicalSupport R := by
      rw [← sectorOfSet_le_iff_subset (isFiniteHalfOpenUnion_canonicalSupport R₁)
        (isFiniteHalfOpenUnion_canonicalSupport R),
        sectorOfSet_canonicalSupport hRob₁, sectorOfSet_canonicalSupport hRob]
      exact hLe
    exact ⟨hSub hp.1, hp.2⟩
  disjoint_of_isAdmissibleSplit := by
    intro Ψ _ R R₁ R₂ _ hSplit; obtain ⟨n, k, hk, _, rfl, rfl⟩ := hSplit
    rw [Set.disjoint_left]; intro p hp₁ hp₂
    rw [mem_equalSplitBundle_iff] at hp₁ hp₂
    exact (Set.disjoint_left.mp (dyadicInterval_split n k).1
      (canonicalSupport_dyadicSector (n := n + 1) (k := 2 * k) (by omega) ▸ hp₁.1))
      (canonicalSupport_dyadicSector (n := n + 1) (k := 2 * k + 1) (by omega) ▸ hp₂.1)
  subset_union_of_isAdmissibleSplit := by
    intro Ψ _ R R₁ R₂ _ hSplit p hp; obtain ⟨n, k, hk, rfl, rfl, rfl⟩ := hSplit
    rw [mem_equalSplitBundle_iff] at hp
    have hp' : (p.1 : ℝ) ∈ dyadicInterval n k := canonicalSupport_dyadicSector hk ▸ hp.1
    rw [← (dyadicInterval_split n k).2, Set.mem_union] at hp'
    rcases hp' with hMem | hMem
    · exact Or.inl ((mem_equalSplitBundle_iff _ _ _).mpr
        ⟨(canonicalSupport_dyadicSector (n := n + 1) (k := 2 * k) (by omega)).symm ▸ hMem, hp.2⟩)
    · exact Or.inr ((mem_equalSplitBundle_iff _ _ _).mpr
        ⟨(canonicalSupport_dyadicSector (n := n + 1) (k := 2 * k + 1)
          (by omega)).symm ▸ hMem, hp.2⟩)

@[simp] private lemma equalSplitRecordLayer_states (Ψ : L2Unit) :
    Ψ ∈ equalSplitRecordLayer.states ↔ ∃ c : ℂ, Ψ = Lp.const 2 unitIntervalMeasure c := Iff.rfl

@[simp] private lemma equalSplitRecordLayer_isRobustSector (R : ClosedSubmodule ℂ L2Unit) :
    equalSplitRecordLayer.IsRobustSector R ↔
      R = ⊥ ∨ ∃ n k : ℕ, k < 2 ^ n ∧ R = dyadicSector n k := Iff.rfl

/-- On `equalSplitRecordLayer`, the induced record weight of every state `Ψ ∈ states` and
robust sector `R` equals `equalSplitWeight (1 / 2) ‖projectedComponent R Ψ‖`. -/
theorem equalSplitRecordLayer_inducedWeight_eq :
    ∀ ⦃Ψ : L2Unit⦄, Ψ ∈ equalSplitRecordLayer.states →
      ∀ ⦃R : ClosedSubmodule ℂ L2Unit⦄, equalSplitRecordLayer.IsRobustSector R →
        equalSplitRecordLayer.inducedWeight Ψ R =
          equalSplitWeight (1 / 2) ‖projectedComponent R Ψ‖ := by
  intro Ψ hΨ R hR; obtain ⟨c, rfl⟩ := (equalSplitRecordLayer_states Ψ).mp hΨ
  rw [RecordLayer.inducedWeight_def]
  change intervalProdMeasure.real (equalSplitBundle (Lp.const 2 unitIntervalMeasure c) R) =
    equalSplitWeight (1 / 2) ‖projectedComponent R (Lp.const 2 unitIntervalMeasure c)‖
  rw [measureReal_def, intervalProdMeasure_equalSplitBundle, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (equalSplitWeight_nonneg (by norm_num) (by norm_num) _)]
  change unitIntervalMeasure.real (canonicalSupport R) * _ = _
  rcases (equalSplitRecordLayer_isRobustSector R).mp hR with rfl | ⟨n, k, hk, rfl⟩
  · have hBot : canonicalSupport (⊥ : ClosedSubmodule ℂ L2Unit) = ∅ := by
      rw [← sectorOfSet_empty, canonicalSupport_sectorOfSet isFiniteHalfOpenUnion_empty]
    rw [hBot, measureReal_empty, zero_mul, projectedComponent_bot, norm_zero]
    have hZero := equalSplitWeight_self_eq_two_mul (1 / 2) le_rfl; rw [zero_div] at hZero; linarith
  · rw [canonicalSupport_dyadicSector hk, unitIntervalMeasure_real_dyadicInterval hk,
      norm_projectedComponent_dyadicSector_const c hk,
      equalSplitWeight_eq_two_pow_mul (1 / 2) n (norm_nonneg _), ← mul_assoc, ← mul_pow]; norm_num

/-- `equalSplitRecordLayer` satisfies the internal equivalence principle. -/
theorem equalSplitRecordLayer_hasInternalEquivalence :
    equalSplitRecordLayer.HasInternalEquivalence :=
  equalSplitRecordLayer.hasInternalEquivalence_of_inducedWeight_eq
    equalSplitRecordLayer_inducedWeight_eq

/-- `equalSplitRecordLayer` is refinement-stable. -/
theorem equalSplitRecordLayer_isRefinementStable :
    equalSplitRecordLayer.IsRefinementStable := equalSplitRecordLayer.isRefinementStable

/-- Every dyadic robust sector `dyadicSector n k` (`k < 2 ^ n`) in `equalSplitRecordLayer`
admits an equal-norm binary refinement realizing `(‖Π_R Ψ‖ / √2, ‖Π_R Ψ‖ / √2)`. -/
theorem equalSplitRecordLayer_equalSplit_saturated :
    ∀ ⦃Ψ : L2Unit⦄, Ψ ∈ equalSplitRecordLayer.states → ∀ ⦃n k : ℕ⦄, k < 2 ^ n →
      ∃ R₁ R₂ : ClosedSubmodule ℂ L2Unit,
        equalSplitRecordLayer.IsAdmissibleRefinement Ψ (dyadicSector n k) R₁ R₂ ∧
        ‖projectedComponent R₁ Ψ‖ = ‖projectedComponent (dyadicSector n k) Ψ‖ / √2 ∧
        ‖projectedComponent R₂ Ψ‖ = ‖projectedComponent (dyadicSector n k) Ψ‖ / √2 := by
  intro Ψ hΨ n k hk; obtain ⟨c, rfl⟩ := (equalSplitRecordLayer_states Ψ).mp hΨ
  refine ⟨dyadicSector (n + 1) (2 * k), dyadicSector (n + 1) (2 * k + 1), ?_, ?_, ?_⟩
  · rw [RecordLayer.isAdmissibleRefinement_iff]; obtain ⟨hOrtho, hSup⟩ := dyadicSector_split n k
    refine ⟨hSup, hOrtho,
      (equalSplitRecordLayer_isRobustSector _).mpr (Or.inr ⟨n + 1, 2 * k, by omega, rfl⟩),
      (equalSplitRecordLayer_isRobustSector _).mpr (Or.inr ⟨n + 1, 2 * k + 1, by omega, rfl⟩), ?_⟩
    exact ⟨n, k, hk, rfl, rfl, rfl⟩
  · rw [norm_projectedComponent_dyadicSector_const c (by omega),
      norm_projectedComponent_dyadicSector_const c hk, pow_succ, div_div]
  · rw [norm_projectedComponent_dyadicSector_const c (by omega),
      norm_projectedComponent_dyadicSector_const c hk, pow_succ, div_div]

/-- Every non-bottom robust sector in `equalSplitRecordLayer` admits an equal-norm binary
refinement realizing `(‖Π_R Ψ‖ / √2, ‖Π_R Ψ‖ / √2)`. -/
theorem equalSplitRecordLayer_equalSplit_of_ne_bot :
    ∀ ⦃Ψ : L2Unit⦄, Ψ ∈ equalSplitRecordLayer.states →
      ∀ ⦃R : ClosedSubmodule ℂ L2Unit⦄, equalSplitRecordLayer.IsRobustSector R → R ≠ ⊥ →
        ∃ R₁ R₂ : ClosedSubmodule ℂ L2Unit,
          equalSplitRecordLayer.IsAdmissibleRefinement Ψ R R₁ R₂ ∧
          ‖projectedComponent R₁ Ψ‖ = ‖projectedComponent R Ψ‖ / √2 ∧
          ‖projectedComponent R₂ Ψ‖ = ‖projectedComponent R Ψ‖ / √2 := by
  intro Ψ hΨ R hR hNe
  rcases (equalSplitRecordLayer_isRobustSector R).mp hR with rfl | ⟨n, k, hk, rfl⟩
  · exact False.elim (hNe rfl)
  · exact equalSplitRecordLayer_equalSplit_saturated hΨ hk

/-- The induced weight on `equalSplitRecordLayer` does not take the quadratic form
`c * ‖projectedComponent R Ψ‖ ^ 2` for any constant `c : ℝ`. -/
theorem equalSplitRecordLayer_not_quadratic :
    ¬ ∃ c : ℝ, ∀ Ψ ∈ equalSplitRecordLayer.states,
      ∀ R : ClosedSubmodule ℂ L2Unit, equalSplitRecordLayer.IsRobustSector R →
        equalSplitRecordLayer.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2 := by
  rintro ⟨c, hc⟩
  refine not_exists_mul_sq_equalSplitWeight (by norm_num : (0 : ℝ) < 1 / 2) ⟨c, fun s hs ↦ ?_⟩
  let Ψ : L2Unit := Lp.const 2 unitIntervalMeasure (s : ℂ)
  have hΨ : Ψ ∈ equalSplitRecordLayer.states := (equalSplitRecordLayer_states Ψ).mpr ⟨(s : ℂ), rfl⟩
  have hTop : equalSplitRecordLayer.IsRobustSector (dyadicSector 0 0) :=
    (equalSplitRecordLayer_isRobustSector _).mpr (Or.inr ⟨0, 0, by norm_num, rfl⟩)
  have hZero : dyadicSector 0 0 = ⊤ := by
    have hEq : dyadicInterval 0 0 = Set.Ico (0 : ℝ) 1 := by simp [dyadicInterval]
    rw [dyadicSector, hEq, sectorOfSet_Ico_zero_one]
  have hNorm : ‖projectedComponent (dyadicSector 0 0) Ψ‖ = s := by
    rw [hZero, projectedComponent_top, norm_Lp_const_unit, Complex.norm_of_nonneg hs]
  have hEq := equalSplitRecordLayer_inducedWeight_eq hΨ hTop
  have hQuad := hc Ψ hΨ (dyadicSector 0 0) hTop
  rw [hNorm] at hEq hQuad; exact hEq.symm.trans hQuad

/-- `equalSplitRecordLayer` fails admissible binary saturation, showing that internal equivalence
and refinement stability alone do not force the quadratic Born assignment without sufficient
refinement richness. -/
theorem equalSplitRecordLayer_not_isBinarySaturated :
    ¬ equalSplitRecordLayer.IsBinarySaturated := by
  intro hSat
  obtain ⟨c, _, hc⟩ := RecordLayer.inducedWeight_eq_const_mul_norm_sq equalSplitRecordLayer
    equalSplitRecordLayer_hasInternalEquivalence hSat
  exact equalSplitRecordLayer_not_quadratic ⟨c, fun _ hΨ _ hR ↦ hc hΨ hR⟩

private lemma biUnion_dyadicInterval_univ (n : ℕ) :
    (⋃ i : Fin (2 ^ n), dyadicInterval n i.1) = Set.Ico (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ dyadicInterval_subset_Ico i.2) ?_
  rintro x ⟨hx0, hx1⟩
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hProdNonneg : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx0 hPowPos.le
  have hProdLt : x * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
    simpa using (mul_lt_iff_lt_one_left hPowPos).mpr hx1
  refine Set.mem_iUnion.mpr ⟨⟨Nat.floor (x * (2 : ℝ) ^ n), (Nat.floor_lt hProdNonneg).mpr hProdLt⟩,
    ?_⟩
  rw [dyadicInterval, Set.mem_Ico, div_le_iff₀ hPowPos, lt_div_iff₀ hPowPos]
  refine ⟨Nat.floor_le hProdNonneg, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)

private lemma biUnion_dyadicSector (n : ℕ) (A : Finset (Fin (2 ^ n))) :
    (⨆ i ∈ A, dyadicSector n i.1) = sectorOfSet (⋃ i ∈ A, dyadicInterval n i.1) := by
  dsimp only [dyadicSector]
  exact sectorOfSet_biUnion_of_pairwiseDisjoint A (fun i ↦ dyadicInterval n i.1)
    (fun _ _ ↦ measurableSet_dyadicInterval _ _)
    (fun _ _ _ _ hij ↦ disjoint_dyadicInterval_of_ne (Fin.val_ne_of_ne hij))

/-- Concrete dyadic dense-saturation witness on `intervalRecordLayer` for the unit constant state
`Ψ = Lp.const 2 unitIntervalMeasure 1` and `R = ⊤`, instantiating
`RecordLayer.dense_realizedSplitNorms` to obtain `Set.Icc 0 1 ⊆ closure (realizedSplitNorms Ψ S)`.
-/
theorem dyadic_dense_realizedSplitNorms :
    Set.Icc (0 : ℝ) 1 ⊆ closure (realizedSplitNorms
      (Lp.const 2 unitIntervalMeasure (1 : ℂ))
      (fun (n : ℕ) (i : Fin (2 ^ n)) ↦ dyadicSector n i.1)) := by
  let Ψ : L2Unit := Lp.const 2 unitIntervalMeasure (1 : ℂ)
  let S : (n : ℕ) → Fin (2 ^ n) → ClosedSubmodule ℂ L2Unit := fun n i ↦ dyadicSector n i.1
  have hOrtho : ∀ n : ℕ, Pairwise fun i j : Fin (2 ^ n) ↦
      (S n i : Submodule ℂ L2Unit) ⟂ (S n j : Submodule ℂ L2Unit) :=
    fun n _ _ hij ↦ sectorOfSet_isOrtho_of_disjoint (measurableSet_dyadicInterval _ _)
      (measurableSet_dyadicInterval _ _) (disjoint_dyadicInterval_of_ne (Fin.val_ne_of_ne hij))
  have hSup : ∀ n : ℕ, (⨆ i : Fin (2 ^ n), S n i) = ⊤ := by
    intro n
    have hUniv : (⨆ i : Fin (2 ^ n), S n i) =
        ⨆ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), dyadicSector n i.1 := by simp [S]
    rw [hUniv, biUnion_dyadicSector]
    have hUnion : (⋃ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), dyadicInterval n i.1) =
        Set.Ico 0 1 := by simpa using biUnion_dyadicInterval_univ n
    rw [hUnion, sectorOfSet_Ico_zero_one]
  have hAdmiss : ∀ (n : ℕ) (A : Finset (Fin (2 ^ n))),
      intervalRecordLayer.IsAdmissibleRefinement Ψ ⊤ (⨆ i ∈ A, S n i) (⨆ i ∈ Aᶜ, S n i) := by
    intro n A
    have hEqA := biUnion_dyadicSector n A; have hEqAc := biUnion_dyadicSector n Aᶜ
    have hRobA : ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ (⨆ i ∈ A, S n i) = sectorOfSet s :=
      ⟨_, IsFiniteHalfOpenUnion.biUnion A (fun i ↦ dyadicInterval n i.1)
        fun i _ ↦ isFiniteHalfOpenUnion_dyadicInterval i.2, hEqA⟩
    have hRobAc : ∃ s : Set ℝ, IsFiniteHalfOpenUnion s ∧ (⨆ i ∈ Aᶜ, S n i) = sectorOfSet s :=
      ⟨_, IsFiniteHalfOpenUnion.biUnion Aᶜ (fun i ↦ dyadicInterval n i.1)
        fun i _ ↦ isFiniteHalfOpenUnion_dyadicInterval i.2, hEqAc⟩
    have hDisjSet : Disjoint (⋃ i ∈ A, dyadicInterval n i.1)
        (⋃ i ∈ Aᶜ, dyadicInterval n i.1) := by
      rw [Set.disjoint_iUnion₂_left]; intro i hi; rw [Set.disjoint_iUnion₂_right]; intro j hj
      exact disjoint_dyadicInterval_of_ne
        (Fin.val_ne_of_ne fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi))
    have hOrthoA : ((⨆ i ∈ A, S n i : ClosedSubmodule ℂ L2Unit) : Submodule ℂ L2Unit) ⟂
        ((⨆ i ∈ Aᶜ, S n i : ClosedSubmodule ℂ L2Unit) : Submodule ℂ L2Unit) := by
      change (⨆ i ∈ A, dyadicSector n i.1 : ClosedSubmodule ℂ L2Unit).toSubmodule ⟂
        (⨆ i ∈ Aᶜ, dyadicSector n i.1 : ClosedSubmodule ℂ L2Unit).toSubmodule
      rw [hEqA, hEqAc]
      exact sectorOfSet_isOrtho_of_disjoint
        (Finset.measurableSet_biUnion A fun _ _ ↦ measurableSet_dyadicInterval _ _)
        (Finset.measurableSet_biUnion Aᶜ fun _ _ ↦ measurableSet_dyadicInterval _ _) hDisjSet
    have hSupA : (⨆ i ∈ A, S n i) ⊔ (⨆ i ∈ Aᶜ, S n i) = ⊤ := by
      change (⨆ i ∈ A, dyadicSector n i.1) ⊔ (⨆ i ∈ Aᶜ, dyadicSector n i.1) = ⊤
      rw [hEqA, hEqAc, sectorOfSet_union_of_disjoint
        (Finset.measurableSet_biUnion A fun _ _ ↦ measurableSet_dyadicInterval _ _)
        (Finset.measurableSet_biUnion Aᶜ fun _ _ ↦ measurableSet_dyadicInterval _ _) hDisjSet]
      have hUnion : (⋃ i ∈ A, dyadicInterval n i.1) ∪ (⋃ i ∈ Aᶜ, dyadicInterval n i.1) =
          Set.Ico 0 1 := by
        rw [← biUnion_dyadicInterval_univ n]; ext x; simp only [Set.mem_union, Set.mem_iUnion]
        refine ⟨fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩) fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
          fun ⟨i, hi⟩ ↦ ?_⟩
        by_cases hiA : i ∈ A
        · exact Or.inl ⟨i, hiA, hi⟩
        · exact Or.inr ⟨i, Finset.mem_compl.mpr hiA, hi⟩
      rw [hUnion, sectorOfSet_Ico_zero_one]
    rw [RecordLayer.isAdmissibleRefinement_iff, intervalRecordLayer_isAdmissibleSplit_iff]
    exact ⟨hSupA, hOrthoA, (intervalRecordLayer_isRobustSector_iff _).mpr hRobA,
      (intervalRecordLayer_isRobustSector_iff _).mpr hRobAc, hSupA, hOrthoA, hRobA, hRobAc⟩
  have hBound : ∀ (n : ℕ) (i : Fin (2 ^ n)),
      ‖projectedComponent (S n i) Ψ‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ n * ‖projectedComponent (⊤ : ClosedSubmodule ℂ L2Unit) Ψ‖ ^ 2 := by
    intro n i; dsimp only [S, dyadicSector, Ψ]
    rw [projectedComponent_top,
      norm_sq_projectedComponent_const_one (measurableSet_dyadicInterval n i.1),
      unitIntervalMeasure_real_dyadicInterval i.2, norm_Lp_const_unit, norm_one, one_pow, mul_one]
  have hTendsto : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hDense := intervalRecordLayer.dense_realizedSplitNorms S hOrtho hSup hAdmiss hBound hTendsto
  have hNormTop : ‖projectedComponent (⊤ : ClosedSubmodule ℂ L2Unit) Ψ‖ = 1 := by
    rw [projectedComponent_top, norm_Lp_const_unit, norm_one]
  dsimp only [Ψ, S] at hDense hNormTop; rw [hNormTop] at hDense; exact hDense

end EqualSplitAndDyadic

end Papers.arxiv_2603_24619
