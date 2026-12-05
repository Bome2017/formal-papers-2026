module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "What to Expect When
   You're Expecting", arXiv:2606.30400 (2026-06-29), https://arxiv.org/abs/2606.30400.
   Original paper copyright (c) 2026 Mark Whitmeyer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Probability.ExtendedExpectation.Basic

/-!
# The Marginal Degree of Sums and the Upper Bound

This module formalizes Section 1 and Section 1.1 (`expecting.tex`, lines 42–140) of Mark Whitmeyer,
*What to Expect When You're Expecting* (`arXiv:2606.30400`).

For a dimension `n` and marginal order `1 ≤ k ≤ n`, the extended expectation of the coordinate sum
is determined by `k`-marginals
(`Papers.arxiv_2606_30400.IsSumExpectationDeterminedByMarginals n k`) when any two
`ℝⁿ`-valued random vectors whose subcollections of at most `k` coordinates have identical joint
distributions also have equal extended coordinate-sum expectations whenever both coordinate sums
have defined extended expectations. The marginal degree of sums
`Papers.arxiv_2606_30400.marginalDegreeOfSums n` (`σ(n)`) is the least such `k`.

Using Simons's two-variable marginal expectation theorem
(`Papers.arxiv_2606_30400.simons_marginal_expectation`, imported from
`PaperLib.Probability.ExtendedExpectation.Basic`) and partitioning `Fin n` into two
complementary blocks of size at most `⌈n / 2⌉ = (n + 1) / 2`, we prove the upper bound
`σ(n) ≤ ⌈n / 2⌉` for every `n ≥ 2` together with the two-variable evaluation `σ(2) = 1`.

## Main declarations

* `IsSumExpectationDeterminedByMarginals` and `isSumExpectationDeterminedByMarginals_def` —
  predicate expressing that `k`-dimensional marginals determine the extended expectation of the
  coordinate sum in dimension `n`.
* `isSumExpectationDeterminedByMarginals_self`, `isSumExpectationDeterminedByMarginals_mono`, and
  `extendedExpectation_sum_eq_of_isSumExpectationDeterminedByMarginals` — full-joint determination,
  monotonicity in `k`, and universe-polymorphic transfer across arbitrary probability spaces via
  pushforward onto `Fin n → ℝ`.
* `marginalDegreeOfSums` and `marginalDegreeOfSums_def` — the marginal degree of sums `σ(n)`
  defined as `sInf {k : ℕ | IsSumExpectationDeterminedByMarginals n k}`, together with
  `isSumExpectationDeterminedByMarginals_marginalDegreeOfSums`, `one_le_marginalDegreeOfSums`,
  `marginalDegreeOfSums_le_self`,
  `marginalDegreeOfSums_le_of_isSumExpectationDeterminedByMarginals`,
  `lt_marginalDegreeOfSums_of_not_isSumExpectationDeterminedByMarginals`, and
  `ceil_half_eq_nat_ceil`.
* `identDistrib_pi_of_subset`, `forall_identDistrib_card_le_iff_card_eq`,
  `not_isSumExpectationDeterminedByMarginals_of_sum_ne`, and
  `not_isSumExpectationDeterminedByMarginals_of_integral_sum_ne` — equivalence between matching
  all marginals of size `≤ k` and matching all marginals of exact size `k` when `k ≤ n`, together
  with refutation criteria for `k`-marginal determination.
* `simons_marginal_expectation` and `remark_existence_not_determined_by_marginals` — Simons's
  two-variable theorem on probability spaces and the standard Cauchy sharpness witness showing that
  existence of the sum's extended expectation is not determined by one-dimensional marginals.
* `isSumExpectationDeterminedByMarginals_ceil_half`, `marginalDegreeOfSums_le_ceil_half`,
  `marginalDegreeOfSums_le_natCeil`, and `marginalDegreeOfSums_two` — the upper bound
  `σ(n) ≤ ⌈n / 2⌉` for all `n ≥ 2` and `σ(2) = 1`.

## Source correspondence

* Section 1 (`expecting.tex`, lines 48–55): Definition 1
  (`IsSumExpectationDeterminedByMarginals`, `marginalDegreeOfSums`).
* Section 1.1 (`expecting.tex`, lines 67–130): Lemma 1 (`simons_marginal_expectation`) and Remark 1
  (`remark_existence_not_determined_by_marginals`).
* Section 1.1 (`expecting.tex`, lines 132–140) and Section 1.4 (`expecting.tex`, line 423): Lemma 2
  (`isSumExpectationDeterminedByMarginals_ceil_half`, `marginalDegreeOfSums_le_ceil_half`,
  `marginalDegreeOfSums_le_natCeil`) and `σ(2) = 1` (`marginalDegreeOfSums_two`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_30400

universe u v w

/-! ### Determination of coordinate-sum expectations by `k`-marginals -/

/-- For natural numbers `n` and `k`, the extended expectation of the coordinate sum in dimension
`n` is determined by `k`-marginals if `1 ≤ k ≤ n` and whenever two `ℝⁿ`-valued random vectors `X`
and `Y` on probability spaces have identical marginal distributions on every coordinate subset `S`
of cardinality at most `k` and both coordinate sums have defined extended expectations, those
extended expectations are equal. -/
def IsSumExpectationDeterminedByMarginals (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧
    ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      {X : Ω₁ → Fin n → ℝ} {Y : Ω₂ → Fin n → ℝ},
      AEMeasurable X P₁ → AEMeasurable Y P₂ →
      (∀ S : Finset (Fin n), S.card ≤ k →
        IdentDistrib (fun ω (i : S) ↦ X ω i) (fun ω (i : S) ↦ Y ω i) P₁ P₂) →
      HasDefinedExtendedExpectation P₁ (fun ω ↦ ∑ i, X ω i) →
      HasDefinedExtendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i) →
      extendedExpectation P₁ (fun ω ↦ ∑ i, X ω i) =
        extendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i)

/-- Definitional characterization of `IsSumExpectationDeterminedByMarginals`. -/
theorem isSumExpectationDeterminedByMarginals_def (n k : ℕ) :
    IsSumExpectationDeterminedByMarginals n k ↔
      1 ≤ k ∧ k ≤ n ∧
        ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
          {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
          [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
          {X : Ω₁ → Fin n → ℝ} {Y : Ω₂ → Fin n → ℝ},
          AEMeasurable X P₁ → AEMeasurable Y P₂ →
          (∀ S : Finset (Fin n), S.card ≤ k →
            IdentDistrib (fun ω (i : S) ↦ X ω i) (fun ω (i : S) ↦ Y ω i) P₁ P₂) →
          HasDefinedExtendedExpectation P₁ (fun ω ↦ ∑ i, X ω i) →
          HasDefinedExtendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i) →
          extendedExpectation P₁ (fun ω ↦ ∑ i, X ω i) =
            extendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i) := by
  rw [IsSumExpectationDeterminedByMarginals.eq_def]

/-- Lower bound `1 ≤ k` extracted from `IsSumExpectationDeterminedByMarginals n k`. -/
theorem IsSumExpectationDeterminedByMarginals.one_le {n k : ℕ}
    (h : IsSumExpectationDeterminedByMarginals n k) : 1 ≤ k :=
  h.1

/-- Dimension bound `k ≤ n` extracted from `IsSumExpectationDeterminedByMarginals n k`. -/
theorem IsSumExpectationDeterminedByMarginals.le_dim {n k : ℕ}
    (h : IsSumExpectationDeterminedByMarginals n k) : k ≤ n :=
  h.2.1

/-- Zero-dimensional marginals (`k = 0`) never satisfy `IsSumExpectationDeterminedByMarginals`. -/
@[simp]
theorem not_isSumExpectationDeterminedByMarginals_zero (n : ℕ) :
    ¬ IsSumExpectationDeterminedByMarginals n 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- In dimension `0`, no `k` satisfies `IsSumExpectationDeterminedByMarginals 0 k`. -/
@[simp]
theorem not_isSumExpectationDeterminedByMarginals_zero_left (k : ℕ) :
    ¬ IsSumExpectationDeterminedByMarginals 0 k :=
  fun h ↦ Nat.not_succ_le_zero 0 (h.1.trans h.2.1)

/-- For every `n ≥ 2`, the full `n`-dimensional joint distribution determines the extended
expectation of the coordinate sum. -/
theorem isSumExpectationDeterminedByMarginals_self {n : ℕ} (hn : 2 ≤ n) :
    IsSumExpectationDeterminedByMarginals n n := by
  refine ⟨by omega, le_rfl, ?_⟩
  intro Ω₁ Ω₂ _ _ P₁ P₂ _ _ X Y _ _ h_marg _ _
  let U : Finset (Fin n) := Finset.univ
  have huniv_card : U.card ≤ n := by simp [U]
  have huniv := h_marg U huniv_card
  have hmeas_sum : Measurable (fun z : U → ℝ ↦ ∑ i, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hcomp := huniv.comp hmeas_sum
  have hsum_eq₁ :
      ((fun z : U → ℝ ↦ ∑ i, z i) ∘ fun ω (i : U) ↦ X ω i) = fun ω ↦ ∑ i, X ω i := by
    funext ω
    simp [U]
  have hsum_eq₂ :
      ((fun z : U → ℝ ↦ ∑ i, z i) ∘ fun ω (i : U) ↦ Y ω i) = fun ω ↦ ∑ i, Y ω i := by
    funext ω
    simp [U]
  rw [hsum_eq₁, hsum_eq₂] at hcomp
  exact hcomp.extendedExpectation_eq

/-- Monotonicity in the marginal order: if `k₁`-marginals determine the coordinate-sum extended
expectation and `k₁ ≤ k₂ ≤ n`, then `k₂`-marginals also determine it. -/
theorem isSumExpectationDeterminedByMarginals_mono {n k₁ k₂ : ℕ}
    (hk₁ : IsSumExpectationDeterminedByMarginals n k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n) :
    IsSumExpectationDeterminedByMarginals n k₂ := by
  refine ⟨hk₁.1.trans hk₁₂, hk₂n, ?_⟩
  intro Ω₁ Ω₂ _ _ P₁ P₂ _ _ X Y hX hY h_marg hdef₁ hdef₂
  exact hk₁.2.2 hX hY (fun S hS ↦ h_marg S (hS.trans hk₁₂)) hdef₁ hdef₂

/-- Universe-polymorphic transfer for `IsSumExpectationDeterminedByMarginals`: pushing `P₁` forward
along `X` and `P₂` forward along `Y` onto `Fin n → ℝ : Type` transfers coordinate-sum determination
from `Type` to arbitrary probability spaces `Ω₁ : Type u` and `Ω₂ : Type v`. -/
theorem extendedExpectation_sum_eq_of_isSumExpectationDeterminedByMarginals
    {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {n k : ℕ} (hk : IsSumExpectationDeterminedByMarginals n k)
    {X : Ω₁ → Fin n → ℝ} {Y : Ω₂ → Fin n → ℝ}
    (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    (h_marg : ∀ S : Finset (Fin n), S.card ≤ k →
      IdentDistrib (fun ω (i : S) ↦ X ω i) (fun ω (i : S) ↦ Y ω i) P₁ P₂)
    (hdef₁ : HasDefinedExtendedExpectation P₁ (fun ω ↦ ∑ i, X ω i))
    (hdef₂ : HasDefinedExtendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i)) :
    extendedExpectation P₁ (fun ω ↦ ∑ i, X ω i) =
      extendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i) := by
  let μ₁ : Measure (Fin n → ℝ) := P₁.map X
  let μ₂ : Measure (Fin n → ℝ) := P₂.map Y
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hX_id : IdentDistrib X id P₁ μ₁ := ⟨hX, aemeasurable_id, Measure.map_id.symm⟩
  have hY_id : IdentDistrib Y id P₂ μ₂ := ⟨hY, aemeasurable_id, Measure.map_id.symm⟩
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hX_sum : IdentDistrib (fun ω ↦ ∑ i, X ω i) (fun x ↦ ∑ i, x i) P₁ μ₁ :=
    hX_id.comp hmeas_sum
  have hY_sum : IdentDistrib (fun ω ↦ ∑ i, Y ω i) (fun y ↦ ∑ i, y i) P₂ μ₂ :=
    hY_id.comp hmeas_sum
  have h_marg_id : ∀ S : Finset (Fin n), S.card ≤ k →
      IdentDistrib (fun x (i : S) ↦ x i) (fun y (i : S) ↦ y i) μ₁ μ₂ := by
    intro S hS
    have hπ : Measurable (fun x : Fin n → ℝ ↦ fun i : S ↦ x i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    exact ((hX_id.comp hπ).symm.trans (h_marg S hS)).trans (hY_id.comp hπ)
  rw [hX_sum.extendedExpectation_eq, hY_sum.extendedExpectation_eq]
  exact @hk.2.2 (Fin n → ℝ) (Fin n → ℝ) _ _ μ₁ μ₂ hμ₁ hμ₂ id id aemeasurable_id aemeasurable_id
    h_marg_id (hX_sum.hasDefinedExtendedExpectation_iff.mp hdef₁)
    (hY_sum.hasDefinedExtendedExpectation_iff.mp hdef₂)

/-! ### The marginal degree of sums `σ(n)` -/

/-- The marginal degree of sums `σ(n)` in dimension `n`, defined as the least `k : ℕ` such that
`k`-marginals determine the extended expectation of the coordinate sum in dimension `n`. -/
noncomputable def marginalDegreeOfSums (n : ℕ) : ℕ :=
  sInf {k : ℕ | IsSumExpectationDeterminedByMarginals n k}

/-- Definitional formula for `marginalDegreeOfSums`. -/
theorem marginalDegreeOfSums_def (n : ℕ) :
    marginalDegreeOfSums n = sInf {k : ℕ | IsSumExpectationDeterminedByMarginals n k} :=
  marginalDegreeOfSums.eq_def n

/-- Totalized value of `marginalDegreeOfSums` at `n = 0`. -/
@[simp, grind =]
theorem marginalDegreeOfSums_zero : marginalDegreeOfSums 0 = 0 := by
  rw [marginalDegreeOfSums_def]
  simp

/-- For every `n ≥ 2`, `marginalDegreeOfSums n` itself satisfies
`IsSumExpectationDeterminedByMarginals n (marginalDegreeOfSums n)`. -/
theorem isSumExpectationDeterminedByMarginals_marginalDegreeOfSums {n : ℕ} (hn : 2 ≤ n) :
    IsSumExpectationDeterminedByMarginals n (marginalDegreeOfSums n) := by
  rw [marginalDegreeOfSums_def]
  have hne : {k : ℕ | IsSumExpectationDeterminedByMarginals n k}.Nonempty :=
    ⟨n, isSumExpectationDeterminedByMarginals_self hn⟩
  exact Nat.sInf_mem hne

/-- For every `n ≥ 2`, the marginal degree of sums satisfies `1 ≤ marginalDegreeOfSums n`. -/
theorem one_le_marginalDegreeOfSums {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ marginalDegreeOfSums n :=
  (isSumExpectationDeterminedByMarginals_marginalDegreeOfSums hn).1

/-- For every `n ≥ 2`, the marginal degree of sums satisfies `marginalDegreeOfSums n ≤ n`. -/
theorem marginalDegreeOfSums_le_self {n : ℕ} (hn : 2 ≤ n) :
    marginalDegreeOfSums n ≤ n :=
  (isSumExpectationDeterminedByMarginals_marginalDegreeOfSums hn).2.1

/-- Any `k` for which `k`-marginals determine the coordinate-sum extended expectation is an upper
bound on `marginalDegreeOfSums n`. -/
theorem marginalDegreeOfSums_le_of_isSumExpectationDeterminedByMarginals {n k : ℕ}
    (hk : IsSumExpectationDeterminedByMarginals n k) :
    marginalDegreeOfSums n ≤ k := by
  rw [marginalDegreeOfSums_def]
  exact Nat.sInf_le hk

/-- For `n ≥ 2` and `k ≤ n`, if `k`-marginals do not determine the extended expectation of the
coordinate sum in dimension `n`, then `k < marginalDegreeOfSums n`. -/
theorem lt_marginalDegreeOfSums_of_not_isSumExpectationDeterminedByMarginals {n k : ℕ}
    (hn : 2 ≤ n) (hkn : k ≤ n) (hk : ¬ IsSumExpectationDeterminedByMarginals n k) :
    k < marginalDegreeOfSums n := by
  by_contra! hle
  exact hk (isSumExpectationDeterminedByMarginals_mono
    (isSumExpectationDeterminedByMarginals_marginalDegreeOfSums hn) hle hkn)

/-- Arithmetic equivalence between integer division `(n + 1) / 2` and the real ceiling
`⌈(n : ℝ) / 2⌉₊` for every natural number `n`. -/
theorem ceil_half_eq_nat_ceil (n : ℕ) : (n + 1) / 2 = Nat.ceil ((n : ℝ) / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · symm
    have hm_ne : (n + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hm_ne]
    set m := (n + 1) / 2
    have hlo_nat : 2 * (m - 1) < n := by omega
    have hhi_nat : n ≤ 2 * m := by omega
    have hlo_real : (2 : ℝ) * ((m - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlo_nat
    have hhi_real : (n : ℝ) ≤ (2 : ℝ) * (m : ℝ) := by exact_mod_cast hhi_nat
    constructor <;> linarith

/-! ### Restriction of marginals from cardinality `k` to cardinality `≤ k` -/

/-- Projecting matching `T`-marginals onto a subset `S ⊆ T` preserves identical distribution. -/
theorem identDistrib_pi_of_subset
    {Ω₁ : Type u} {Ω₂ : Type v} {ι α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {S T : Finset ι} (hST : S ⊆ T)
    {X : Ω₁ → ι → α} {Y : Ω₂ → ι → α}
    (hT : IdentDistrib (fun ω (j : T) ↦ X ω j) (fun ω (j : T) ↦ Y ω j) P₁ P₂) :
    IdentDistrib (fun ω (i : S) ↦ X ω i) (fun ω (i : S) ↦ Y ω i) P₁ P₂ := by
  have hres : Measurable (fun (z : T → α) (i : S) ↦ z ⟨i.1, hST i.2⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, hST i.2⟩ : T)
  exact hT.comp hres

/-- For `k ≤ n`, two random vectors indexed by `Fin n` have identical `S`-marginals for all
subsets `S` with `S.card ≤ k` if and only if they have identical `T`-marginals for all subsets `T`
with `T.card = k`. -/
theorem forall_identDistrib_card_le_iff_card_eq
    {Ω₁ : Type u} {Ω₂ : Type v} {α : Type w}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n k : ℕ} (hk : k ≤ n)
    {X : Ω₁ → Fin n → α} {Y : Ω₂ → Fin n → α} :
    (∀ S : Finset (Fin n), S.card ≤ k →
      IdentDistrib (fun ω (i : S) ↦ X ω i) (fun ω (i : S) ↦ Y ω i) P₁ P₂) ↔
    (∀ T : Finset (Fin n), T.card = k →
      IdentDistrib (fun ω (i : T) ↦ X ω i) (fun ω (i : T) ↦ Y ω i) P₁ P₂) := by
  refine ⟨fun h T hT ↦ h T hT.le, fun h S hS ↦ ?_⟩
  have hk_card : k ≤ Fintype.card (Fin n) := by simpa using hk
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS hk_card
  exact identDistrib_pi_of_subset hST (h T hT)

/-- Refutation criterion for `IsSumExpectationDeterminedByMarginals n k`: if `k ≤ n` and two
random vectors on arbitrary probability spaces have matching `k`-coordinate marginals and defined
but unequal extended coordinate-sum expectations, then `k`-marginals do not determine the sum
expectation. -/
theorem not_isSumExpectationDeterminedByMarginals_of_sum_ne
    {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {n k : ℕ} (hkn : k ≤ n)
    {X : Ω₁ → Fin n → ℝ} {Y : Ω₂ → Fin n → ℝ}
    (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    (h_marg : ∀ T : Finset (Fin n), T.card = k →
      IdentDistrib (fun ω (i : T) ↦ X ω i) (fun ω (i : T) ↦ Y ω i) P₁ P₂)
    (hdef₁ : HasDefinedExtendedExpectation P₁ (fun ω ↦ ∑ i, X ω i))
    (hdef₂ : HasDefinedExtendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i))
    (hne : extendedExpectation P₁ (fun ω ↦ ∑ i, X ω i) ≠
      extendedExpectation P₂ (fun ω ↦ ∑ i, Y ω i)) :
    ¬ IsSumExpectationDeterminedByMarginals n k := by
  intro hk
  exact hne (extendedExpectation_sum_eq_of_isSumExpectationDeterminedByMarginals hk hX hY
    ((forall_identDistrib_card_le_iff_card_eq hkn).mpr h_marg) hdef₁ hdef₂)

/-- Bochner-integrable refutation criterion for `IsSumExpectationDeterminedByMarginals n k`: if
`k ≤ n` and two random vectors on arbitrary probability spaces have matching `k`-coordinate
marginals and integrable coordinate sums with unequal expectations, then `k`-marginals do not
determine the sum expectation. -/
theorem not_isSumExpectationDeterminedByMarginals_of_integral_sum_ne
    {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {n k : ℕ} (hkn : k ≤ n)
    {X : Ω₁ → Fin n → ℝ} {Y : Ω₂ → Fin n → ℝ}
    (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    (h_marg : ∀ T : Finset (Fin n), T.card = k →
      IdentDistrib (fun ω (i : T) ↦ X ω i) (fun ω (i : T) ↦ Y ω i) P₁ P₂)
    (hint₁ : Integrable (fun ω ↦ ∑ i, X ω i) P₁)
    (hint₂ : Integrable (fun ω ↦ ∑ i, Y ω i) P₂)
    (hne : (∫ ω, ∑ i, X ω i ∂P₁) ≠ ∫ ω, ∑ i, Y ω i ∂P₂) :
    ¬ IsSumExpectationDeterminedByMarginals n k := by
  refine not_isSumExpectationDeterminedByMarginals_of_sum_ne hkn hX hY h_marg
    (HasDefinedExtendedExpectation.of_integrable hint₁)
    (HasDefinedExtendedExpectation.of_integrable hint₂) ?_
  rw [extendedExpectation_of_integrable hint₁, extendedExpectation_of_integrable hint₂]
  exact_mod_cast hne

/-! ### Simons's two-variable theorem and non-determination of existence -/

/-- **Simons's two-variable marginal expectation theorem.** For pairs of real random variables
`(X, Y)` on a probability space `(Ω₁, P₁)` and `(X', Y')` on `(Ω₂, P₂)` with matching
one-dimensional marginal distributions, if both `X + Y` and `X' + Y'` have defined extended
expectations, then those extended expectations coincide. -/
theorem simons_marginal_expectation {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁]
    {X Y : Ω₁ → ℝ} {X' Y' : Ω₂ → ℝ}
    (hX : IdentDistrib X X' P₁ P₂) (hY : IdentDistrib Y Y' P₁ P₂)
    (hdef₁ : HasDefinedExtendedExpectation P₁ (fun ω ↦ X ω + Y ω))
    (hdef₂ : HasDefinedExtendedExpectation P₂ (fun ω ↦ X' ω + Y' ω)) :
    extendedExpectation P₁ (fun ω ↦ X ω + Y ω) =
      extendedExpectation P₂ (fun ω ↦ X' ω + Y' ω) :=
  extendedExpectation_add_eq_of_identDistrib hX hY hdef₁ hdef₂

/-- **Existence of the sum's extended expectation is not determined by one-dimensional marginals.**
There exist a probability measure `P` on `ℝ` and pairs of real random variables `(X, Y)` and
`(X', Y')` with identical one-dimensional marginal laws such that `X' + Y'` has a defined extended
expectation whereas `X + Y` does not. -/
theorem remark_existence_not_determined_by_marginals :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X Y X' Y' : ℝ → ℝ),
      IdentDistrib X X' P P ∧ IdentDistrib Y Y' P P ∧
      HasDefinedExtendedExpectation P (fun ω ↦ X' ω + Y' ω) ∧
      ¬ HasDefinedExtendedExpectation P (fun ω ↦ X ω + Y ω) := by
  obtain ⟨P, hP, X, Y, X', Y', hX, hY, _, hdef, hndef, _⟩ :=
    exists_identDistrib_extendedExpectation_add_defined_and_not_defined
  exact ⟨P, hP, X, Y, X', Y', hX, hY, hdef, hndef⟩

/-! ### The upper bound `σ(n) ≤ ⌈n / 2⌉` -/

/-- **Upper-bound determination theorem.** For every `n ≥ 2`, marginals of size at most
`(n + 1) / 2 = ⌈n / 2⌉` determine the extended expectation of the coordinate sum in dimension `n`.
Partitioning `Fin n` into `A = {i | i < (n + 1) / 2}` and `B = Aᶜ` expresses the total sum as a sum
of two block variables whose marginal laws are determined by `((n + 1) / 2)`-marginals, reducing to
Simons's two-variable theorem. -/
theorem isSumExpectationDeterminedByMarginals_ceil_half {n : ℕ} (hn : 2 ≤ n) :
    IsSumExpectationDeterminedByMarginals n ((n + 1) / 2) := by
  classical
  set m := (n + 1) / 2
  have hm_one : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  refine ⟨hm_one, hmn, ?_⟩
  intro Ω₁ Ω₂ _ _ P₁ P₂ _ _ X Y _ _ h_marg hdef₁ hdef₂
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < m)
  let B : Finset (Fin n) := Aᶜ
  have hA_map : A.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range m := by
    ext k
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hk ↦ ⟨⟨k, hk.trans_le hmn⟩, hk, rfl⟩⟩
  have hA_card_eq : A.card = m := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hA_map, Finset.card_range]
  have hA_card : A.card ≤ m := hA_card_eq.le
  have hB_card : B.card ≤ m := by
    have hsum : A.card + B.card = n := by simp [B]
    omega
  let U_X : Ω₁ → ℝ := fun ω ↦ ∑ i : A, X ω i.1
  let V_X : Ω₁ → ℝ := fun ω ↦ ∑ j : B, X ω j.1
  let U_Y : Ω₂ → ℝ := fun ω ↦ ∑ i : A, Y ω i.1
  let V_Y : Ω₂ → ℝ := fun ω ↦ ∑ j : B, Y ω j.1
  have hmeas_A : Measurable (fun z : A → ℝ ↦ ∑ i : A, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmeas_B : Measurable (fun z : B → ℝ ↦ ∑ j : B, z j) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hU : IdentDistrib U_X U_Y P₁ P₂ := (h_marg A hA_card).comp hmeas_A
  have hV : IdentDistrib V_X V_Y P₁ P₂ := (h_marg B hB_card).comp hmeas_B
  have hsplit_X : U_X + V_X = fun ω ↦ ∑ i, X ω i := by
    funext ω
    change (∑ i : A, X ω i.1) + (∑ j : B, X ω j.1) = ∑ i, X ω i
    rw [Finset.sum_coe_sort A (X ω), Finset.sum_coe_sort B (X ω)]
    exact Finset.sum_add_sum_compl A (X ω)
  have hsplit_Y : U_Y + V_Y = fun ω ↦ ∑ i, Y ω i := by
    funext ω
    change (∑ i : A, Y ω i.1) + (∑ j : B, Y ω j.1) = ∑ i, Y ω i
    rw [Finset.sum_coe_sort A (Y ω), Finset.sum_coe_sort B (Y ω)]
    exact Finset.sum_add_sum_compl A (Y ω)
  rw [← hsplit_X] at hdef₁ ⊢
  rw [← hsplit_Y] at hdef₂ ⊢
  exact extendedExpectation_add_eq_of_identDistrib hU hV hdef₁ hdef₂

/-- **Upper bound on the marginal degree of sums (`ℕ` floor form).** For every `n ≥ 2`,
`marginalDegreeOfSums n ≤ (n + 1) / 2`. -/
theorem marginalDegreeOfSums_le_ceil_half {n : ℕ} (hn : 2 ≤ n) :
    marginalDegreeOfSums n ≤ (n + 1) / 2 :=
  marginalDegreeOfSums_le_of_isSumExpectationDeterminedByMarginals
    (isSumExpectationDeterminedByMarginals_ceil_half hn)

/-- **Upper bound on the marginal degree of sums (`Nat.ceil` form).** For every `n ≥ 2`,
`marginalDegreeOfSums n ≤ ⌈(n : ℝ) / 2⌉₊`. -/
theorem marginalDegreeOfSums_le_natCeil {n : ℕ} (hn : 2 ≤ n) :
    marginalDegreeOfSums n ≤ Nat.ceil ((n : ℝ) / 2) := by
  rw [← ceil_half_eq_nat_ceil]
  exact marginalDegreeOfSums_le_ceil_half hn

/-- In dimension `2`, the marginal degree of sums equals `1`. -/
@[simp, grind =]
theorem marginalDegreeOfSums_two : marginalDegreeOfSums 2 = 1 :=
  le_antisymm (marginalDegreeOfSums_le_ceil_half le_rfl) (one_le_marginalDegreeOfSums le_rfl)

end Papers.arxiv_2606_30400
