module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto Vila and Frederico Almeida,
"Characterizations of independence between order statistics and rank indicators",
arXiv:2608.05428 (v1), https://arxiv.org/abs/2608.05428. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Reweighted Rank Measures and Independence of Order Statistics and Rank Indicators

General probabilistic framework for the independence between a 1-indexed $k$-th order statistic
$Z = X_{k:m}$ and its $i$-th rank indicator $\delta_i$ for independent nonnegative real random
variables $X_1, \ldots, X_m$. For each observation $X_i$, the conditional rank-attainment weight
$W_{k,i}(x) = \mathbb{P}(\delta_i = 1 \mid X_i = x)$ induces a reweighted Borel probability measure
$\mathbb{P}_{k,i}^*$ on $\mathbb{R}$ that coincides with the conditional law of $Z$ given
$\delta_i = 1$. Comparing the survival function of $\mathbb{P}_{k,i}^*$ on $[0, \infty)$ against
the marginal survival function of $Z$ yields a necessary and sufficient criterion for independence
between $Z$ and $\delta_i$, accompanied by finite-sum and product formulas for $W_{k,i}$ and
$S_{k:m}$ in terms of marginal survival functions and their left limits.

## Main declarations

- `Papers.arxiv_2608_05428.kthOrderStat`: 1-indexed $k$-th order statistic $X_{k:m}$ of
  `X : Fin m → Ω → ℝ`.
- `Papers.arxiv_2608_05428.rankIndicator`: indicator $\delta_i$ of the event that $X_i$ occupies
  rank $k$.
- `Papers.arxiv_2608_05428.rankWeight`: conditional rank probability function $W_{k,i}(x)$.
- `Papers.arxiv_2608_05428.reweightedMeasure`: reweighted probability law $\mathbb{P}_{k,i}^*$ on
  `ℝ`.
- `Papers.arxiv_2608_05428.reweightedMeasure_eq_map_cond`: identification of `reweightedMeasure`
  with the conditional law of `kthOrderStat` given `rankIndicator = 1`.
- `Papers.arxiv_2608_05428.survivalFun_reweightedMeasure_eq_iff_indepFun`: equivalence between
  equality of reweighted and marginal survival functions on `[0, ∞)` and `IndepFun` of
  `kthOrderStat` and `rankIndicator`.
- `Papers.arxiv_2608_05428.rankWeight_eq_sum_disjoint`,
  `Papers.arxiv_2608_05428.survivalFun_map_kthOrderStat_eq_sum`: explicit combinatorial
  representations of $W_{k,i}(x)$ and $S_{k:m}(z)$ allowing atoms and ties.
- `Papers.arxiv_2608_05428.rankWeight_one_eq_prod`,
  `Papers.arxiv_2608_05428.rankWeight_last_eq_prod`,
  `Papers.arxiv_2608_05428.survivalFun_map_firstOrderStat_eq_prod`,
  `Papers.arxiv_2608_05428.survivalFun_map_lastOrderStat_eq_one_sub_prod`: closed product formulas
  for minimum ($k = 1$) and maximum ($k = m$) order statistics and rank weights.
- `Papers.arxiv_2608_05428.indepFun_kthOrderStat_rankIndicator_expMeasure`: concrete
  intended-domain verification on two independent unit-rate exponential coordinates.

## Source correspondence

Formalizes Section 2 of `main.tex`
(`arXiv:2608.05428`):
- `\label{thm:kth-order-general}`: `kthOrderStat`, `rankIndicator`, `rankWeight`,
  `reweightedMeasure`, `integral_rankWeight_mul_indicator`, `integral_rankWeight_eq_measureReal`,
  `rankWeight_comp_ae_eq_condExp`, `reweightedMeasure_eq_map_cond`,
  `survivalFun_reweightedMeasure_eq_cond`, `survivalFun_reweightedMeasure_eq_iff_indepFun`.
- `\label{prop:W-general}`: `leftLim_survivalFun_map_eq`, `tendsto_survivalFun_map_nhdsLT`,
  `rankWeight_eq_sum_disjoint`, `survivalFun_map_kthOrderStat_eq_sum`.
- `\label{cor:min-max-general}`: `rankWeight_one_eq_prod`, `rankWeight_last_eq_prod`,
  `survivalFun_map_firstOrderStat_eq_prod`, `survivalFun_map_lastOrderStat_eq_one_sub_prod`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_05428

/-! ### 1-indexed order statistics -/

section KthOrderStat

/-- The 1-indexed `k`-th order statistic $X_{k:m}(\omega)$ of a tuple of real random variables
`X : Fin m → Ω → ℝ`, defined as `TauCeti.orderStatistic ⟨k - 1, _⟩ (fun j ↦ X j ω)` when
`1 ≤ k ≤ m` and `0` out of range. -/
noncomputable def kthOrderStat {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ m then
    TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun j ↦ X j ω)
  else 0

/-- Definitional expansion of `kthOrderStat`. -/
theorem kthOrderStat_def {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kthOrderStat X k ω =
      if h : 1 ≤ k ∧ k ≤ m then
        TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun j ↦ X j ω)
      else 0 := by rfl

/-- Within the valid rank range `1 ≤ k ≤ m`, `kthOrderStat X k ω` equals the `(k - 1)`-th
0-indexed `TauCeti.orderStatistic`. -/
theorem kthOrderStat_eq_orderStatistic {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) (ω : Ω) :
    kthOrderStat X k ω = TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun j ↦ X j ω) := by
  have hk : 1 ≤ k ∧ k ≤ m := ⟨hk₁, hkm⟩
  simp [kthOrderStat_def, hk]

@[simp, grind =]
theorem kthOrderStat_zero {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (ω : Ω) :
    kthOrderStat X 0 ω = 0 := by
  simp [kthOrderStat_def]

/-- Above the sample size `m < k`, `kthOrderStat X k ω` evaluates to `0`. -/
theorem kthOrderStat_of_gt {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) {k : ℕ} (hk : m < k)
    (ω : Ω) : kthOrderStat X k ω = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ m) := by omega
  simp [kthOrderStat_def, hnot]

/-- For a nonempty tuple (`[NeZero m]`), the first order statistic `kthOrderStat X 1 ω` is the
sample minimum `Finset.univ.inf' Finset.univ_nonempty (fun j ↦ X j ω)`. -/
@[simp, grind =]
theorem kthOrderStat_one_eq_inf' {m : ℕ} [NeZero m] {Ω : Type*} (X : Fin m → Ω → ℝ) (ω : Ω) :
    kthOrderStat X 1 ω = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ X j ω) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [kthOrderStat_eq_orderStatistic X le_rfl hm]
  have hzero : (⟨1 - 1, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
  rw [hzero, TauCeti.orderStatistic_zero]

/-- For a nonempty tuple (`[NeZero m]`), the `m`-th order statistic `kthOrderStat X m ω` is the
sample maximum `Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω)`. -/
@[simp, grind =]
theorem kthOrderStat_self_eq_sup' {m : ℕ} [NeZero m] {Ω : Type*} (X : Fin m → Ω → ℝ) (ω : Ω) :
    kthOrderStat X m ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [kthOrderStat_eq_orderStatistic X hm le_rfl]
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, Finset.sup'_le_iff]
  have hle : (Finset.univ.filter fun i : Fin m ↦ X i ω ≤ t).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hiff : m - 1 < (Finset.univ.filter fun i : Fin m ↦ X i ω ≤ t).card ↔
      (Finset.univ.filter fun i : Fin m ↦ X i ω ≤ t).card = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  rw [hiff, Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]

/-- Counting characterization of sublevel sets of `kthOrderStat`: for `1 ≤ k ≤ m`,
`kthOrderStat X k ω ≤ z` holds if and only if at least `k` coordinates are at most `z`. -/
theorem kthOrderStat_le_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {ω : Ω} {z : ℝ} :
    kthOrderStat X k ω ≤ z ↔ k ≤ (Finset.univ.filter fun j : Fin m ↦ X j ω ≤ z).card := by
  rw [kthOrderStat_eq_orderStatistic X hk₁ hkm, TauCeti.orderStatistic_le_iff]
  dsimp only
  omega

/-- Strict lower-tail counting characterization of `kthOrderStat`: for `1 ≤ k ≤ m`,
`kthOrderStat X k ω < z` holds if and only if at least `k` coordinates are strictly below `z`. -/
theorem kthOrderStat_lt_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {ω : Ω} {z : ℝ} :
    kthOrderStat X k ω < z ↔ k ≤ (Finset.univ.filter fun j : Fin m ↦ X j ω < z).card := by
  rw [kthOrderStat_eq_orderStatistic X hk₁ hkm, TauCeti.orderStatistic_lt_iff]
  dsimp only
  omega

/-- Upper-tail counting characterization of `kthOrderStat` via lower counts: for `1 ≤ k ≤ m`,
`z < kthOrderStat X k ω` holds if and only if fewer than `k` coordinates are at most `z`. -/
theorem lt_kthOrderStat_iff_card_le_lt {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {ω : Ω} {z : ℝ} :
    z < kthOrderStat X k ω ↔ (Finset.univ.filter fun j : Fin m ↦ X j ω ≤ z).card < k := by
  rw [← not_le, kthOrderStat_le_iff hk₁ hkm, not_le]

/-- Upper-tail counting characterization of `kthOrderStat`: for `1 ≤ k ≤ m`,
`z < kthOrderStat X k ω` holds if and only if at least `m - k + 1` coordinates exceed `z`. -/
theorem lt_kthOrderStat_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {ω : Ω} {z : ℝ} :
    z < kthOrderStat X k ω ↔
      m - k + 1 ≤ (Finset.univ.filter fun j : Fin m ↦ z < X j ω).card := by
  rw [lt_kthOrderStat_iff_card_le_lt hk₁ hkm]
  have hsum : (Finset.univ.filter fun j : Fin m ↦ X j ω ≤ z).card +
      (Finset.univ.filter fun j : Fin m ↦ z < X j ω).card = m := by
    have hnot : (Finset.univ.filter fun j : Fin m ↦ z < X j ω) =
        Finset.univ.filter (fun j : Fin m ↦ ¬ X j ω ≤ z) := by
      ext j; simp [not_le]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- Weak upper-tail counting characterization of `kthOrderStat`: for `1 ≤ k ≤ m`,
`z ≤ kthOrderStat X k ω` holds if and only if at least `m - k + 1` coordinates are at least `z`. -/
theorem le_kthOrderStat_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {ω : Ω} {z : ℝ} :
    z ≤ kthOrderStat X k ω ↔
      m - k + 1 ≤ (Finset.univ.filter fun j : Fin m ↦ z ≤ X j ω).card := by
  rw [← not_lt, kthOrderStat_lt_iff hk₁ hkm, not_le]
  have hsum : (Finset.univ.filter fun j : Fin m ↦ X j ω < z).card +
      (Finset.univ.filter fun j : Fin m ↦ z ≤ X j ω).card = m := by
    have hnot : (Finset.univ.filter fun j : Fin m ↦ z ≤ X j ω) =
        Finset.univ.filter (fun j : Fin m ↦ ¬ X j ω < z) := by
      ext j; simp [not_lt]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- If all coordinates `X j ω` are nonnegative at `ω`, then `kthOrderStat X k ω` is nonnegative. -/
theorem kthOrderStat_nonneg {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {ω : Ω}
    (h : ∀ j, 0 ≤ X j ω) (k : ℕ) : 0 ≤ kthOrderStat X k ω := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · rw [le_kthOrderStat_iff hk.1 hk.2]
    have hall : (Finset.univ.filter fun j : Fin m ↦ 0 ≤ X j ω) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ h j
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · simp [kthOrderStat_def, hk]

/-- Each 1-indexed order statistic of measurable real random variables is Borel measurable. -/
@[fun_prop]
theorem measurable_kthOrderStat {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ) : Measurable (kthOrderStat X k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · have heq : kthOrderStat X k =
        (TauCeti.orderStatistic ⟨k - 1, by omega⟩) ∘ (fun ω j ↦ X j ω) := by
      ext ω; exact kthOrderStat_eq_orderStatistic X hk.1 hk.2 ω
    rw [heq]
    exact (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr hmeas)
  · have heq : kthOrderStat X k = fun _ ↦ 0 := by
      ext ω; simp [kthOrderStat_def, hk]
    rw [heq]
    exact measurable_const

/-- Each 1-indexed order statistic of `P`-a.e. measurable real random variables is `P`-a.e.
measurable. -/
theorem aemeasurable_kthOrderStat {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, AEMeasurable (X j) P) (k : ℕ) :
    AEMeasurable (kthOrderStat X k) P := by
  refine ⟨kthOrderStat (fun j ↦ (hmeas j).mk (X j)) k,
    measurable_kthOrderStat (fun j ↦ (hmeas j).measurable_mk) k, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = (hmeas j).mk (X j) ω :=
    ae_all_iff.mpr fun j ↦ (hmeas j).ae_eq_mk
  filter_upwards [hae] with ω hω
  have hfun : (fun j ↦ X j ω) = fun j ↦ (hmeas j).mk (X j) ω := funext hω
  simp only [kthOrderStat_def, hfun]

/-- If every coordinate `X j` is `P`-a.e. nonnegative, then `kthOrderStat X k` is `P`-a.e.
nonnegative. -/
theorem ae_nonneg_kthOrderStat {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Ω → ℝ} (hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) (k : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ kthOrderStat X k ω := by
  filter_upwards [ae_all_iff.mpr hnonneg] with ω hω
  exact kthOrderStat_nonneg hω k

/-- When all coordinates `X j` are measurable and `P`-a.e. nonnegative, the pushforward law of
`kthOrderStat X k` assigns mass `0` to `(-∞, 0)`. -/
theorem map_kthOrderStat_Iio_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω)
    (k : ℕ) : (P.map (kthOrderStat X k)) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply (measurable_kthOrderStat hmeas k) measurableSet_Iio]
  exact measure_eq_zero_iff_ae_notMem.mpr
    ((ae_nonneg_kthOrderStat hnonneg k).mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)

end KthOrderStat

/-! ### Rank indicators -/

section RankIndicator

/-- The `k`-th **rank indicator** $\delta_i(\omega)$ of observation `i : Fin m` in `X`, equal to `1`
when strictly fewer than `k` other observations lie strictly below `X i ω` and at least `k - 1`
other observations are at most `X i ω`, and `0` otherwise. -/
noncomputable def rankIndicator {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m)
    (ω : Ω) : ℝ :=
  Set.indicator
    {ω' | (∑ j ∈ Finset.univ.erase i, if X j ω' < X i ω' then (1 : ℕ) else 0) < k ∧
      k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω' ≤ X i ω' then (1 : ℕ) else 0}
    1 ω

/-- Definitional expansion of `rankIndicator`. -/
theorem rankIndicator_def {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) :
    rankIndicator X k i = Set.indicator
      {ω' | (∑ j ∈ Finset.univ.erase i, if X j ω' < X i ω' then (1 : ℕ) else 0) < k ∧
        k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω' ≤ X i ω' then (1 : ℕ) else 0}
      1 := by rfl

/-- Pointwise evaluation of `rankIndicator` as a `1`/`0` conditional expression. -/
theorem rankIndicator_apply {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) (ω : Ω) :
    rankIndicator X k i ω =
      if (∑ j ∈ Finset.univ.erase i, if X j ω < X i ω then (1 : ℕ) else 0) < k ∧
          k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ X i ω then (1 : ℕ) else 0
      then 1 else 0 := by
  classical
  simp [rankIndicator_def, Set.indicator_apply]

/-- Every value of `rankIndicator` is either `1` or `0`. -/
theorem rankIndicator_eq_one_or_zero {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m)
    (ω : Ω) : rankIndicator X k i ω = 1 ∨ rankIndicator X k i ω = 0 := by
  classical
  rw [rankIndicator_apply]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `rankIndicator` is everywhere nonnegative. -/
theorem rankIndicator_nonneg {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m)
    (ω : Ω) : 0 ≤ rankIndicator X k i ω := by
  rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> linarith

/-- `rankIndicator` is everywhere bounded above by `1`. -/
theorem rankIndicator_le_one {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m)
    (ω : Ω) : rankIndicator X k i ω ≤ 1 := by
  rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> linarith

private lemma sum_erase_lt_eq_card_filter {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (t : ℝ)
    (hti : ¬ x i < t) :
    (∑ j ∈ Finset.univ.erase i, if x j < t then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j : Fin m ↦ x j < t).card := by
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hji ↦ hti (hji ▸ h), h⟩⟩

private lemma one_add_sum_erase_le_eq_card_filter {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    1 + (∑ j ∈ Finset.univ.erase i, if x j ≤ x i then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j : Fin m ↦ x j ≤ x i).card := by
  rw [Finset.sum_boole, Nat.cast_id]
  have hins : (Finset.univ.filter fun j : Fin m ↦ x j ≤ x i) =
      insert i ((Finset.univ.erase i).filter fun j ↦ x j ≤ x i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hins, Finset.card_insert_of_notMem (by simp), add_comm]

/-- Pointwise rank-order identity: for `1 ≤ k ≤ m`, `rankIndicator X k i ω = 1` holds if and only if
the `k`-th order statistic `kthOrderStat X k ω` equals `X i ω`. -/
theorem rankIndicator_eq_one_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {i : Fin m} {ω : Ω} :
    rankIndicator X k i ω = 1 ↔ kthOrderStat X k ω = X i ω := by
  classical
  rw [rankIndicator_apply, ite_eq_left_iff]
  simp only [zero_ne_one, imp_false, Decidable.not_not]
  rw [sum_erase_lt_eq_card_filter (fun j ↦ X j ω) i (X i ω) (lt_irrefl _),
    one_add_sum_erase_le_eq_card_filter (fun j ↦ X j ω) i]
  have hlt : (Finset.univ.filter fun j : Fin m ↦ X j ω < X i ω).card < k ↔
      ¬ kthOrderStat X k ω < X i ω := by
    rw [kthOrderStat_lt_iff hk₁ hkm, not_le]
  rw [hlt, ← kthOrderStat_le_iff hk₁ hkm, not_lt]
  exact ⟨fun ⟨hge, hle⟩ ↦ le_antisymm hle hge, fun heq ↦ ⟨heq.ge, heq.le⟩⟩

/-- Pointwise complement identity: for `1 ≤ k ≤ m`, `rankIndicator X k i ω = 0` holds if and only if
`kthOrderStat X k ω ≠ X i ω`. -/
theorem rankIndicator_eq_zero_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {i : Fin m} {ω : Ω} :
    rankIndicator X k i ω = 0 ↔ kthOrderStat X k ω ≠ X i ω := by
  rw [ne_eq, ← rankIndicator_eq_one_iff hk₁ hkm]
  rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> simp [h]

/-- On the event `rankIndicator X k i ω = 1` (with `1 ≤ k ≤ m`), `kthOrderStat X k ω = X i ω`. -/
theorem kthOrderStat_eq_of_rankIndicator_eq_one {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k ≤ m) {i : Fin m} {ω : Ω} (h : rankIndicator X k i ω = 1) :
    kthOrderStat X k ω = X i ω :=
  (rankIndicator_eq_one_iff hk₁ hkm).mp h

/-- Minimum-rank specialization: `rankIndicator X 1 i ω = 1` holds if and only if `X i ω ≤ X j ω`
for every `j ≠ i`. -/
theorem rankIndicator_one_eq_one_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {i : Fin m}
    {ω : Ω} :
    rankIndicator X 1 i ω = 1 ↔ ∀ j ≠ i, X i ω ≤ X j ω := by
  classical
  rw [rankIndicator_apply, ite_eq_left_iff]
  simp only [zero_ne_one, imp_false, Decidable.not_not, Nat.lt_one_iff,
    Finset.sum_eq_zero_iff, Finset.mem_erase, Finset.mem_univ, and_true, ite_eq_right_iff,
    one_ne_zero, not_lt]
  exact ⟨fun h j hji ↦ h.1 j hji, fun h ↦ ⟨fun j hji ↦ h j hji, by omega⟩⟩

/-- Minimum-rank specialization over all indices: `rankIndicator X 1 i ω = 1` holds if and only if
`X i ω ≤ X j ω` for every `j : Fin m`. -/
theorem rankIndicator_one_eq_one_iff_forall {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {i : Fin m}
    {ω : Ω} :
    rankIndicator X 1 i ω = 1 ↔ ∀ j, X i ω ≤ X j ω := by
  rw [rankIndicator_one_eq_one_iff]
  exact ⟨fun h j ↦ if hji : j = i then hji ▸ le_rfl else h j hji, fun h j _ ↦ h j⟩

private lemma erase_last_rank_iff {m : ℕ} (y : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    ((∑ j ∈ Finset.univ.erase i, if y j < t then (1 : ℕ) else 0) < m ∧
      m ≤ 1 + ∑ j ∈ Finset.univ.erase i, if y j ≤ t then (1 : ℕ) else 0) ↔
      ∀ j ≠ i, y j ≤ t := by
  have hm : 1 ≤ m := by have := i.isLt; omega
  have hcard : (Finset.univ.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hlt_ub : (∑ j ∈ Finset.univ.erase i, if y j < t then (1 : ℕ) else 0) < m := by
    have hle : (∑ j ∈ Finset.univ.erase i, if y j < t then (1 : ℕ) else 0) ≤
        ∑ _j ∈ Finset.univ.erase i, 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hle
    omega
  simp only [hlt_ub, true_and]
  rw [Finset.sum_boole, Nat.cast_id]
  have hsub : ((Finset.univ.erase i).filter fun j ↦ y j ≤ t) ⊆ Finset.univ.erase i :=
    Finset.filter_subset _ _
  have hiff : m ≤ 1 + ((Finset.univ.erase i).filter fun j ↦ y j ≤ t).card ↔
      ((Finset.univ.erase i).filter fun j ↦ y j ≤ t) = Finset.univ.erase i :=
    ⟨fun h ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; omega),
      fun h ↦ by rw [h, hcard]; omega⟩
  rw [hiff, Finset.filter_eq_self]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- Maximum-rank specialization: `rankIndicator X m i ω = 1` holds if and only if `X j ω ≤ X i ω`
for every `j ≠ i`. -/
theorem rankIndicator_last_eq_one_iff {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {i : Fin m}
    {ω : Ω} :
    rankIndicator X m i ω = 1 ↔ ∀ j ≠ i, X j ω ≤ X i ω := by
  classical
  rw [rankIndicator_apply, ite_eq_left_iff]
  simp only [zero_ne_one, imp_false, Decidable.not_not]
  exact erase_last_rank_iff (fun j ↦ X j ω) i (X i ω)

/-- Maximum-rank specialization over all indices: `rankIndicator X m i ω = 1` holds if and only if
`X j ω ≤ X i ω` for every `j : Fin m`. -/
theorem rankIndicator_last_eq_one_iff_forall {m : ℕ} {Ω : Type*} {X : Fin m → Ω → ℝ} {i : Fin m}
    {ω : Ω} :
    rankIndicator X m i ω = 1 ↔ ∀ j, X j ω ≤ X i ω := by
  rw [rankIndicator_last_eq_one_iff]
  exact ⟨fun h j ↦ if hji : j = i then hji ▸ le_rfl else h j hji, fun h j _ ↦ h j⟩

private lemma measurable_sum_erase_lt {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (i : Fin m) :
    Measurable fun ω ↦ ∑ j ∈ Finset.univ.erase i, if X j ω < X i ω then (1 : ℕ) else 0 := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have heq : (fun ω ↦ if X j ω < X i ω then (1 : ℕ) else 0) =
      {ω | X j ω < X i ω}.indicator 1 := by
    ext ω; simp [Set.indicator_apply]
  rw [heq]
  exact measurable_const.indicator (measurableSet_lt (hmeas j) (hmeas i))

private lemma measurable_sum_erase_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (i : Fin m) :
    Measurable fun ω ↦ ∑ j ∈ Finset.univ.erase i, if X j ω ≤ X i ω then (1 : ℕ) else 0 := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have heq : (fun ω ↦ if X j ω ≤ X i ω then (1 : ℕ) else 0) =
      {ω | X j ω ≤ X i ω}.indicator 1 := by
    ext ω; simp [Set.indicator_apply]
  rw [heq]
  exact measurable_const.indicator (measurableSet_le (hmeas j) (hmeas i))

/-- The rank event `{ω | rankIndicator X k i ω = 1}` is measurable when all `X j` are measurable. -/
theorem measurableSet_rankIndicator_eq_one {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (k : ℕ) (i : Fin m) :
    MeasurableSet {ω | rankIndicator X k i ω = 1} := by
  have heq : {ω | rankIndicator X k i ω = 1} =
      {ω | (∑ j ∈ Finset.univ.erase i, if X j ω < X i ω then (1 : ℕ) else 0) < k} ∩
        {ω | k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ X i ω then (1 : ℕ) else 0} := by
    classical
    ext ω
    simp [rankIndicator_apply]
  rw [heq]
  exact (measurableSet_lt (measurable_sum_erase_lt hmeas i) measurable_const).inter
    (measurableSet_le measurable_const
      (measurable_const.add (measurable_sum_erase_le hmeas i)))

/-- Each rank indicator of measurable real random variables is Borel measurable. -/
@[fun_prop]
theorem measurable_rankIndicator {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ) (i : Fin m) :
    Measurable (rankIndicator X k i) := by
  have heq : rankIndicator X k i = {ω | rankIndicator X k i ω = 1}.indicator 1 := by
    ext ω
    rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> simp [h]
  rw [heq]
  exact measurable_const.indicator (measurableSet_rankIndicator_eq_one hmeas k i)

/-- On any finite measure space, `rankIndicator X k i` of measurable random variables is
integrable. -/
theorem integrable_rankIndicator {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (k : ℕ) (i : Fin m) :
    Integrable (rankIndicator X k i) P := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_rankIndicator hmeas k i).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rankIndicator_nonneg X k i ω)]
  exact rankIndicator_le_one X k i ω

end RankIndicator

/-! ### Conditional rank weights and regular conditional probability -/

section RankWeight

/-- The conditional rank weight $W_{k,i}(x) = \mathbb{P}(\delta_i = 1 \mid X_i = x)$ under `P`,
evaluating at threshold `x : ℝ` the probability that the remaining coordinates `j ≠ i` place `x`
in the `k`-th sorted position. -/
noncomputable def rankWeight {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) (x : ℝ) : ℝ :=
  P.real {ω |
    (∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0) < k ∧
      k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0}

/-- Definitional expansion of `rankWeight`. -/
theorem rankWeight_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) (x : ℝ) :
    rankWeight P X k i x = P.real {ω |
      (∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0) < k ∧
        k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0} := by rfl

/-- `rankWeight` is everywhere nonnegative. -/
theorem rankWeight_nonneg {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) (x : ℝ) :
    0 ≤ rankWeight P X k i x :=
  measureReal_nonneg

/-- On a probability space, `rankWeight` is bounded above by `1`. -/
theorem rankWeight_le_one {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) (x : ℝ) :
    rankWeight P X k i x ≤ 1 :=
  measureReal_le_one

/-- On any finite measure space with measurable coordinates `X j`, `rankWeight P X k i` is Borel
measurable. -/
@[fun_prop]
theorem measurable_rankWeight {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j))
    (k : ℕ) (i : Fin m) : Measurable (rankWeight P X k i) := by
  let U : ℝ → Set Ω := fun x ↦
    {ω | k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0}
  let V : ℝ → Set Ω := fun x ↦
    {ω | k ≤ ∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0}
  have hmeasV : ∀ x, MeasurableSet (V x) := fun x ↦ by
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ ?_)
    have heq : (fun ω ↦ if X j ω < x then (1 : ℕ) else 0) = {ω | X j ω < x}.indicator 1 := by
      ext ω; simp [Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator (measurableSet_lt (hmeas j) measurable_const)
  have hsub : ∀ x, V x ⊆ U x := fun x ω hω ↦ by
    simp only [U, V, mem_ofPred_eq] at hω ⊢
    have hle : (∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0) ≤
        ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h : X j ω < x
      · simp [h, h.le]
      · simp [h]
    omega
  have hmonoU : Monotone fun x ↦ P.real (U x) := fun x₁ x₂ hx ↦ by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [U, mem_ofPred_eq] at hω ⊢
    have hle : (∑ j ∈ Finset.univ.erase i, if X j ω ≤ x₁ then (1 : ℕ) else 0) ≤
        ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x₂ then (1 : ℕ) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h : X j ω ≤ x₁
      · simp [h, h.trans hx]
      · simp [h]
    omega
  have hmonoV : Monotone fun x ↦ P.real (V x) := fun x₁ x₂ hx ↦ by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [V, mem_ofPred_eq] at hω ⊢
    have hle : (∑ j ∈ Finset.univ.erase i, if X j ω < x₁ then (1 : ℕ) else 0) ≤
        ∑ j ∈ Finset.univ.erase i, if X j ω < x₂ then (1 : ℕ) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h : X j ω < x₁
      · simp [h, h.trans_le hx]
      · simp [h]
    omega
  have heq : rankWeight P X k i = fun x ↦ P.real (U x) - P.real (V x) := by
    ext x
    rw [rankWeight_def, ← measureReal_sdiff (hsub x) (hmeasV x)]
    congr 1
    ext ω
    simp [U, V, not_le, and_comm]
  rw [heq]
  exact hmonoU.measurable.sub hmonoV.measurable

/-- On a finite measure space with measurable coordinates `X j`, the composed weight
`ω ↦ rankWeight P X k i (X i ω)` is integrable. -/
theorem integrable_rankWeight_comp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j))
    (k : ℕ) (i : Fin m) : Integrable (fun ω ↦ rankWeight P X k i (X i ω)) P := by
  refine (integrable_const (P.real Set.univ)).mono'
    ((measurable_rankWeight hmeas k i).comp (hmeas i)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rankWeight_nonneg P X k i (X i ω))]
  exact measureReal_mono (Set.subset_univ _)

private lemma indepFun_coord_erase {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P) (i : Fin m) :
    IndepFun (X i) (fun ω (j : Finset.univ.erase i) ↦ X j.1 ω) P := by
  have hdisj : Disjoint ({i} : Finset (Fin m)) (Finset.univ.erase i) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
  have hind := hindep.indepFun_finset ({i} : Finset (Fin m)) (Finset.univ.erase i) hdisj hmeas
  have hproj : X i = (fun f : ({i} : Finset (Fin m)) → ℝ ↦ f ⟨i, Finset.mem_singleton_self i⟩) ∘
      (fun ω (j : ({i} : Finset (Fin m))) ↦ X j.1 ω) := rfl
  rw [hproj]
  exact hind.comp (measurable_pi_apply _) measurable_id

private lemma sum_coe_erase {m : ℕ} (i : Fin m) (f : Fin m → ℕ) :
    (∑ j : Finset.univ.erase i, f j.1) = ∑ j ∈ Finset.univ.erase i, f j := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.univ.erase i) f]

/-- Disintegration identity for `rankWeight`: for independent coordinates `X`, integrating
`rankWeight P X k i (X i ω) * A.indicator 1 (X i ω)` recovers the joint probability
`P.real {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1}`. -/
theorem integral_rankWeight_mul_indicator {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P) (k : ℕ) (i : Fin m)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω, rankWeight P X k i (X i ω) * A.indicator 1 (X i ω) ∂P =
      P.real {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1} := by
  let Y : Ω → (Finset.univ.erase i → ℝ) := fun ω j ↦ X j.1 ω
  have hY : Measurable Y := measurable_pi_iff.mpr fun j ↦ hmeas j.1
  have hindXY : IndepFun (X i) Y P := indepFun_coord_erase hmeas hindep i
  let E : Set (ℝ × (Finset.univ.erase i → ℝ)) :=
    {p | (∑ j : Finset.univ.erase i, if p.2 j < p.1 then (1 : ℕ) else 0) < k ∧
      k ≤ 1 + ∑ j : Finset.univ.erase i, if p.2 j ≤ p.1 then (1 : ℕ) else 0}
  have hmeasE : MeasurableSet E := by
    have h1 : Measurable fun p : ℝ × (Finset.univ.erase i → ℝ) ↦
        ∑ j : Finset.univ.erase i, if p.2 j < p.1 then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have heq : (fun p : ℝ × (Finset.univ.erase i → ℝ) ↦ if p.2 j < p.1 then (1 : ℕ) else 0) =
          {p : ℝ × (Finset.univ.erase i → ℝ) | p.2 j < p.1}.indicator 1 := by
        ext p; simp [Set.indicator_apply]
      rw [heq]
      exact measurable_const.indicator
        (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
    have h2 : Measurable fun p : ℝ × (Finset.univ.erase i → ℝ) ↦
        ∑ j : Finset.univ.erase i, if p.2 j ≤ p.1 then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have heq : (fun p : ℝ × (Finset.univ.erase i → ℝ) ↦ if p.2 j ≤ p.1 then (1 : ℕ) else 0) =
          {p : ℝ × (Finset.univ.erase i → ℝ) | p.2 j ≤ p.1}.indicator 1 := by
        ext p; simp [Set.indicator_apply]
      rw [heq]
      exact measurable_const.indicator
        (measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
    exact (measurableSet_lt h1 measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.add h2))
  let SA : Set (ℝ × (Finset.univ.erase i → ℝ)) := (A ×ˢ Set.univ) ∩ E
  have hmeasSA : MeasurableSet SA := (hA.prod MeasurableSet.univ).inter hmeasE
  have hprod : P.map (fun ω ↦ (X i ω, Y ω)) = (P.map (X i)).prod (P.map Y) :=
    (hindXY.hasLaw_prod (hasLaw_map (hmeas i).aemeasurable) (hasLaw_map hY.aemeasurable)).map_eq
  have hpre : (fun ω ↦ (X i ω, Y ω)) ⁻¹' SA = {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1} := by
    classical
    ext ω
    change (X i ω ∈ A ∧ True) ∧
        ((∑ j : Finset.univ.erase i, if X j.1 ω < X i ω then (1 : ℕ) else 0) < k ∧
          k ≤ 1 + ∑ j : Finset.univ.erase i, if X j.1 ω ≤ X i ω then (1 : ℕ) else 0) ↔
      X i ω ∈ A ∧ rankIndicator X k i ω = 1
    rw [sum_coe_erase i (fun j ↦ if X j ω < X i ω then (1 : ℕ) else 0),
      sum_coe_erase i (fun j ↦ if X j ω ≤ X i ω then (1 : ℕ) else 0), rankIndicator_apply]
    simp
  have hsec : ∀ x : ℝ, (P.map Y) (Prod.mk x ⁻¹' SA) =
      ENNReal.ofReal (rankWeight P X k i x * A.indicator 1 x) := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, rankWeight_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _), Measure.map_apply hY
          (hmeasSA.preimage measurable_prodMk_left)]
      congr 1
      ext ω
      change (x ∈ A ∧ True) ∧
          ((∑ j : Finset.univ.erase i, if X j.1 ω < x then (1 : ℕ) else 0) < k ∧
            k ≤ 1 + ∑ j : Finset.univ.erase i, if X j.1 ω ≤ x then (1 : ℕ) else 0) ↔
        (∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0) < k ∧
          k ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0
      rw [sum_coe_erase i (fun j ↦ if X j ω < x then (1 : ℕ) else 0),
        sum_coe_erase i (fun j ↦ if X j ω ≤ x then (1 : ℕ) else 0)]
      simp [hx]
    · rw [Set.indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero]
      have hemp : Prod.mk x ⁻¹' SA = ∅ := by ext y; simp [SA, hx]
      rw [hemp, measure_empty]
  have hlint : P {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1} =
      ∫⁻ ω, ENNReal.ofReal (rankWeight P X k i (X i ω) * A.indicator 1 (X i ω)) ∂P := by
    rw [← hpre, ← Measure.map_apply ((hmeas i).prodMk hY) hmeasSA, hprod,
      Measure.prod_apply hmeasSA]
    simp_rw [hsec]
    exact lintegral_map
      (((measurable_rankWeight hmeas k i).mul (measurable_const.indicator hA)).ennreal_ofReal)
      (hmeas i)
  have hnn : 0 ≤ᵐ[P] fun ω ↦ rankWeight P X k i (X i ω) * A.indicator 1 (X i ω) :=
    ae_of_all _ fun ω ↦ mul_nonneg (rankWeight_nonneg P X k i (X i ω))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint : Integrable (fun ω ↦ rankWeight P X k i (X i ω) * A.indicator 1 (X i ω)) P := by
    refine (integrable_rankWeight_comp hmeas k i).mono'
      (((measurable_rankWeight hmeas k i).comp (hmeas i)).mul
        ((measurable_const.indicator hA).comp (hmeas i))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    by_cases h : X i ω ∈ A <;>
      simp [h, abs_of_nonneg (rankWeight_nonneg P X k i (X i ω)), rankWeight_nonneg]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable, ← hlint, measureReal_def]

/-- Expectation of `rankWeight P X k i (X i ω)` equals the marginal rank probability
`P.real {ω | rankIndicator X k i ω = 1}`. -/
theorem integral_rankWeight_eq_measureReal {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P) (k : ℕ) (i : Fin m) :
    ∫ ω, rankWeight P X k i (X i ω) ∂P = P.real {ω | rankIndicator X k i ω = 1} := by
  simpa using integral_rankWeight_mul_indicator hmeas hindep k i MeasurableSet.univ

/-- Regular conditional probability identification: `ω ↦ rankWeight P X k i (X i ω)` is a version
of the conditional expectation `P[rankIndicator X k i | MeasurableSpace.comap (X i) inferInstance]`.
-/
theorem rankWeight_comp_ae_eq_condExp {m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P) (k : ℕ) (i : Fin m) :
    (fun ω ↦ rankWeight P X k i (X i ω)) =ᵐ[P]
      P[rankIndicator X k i | MeasurableSpace.comap (X i) inferInstance] := by
  have hmle : MeasurableSpace.comap (X i) inferInstance ≤ mΩ := (hmeas i).comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance]
      (fun ω ↦ rankWeight P X k i (X i ω)) :=
    (measurable_rankWeight hmeas k i).stronglyMeasurable.comp_measurable
      (@Measurable.of_comap_le _ _ (MeasurableSpace.comap (X i) inferInstance) _ (X i) le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq hmle (integrable_rankIndicator hmeas k i)
    (fun _ _ _ ↦ (integrable_rankWeight_comp hmeas k i).integrableOn) ?_
    hsm.aestronglyMeasurable
  rintro s ⟨A, hA, rfl⟩ _
  have hpre : MeasurableSet (X i ⁻¹' A) := hmeas i hA
  have lhs_eq : ∫ ω in X i ⁻¹' A, rankWeight P X k i (X i ω) ∂P =
      ∫ ω, rankWeight P X k i (X i ω) * A.indicator 1 (X i ω) ∂P := by
    rw [← integral_indicator hpre]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases h : X i ω ∈ A <;> simp [h]
  have rhs_eq : ∫ ω in X i ⁻¹' A, rankIndicator X k i ω ∂P =
      P.real {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1} := by
    have hind_eq : (X i ⁻¹' A).indicator (rankIndicator X k i) =
        {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1}.indicator 1 := by
      ext ω
      by_cases h1 : X i ω ∈ A
      · rcases rankIndicator_eq_one_or_zero X k i ω with h2 | h2 <;> simp [h1, h2]
      · simp [h1]
    have hmeas_inter : MeasurableSet {ω | X i ω ∈ A ∧ rankIndicator X k i ω = 1} :=
      hpre.inter (measurableSet_rankIndicator_eq_one hmeas k i)
    rw [← integral_indicator hpre, hind_eq, integral_indicator_one hmeas_inter]
  rw [lhs_eq, integral_rankWeight_mul_indicator hmeas hindep k i hA, rhs_eq]

end RankWeight

/-! ### Reweighted probability measure and general independence characterization -/

section ReweightedMeasure

/-- The reweighted Borel measure $\mathbb{P}_{k,i}^*$ on `ℝ`, obtained by tilting `P` by
`ω ↦ rankWeight P X k i (X i ω)`, pushing forward along `X i`, and normalizing by the expected
rank weight `∫ ω, rankWeight P X k i (X i ω) ∂P`. -/
noncomputable def reweightedMeasure {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) : Measure ℝ :=
  (ENNReal.ofReal (∫ ω, rankWeight P X k i (X i ω) ∂P))⁻¹ •
    (P.withDensity fun ω ↦ ENNReal.ofReal (rankWeight P X k i (X i ω))).map (X i)

/-- Definitional expansion of `reweightedMeasure`. -/
theorem reweightedMeasure_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (k : ℕ) (i : Fin m) :
    reweightedMeasure P X k i =
      (ENNReal.ofReal (∫ ω, rankWeight P X k i (X i ω) ∂P))⁻¹ •
        (P.withDensity fun ω ↦ ENNReal.ofReal (rankWeight P X k i (X i ω))).map (X i) := by rfl

/-- Whenever the normalizing expectation `∫ ω, rankWeight P X k i (X i ω) ∂P` is strictly positive
and `X` has measurable coordinates, `reweightedMeasure P X k i` is a Borel probability measure. -/
theorem isProbabilityMeasure_reweightedMeasure {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (k : ℕ) (i : Fin m)
    (hpos : 0 < ∫ ω, rankWeight P X k i (X i ω) ∂P) :
    IsProbabilityMeasure (reweightedMeasure P X k i) := by
  have hint : Integrable (fun ω ↦ rankWeight P X k i (X i ω)) P := by
    contrapose! hpos
    rw [integral_undef hpos]
  have hlint : ∫⁻ ω, ENNReal.ofReal (rankWeight P X k i (X i ω)) ∂P =
      ENNReal.ofReal (∫ ω, rankWeight P X k i (X i ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ rankWeight_nonneg P X k i (X i ω))).symm
  refine ⟨?_⟩
  rw [reweightedMeasure_def, smul_apply, Measure.map_apply (hmeas i) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- Real evaluation formula for `reweightedMeasure`: for any measurable `A : Set ℝ`,
`(reweightedMeasure P X k i).real A` equals the ratio of weighted expectations. -/
theorem reweightedMeasure_real_apply {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (k : ℕ) (i : Fin m)
    (hpos : 0 < ∫ ω, rankWeight P X k i (X i ω) ∂P) {A : Set ℝ} (hA : MeasurableSet A) :
    (reweightedMeasure P X k i).real A =
      (∫ ω, rankWeight P X k i (X i ω) * A.indicator 1 (X i ω) ∂P) /
        (∫ ω, rankWeight P X k i (X i ω) ∂P) := by
  have hint : Integrable (fun ω ↦ rankWeight P X k i (X i ω)) P := by
    contrapose! hpos
    rw [integral_undef hpos]
  have hintA : Integrable (fun ω ↦ rankWeight P X k i (X i ω) * A.indicator 1 (X i ω)) P := by
    have heq : (fun ω ↦ rankWeight P X k i (X i ω) * A.indicator 1 (X i ω)) =
        (X i ⁻¹' A).indicator (fun ω ↦ rankWeight P X k i (X i ω)) := by
      ext ω
      by_cases h : X i ω ∈ A <;> simp [h]
    rw [heq]
    exact hint.indicator (hmeas i hA)
  have hnnA : 0 ≤ᵐ[P] fun ω ↦ rankWeight P X k i (X i ω) * A.indicator 1 (X i ω) :=
    ae_of_all _ fun ω ↦ mul_nonneg (rankWeight_nonneg P X k i (X i ω))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hlintA : ∫⁻ ω in X i ⁻¹' A, ENNReal.ofReal (rankWeight P X k i (X i ω)) ∂P =
      ENNReal.ofReal (∫ ω, rankWeight P X k i (X i ω) * A.indicator 1 (X i ω) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintA hnnA, ← lintegral_indicator (hmeas i hA)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : X i ω ∈ A <;> simp [h]
  rw [measureReal_def, reweightedMeasure_def, smul_apply,
    Measure.map_apply (hmeas i) hA, withDensity_apply _ (hmeas i hA), hlintA, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnnA), div_eq_inv_mul]

/-- When `X i` is measurable and `P`-a.e. nonnegative, `reweightedMeasure P X k i` assigns zero
mass to `(-∞, 0)`. -/
theorem reweightedMeasure_Iio_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Ω → ℝ} {i : Fin m} (hXi : Measurable (X i))
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ X i ω) (k : ℕ) :
    reweightedMeasure P X k i (Set.Iio 0) = 0 := by
  have hnull : P (X i ⁻¹' Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hnonneg.mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)
  rw [reweightedMeasure_def, smul_apply, Measure.map_apply hXi measurableSet_Iio,
    withDensity_absolutelyContinuous P _ hnull, smul_zero]

/-- Expectation under `reweightedMeasure`: for any Borel measurable `g : ℝ → ℝ`, integrating `g`
against `reweightedMeasure P X k i` yields the normalized `rankWeight`-weighted expectation of
`g ∘ X i`. -/
theorem integral_reweightedMeasure {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j))
    (k : ℕ) (i : Fin m) (hpos : 0 < ∫ ω, rankWeight P X k i (X i ω) ∂P)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(reweightedMeasure P X k i) =
      (∫ ω, rankWeight P X k i (X i ω) * g (X i ω) ∂P) /
        (∫ ω, rankWeight P X k i (X i ω) ∂P) := by
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (rankWeight P X k i (X i ω)) :=
    ((measurable_rankWeight hmeas k i).comp (hmeas i)).ennreal_ofReal
  rw [reweightedMeasure_def, integral_smul_measure,
    integral_map (hmeas i).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (rankWeight_nonneg P X k i (X i ω))]

/-- Conditional-law identification: for `1 ≤ k ≤ m` and independent coordinates `X`, the reweighted
measure `reweightedMeasure P X k i` coincides with the conditional distribution of
`kthOrderStat X k` given `rankIndicator X k i = 1`. -/
theorem reweightedMeasure_eq_map_cond {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    {k : ℕ} (hk₁ : 1 ≤ k) (hkm : k ≤ m) (i : Fin m)
    (hpos : 0 < ∫ ω, rankWeight P X k i (X i ω) ∂P) :
    reweightedMeasure P X k i =
      (ProbabilityTheory.cond P {ω | rankIndicator X k i ω = 1}).map (kthOrderStat X k) := by
  have instRew : IsProbabilityMeasure (reweightedMeasure P X k i) :=
    isProbabilityMeasure_reweightedMeasure hmeas k i hpos
  have hE1_meas : MeasurableSet {ω | rankIndicator X k i ω = 1} :=
    measurableSet_rankIndicator_eq_one hmeas k i
  have hE1_real : P.real {ω | rankIndicator X k i ω = 1} =
      ∫ ω, rankWeight P X k i (X i ω) ∂P :=
    (integral_rankWeight_eq_measureReal hmeas hindep k i).symm
  have hE1_ne_zero : P {ω | rankIndicator X k i ω = 1} ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hE1_real
    linarith
  have instCond : IsProbabilityMeasure
      (ProbabilityTheory.cond P {ω | rankIndicator X k i ω = 1}) :=
    cond_isProbabilityMeasure hE1_ne_zero
  ext A hA
  rw [← ENNReal.ofReal_toReal (measure_ne_top (reweightedMeasure P X k i) A),
    ← ENNReal.ofReal_toReal (measure_ne_top
      ((ProbabilityTheory.cond P {ω | rankIndicator X k i ω = 1}).map (kthOrderStat X k)) A)]
  congr 1
  change (reweightedMeasure P X k i).real A =
    ((ProbabilityTheory.cond P {ω | rankIndicator X k i ω = 1}).map (kthOrderStat X k)).real A
  rw [reweightedMeasure_real_apply hmeas k i hpos hA,
    integral_rankWeight_mul_indicator hmeas hindep k i hA, ← hE1_real,
    map_measureReal_apply (measurable_kthOrderStat hmeas k) hA,
    measureReal_def (μ := ProbabilityTheory.cond P _), cond_apply hE1_meas,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hXi, hδ⟩
    exact ⟨hδ, (kthOrderStat_eq_of_rankIndicator_eq_one hk₁ hkm hδ).symm ▸ hXi⟩
  · rintro ⟨hδ, hZ⟩
    exact ⟨kthOrderStat_eq_of_rankIndicator_eq_one hk₁ hkm hδ ▸ hZ, hδ⟩

/-- Conditional survival representation: for `1 ≤ k ≤ m` and independent coordinates `X`,
`survivalFun (reweightedMeasure P X k i) z` is the conditional probability that
`z < kthOrderStat X k ω` given `rankIndicator X k i ω = 1`. -/
theorem survivalFun_reweightedMeasure_eq_cond {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    {k : ℕ} (hk₁ : 1 ≤ k) (hkm : k ≤ m) (i : Fin m)
    (hpos : 0 < ∫ ω, rankWeight P X k i (X i ω) ∂P) (z : ℝ) :
    survivalFun (reweightedMeasure P X k i) z =
      (ProbabilityTheory.cond P {ω | rankIndicator X k i ω = 1}).real
        {ω | z < kthOrderStat X k ω} := by
  have hE1_real : P.real {ω | rankIndicator X k i ω = 1} =
      ∫ ω, rankWeight P X k i (X i ω) ∂P :=
    (integral_rankWeight_eq_measureReal hmeas hindep k i).symm
  have hE1_ne_zero : P {ω | rankIndicator X k i ω = 1} ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hE1_real
    linarith
  have instCond : IsProbabilityMeasure
      (ProbabilityTheory.cond P {ω | rankIndicator X k i ω = 1}) :=
    cond_isProbabilityMeasure hE1_ne_zero
  rw [reweightedMeasure_eq_map_cond hmeas hindep hk₁ hkm i hpos,
    survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply (measurable_kthOrderStat hmeas k) measurableSet_Ioi]
  rfl

/-- General reweighted-survival characterization of independence between the `k`-th order statistic
and its `i`-th rank indicator: for independent `P`-a.e. nonnegative random variables `X`,
`survivalFun (reweightedMeasure P X k i)` agrees with `survivalFun (P.map (kthOrderStat X k))` on
`[0, ∞)` if and only if `kthOrderStat X k` and `rankIndicator X k i` are independent under `P`. -/
theorem survivalFun_reweightedMeasure_eq_iff_indepFun
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    (hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω) {k : ℕ} (hk₁ : 1 ≤ k) (hkm : k ≤ m) (i : Fin m)
    (hpos : 0 < ∫ ω, rankWeight P X k i (X i ω) ∂P) :
    (∀ z ≥ 0, survivalFun (reweightedMeasure P X k i) z =
        survivalFun (P.map (kthOrderStat X k)) z) ↔
      IndepFun (kthOrderStat X k) (rankIndicator X k i) P := by
  have instRew : IsProbabilityMeasure (reweightedMeasure P X k i) :=
    isProbabilityMeasure_reweightedMeasure hmeas k i hpos
  let E₁ : Set Ω := {ω | rankIndicator X k i ω = 1}
  have hE1_meas : MeasurableSet E₁ := measurableSet_rankIndicator_eq_one hmeas k i
  have hE1_real : P.real E₁ = ∫ ω, rankWeight P X k i (X i ω) ∂P :=
    (integral_rankWeight_eq_measureReal hmeas hindep k i).symm
  have hE1_ne_zero : P E₁ ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hE1_real
    linarith
  have instCond : IsProbabilityMeasure (ProbabilityTheory.cond P E₁) :=
    cond_isProbabilityMeasure hE1_ne_zero
  have hZ_meas : Measurable (kthOrderStat X k) := measurable_kthOrderStat hmeas k
  constructor
  · intro hS
    have hall : ∀ z : ℝ, survivalFun (reweightedMeasure P X k i) z =
        survivalFun (P.map (kthOrderStat X k)) z := fun z ↦ by
      rcases le_or_gt 0 z with hz | hz
      · exact hS z hz
      · have hsub : Set.Iic z ⊆ Set.Iio (0 : ℝ) := fun y hy ↦ hy.trans_lt hz
        have h1 : survivalFun (reweightedMeasure P X k i) z = 1 :=
          survivalFun_eq_one_of_measure_Iic_eq_zero
            (measure_mono_null hsub (reweightedMeasure_Iio_zero (hmeas i) (hnonneg i) k))
        have h2 : survivalFun (P.map (kthOrderStat X k)) z = 1 :=
          survivalFun_eq_one_of_measure_Iic_eq_zero
            (measure_mono_null hsub (map_kthOrderStat_Iio_zero hmeas hnonneg k))
        rw [h1, h2]
    have hmap_eq : (ProbabilityTheory.cond P E₁).map (kthOrderStat X k) =
        P.map (kthOrderStat X k) := by
      rw [← reweightedMeasure_eq_map_cond hmeas hindep hk₁ hkm i hpos]
      exact (survivalFun_eq_iff _ _).mp hall
    have hinter_E1 : ∀ {A : Set ℝ}, MeasurableSet A →
        P (kthOrderStat X k ⁻¹' A ∩ E₁) = P (kthOrderStat X k ⁻¹' A) * P E₁ := by
      intro A hA
      have happ := Measure.ext_iff.mp hmap_eq A hA
      rw [Measure.map_apply hZ_meas hA, Measure.map_apply hZ_meas hA,
        cond_apply hE1_meas, Set.inter_comm] at happ
      calc P (kthOrderStat X k ⁻¹' A ∩ E₁)
          = P E₁ * ((P E₁)⁻¹ * P (kthOrderStat X k ⁻¹' A ∩ E₁)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hE1_ne_zero (measure_ne_top P E₁), one_mul]
        _ = P E₁ * P (kthOrderStat X k ⁻¹' A) := by rw [happ]
        _ = P (kthOrderStat X k ⁻¹' A) * P E₁ := mul_comm _ _
    have hinter_E1c : ∀ {A : Set ℝ}, MeasurableSet A →
        P (kthOrderStat X k ⁻¹' A ∩ E₁ᶜ) = P (kthOrderStat X k ⁻¹' A) * P E₁ᶜ := by
      intro A hA
      have hfin : P (kthOrderStat X k ⁻¹' A) * P E₁ ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
      apply (ENNReal.add_left_inj hfin).mp
      have hunion : P (kthOrderStat X k ⁻¹' A ∩ E₁) + P (kthOrderStat X k ⁻¹' A \ E₁) =
          P (kthOrderStat X k ⁻¹' A) :=
        measure_inter_add_sdiff (kthOrderStat X k ⁻¹' A) hE1_meas
      have hprob_sum : P E₁ + P E₁ᶜ = 1 := by
        rw [measure_add_measure_compl hE1_meas, measure_univ]
      calc P (kthOrderStat X k ⁻¹' A ∩ E₁ᶜ) + P (kthOrderStat X k ⁻¹' A) * P E₁
          = P (kthOrderStat X k ⁻¹' A ∩ E₁) + P (kthOrderStat X k ⁻¹' A \ E₁) := by
            rw [hinter_E1 hA, add_comm]; rfl
        _ = P (kthOrderStat X k ⁻¹' A) * 1 := by rw [hunion, mul_one]
        _ = P (kthOrderStat X k ⁻¹' A) * (P E₁ᶜ + P E₁) := by rw [add_comm (P E₁ᶜ), hprob_sum]
        _ = P (kthOrderStat X k ⁻¹' A) * P E₁ᶜ + P (kthOrderStat X k ⁻¹' A) * P E₁ := mul_add _ _ _
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    by_cases h1 : (1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B
    · have hB_eq : rankIndicator X k i ⁻¹' B = Set.univ := by
        ext ω
        rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> simp [h, h1, h0]
      rw [hB_eq, Set.inter_univ, measure_univ, mul_one]
    · have hB_eq : rankIndicator X k i ⁻¹' B = E₁ := by
        ext ω
        rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> simp [E₁, h, h1, h0]
      rw [hB_eq]
      exact hinter_E1 hA
    · have hB_eq : rankIndicator X k i ⁻¹' B = E₁ᶜ := by
        ext ω
        rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> simp [E₁, h, h1, h0]
      rw [hB_eq]
      exact hinter_E1c hA
    · have hB_eq : rankIndicator X k i ⁻¹' B = ∅ := by
        ext ω
        rcases rankIndicator_eq_one_or_zero X k i ω with h | h <;> simp [h, h1, h0]
      rw [hB_eq, Set.inter_empty, measure_empty, mul_zero]
  · intro hInd z _
    rw [survivalFun_reweightedMeasure_eq_cond hmeas hindep hk₁ hkm i hpos z,
      survivalFun_eq_measureReal_Ioi, map_measureReal_apply hZ_meas measurableSet_Ioi]
    have hE1_pre : E₁ = rankIndicator X k i ⁻¹' {(1 : ℝ)} := rfl
    have hZ_pre : {ω | z < kthOrderStat X k ω} = kthOrderStat X k ⁻¹' Set.Ioi z := rfl
    rw [measureReal_def, cond_apply hE1_meas, hE1_pre, hZ_pre, Set.inter_comm,
      hInd.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi (measurableSet_singleton 1),
      ← hE1_pre, mul_comm (P E₁)⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel hE1_ne_zero (measure_ne_top P E₁), mul_one, ← measureReal_def]

end ReweightedMeasure

/-! ### Explicit survival-function and rank-weight representations -/

section ExplicitRepresentations

/-- For a measurable real random variable `Y`, `survivalFun (P.map Y)` approaches
`P.real {ω | x ≤ Y ω}` strictly from the left at every threshold `x : ℝ`. -/
theorem tendsto_survivalFun_map_nhdsLT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    Tendsto (survivalFun (P.map Y)) (𝓝[<] x) (𝓝 (P.real {ω | x ≤ Y ω})) := by
  have ht := tendsto_survivalFun_nhdsLT (P.map Y) x
  rwa [map_measureReal_apply hY measurableSet_Ici] at ht

/-- Left limit of the marginal survival function: `leftLim (survivalFun (P.map Y)) x` equals
`P.real {ω | x ≤ Y ω}` at every `x : ℝ`. -/
theorem leftLim_survivalFun_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    leftLim (survivalFun (P.map Y)) x = P.real {ω | x ≤ Y ω} :=
  leftLim_eq_of_tendsto (tendsto_survivalFun_map_nhdsLT hY x)

/-- For an atomless real probability measure `μ`, the left limit `leftLim (survivalFun μ) x`
agrees with `survivalFun μ x` everywhere. -/
theorem leftLim_survivalFun_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) :
    leftLim (survivalFun μ) x = survivalFun μ x := by
  have hsing := measureReal_singleton_eq_sub_survivalFun μ x
  rw [measureReal_def, measure_singleton, ENNReal.toReal_zero, ← leftLim_survivalFun μ x] at hsing
  linarith

private lemma one_sub_leftLim_survivalFun_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    1 - leftLim (survivalFun (P.map Y)) x = P.real {ω | Y ω < x} := by
  rw [leftLim_survivalFun_map_eq hY x,
    ← probReal_compl_eq_one_sub (measurableSet_le measurable_const hY)]
  congr 1
  ext ω
  simp [not_le]

private lemma leftLim_sub_survivalFun_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    leftLim (survivalFun (P.map Y)) x - survivalFun (P.map Y) x = P.real {ω | Y ω = x} := by
  rw [leftLim_survivalFun (P.map Y) x, ← measureReal_singleton_eq_sub_survivalFun (P.map Y) x,
    map_measureReal_apply hY (measurableSet_singleton x)]
  rfl

private lemma survivalFun_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    survivalFun (P.map Y) x = P.real {ω | x < Y ω} := by
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply hY measurableSet_Ioi]
  rfl

private lemma disjoint_cell_eq_biInter {m : ℕ} {Ω : Type*} (X : Fin m → Ω → ℝ)
    (I A B : Finset (Fin m)) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hsubA : A ⊆ I) (hsubB : B ⊆ I) (hdisj : Disjoint A B) (x : ℝ) :
    {ω | (I.filter fun j ↦ X j ω < x) = A ∧ (I.filter fun j ↦ X j ω = x) = B} =
      ⋂ j ∈ I, X j ⁻¹' (if j ∈ A then Set.Iio x else if j ∈ B then {x} else Set.Ioi x) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.ext_iff,
    Finset.mem_filter]
  constructor
  · rintro ⟨hL, hE⟩ j hjI
    by_cases hj1 : j ∈ A
    · rw [ite_eq_left hj1]; exact ((hL j).mpr hj1).2
    · rw [ite_eq_right hj1]
      by_cases hj2 : j ∈ B
      · rw [ite_eq_left hj2]; exact ((hE j).mpr hj2).2
      · rw [ite_eq_right hj2, Set.mem_Ioi]
        have hnotlt : ¬ X j ω < x := fun hlt ↦ hj1 ((hL j).mp ⟨hjI, hlt⟩)
        have hne : X j ω ≠ x := fun heq ↦ hj2 ((hE j).mp ⟨hjI, heq⟩)
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
  · intro h
    refine ⟨fun j ↦ ⟨fun ⟨hjI, hlt⟩ ↦ ?_, fun hj1 ↦ ⟨hsubA hj1, ?_⟩⟩,
      fun j ↦ ⟨fun ⟨hjI, heq⟩ ↦ ?_, fun hj2 ↦ ⟨hsubB hj2, ?_⟩⟩⟩
    · specialize h j hjI
      by_cases hj1 : j ∈ A
      · exact hj1
      · rw [ite_eq_right hj1] at h
        by_cases hj2 : j ∈ B
        · rw [ite_eq_left hj2, Set.mem_singleton_iff] at h
          exact absurd (h ▸ hlt) (lt_irrefl x)
        · rw [ite_eq_right hj2, Set.mem_Ioi] at h
          exact absurd (hlt.trans h) (lt_irrefl _)
    · have hj := h j (hsubA hj1); rwa [ite_eq_left hj1] at hj
    · specialize h j hjI
      by_cases hj1 : j ∈ A
      · rw [ite_eq_left hj1, Set.mem_Iio] at h; exact absurd (heq ▸ h) (lt_irrefl x)
      · rw [ite_eq_right hj1] at h
        by_cases hj2 : j ∈ B
        · exact hj2
        · rw [ite_eq_right hj2, Set.mem_Ioi] at h; exact absurd (heq ▸ h) (lt_irrefl x)
    · have hj := h j (hsubB hj2)
      rwa [ite_eq_right (Finset.disjoint_right.mp hdisj hj2), ite_eq_left hj2] at hj

/-- Explicit combinatorial expansion of `rankWeight P X k i x` over disjoint pairs `(L, E)` of
strict-lower and tie subsets of `Finset.univ.erase i` satisfying `L.card < k ≤ L.card + E.card + 1`,
expressed via `survivalFun` and `leftLim (survivalFun ·)`. -/
theorem rankWeight_eq_sum_disjoint
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    (k : ℕ) (i : Fin m) (x : ℝ) :
    rankWeight P X k i x =
      ∑ p ∈ ((Finset.univ.erase i).powerset ×ˢ (Finset.univ.erase i).powerset).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ p.1.card < k ∧ k ≤ p.1.card + p.2.card + 1),
        (∏ j ∈ p.1, (1 - leftLim (survivalFun (P.map (X j))) x)) *
          (∏ j ∈ p.2, (leftLim (survivalFun (P.map (X j))) x -
            survivalFun (P.map (X j)) x)) *
          (∏ l ∈ (Finset.univ.erase i) \ (p.1 ∪ p.2), survivalFun (P.map (X l)) x) := by
  classical
  let I : Finset (Fin m) := Finset.univ.erase i
  let ℱ := (I.powerset ×ˢ I.powerset).filter
    fun p ↦ Disjoint p.1 p.2 ∧ p.1.card < k ∧ k ≤ p.1.card + p.2.card + 1
  let Lset : Ω → Finset (Fin m) := fun ω ↦ I.filter fun j ↦ X j ω < x
  let Eset : Ω → Finset (Fin m) := fun ω ↦ I.filter fun j ↦ X j ω = x
  let cell : Finset (Fin m) × Finset (Fin m) → Set Ω :=
    fun p ↦ {ω | Lset ω = p.1 ∧ Eset ω = p.2}
  have hcell_eq : ∀ p ∈ ℱ, cell p =
      ⋂ j ∈ I, X j ⁻¹' (if j ∈ p.1 then Set.Iio x else if j ∈ p.2 then {x} else Set.Ioi x) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hdisj, _, _⟩
    rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
    exact disjoint_cell_eq_biInter X I p.1 p.2
      (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2) hdisj x
  have hcell_meas : ∀ p ∈ ℱ, MeasurableSet (cell p) := fun p hp ↦ by
    rw [hcell_eq p hp]
    refine MeasurableSet.biInter I.countable_toSet fun j _ ↦ ?_
    split_ifs
    · exact hmeas j measurableSet_Iio
    · exact hmeas j (measurableSet_singleton x)
    · exact hmeas j measurableSet_Ioi
  have hdisj_cells : (ℱ : Set (Finset (Fin m) × Finset (Fin m))).PairwiseDisjoint cell := by
    intro p₁ _ p₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have hunion : {ω | (∑ j ∈ I, if X j ω < x then (1 : ℕ) else 0) < k ∧
      k ≤ 1 + ∑ j ∈ I, if X j ω ≤ x then (1 : ℕ) else 0} = ⋃ p ∈ ℱ, cell p := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cell]
    have hcardL : (∑ j ∈ I, if X j ω < x then (1 : ℕ) else 0) = (Lset ω).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    have hcardLE : (∑ j ∈ I, if X j ω ≤ x then (1 : ℕ) else 0) =
        (Lset ω).card + (Eset ω).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hun : (I.filter fun j ↦ X j ω ≤ x) = Lset ω ∪ Eset ω := by
        ext j
        simp [Lset, Eset, le_iff_lt_or_eq, and_or_left]
      have hdj : Disjoint (Lset ω) (Eset ω) :=
        Finset.disjoint_left.mpr fun j hjL hjE ↦
          ne_of_lt (Finset.mem_filter.mp hjL).2 (Finset.mem_filter.mp hjE).2
      rw [hun, Finset.card_union_of_disjoint hdj]
    rw [hcardL, hcardLE]
    constructor
    · rintro ⟨hlt, hle⟩
      refine ⟨(Lset ω, Eset ω), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,
        Finset.disjoint_left.mpr fun j hjL hjE ↦
          ne_of_lt (Finset.mem_filter.mp hjL).2 (Finset.mem_filter.mp hjE).2,
        hlt, by dsimp only; omega⟩, rfl, rfl⟩
    · rintro ⟨p, hp, hLp, hEp⟩
      rcases Finset.mem_filter.mp hp with ⟨_, _, hlt, hle⟩
      rw [hLp, hEp]
      exact ⟨hlt, by omega⟩
  rw [rankWeight_def]
  change P.real {ω | (∑ j ∈ I, if X j ω < x then (1 : ℕ) else 0) < k ∧
      k ≤ 1 + ∑ j ∈ I, if X j ω ≤ x then (1 : ℕ) else 0} = ∑ p ∈ ℱ, _
  rw [hunion, measureReal_biUnion_finset hdisj_cells hcell_meas]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hmem, hdisj, _, _⟩
  rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
  have hsub1 : p.1 ⊆ I := Finset.mem_powerset.mp hp1
  have hsub2 : p.2 ⊆ I := Finset.mem_powerset.mp hp2
  have hsubU : p.1 ∪ p.2 ⊆ I := Finset.union_subset hsub1 hsub2
  rw [hcell_eq p hp, measureReal_def,
    hindep.measure_inter_preimage_eq_mul I (fun j _ ↦ by
      split_ifs
      · exact measurableSet_Iio
      · exact measurableSet_singleton x
      · exact measurableSet_Ioi),
    ENNReal.toReal_prod]
  have hsplit1 : I = (p.1 ∪ p.2) ∪ (I \ (p.1 ∪ p.2)) :=
    (Finset.union_sdiff_of_subset hsubU).symm
  have hdisj_sdiff : Disjoint (p.1 ∪ p.2) (I \ (p.1 ∪ p.2)) :=
    Finset.disjoint_sdiff
  conv_lhs => rw [hsplit1]
  rw [Finset.prod_union hdisj_sdiff, Finset.prod_union hdisj]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun j hj1 ↦ ?_
      rw [ite_eq_left hj1, ← measureReal_def, one_sub_leftLim_survivalFun_map_eq (hmeas j) x]
      rfl
    · refine Finset.prod_congr rfl fun j hj2 ↦ ?_
      have hj1 : j ∉ p.1 := Finset.disjoint_right.mp hdisj hj2
      rw [ite_eq_right hj1, ite_eq_left hj2, ← measureReal_def,
        leftLim_sub_survivalFun_map_eq (hmeas j) x]
      rfl
  · refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hnotU : l ∉ p.1 ∪ p.2 := (Finset.mem_sdiff.mp hl).2
    have hl1 : l ∉ p.1 := fun h ↦ hnotU (Finset.mem_union_left _ h)
    have hl2 : l ∉ p.2 := fun h ↦ hnotU (Finset.mem_union_right _ h)
    rw [ite_eq_right hl1, ite_eq_right hl2, ← measureReal_def, survivalFun_map_eq (hmeas l) x]
    rfl

/-- Explicit combinatorial representation of the survival function of `kthOrderStat X k` for
`1 ≤ k ≤ m` and independent coordinates `X`, summing over exceedance subsets `B` of cardinality
`m - k + 1 ≤ r ≤ m`. -/
theorem survivalFun_map_kthOrderStat_eq_sum
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    {k : ℕ} (hk₁ : 1 ≤ k) (hkm : k ≤ m) (z : ℝ) :
    survivalFun (P.map (kthOrderStat X k)) z =
      ∑ r ∈ Finset.Icc (m - k + 1) m,
        ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (∏ i ∈ B, survivalFun (P.map (X i)) z) *
            (∏ j ∈ Finset.univ \ B, (1 - survivalFun (P.map (X j)) z)) := by
  classical
  let G : Ω → Finset (Fin m) := fun ω ↦ Finset.univ.filter fun i ↦ z < X i ω
  let cell : Finset (Fin m) → Set Ω := fun B ↦ {ω | G ω = B}
  have hcell_eq : ∀ B : Finset (Fin m),
      cell B = ⋂ i ∈ (Finset.univ : Finset (Fin m)),
        X i ⁻¹' (if i ∈ B then Set.Ioi z else Set.Iic z) := fun B ↦ by
    ext ω
    simp only [cell, G, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies,
      Set.mem_preimage, Finset.ext_iff, Finset.mem_filter, true_and]
    constructor
    · intro h i
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi]; exact (h i).mpr hi
      · rw [ite_eq_right hi, Set.mem_Iic, ← not_lt]; exact fun hlt ↦ hi ((h i).mp hlt)
    · intro h i
      specialize h i
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi] at h; exact ⟨fun _ ↦ hi, fun _ ↦ h⟩
      · rw [ite_eq_right hi, Set.mem_Iic, ← not_lt] at h
        exact ⟨fun hlt ↦ absurd hlt h, fun h' ↦ absurd h' hi⟩
  have hcell_meas : ∀ B : Finset (Fin m), MeasurableSet (cell B) := fun B ↦ by
    rw [hcell_eq B]
    refine MeasurableSet.biInter Finset.univ.countable_toSet fun i _ ↦ ?_
    split_ifs
    · exact hmeas i measurableSet_Ioi
    · exact hmeas i measurableSet_Iic
  have hcell_prob : ∀ B : Finset (Fin m), P.real (cell B) =
      (∏ i ∈ B, survivalFun (P.map (X i)) z) *
        (∏ j ∈ Finset.univ \ B, (1 - survivalFun (P.map (X j)) z)) := fun B ↦ by
    rw [hcell_eq B, measureReal_def,
      hindep.measure_inter_preimage_eq_mul Finset.univ (fun i _ ↦ by
        split_ifs
        · exact measurableSet_Ioi
        · exact measurableSet_Iic),
      ENNReal.toReal_prod]
    have hsplit : (Finset.univ : Finset (Fin m)) = B ∪ (Finset.univ \ B) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left hi, ← measureReal_def, survivalFun_map_eq (hmeas i) z]
      rfl
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjB : j ∉ B := (Finset.mem_sdiff.mp hj).2
      rw [ite_eq_right hjB, ← measureReal_def, survivalFun_def, cdf_eq_real,
        map_measureReal_apply (hmeas j) measurableSet_Iic, sub_sub_cancel]
  let ℬ := (Finset.Icc (m - k + 1) m).biUnion
    fun r ↦ (Finset.univ : Finset (Fin m)).powersetCard r
  have hdisj_biUnion : (Finset.Icc (m - k + 1) m : Set ℕ).PairwiseDisjoint
      (fun r ↦ (Finset.univ : Finset (Fin m)).powersetCard r) := fun r₁ _ r₂ _ hne ↦
    Finset.disjoint_left.mpr fun B h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hdisj_cells : (ℬ : Set (Finset (Fin m))).PairwiseDisjoint cell := fun B₁ _ B₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion : {ω | z < kthOrderStat X k ω} = ⋃ B ∈ ℬ, cell B := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_kthOrderStat_iff hk₁ hkm, Set.mem_iUnion, ℬ,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      cell]
    constructor
    · intro hle
      have hub : (G ω).card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      exact ⟨G ω, ⟨(G ω).card, ⟨hle, hub⟩, rfl⟩, rfl⟩
    · rintro ⟨B, ⟨r, ⟨hr1, _⟩, rfl⟩, rfl⟩
      exact hr1
  rw [survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply (measurable_kthOrderStat hmeas k) measurableSet_Ioi]
  change P.real {ω | z < kthOrderStat X k ω} = _
  rw [hunion, measureReal_biUnion_finset hdisj_cells (fun B _ ↦ hcell_meas B),
    Finset.sum_biUnion hdisj_biUnion]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun B _ ↦ hcell_prob B

/-- Closed product formula for the minimum rank weight `W_{1,i}(x)`: for independent coordinates
`X`, `rankWeight P X 1 i x` is the product of `leftLim (survivalFun (P.map (X j))) x` over `j ≠ i`.
-/
theorem rankWeight_one_eq_prod
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    (i : Fin m) (x : ℝ) :
    rankWeight P X 1 i x =
      ∏ j ∈ Finset.univ.erase i, leftLim (survivalFun (P.map (X j))) x := by
  have heq : {ω | (∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0) < 1 ∧
      1 ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0} =
      ⋂ j ∈ Finset.univ.erase i, X j ⁻¹' Set.Ici x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.lt_one_iff, Finset.sum_eq_zero_iff, ite_eq_right_iff,
      one_ne_zero, imp_false, not_lt, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun h j hj ↦ h.1 j hj, fun h ↦ ⟨fun j hj ↦ h j hj, by omega⟩⟩
  rw [rankWeight_def, heq, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.univ.erase i) (fun _ _ ↦ measurableSet_Ici),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, leftLim_survivalFun_map_eq (hmeas j) x]
  rfl

/-- Closed product formula for the maximum rank weight `W_{m,i}(x)`: for independent coordinates
`X`, `rankWeight P X m i x` is the product of `1 - survivalFun (P.map (X j)) x` over `j ≠ i`. -/
theorem rankWeight_last_eq_prod
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    (i : Fin m) (x : ℝ) :
    rankWeight P X m i x =
      ∏ j ∈ Finset.univ.erase i, (1 - survivalFun (P.map (X j)) x) := by
  have heq : {ω | (∑ j ∈ Finset.univ.erase i, if X j ω < x then (1 : ℕ) else 0) < m ∧
      m ≤ 1 + ∑ j ∈ Finset.univ.erase i, if X j ω ≤ x then (1 : ℕ) else 0} =
      ⋂ j ∈ Finset.univ.erase i, X j ⁻¹' Set.Iic x := by
    ext ω
    simp only [Set.mem_ofPred_eq, erase_last_rank_iff (fun j ↦ X j ω) i x,
      Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_preimage, Set.mem_Iic]
  rw [rankWeight_def, heq, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.univ.erase i) (fun _ _ ↦ measurableSet_Iic),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, survivalFun_def, cdf_eq_real,
    map_measureReal_apply (hmeas j) measurableSet_Iic, sub_sub_cancel]

/-- Product survival law of the minimum order statistic (`k = 1`, `1 ≤ m`):
`survivalFun (P.map (kthOrderStat X 1)) z = ∏ j, survivalFun (P.map (X j)) z`. -/
theorem survivalFun_map_firstOrderStat_eq_prod
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    (hm : 1 ≤ m) (z : ℝ) :
    survivalFun (P.map (kthOrderStat X 1)) z = ∏ j : Fin m, survivalFun (P.map (X j)) z := by
  have hne : NeZero m := ⟨by omega⟩
  have hnonempty : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hfun : kthOrderStat X 1 = fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ X j ω := by
    ext ω; exact kthOrderStat_one_eq_inf' X ω
  rw [hfun]
  exact survivalFun_min_indep hindep (fun j ↦ hasLaw_map (hmeas j).aemeasurable) z

/-- Survival law of the maximum order statistic (`k = m`, `1 ≤ m`):
`survivalFun (P.map (kthOrderStat X m)) z = 1 - ∏ j, (1 - survivalFun (P.map (X j)) z)`. -/
theorem survivalFun_map_lastOrderStat_eq_one_sub_prod
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → ℝ} (hmeas : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    (hm : 1 ≤ m) (z : ℝ) :
    survivalFun (P.map (kthOrderStat X m)) z =
      1 - ∏ j : Fin m, (1 - survivalFun (P.map (X j)) z) := by
  have hne : NeZero m := ⟨by omega⟩
  have hnonempty : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hfun : kthOrderStat X m = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ X j ω := by
    ext ω; exact kthOrderStat_self_eq_sup' X ω
  rw [hfun, survivalFun_def,
    TauCeti.Probability.cdf_max_indep hindep (fun j ↦ hasLaw_map (hmeas j).aemeasurable) z]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [survivalFun_def, sub_sub_cancel]

end ExplicitRepresentations

/-! ### Intended-domain verification on independent exponential coordinates -/

section ExponentialSanityCheck

/-- Concrete intended-domain verification on two independent unit-rate exponential coordinates
`P = Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)`: all hypotheses of
`survivalFun_reweightedMeasure_eq_iff_indepFun` hold simultaneously, the expected rank weight is
`1 / 2 > 0`, the reweighted and marginal survival functions agree (`exp (-2 * z)` on `[0, ∞)`),
and `kthOrderStat X 1` is independent of `rankIndicator X 1 0`. -/
theorem indepFun_kthOrderStat_rankIndicator_expMeasure :
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
    (∫ ω, rankWeight P X 1 0 (X 0 ω) ∂P = 1 / 2) ∧
      (∀ z ≥ 0, survivalFun (reweightedMeasure P X 1 0) z =
        survivalFun (P.map (kthOrderStat X 1)) z) ∧
      IndepFun (kthOrderStat X 1) (rankIndicator X 1 0) P := by
  intro P X
  have instExp1 : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have instExp2 : IsProbabilityMeasure (expMeasure 2) :=
    isProbabilityMeasure_expMeasure zero_lt_two
  have instP : IsProbabilityMeasure P := inferInstance
  have hmeas : ∀ j : Fin 2, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmap : ∀ j : Fin 2, P.map (X j) = expMeasure 1 :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 1) j).map_eq
  have hnonneg : ∀ j : Fin 2, ∀ᵐ ω ∂P, 0 ≤ X j ω := fun j ↦ by
    have hae : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
    exact ae_of_ae_map (hmeas j).aemeasurable (by rwa [hmap j])
  have hW : ∀ x : ℝ, 0 ≤ x → rankWeight P X 1 0 x = Real.exp (-x) := fun x hx ↦ by
    rw [rankWeight_one_eq_prod hmeas hindep 0 x]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.prod_singleton, hmap 1, leftLim_survivalFun_of_noAtoms (expMeasure 1) x,
      survivalFun_expMeasure_of_nonneg zero_lt_one hx]
    ring_nf
  have hexp_int : ∫ ω, rankWeight P X 1 0 (X 0 ω) ∂P = 1 / 2 := by
    rw [← integral_map (hmeas 0).aemeasurable
        (measurable_rankWeight hmeas 1 0).aestronglyMeasurable,
      hmap 0, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), (1 * Real.exp (-(1 * x))) • rankWeight P X 1 0 x =
        (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), (2 * Real.exp (-(2 * x))) • (1 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [hW x (Set.mem_Ioi.mp hx).le, smul_eq_mul, smul_eq_mul, mul_one, one_mul, ← Real.exp_add]
      have hexp : -(1 * x) + -x = -(2 * x) := by ring
      rw [hexp]
      ring
    rw [hcongr, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_two,
      integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
  have hpos : 0 < ∫ ω, rankWeight P X 1 0 (X 0 ω) ∂P := by linarith
  have hsurv : ∀ z ≥ 0, survivalFun (reweightedMeasure P X 1 0) z =
      survivalFun (P.map (kthOrderStat X 1)) z := by
    intro z hz
    have instRew : IsProbabilityMeasure (reweightedMeasure P X 1 0) :=
      isProbabilityMeasure_reweightedMeasure hmeas 1 0 hpos
    rw [survivalFun_eq_measureReal_Ioi (reweightedMeasure P X 1 0) z,
      reweightedMeasure_real_apply hmeas 1 0 hpos measurableSet_Ioi, hexp_int]
    have hnum : ∫ ω, rankWeight P X 1 0 (X 0 ω) * (Set.Ioi z).indicator 1 (X 0 ω) ∂P =
        (1 / 2 : ℝ) * Real.exp (-2 * z) := by
      have hm_prod : Measurable fun x : ℝ ↦ rankWeight P X 1 0 x * (Set.Ioi z).indicator 1 x :=
        (measurable_rankWeight hmeas 1 0).mul (measurable_const.indicator measurableSet_Ioi)
      rw [← integral_map (hmeas 0).aemeasurable hm_prod.aestronglyMeasurable, hmap 0,
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
      have hcongr : ∫ x in Set.Ioi (0 : ℝ),
          (1 * Real.exp (-(1 * x))) • (rankWeight P X 1 0 x * (Set.Ioi z).indicator 1 x) =
          (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ),
            (2 * Real.exp (-(2 * x))) • ((Set.Ioi z).indicator (1 : ℝ → ℝ) x) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [hW x (Set.mem_Ioi.mp hx).le, smul_eq_mul, smul_eq_mul, one_mul, ← mul_assoc,
          ← Real.exp_add]
        have hexp : -(1 * x) + -x = -(2 * x) := by ring
        rw [hexp]
        ring
      rw [hcongr, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_two,
        integral_indicator_one measurableSet_Ioi, ← survivalFun_eq_measureReal_Ioi (expMeasure 2) z,
        survivalFun_expMeasure_of_nonneg zero_lt_two hz]
    rw [hnum, survivalFun_map_firstOrderStat_eq_prod hmeas hindep (by norm_num) z,
      Fin.prod_univ_two, hmap 0, hmap 1, survivalFun_expMeasure_of_nonneg zero_lt_one hz,
      ← Real.exp_add]
    have hexp2 : -1 * z + -1 * z = -2 * z := by ring
    rw [hexp2]
    ring
  exact ⟨hexp_int, hsurv,
    (survivalFun_reweightedMeasure_eq_iff_indepFun hmeas hindep hnonneg le_rfl (by norm_num) 0
      hpos).mp hsurv⟩

end ExponentialSanityCheck

end Papers.arxiv_2608_05428
