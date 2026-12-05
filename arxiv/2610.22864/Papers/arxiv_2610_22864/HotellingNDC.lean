module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiao Liu, Lijian Lu, Mingzheng Wang, "The
   Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization",
   arXiv:2610.22864 (v1), https://arxiv.org/abs/2610.22864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hotelling Microfoundation and No-Data-Collection Benchmark

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Hotelling product-market microfoundation, Pareto-improvement relation on stakeholder payoffs, and
No Data Collection (NDC) uniform-pricing benchmark from Hexiao Liu, Lijian Lu, and Mingzheng Wang,
*The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization*
(`arXiv:2610.22864v1`).

## Main declarations

- `Papers.arxiv_2610_22864.HotellingMarket`, `Papers.arxiv_2610_22864.ContractMarket`,
  `Papers.arxiv_2610_22864.benchmarkMarket`, `Papers.arxiv_2610_22864.fig3Market`,
  `Papers.arxiv_2610_22864.highValMarket`: market structures and concrete scenario instances.
- `Papers.arxiv_2610_22864.ParetoImproves`: strict-for-some, weak-for-all Pareto dominance across
  stakeholder payoff vectors.
- `Papers.arxiv_2610_22864.purchaseUtil1`, `Papers.arxiv_2610_22864.purchaseUtil2`,
  `Papers.arxiv_2610_22864.exAnteUtil1`, `Papers.arxiv_2610_22864.exAnteUtil2`: consumer
  utilities.
- `Papers.arxiv_2610_22864.ndcBuyerSet1`, `Papers.arxiv_2610_22864.ndcBuyerSet2`,
  `Papers.arxiv_2610_22864.ndcDemand1`, `Papers.arxiv_2610_22864.ndcDemand2`,
  `Papers.arxiv_2610_22864.ndcDemand1_eq_volume`,
  `Papers.arxiv_2610_22864.ndcDemand2_eq_volume`, `Papers.arxiv_2610_22864.ndcRevenue1`,
  `Papers.arxiv_2610_22864.ndcRevenue2`, `Papers.arxiv_2610_22864.IsNDCEquilibrium`: NDC
  demand, Lebesgue measure identities, revenue, and Nash equilibrium via
  `GameTheory.IsNashEquilibriumOn`.
- `Papers.arxiv_2610_22864.pNDC`, `Papers.arxiv_2610_22864.rNDC`,
  `Papers.arxiv_2610_22864.piNDC`, `Papers.arxiv_2610_22864.platformProfitNDC`,
  `Papers.arxiv_2610_22864.coverageNDC`, `Papers.arxiv_2610_22864.csNDC`,
  `Papers.arxiv_2610_22864.swNDC`, `Papers.arxiv_2610_22864.prop_ndc_benchmark`: NDC
  equilibrium prices, revenues, profits, coverage, welfare integrals, uniqueness, and regime
  closed forms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Section 2.2: `HotellingMarket`, `ContractMarket`, `purchaseUtil1`,
  `purchaseUtil2`, `exAnteUtil1`, `exAnteUtil2`.
- Section 3.1: `ndcBuyerSet1`, `ndcBuyerSet2`, `ndcDemand1`, `ndcDemand2`,
  `ndcDemand1_eq_volume`, `ndcDemand2_eq_volume`, `ndcRevenue1`, `ndcRevenue2`, `IsNDCEquilibrium`.
- Section 3.1 & Appendix EC.3: `pNDC`,
  `rNDC`, `piNDC`, `platformProfitNDC`, `coverageNDC`, `csNDC`, `swNDC`, `ndc_all_consumers_enter`,
  `isNDCEquilibrium_pNDC`, `eq_pNDC_of_isNDCEquilibrium_symm`, `rNDC_eq_ndcRevenue1`,
  `rNDC_eq_ndcRevenue2`, `coverageNDC_eq_demand_sum`, `csNDC_eq_integral`,
  `swNDC_eq_cs_add_revenue`, `swNDC_eq_cs_add_profits`, `rNDC_pos`, `prop_ndc_benchmark`,
  `ContractMarket.prop_ndc_benchmark`.
- Section 3.3 and Section 4.4: `fig3Market`, `benchmarkMarket`,
  `highValMarket`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

section HotellingPrimitives

/-- Hotelling product-market primitives with unit mismatch cost (`t = 1`), strictly positive
consumer product valuation `v`, and strictly positive consumer privacy cost `c`. -/
@[ext]
structure HotellingMarket where
  /-- Common consumer valuation `v > 0` for either seller's product. -/
  v : ℝ
  /-- Baseline consumer privacy cost `c > 0` incurred when personal data becomes usable. -/
  c : ℝ
  /-- Positivity of consumer valuation. -/
  hv : 0 < v
  /-- Positivity of consumer privacy cost. -/
  hc : 0 < c

/-- Hotelling market augmented with the platform's exogenous commission rate `γ ∈ [0, 1)`
on gross product sales. -/
@[ext]
structure ContractMarket extends HotellingMarket where
  /-- Exogenous platform commission rate `γ ∈ [0, 1)` on gross sales revenue. -/
  γ : ℝ
  /-- Nonnegativity of the platform commission rate. -/
  hγ0 : 0 ≤ γ
  /-- Strict upper bound `γ < 1` leaving sellers a positive revenue share. -/
  hγ1 : γ < 1

/-- Nonnegativity of consumer valuation in a `HotellingMarket`. -/
theorem HotellingMarket.v_nonneg (m : HotellingMarket) : 0 ≤ m.v := m.hv.le

/-- Nonnegativity of consumer privacy cost in a `HotellingMarket`. -/
theorem HotellingMarket.c_nonneg (m : HotellingMarket) : 0 ≤ m.c := m.hc.le

/-- Positivity of the seller's retained revenue share `1 - γ` in a `ContractMarket`. -/
theorem ContractMarket.one_sub_γ_pos (m : ContractMarket) : 0 < 1 - m.γ := sub_pos.mpr m.hγ1

/-- Pareto improvement relation across a finite stakeholder family: every stakeholder is weakly
better off and at least one stakeholder is strictly better off. -/
def ParetoImproves {ι : Type*} (u v : ι → ℝ) : Prop :=
  (∀ i, v i ≤ u i) ∧ ∃ i, v i < u i

@[simp]
theorem paretoImproves_iff {ι : Type*} {u v : ι → ℝ} :
    ParetoImproves u v ↔ (∀ i, v i ≤ u i) ∧ ∃ i, v i < u i := by rfl

/-- Baseline numerical scenario market (`v = 0.73`, `c = 0.08`, `γ = 0.15`). -/
noncomputable def benchmarkMarket : ContractMarket :=
  ⟨⟨73 / 100, 8 / 100, by norm_num, by norm_num⟩, 15 / 100, by norm_num, by norm_num⟩

@[simp] theorem benchmarkMarket_v : benchmarkMarket.v = 73 / 100 := by rfl
@[simp] theorem benchmarkMarket_c : benchmarkMarket.c = 8 / 100 := by rfl
@[simp] theorem benchmarkMarket_γ : benchmarkMarket.γ = 15 / 100 := by rfl

/-- Illustrative market parameters (`v = 0.8`, `c = 0.06`, `γ = 0.15`). -/
noncomputable def fig3Market : ContractMarket :=
  ⟨⟨4 / 5, 3 / 50, by norm_num, by norm_num⟩, 15 / 100, by norm_num, by norm_num⟩

@[simp] theorem fig3Market_v : fig3Market.v = 4 / 5 := by rfl
@[simp] theorem fig3Market_c : fig3Market.c = 3 / 50 := by rfl
@[simp] theorem fig3Market_γ : fig3Market.γ = 15 / 100 := by rfl

/-- High-valuation market instance (`v = 2`, `c = 1.2`, `γ = 0.15`). -/
noncomputable def highValMarket : ContractMarket :=
  ⟨⟨2, 6 / 5, by norm_num, by norm_num⟩, 15 / 100, by norm_num, by norm_num⟩

@[simp] theorem highValMarket_v : highValMarket.v = 2 := by rfl
@[simp] theorem highValMarket_c : highValMarket.c = 6 / 5 := by rfl
@[simp] theorem highValMarket_γ : highValMarket.γ = 15 / 100 := by rfl

/-- Consumer `x`'s net purchase utility `v - p₁ - x` from seller 1 (at `0`) with `t = 1`. -/
def purchaseUtil1 (v x p₁ : ℝ) : ℝ := v - p₁ - x

/-- Definitional equality for `purchaseUtil1`. -/
theorem purchaseUtil1_def (v x p₁ : ℝ) : purchaseUtil1 v x p₁ = v - p₁ - x := by rfl

/-- Consumer `x`'s net purchase utility `v - p₂ - (1 - x)` from seller 2 (at `1`) with `t = 1`. -/
def purchaseUtil2 (v x p₂ : ℝ) : ℝ := v - p₂ - (1 - x)

/-- Definitional equality for `purchaseUtil2`. -/
theorem purchaseUtil2_def (v x p₂ : ℝ) : purchaseUtil2 v x p₂ = v - p₂ - (1 - x) := by rfl

/-- Reflection symmetry between `purchaseUtil2` and `purchaseUtil1`. -/
@[simp] theorem purchaseUtil2_one_sub (v x p : ℝ) :
    purchaseUtil2 v (1 - x) p = purchaseUtil1 v x p := by
  simp [purchaseUtil1_def, purchaseUtil2_def]

/-- Utility difference `U₁(x) - U₂(x) = 1 + p₂ - p₁ - 2x` between seller 1 and seller 2. -/
theorem purchaseUtil1_sub_purchaseUtil2 (v x p₁ p₂ : ℝ) :
    purchaseUtil1 v x p₁ - purchaseUtil2 v x p₂ = 1 + p₂ - p₁ - 2 * x := by
  rw [purchaseUtil1_def, purchaseUtil2_def]; ring

/-- Consumer `x`'s ex-ante net utility `v - p₁ - x - c * δ(x)` from seller 1. -/
def exAnteUtil1 (v c x p₁ : ℝ) (disclosed : Bool) : ℝ :=
  purchaseUtil1 v x p₁ - if disclosed then c else 0

/-- Definitional equality for `exAnteUtil1`. -/
theorem exAnteUtil1_def (v c x p₁ : ℝ) (disclosed : Bool) :
    exAnteUtil1 v c x p₁ disclosed = purchaseUtil1 v x p₁ - if disclosed then c else 0 := by rfl

@[simp] theorem exAnteUtil1_false (v c x p₁ : ℝ) :
    exAnteUtil1 v c x p₁ false = purchaseUtil1 v x p₁ := by simp [exAnteUtil1_def]

@[simp] theorem exAnteUtil1_true (v c x p₁ : ℝ) :
    exAnteUtil1 v c x p₁ true = purchaseUtil1 v x p₁ - c := by simp [exAnteUtil1_def]

/-- Consumer `x`'s ex-ante net utility `v - p₂ - (1 - x) - c * δ(x)` from seller 2. -/
def exAnteUtil2 (v c x p₂ : ℝ) (disclosed : Bool) : ℝ :=
  purchaseUtil2 v x p₂ - if disclosed then c else 0

/-- Definitional equality for `exAnteUtil2`. -/
theorem exAnteUtil2_def (v c x p₂ : ℝ) (disclosed : Bool) :
    exAnteUtil2 v c x p₂ disclosed = purchaseUtil2 v x p₂ - if disclosed then c else 0 := by rfl

@[simp] theorem exAnteUtil2_false (v c x p₂ : ℝ) :
    exAnteUtil2 v c x p₂ false = purchaseUtil2 v x p₂ := by simp [exAnteUtil2_def]

@[simp] theorem exAnteUtil2_true (v c x p₂ : ℝ) :
    exAnteUtil2 v c x p₂ true = purchaseUtil2 v x p₂ - c := by simp [exAnteUtil2_def]

end HotellingPrimitives

section NDCDemandAndGame

/-- Consumer locations `x ∈ [0, 1]` buying from seller 1 under NDC (`x ≤ 1/2` on ties). -/
def ndcBuyerSet1 (v p₁ p₂ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 1 | 0 ≤ purchaseUtil1 v x p₁ ∧ (purchaseUtil2 v x p₂ < purchaseUtil1 v x p₁ ∨
    (purchaseUtil1 v x p₁ = purchaseUtil2 v x p₂ ∧ x ≤ 1 / 2))}

/-- Definitional equality for `ndcBuyerSet1`. -/
theorem ndcBuyerSet1_def (v p₁ p₂ : ℝ) : ndcBuyerSet1 v p₁ p₂ =
    {x ∈ Set.Icc 0 1 | 0 ≤ purchaseUtil1 v x p₁ ∧ (purchaseUtil2 v x p₂ < purchaseUtil1 v x p₁ ∨
      (purchaseUtil1 v x p₁ = purchaseUtil2 v x p₂ ∧ x ≤ 1 / 2))} := by rfl

@[simp] theorem mem_ndcBuyerSet1_iff (v p₁ p₂ x : ℝ) : x ∈ ndcBuyerSet1 v p₁ p₂ ↔
    x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ purchaseUtil1 v x p₁ ∧
      (purchaseUtil2 v x p₂ < purchaseUtil1 v x p₁ ∨
        (purchaseUtil1 v x p₁ = purchaseUtil2 v x p₂ ∧ x ≤ 1 / 2)) := by rfl

/-- Consumer locations `x ∈ [0, 1]` buying from seller 2 under NDC (ties broken by `1/2 < x`). -/
def ndcBuyerSet2 (v p₁ p₂ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 1 | 0 ≤ purchaseUtil2 v x p₂ ∧ (purchaseUtil1 v x p₁ < purchaseUtil2 v x p₂ ∨
    (purchaseUtil1 v x p₁ = purchaseUtil2 v x p₂ ∧ 1 / 2 < x))}

/-- Definitional equality for `ndcBuyerSet2`. -/
theorem ndcBuyerSet2_def (v p₁ p₂ : ℝ) : ndcBuyerSet2 v p₁ p₂ =
    {x ∈ Set.Icc 0 1 | 0 ≤ purchaseUtil2 v x p₂ ∧ (purchaseUtil1 v x p₁ < purchaseUtil2 v x p₂ ∨
      (purchaseUtil1 v x p₁ = purchaseUtil2 v x p₂ ∧ 1 / 2 < x))} := by rfl

@[simp] theorem mem_ndcBuyerSet2_iff (v p₁ p₂ x : ℝ) : x ∈ ndcBuyerSet2 v p₁ p₂ ↔
    x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ purchaseUtil2 v x p₂ ∧
      (purchaseUtil1 v x p₁ < purchaseUtil2 v x p₂ ∨
        (purchaseUtil1 v x p₁ = purchaseUtil2 v x p₂ ∧ 1 / 2 < x)) := by rfl

/-- Closed-form NDC demand for seller 1 given valuation `v` and uniform prices `(p₁, p₂)`. -/
noncomputable def ndcDemand1 (v p₁ p₂ : ℝ) : ℝ := max 0 (min 1 (min (v - p₁) ((1 + p₂ - p₁) / 2)))

/-- Definitional equality for `ndcDemand1`. -/
theorem ndcDemand1_def (v p₁ p₂ : ℝ) :
    ndcDemand1 v p₁ p₂ = max 0 (min 1 (min (v - p₁) ((1 + p₂ - p₁) / 2))) := by rfl

/-- Closed-form NDC demand for seller 2 given valuation `v` and uniform prices `(p₁, p₂)`. -/
noncomputable def ndcDemand2 (v p₁ p₂ : ℝ) : ℝ := ndcDemand1 v p₂ p₁

/-- Definitional equality for `ndcDemand2`. -/
theorem ndcDemand2_def (v p₁ p₂ : ℝ) : ndcDemand2 v p₁ p₂ = ndcDemand1 v p₂ p₁ := by rfl

/-- Nonnegativity of `ndcDemand1`. -/
theorem ndcDemand1_nonneg (v p₁ p₂ : ℝ) : 0 ≤ ndcDemand1 v p₁ p₂ := le_max_left 0 _

/-- Upper bound `ndcDemand1 ≤ 1`. -/
theorem ndcDemand1_le_one (v p₁ p₂ : ℝ) : ndcDemand1 v p₁ p₂ ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

/-- Nonnegativity of `ndcDemand2`. -/
theorem ndcDemand2_nonneg (v p₁ p₂ : ℝ) : 0 ≤ ndcDemand2 v p₁ p₂ := ndcDemand1_nonneg v p₂ p₁

/-- Upper bound `ndcDemand2 ≤ 1`. -/
theorem ndcDemand2_le_one (v p₁ p₂ : ℝ) : ndcDemand2 v p₁ p₂ ≤ 1 := ndcDemand1_le_one v p₂ p₁

private lemma volume_restrict_Icc_eq_of_subset {s t : Set ℝ} {a b : ℝ}
    (hs1 : s ⊆ Set.Icc 0 1) (htvol : volume t = ENNReal.ofReal (b - a))
    (hlo : t ⊆ s) (hhi : s ⊆ Set.Icc a b) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) s).toReal = max (b - a) 0 := by
  have hinter : s ∩ Set.Icc (0 : ℝ) 1 = s := Set.inter_eq_left.mpr hs1
  have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) s = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply' measurableSet_Icc, hinter]
    exact le_antisymm ((measure_mono hhi).trans Real.volume_Icc.le)
      (htvol.symm.trans_le (measure_mono hlo))
  rw [hvol, ENNReal.toReal_ofReal']

private lemma max_one_sub_max_zero (b : ℝ) :
    max (1 - max 0 (1 - b)) 0 = max 0 (min 1 b) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

/-- Lebesgue measure of seller 1's buyer set on `[0, 1]` equals `ndcDemand1`. -/
theorem ndcDemand1_eq_volume (v p₁ p₂ : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) (ndcBuyerSet1 v p₁ p₂)).toReal =
      ndcDemand1 v p₁ p₂ := by
  let u : ℝ := min 1 (min (v - p₁) ((1 + p₂ - p₁) / 2))
  have hsub1 : Set.Ico (0 : ℝ) u ⊆ ndcBuyerSet1 v p₁ p₂ := by
    intro x ⟨hx0, hxu⟩
    have hx1 : x < 1 := lt_of_lt_of_le hxu (min_le_left _ _)
    have hxb : x < min (v - p₁) ((1 + p₂ - p₁) / 2) := lt_of_lt_of_le hxu (min_le_right _ _)
    simp only [mem_ndcBuyerSet1_iff, Set.mem_Icc, purchaseUtil1_def, purchaseUtil2_def]
    exact ⟨⟨hx0, hx1.le⟩, by linarith [min_le_left (v - p₁) ((1 + p₂ - p₁) / 2)],
      Or.inl (by linarith [min_le_right (v - p₁) ((1 + p₂ - p₁) / 2)])⟩
  have hsub2 : ndcBuyerSet1 v p₁ p₂ ⊆ Set.Icc (0 : ℝ) u := by
    intro x hx
    rcases (mem_ndcBuyerSet1_iff v p₁ p₂ x).1 hx with ⟨⟨hx0, hx1⟩, hpu1, htie⟩
    simp only [purchaseUtil1_def, purchaseUtil2_def] at hpu1 htie
    refine ⟨hx0, le_min hx1 (le_min (by linarith) ?_)⟩
    rcases htie with hlt | ⟨heq, _⟩ <;> linarith
  rw [volume_restrict_Icc_eq_of_subset
    (fun x hx ↦ ((mem_ndcBuyerSet1_iff v p₁ p₂ x).1 hx).1) Real.volume_Ico hsub1 hsub2,
    sub_zero, max_comm, ndcDemand1_def]

/-- Lebesgue measure of seller 2's buyer set on `[0, 1]` equals `ndcDemand2`. -/
theorem ndcDemand2_eq_volume (v p₁ p₂ : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) (ndcBuyerSet2 v p₁ p₂)).toReal =
      ndcDemand2 v p₁ p₂ := by
  let b : ℝ := min (v - p₂) ((1 + p₁ - p₂) / 2)
  let l : ℝ := max 0 (1 - b)
  have hsub1 : Set.Ioc l 1 ⊆ ndcBuyerSet2 v p₁ p₂ := by
    intro x ⟨hlx, hx1⟩
    have hx0 : 0 ≤ x := le_trans (le_max_left 0 _) hlx.le
    have hbx : 1 - b < x := lt_of_le_of_lt (le_max_right _ _) hlx
    simp only [mem_ndcBuyerSet2_iff, Set.mem_Icc, purchaseUtil1_def, purchaseUtil2_def]
    exact ⟨⟨hx0, hx1⟩, by linarith [min_le_left (v - p₂) ((1 + p₁ - p₂) / 2)],
      Or.inl (by linarith [min_le_right (v - p₂) ((1 + p₁ - p₂) / 2)])⟩
  have hsub2 : ndcBuyerSet2 v p₁ p₂ ⊆ Set.Icc l 1 := by
    intro x hx
    rcases (mem_ndcBuyerSet2_iff v p₁ p₂ x).1 hx with ⟨⟨hx0, hx1⟩, hpu2, htie⟩
    simp only [purchaseUtil1_def, purchaseUtil2_def] at hpu2 htie
    refine ⟨max_le hx0 (sub_le_comm.mp (le_min (by linarith) ?_)), hx1⟩
    rcases htie with hlt | ⟨heq, _⟩ <;> linarith
  rw [volume_restrict_Icc_eq_of_subset
    (fun x hx ↦ ((mem_ndcBuyerSet2_iff v p₁ p₂ x).1 hx).1) Real.volume_Ioc hsub1 hsub2,
    ndcDemand2_def, ndcDemand1_def]
  exact max_one_sub_max_zero b

/-- Seller 1's gross sales revenue `p₁ * D₁(p₁, p₂)` under NDC uniform pricing. -/
noncomputable def ndcRevenue1 (v p₁ p₂ : ℝ) : ℝ := p₁ * ndcDemand1 v p₁ p₂

/-- Definitional equality for `ndcRevenue1`. -/
theorem ndcRevenue1_def (v p₁ p₂ : ℝ) : ndcRevenue1 v p₁ p₂ = p₁ * ndcDemand1 v p₁ p₂ := by rfl

@[simp] theorem ndcRevenue1_zero_left (v p₂ : ℝ) : ndcRevenue1 v 0 p₂ = 0 := by
  simp [ndcRevenue1_def]

/-- Seller 2's gross sales revenue `p₂ * D₂(p₁, p₂)` under NDC uniform pricing. -/
noncomputable def ndcRevenue2 (v p₁ p₂ : ℝ) : ℝ := p₂ * ndcDemand2 v p₁ p₂

/-- Definitional equality for `ndcRevenue2`. -/
theorem ndcRevenue2_def (v p₁ p₂ : ℝ) : ndcRevenue2 v p₁ p₂ = p₂ * ndcDemand2 v p₁ p₂ := by rfl

@[simp] theorem ndcRevenue2_zero_right (v p₁ : ℝ) : ndcRevenue2 v p₁ 0 = 0 := by
  simp [ndcRevenue2_def]

/-- Symmetry between seller 2's and seller 1's NDC gross revenue functions. -/
theorem ndcRevenue2_eq_ndcRevenue1 (v p₁ p₂ : ℝ) :
    ndcRevenue2 v p₁ p₂ = ndcRevenue1 v p₂ p₁ := by
  rw [ndcRevenue2_def, ndcDemand2_def, ndcRevenue1_def]

/-- Pure-strategy Nash equilibrium predicate for the two-seller NDC uniform-pricing game. -/
def IsNDCEquilibrium (v p₁ p₂ : ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
    (fun i p ↦ if i = 0 then ndcRevenue1 v (p 0) (p 1) else ndcRevenue2 v (p 0) (p 1)) ![p₁, p₂]

/-- Definitional equality for `IsNDCEquilibrium`. -/
theorem isNDCEquilibrium_def (v p₁ p₂ : ℝ) :
    IsNDCEquilibrium v p₁ p₂ = GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
      (fun i p ↦ if i = 0 then ndcRevenue1 v (p 0) (p 1) else ndcRevenue2 v (p 0) (p 1))
      ![p₁, p₂] := by rfl

/-- Unilateral best-response characterization of `IsNDCEquilibrium`. -/
theorem isNDCEquilibrium_iff (v p₁ p₂ : ℝ) :
    IsNDCEquilibrium v p₁ p₂ ↔ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧
      (∀ y : ℝ, 0 ≤ y → ndcRevenue1 v y p₂ ≤ ndcRevenue1 v p₁ p₂) ∧
      (∀ y : ℝ, 0 ≤ y → ndcRevenue2 v p₁ y ≤ ndcRevenue2 v p₁ p₂) := by
  rw [isNDCEquilibrium_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp [Set.mem_Ici, and_assoc]

/-- Symmetric Nash equilibrium characterization for `(p, p)` under NDC. -/
theorem isNDCEquilibrium_symm_iff (v p : ℝ) :
    IsNDCEquilibrium v p p ↔ 0 ≤ p ∧ ∀ y : ℝ, 0 ≤ y → ndcRevenue1 v y p ≤ ndcRevenue1 v p p := by
  rw [isNDCEquilibrium_iff]; simp only [ndcRevenue2_eq_ndcRevenue1]; tauto

end NDCDemandAndGame

section NDCBenchmark

/-- Equilibrium uniform price `p_{i,∅}^{NDC}(v)` under NDC. -/
noncomputable def pNDC (v : ℝ) : ℝ :=
  if v < 1 then v / 2 else if v < 3 / 2 then v - 1 / 2 else 1

/-- Definitional equality for `pNDC`. -/
theorem pNDC_def (v : ℝ) :
    pNDC v = if v < 1 then v / 2 else if v < 3 / 2 then v - 1 / 2 else 1 := by rfl

@[simp] theorem pNDC_lt_one {v : ℝ} (hv : v < 1) : pNDC v = v / 2 := by
  rw [pNDC_def]; split_ifs; rfl

@[simp] theorem pNDC_Ico {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v < 3 / 2) : pNDC v = v - 1 / 2 := by
  rw [pNDC_def]; split_ifs <;> first | rfl | linarith

@[simp] theorem pNDC_ge {v : ℝ} (hv : 3 / 2 ≤ v) : pNDC v = 1 := by
  rw [pNDC_def]; split_ifs <;> first | rfl | linarith

/-- Positivity of `pNDC v` for `v > 0`. -/
theorem pNDC_pos {v : ℝ} (hv : 0 < v) : 0 < pNDC v := by
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1]; linarith
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2]; linarith
    · rw [pNDC_ge h2]; norm_num

/-- Nonnegativity of `pNDC v` for `v > 0`. -/
theorem pNDC_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ pNDC v := (pNDC_pos hv).le

/-- Upper bound `pNDC v ≤ 1` for all `v`. -/
theorem pNDC_le_one (v : ℝ) : pNDC v ≤ 1 := by
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1]; linarith
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2]; linarith
    · rw [pNDC_ge h2]

/-- Equilibrium gross sales revenue `r_i^{NDC}` per seller under NDC. -/
noncomputable def rNDC (v : ℝ) : ℝ :=
  if v < 1 then v ^ 2 / 4 else if v < 3 / 2 then (2 * v - 1) / 4 else 1 / 2

/-- Definitional equality for `rNDC`. -/
theorem rNDC_def (v : ℝ) :
    rNDC v = if v < 1 then v ^ 2 / 4 else if v < 3 / 2 then (2 * v - 1) / 4 else 1 / 2 := by rfl

@[simp] theorem rNDC_lt_one {v : ℝ} (hv : v < 1) : rNDC v = v ^ 2 / 4 := by
  rw [rNDC_def]; split_ifs; rfl

@[simp] theorem rNDC_Ico {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v < 3 / 2) : rNDC v = (2 * v - 1) / 4 := by
  rw [rNDC_def]; split_ifs <;> first | rfl | linarith

@[simp] theorem rNDC_ge {v : ℝ} (hv : 3 / 2 ≤ v) : rNDC v = 1 / 2 := by
  rw [rNDC_def]; split_ifs <;> first | rfl | linarith

/-- Equilibrium per-seller net profit `π_i^{NDC} = (1 - γ) * r_i^{NDC}`. -/
noncomputable def piNDC (v γ : ℝ) : ℝ := (1 - γ) * rNDC v

/-- Definitional equality for `piNDC`. -/
theorem piNDC_def (v γ : ℝ) : piNDC v γ = (1 - γ) * rNDC v := by rfl

@[simp] theorem piNDC_lt_one {v : ℝ} (γ : ℝ) (hv : v < 1) : piNDC v γ = (1 - γ) * (v ^ 2 / 4) := by
  rw [piNDC_def, rNDC_lt_one hv]

@[simp] theorem piNDC_Ico {v : ℝ} (γ : ℝ) (hv1 : 1 ≤ v) (hv2 : v < 3 / 2) :
    piNDC v γ = (1 - γ) * ((2 * v - 1) / 4) := by rw [piNDC_def, rNDC_Ico hv1 hv2]

@[simp] theorem piNDC_ge {v : ℝ} (γ : ℝ) (hv : 3 / 2 ≤ v) : piNDC v γ = (1 - γ) / 2 := by
  rw [piNDC_def, rNDC_ge hv]; ring

/-- Equilibrium platform commission profit `Π_p^{NDC} = 2 * γ * r_i^{NDC}`. -/
noncomputable def platformProfitNDC (v γ : ℝ) : ℝ := 2 * γ * rNDC v

/-- Definitional equality for `platformProfitNDC`. -/
theorem platformProfitNDC_def (v γ : ℝ) : platformProfitNDC v γ = 2 * γ * rNDC v := by rfl

@[simp] theorem platformProfitNDC_lt_one {v : ℝ} (γ : ℝ) (hv : v < 1) :
    platformProfitNDC v γ = γ * v ^ 2 / 2 := by rw [platformProfitNDC_def, rNDC_lt_one hv]; ring

@[simp] theorem platformProfitNDC_Ico {v : ℝ} (γ : ℝ) (hv1 : 1 ≤ v) (hv2 : v < 3 / 2) :
    platformProfitNDC v γ = γ * (v - 1 / 2) := by
  rw [platformProfitNDC_def, rNDC_Ico hv1 hv2]; ring

@[simp] theorem platformProfitNDC_ge {v : ℝ} (γ : ℝ) (hv : 3 / 2 ≤ v) :
    platformProfitNDC v γ = γ := by rw [platformProfitNDC_def, rNDC_ge hv]; ring

/-- Equilibrium total market coverage `D^{NDC} = min v 1` under NDC. -/
def coverageNDC (v : ℝ) : ℝ := min v 1

/-- Definitional equality for `coverageNDC`. -/
theorem coverageNDC_def (v : ℝ) : coverageNDC v = min v 1 := by rfl

@[simp] theorem coverageNDC_lt_one {v : ℝ} (hv : v < 1) : coverageNDC v = v := min_eq_left hv.le

@[simp] theorem coverageNDC_ge_one {v : ℝ} (hv : 1 ≤ v) : coverageNDC v = 1 := min_eq_right hv

/-- Equilibrium aggregate consumer surplus `CS^{NDC}` under NDC. -/
noncomputable def csNDC (v : ℝ) : ℝ :=
  if v < 1 then v ^ 2 / 4 else if v < 3 / 2 then 1 / 4 else v - 5 / 4

/-- Definitional equality for `csNDC`. -/
theorem csNDC_def (v : ℝ) :
    csNDC v = if v < 1 then v ^ 2 / 4 else if v < 3 / 2 then 1 / 4 else v - 5 / 4 := by rfl

@[simp] theorem csNDC_lt_one {v : ℝ} (hv : v < 1) : csNDC v = v ^ 2 / 4 := by
  rw [csNDC_def]; split_ifs; rfl

@[simp] theorem csNDC_Ico {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v < 3 / 2) : csNDC v = 1 / 4 := by
  rw [csNDC_def]; split_ifs <;> first | rfl | linarith

@[simp] theorem csNDC_ge {v : ℝ} (hv : 3 / 2 ≤ v) : csNDC v = v - 5 / 4 := by
  rw [csNDC_def]; split_ifs <;> first | rfl | linarith

/-- Equilibrium social welfare `SW^{NDC}` under NDC. -/
noncomputable def swNDC (v : ℝ) : ℝ :=
  if v < 1 then 3 * v ^ 2 / 4 else v - 1 / 4

/-- Definitional equality for `swNDC`. -/
theorem swNDC_def (v : ℝ) : swNDC v = if v < 1 then 3 * v ^ 2 / 4 else v - 1 / 4 := by rfl

@[simp] theorem swNDC_lt_one {v : ℝ} (hv : v < 1) : swNDC v = 3 * v ^ 2 / 4 := by
  rw [swNDC_def]; split_ifs; rfl

@[simp] theorem swNDC_ge_one {v : ℝ} (hv : 1 ≤ v) : swNDC v = v - 1 / 4 := by
  rw [swNDC_def]; split_ifs <;> first | rfl | linarith

/-- Pointwise individual consumer equilibrium utility under NDC. -/
noncomputable def consumerUtilNDC (v x : ℝ) : ℝ :=
  max 0 (max (purchaseUtil1 v x (pNDC v)) (purchaseUtil2 v x (pNDC v)))

/-- Definitional equality for `consumerUtilNDC`. -/
theorem consumerUtilNDC_def (v x : ℝ) :
    consumerUtilNDC v x =
      max 0 (max (purchaseUtil1 v x (pNDC v)) (purchaseUtil2 v x (pNDC v))) := by rfl

/-- Every consumer `x` obtains nonnegative continuation utility from anonymous entry under NDC. -/
theorem ndc_all_consumers_enter (v x : ℝ) : 0 ≤ consumerUtilNDC v x := by
  rw [consumerUtilNDC_def]; exact le_max_left 0 _

private lemma ndcDemand1_eq_of_left {v y p : ℝ} (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hdv : v - y = d) (hdm : 2 * d ≤ 1 + p - y) : ndcDemand1 v y p = d := by
  have hdm' : d ≤ (1 + p - y) / 2 := by linarith
  rw [ndcDemand1_def, hdv, min_eq_left hdm', min_eq_right hd1, max_eq_right hd0]

private lemma ndcDemand1_eq_of_right {v y p : ℝ} (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hdv : d ≤ v - y) (hdm : (1 + p - y) / 2 = d) : ndcDemand1 v y p = d := by
  rw [ndcDemand1_def, hdm, min_eq_right hdv, min_eq_right hd1, max_eq_right hd0]

private lemma ndcDemand1_eq_zero_of_left {v y p : ℝ} (hvy : v - y ≤ 0) :
    ndcDemand1 v y p = 0 := by
  rw [ndcDemand1_def]
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hvy))

private lemma ndcDemand1_eq_zero_of_right {v y p : ℝ} (hmy : 1 + p - y ≤ 0) :
    ndcDemand1 v y p = 0 := by
  rw [ndcDemand1_def]
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))

private lemma ndcDemand1_le_left {v y p : ℝ} (hvy : 0 ≤ v - y) : ndcDemand1 v y p ≤ v - y := by
  rw [ndcDemand1_def]; exact max_le hvy (le_trans (min_le_right _ _) (min_le_left _ _))

private lemma ndcDemand1_le_right {v y p : ℝ} (hmy : 0 ≤ 1 + p - y) :
    ndcDemand1 v y p ≤ (1 + p - y) / 2 := by
  rw [ndcDemand1_def]; exact max_le (by linarith) (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma ndcDemand1_pNDC_self {v : ℝ} (hv : 0 < v) :
    ndcDemand1 v (pNDC v) (pNDC v) = min (v - pNDC v) (1 / 2) := by
  rw [ndcDemand1_def, show (1 + pNDC v - pNDC v) / 2 = (1 / 2 : ℝ) by ring]
  have hle1 : min (v - pNDC v) (1 / 2) ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hnonneg : 0 ≤ min (v - pNDC v) (1 / 2) := by
    refine le_min ?_ (by norm_num)
    rcases lt_or_ge v 1 with h1 | h1
    · rw [pNDC_lt_one h1]; linarith
    · rcases lt_or_ge v (3 / 2) with h2 | h2
      · rw [pNDC_Ico h1 h2]; linarith
      · rw [pNDC_ge h2]; linarith
  rw [min_eq_right hle1, max_eq_right hnonneg]

private lemma ndcRevenue1_le_pNDC {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y) :
    ndcRevenue1 v y (pNDC v) ≤ ndcRevenue1 v (pNDC v) (pNDC v) := by
  rw [ndcRevenue1_def, ndcRevenue1_def, ndcDemand1_pNDC_self hv]
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1, show v - v / 2 = v / 2 by ring, min_eq_left (by linarith)]
    rcases le_total (v - y) 0 with hvy | hvy
    · rw [ndcDemand1_eq_zero_of_left hvy, mul_zero]; positivity
    · nlinarith [ndcDemand1_le_left (p := v / 2) hvy, sq_nonneg (y - v / 2)]
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2, show v - (v - 1 / 2) = (1 / 2 : ℝ) by ring, min_self]
      rcases le_total y (v - 1 / 2) with hyv | hyv
      · have hle := ndcDemand1_le_right (v := v) (y := y) (p := v - 1 / 2) (by linarith)
        have hfac : 0 ≤ (y - (v - 1 / 2)) * (y - 1) / 2 :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by norm_num)
        nlinarith
      · rcases le_total (v - y) 0 with hvy | hvy
        · rw [ndcDemand1_eq_zero_of_left hvy, mul_zero]; linarith
        · nlinarith [ndcDemand1_le_left (p := v - 1 / 2) hvy,
            mul_nonneg (by linarith : 0 ≤ y - (v - 1 / 2)) (by linarith : 0 ≤ y - 1 / 2)]
    · rw [pNDC_ge h2, min_eq_right (by linarith), mul_one_div]
      rcases le_total (2 - y) 0 with hy2 | hy2
      · rw [ndcDemand1_eq_zero_of_right (by linarith), mul_zero]; norm_num
      · nlinarith [ndcDemand1_le_right (v := v) (y := y) (p := 1) (by linarith),
          sq_nonneg (y - 1)]

/-- For `v > 0`, `(pNDC v, pNDC v)` is a pure-strategy Nash equilibrium under NDC. -/
theorem isNDCEquilibrium_pNDC {v : ℝ} (hv : 0 < v) : IsNDCEquilibrium v (pNDC v) (pNDC v) :=
  (isNDCEquilibrium_symm_iff v (pNDC v)).2 ⟨pNDC_nonneg hv, fun _ hy ↦ ndcRevenue1_le_pNDC hv hy⟩

private lemma eq_pNDC_of_symm_ge_sub_half {v p : ℝ} (hv : 0 < v) (hvp1 : v - 1 / 2 ≤ p)
    (hvp2 : p < v) (hbr : ∀ y : ℝ, 0 ≤ y → ndcRevenue1 v y p ≤ ndcRevenue1 v p p) :
    p = pNDC v := by
  have hd_self := ndcDemand1_eq_of_left (v := v) (y := p) (p := p) (v - p)
    (by linarith) (by linarith) rfl (by linarith)
  have hrev_self : ndcRevenue1 v p p = p * (v - p) := by rw [ndcRevenue1_def, hd_self]
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1]
    have hdev := hbr (v / 2) (by linarith)
    rw [hrev_self, ndcRevenue1_def, ndcDemand1_eq_of_left (v := v) (y := v / 2) (p := p) (v / 2)
      (by linarith) (by linarith) (by ring) (by linarith)] at hdev
    linarith [sq_eq_zero_iff.mp (le_antisymm (by linarith : (p - v / 2) ^ 2 ≤ 0) (sq_nonneg _))]
  · have hp_eq : p = v - 1 / 2 := by
      by_contra hne
      have hgt : v - 1 / 2 < p := lt_of_le_of_ne hvp1 (Ne.symm hne)
      have hdev := hbr (v - 1 / 2) (by linarith)
      rw [hrev_self, ndcRevenue1_def, ndcDemand1_eq_of_left (v := v) (y := v - 1 / 2) (p := p)
        (1 / 2) (by norm_num) (by norm_num) (by ring) (by linarith)] at hdev
      have hfac : 0 < (p - (v - 1 / 2)) * (p - 1 / 2) := mul_pos (by linarith) (by linarith)
      linarith
    rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2, hp_eq]
    · rcases eq_or_lt_of_le h2 with rfl | hgt
      · rw [pNDC_ge h2, hp_eq]; norm_num
      · exfalso
        let y : ℝ := (v + 1 / 2) / 2
        have hmin1 : min (v - y) ((1 + p - y) / 2) = (v + 1 / 2) / 4 := by
          rw [show v - y = (v - 1 / 2) / 2 by dsimp [y]; ring,
            show (1 + p - y) / 2 = (v + 1 / 2) / 4 by dsimp [y]; rw [hp_eq]; ring]
          exact min_eq_right (by linarith)
        have hd_dev : ndcDemand1 v y p = min 1 ((v + 1 / 2) / 4) := by
          rw [ndcDemand1_def, hmin1, max_eq_right (le_min (by norm_num) (by linarith))]
        have hdev := hbr y (by dsimp [y]; linarith)
        rw [hrev_self, ndcRevenue1_def, hd_dev, hp_eq] at hdev
        rcases le_or_gt ((v + 1 / 2) / 4) 1 with hv4 | hv4
        · rw [min_eq_right hv4] at hdev
          have hsq : 0 < (v - 3 / 2) ^ 2 / 8 := by positivity
          nlinarith [show y * ((v + 1 / 2) / 4) = (v ^ 2 + v + 1 / 4) / 8 by dsimp [y]; ring]
        · rw [min_eq_left hv4.le, mul_one] at hdev; dsimp [y] at hdev; linarith

private lemma eq_pNDC_of_symm_lt_sub_half {p v : ℝ} (hp0 : 0 ≤ p) (hvp : p < v - 1 / 2)
    (hbr : ∀ y : ℝ, 0 ≤ y → ndcRevenue1 v y p ≤ ndcRevenue1 v p p) :
    p = pNDC v := by
  have hd_self := ndcDemand1_eq_of_right (v := v) (y := p) (p := p) (1 / 2)
    (by norm_num) (by norm_num) (by linarith) (by ring)
  have hrev_self : ndcRevenue1 v p p = p / 2 := by rw [ndcRevenue1_def, hd_self, mul_one_div]
  rcases lt_trichotomy p 1 with hp1 | rfl | hp1
  · exfalso
    let y : ℝ := min (v - 1 / 2) ((p + 1) / 2)
    have hy_gt : p < y := lt_min hvp (by linarith)
    have hy_lt1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hy_le_v : y ≤ v - 1 / 2 := min_le_left _ _
    have hdev := hbr y (by linarith)
    rw [hrev_self, ndcRevenue1_def, ndcDemand1_eq_of_right (v := v) (y := y) (p := p)
      ((1 + p - y) / 2) (by linarith) (by linarith) (by linarith) rfl] at hdev
    have hfac : 0 < (y - p) * (1 - y) / 2 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    linarith
  · rw [pNDC_ge (by linarith)]
  · exfalso
    rcases le_or_gt p 2 with hp2 | hp2
    · let y : ℝ := (1 + p) / 2
      have hdev := hbr y (by dsimp [y]; linarith)
      rw [hrev_self, ndcRevenue1_def, ndcDemand1_eq_of_right (v := v) (y := y) (p := p)
        ((1 + p) / 4) (by linarith) (by linarith) (by dsimp [y]; linarith)
        (by dsimp [y]; ring)] at hdev
      have hsq : 0 < (p - 1) ^ 2 / 8 := by positivity
      nlinarith [show y * ((1 + p) / 4) = (1 + p) ^ 2 / 8 by dsimp [y]; ring]
    · let y : ℝ := p - 1
      have hdev := hbr y (by dsimp [y]; linarith)
      rw [hrev_self, ndcRevenue1_def, ndcDemand1_eq_of_right (v := v) (y := y) (p := p) 1
        (by norm_num) le_rfl (by dsimp [y]; linarith) (by dsimp [y]; ring), mul_one] at hdev
      dsimp [y] at hdev; linarith

/-- Uniqueness of the symmetric NDC Nash equilibrium price for `v > 0`. -/
theorem eq_pNDC_of_isNDCEquilibrium_symm {v p : ℝ} (hv : 0 < v)
    (h : IsNDCEquilibrium v p p) : p = pNDC v := by
  rcases (isNDCEquilibrium_symm_iff v p).1 h with ⟨hp0, hbr⟩
  rcases le_or_gt v p with hvp | hvp
  · exfalso
    have hd_dev_pos : 0 < ndcDemand1 v (v / 2) p := by
      rw [ndcDemand1_def]
      exact lt_of_lt_of_le (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
        (le_max_right _ _)
    have hdev := hbr (v / 2) (by linarith)
    rw [ndcRevenue1_def, ndcRevenue1_def,
      ndcDemand1_eq_zero_of_left (v := v) (y := p) (p := p) (by linarith), mul_zero] at hdev
    nlinarith [mul_pos (by linarith : 0 < v / 2) hd_dev_pos]
  · rcases le_or_gt (v - 1 / 2) p with hsub | hsub
    · exact eq_pNDC_of_symm_ge_sub_half hv hsub hvp hbr
    · exact eq_pNDC_of_symm_lt_sub_half hp0 hsub hbr

/-- Seller 1's equilibrium gross revenue equals `rNDC v` for `v > 0`. -/
theorem rNDC_eq_ndcRevenue1 {v : ℝ} (hv : 0 < v) :
    rNDC v = ndcRevenue1 v (pNDC v) (pNDC v) := by
  rw [ndcRevenue1_def, ndcDemand1_pNDC_self hv]
  rcases lt_or_ge v 1 with h1 | h1
  · rw [rNDC_lt_one h1, pNDC_lt_one h1, min_eq_left (by linarith)]; ring
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [rNDC_Ico h1 h2, pNDC_Ico h1 h2, show v - (v - 1 / 2) = (1 / 2 : ℝ) by ring, min_self]
      ring
    · rw [rNDC_ge h2, pNDC_ge h2, min_eq_right (by linarith), one_mul]

/-- Seller 2's equilibrium gross revenue equals `rNDC v` for `v > 0`. -/
theorem rNDC_eq_ndcRevenue2 {v : ℝ} (hv : 0 < v) :
    rNDC v = ndcRevenue2 v (pNDC v) (pNDC v) := by
  rw [ndcRevenue2_eq_ndcRevenue1, rNDC_eq_ndcRevenue1 hv]

/-- Total equilibrium demand across both sellers equals `coverageNDC v = min v 1` for `v > 0`. -/
theorem coverageNDC_eq_demand_sum {v : ℝ} (hv : 0 < v) :
    ndcDemand1 v (pNDC v) (pNDC v) + ndcDemand2 v (pNDC v) (pNDC v) = coverageNDC v := by
  rw [ndcDemand2_def, ndcDemand1_pNDC_self hv, coverageNDC_def]
  rcases lt_or_ge v 1 with h1 | h1
  · rw [pNDC_lt_one h1, min_eq_left (by linarith), min_eq_left h1.le]; ring
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [pNDC_Ico h1 h2, show v - (v - 1 / 2) = (1 / 2 : ℝ) by ring, min_self, min_eq_right h1]
      norm_num
    · rw [pNDC_ge h2, min_eq_right (by linarith), min_eq_right (by linarith)]; norm_num

/-- Affine interval integral evaluation helper for piecewise-linear Hotelling consumer utilities. -/
theorem intervalIntegral_eq_affine_of_eqOn {f : ℝ → ℝ} (a b c₁ c₀ : ℝ) (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x = c₁ * x + c₀) :
    ∫ x in a..b, f x = ((c₁ / 2) * b ^ 2 + c₀ * b) - ((c₁ / 2) * a ^ 2 + c₀ * a) := by
  rw [intervalIntegral.integral_congr fun x hx ↦ hf x (Set.uIcc_of_le hab ▸ hx)]
  let F : ℝ → ℝ := fun x ↦ (c₁ / 2) * x ^ 2 + c₀ * x
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (c₁ * x + c₀) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (c₁ / 2) * t ^ 2) ((c₁ / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (c₁ / 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ c₀ * t) (c₀ * 1) x := (hasDerivAt_id x).const_mul c₀
    convert h1.add h2 using 1; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ c₁ * x + c₀) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ c₁ * x + c₀).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma continuous_ndcSurplusIntegrand (v p : ℝ) :
    Continuous (fun x : ℝ ↦ max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p))) := by
  simp only [purchaseUtil1_def, purchaseUtil2_def]; fun_prop

private lemma integral_add_split {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ x in a..c, f x) = (∫ x in a..b, f x) + ∫ x in b..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)).symm

private lemma integral_ndcSurplus_left {v p : ℝ} (a b c₀ : ℝ) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hc₀ : v - p = c₀) (hux : 0 ≤ c₀ - b) :
    (∫ x in a..b, max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p))) =
      ((-1 / 2 : ℝ) * b ^ 2 + c₀ * b) - ((-1 / 2 : ℝ) * a ^ 2 + c₀ * a) := by
  refine intervalIntegral_eq_affine_of_eqOn a b (-1) c₀ hab fun x ⟨_, hxb⟩ ↦ ?_
  rw [purchaseUtil1_def, purchaseUtil2_def,
    max_eq_left (by linarith : v - p - (1 - x) ≤ v - p - x),
    max_eq_right (by linarith : 0 ≤ v - p - x)]
  linarith [hc₀]

private lemma integral_ndcSurplus_right {v p : ℝ} (a b c₀ : ℝ) (hab : a ≤ b) (ha : 1 / 2 ≤ a)
    (hc₀ : v - p - 1 = c₀) (hux : 0 ≤ c₀ + a) :
    (∫ x in a..b, max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p))) =
      ((1 / 2 : ℝ) * b ^ 2 + c₀ * b) - ((1 / 2 : ℝ) * a ^ 2 + c₀ * a) := by
  refine intervalIntegral_eq_affine_of_eqOn a b 1 c₀ hab fun x ⟨hax, _⟩ ↦ ?_
  rw [purchaseUtil1_def, purchaseUtil2_def,
    max_eq_right (by linarith : v - p - x ≤ v - p - (1 - x)),
    max_eq_right (by linarith : 0 ≤ v - p - (1 - x))]
  linarith [hc₀]

private lemma integral_ndcSurplus_zero {v p : ℝ} (a b : ℝ) (hab : a ≤ b) (hu1 : v - p - a ≤ 0)
    (hu2 : v - p - (1 - b) ≤ 0) :
    (∫ x in a..b, max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p))) = 0 := by
  have h := intervalIntegral_eq_affine_of_eqOn
    (f := fun x ↦ max 0 (max (purchaseUtil1 v x p) (purchaseUtil2 v x p))) a b 0 0 hab
    fun x ⟨hax, hxb⟩ ↦ by
      rw [purchaseUtil1_def, purchaseUtil2_def, max_eq_left (max_le (by linarith) (by linarith))]
      ring
  linarith

/-- Aggregate consumer surplus `csNDC v` equals `∫ x in 0..1, consumerUtilNDC v x` for `v > 0`. -/
theorem csNDC_eq_integral {v : ℝ} (hv : 0 < v) :
    (∫ x in (0 : ℝ)..1, consumerUtilNDC v x) = csNDC v := by
  simp only [consumerUtilNDC_def]
  have hs := integral_add_split (continuous_ndcSurplusIntegrand v (pNDC v))
  rcases lt_or_ge v 1 with h1 | h1
  · have hp : pNDC v = v / 2 := pNDC_lt_one h1
    rw [hs 0 (v / 2) 1, hs (v / 2) (1 - v / 2) 1,
      integral_ndcSurplus_left 0 (v / 2) (v / 2) (by linarith) (by linarith)
        (by rw [hp]; ring) (by linarith),
      integral_ndcSurplus_zero (v / 2) (1 - v / 2) (by linarith)
        (by rw [hp]; linarith) (by rw [hp]; linarith),
      integral_ndcSurplus_right (1 - v / 2) 1 (v / 2 - 1) (by linarith) (by linarith)
        (by rw [hp]; ring) (by linarith),
      csNDC_lt_one h1]; ring
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · have hp : pNDC v = v - 1 / 2 := pNDC_Ico h1 h2
      rw [hs 0 (1 / 2) 1,
        integral_ndcSurplus_left 0 (1 / 2) (1 / 2) (by norm_num) le_rfl
          (by rw [hp]; ring) (by norm_num),
        integral_ndcSurplus_right (1 / 2) 1 (-1 / 2) (by norm_num) le_rfl
          (by rw [hp]; ring) (by norm_num),
        csNDC_Ico h1 h2]; ring
    · have hp : pNDC v = 1 := pNDC_ge h2
      rw [hs 0 (1 / 2) 1,
        integral_ndcSurplus_left 0 (1 / 2) (v - 1) (by norm_num) le_rfl (by rw [hp]) (by linarith),
        integral_ndcSurplus_right (1 / 2) 1 (v - 2) (by norm_num) le_rfl
          (by rw [hp]; ring) (by linarith),
        csNDC_ge h2]; ring

/-- Social welfare accounting identity `swNDC v = csNDC v + 2 * rNDC v`. -/
theorem swNDC_eq_cs_add_revenue (v : ℝ) : swNDC v = csNDC v + 2 * rNDC v := by
  rcases lt_or_ge v 1 with h1 | h1
  · rw [swNDC_lt_one h1, csNDC_lt_one h1, rNDC_lt_one h1]; ring
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [swNDC_ge_one h1, csNDC_Ico h1 h2, rNDC_Ico h1 h2]; ring
    · rw [swNDC_ge_one h1, csNDC_ge h2, rNDC_ge h2]; ring

/-- Social welfare equals consumer surplus plus platform and seller net profits:
`swNDC v = csNDC v + platformProfitNDC v γ + 2 * piNDC v γ`. -/
theorem swNDC_eq_cs_add_profits (v γ : ℝ) :
    swNDC v = csNDC v + platformProfitNDC v γ + 2 * piNDC v γ := by
  rw [swNDC_eq_cs_add_revenue, platformProfitNDC_def, piNDC_def]; ring

/-- Positivity of per-seller gross revenue `rNDC v` for `v > 0`. -/
theorem rNDC_pos {v : ℝ} (hv : 0 < v) : 0 < rNDC v := by
  rcases lt_or_ge v 1 with h1 | h1
  · rw [rNDC_lt_one h1]; positivity
  · rcases lt_or_ge v (3 / 2) with h2 | h2
    · rw [rNDC_Ico h1 h2]; linarith
    · rw [rNDC_ge h2]; norm_num

/-- Complete NDC benchmark characterization for `v > 0`: full consumer entry, existence and
uniqueness of the symmetric Nash equilibrium price, equilibrium revenue, market coverage,
integral consumer surplus, social welfare, and closed-form expressions across `v < 1`,
`1 ≤ v < 3/2`, and `3/2 ≤ v`. -/
theorem prop_ndc_benchmark {v : ℝ} (γ : ℝ) (hv : 0 < v) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ consumerUtilNDC v x) ∧
    IsNDCEquilibrium v (pNDC v) (pNDC v) ∧ (∀ p : ℝ, IsNDCEquilibrium v p p → p = pNDC v) ∧
    ndcRevenue1 v (pNDC v) (pNDC v) = rNDC v ∧ ndcRevenue2 v (pNDC v) (pNDC v) = rNDC v ∧
    ndcDemand1 v (pNDC v) (pNDC v) + ndcDemand2 v (pNDC v) (pNDC v) = coverageNDC v ∧
    (∫ x in (0 : ℝ)..1, consumerUtilNDC v x) = csNDC v ∧
    swNDC v = csNDC v + 2 * rNDC v ∧ swNDC v = csNDC v + platformProfitNDC v γ + 2 * piNDC v γ ∧
    (v < 1 → pNDC v = v / 2 ∧ rNDC v = v ^ 2 / 4 ∧ platformProfitNDC v γ = γ * v ^ 2 / 2 ∧
      csNDC v = v ^ 2 / 4 ∧ swNDC v = 3 * v ^ 2 / 4) ∧
    (1 ≤ v → v < 3 / 2 → pNDC v = v - 1 / 2 ∧ rNDC v = (2 * v - 1) / 4 ∧
      platformProfitNDC v γ = γ * (v - 1 / 2) ∧ csNDC v = 1 / 4 ∧ swNDC v = v - 1 / 4) ∧
    (3 / 2 ≤ v → pNDC v = 1 ∧ rNDC v = 1 / 2 ∧ platformProfitNDC v γ = γ ∧
      csNDC v = v - 5 / 4 ∧ swNDC v = v - 1 / 4) ∧
    piNDC v γ = (1 - γ) * rNDC v ∧ coverageNDC v = min v 1 :=
  ⟨fun x _ ↦ ndc_all_consumers_enter v x, isNDCEquilibrium_pNDC hv,
    fun _ hp ↦ eq_pNDC_of_isNDCEquilibrium_symm hv hp, (rNDC_eq_ndcRevenue1 hv).symm,
    (rNDC_eq_ndcRevenue2 hv).symm, coverageNDC_eq_demand_sum hv, csNDC_eq_integral hv,
    swNDC_eq_cs_add_revenue v, swNDC_eq_cs_add_profits v γ,
    fun h1 ↦ ⟨pNDC_lt_one h1, rNDC_lt_one h1, platformProfitNDC_lt_one γ h1,
      csNDC_lt_one h1, swNDC_lt_one h1⟩,
    fun h1 h2 ↦ ⟨pNDC_Ico h1 h2, rNDC_Ico h1 h2, platformProfitNDC_Ico γ h1 h2,
      csNDC_Ico h1 h2, swNDC_ge_one h1⟩,
    fun h2 ↦ ⟨pNDC_ge h2, rNDC_ge h2, platformProfitNDC_ge γ h2, csNDC_ge h2,
      swNDC_ge_one (by linarith)⟩,
    piNDC_def v γ, coverageNDC_def v⟩

/-- NDC benchmark specialization to any `ContractMarket` with strictly positive gross and net
seller profits. -/
theorem ContractMarket.prop_ndc_benchmark (m : ContractMarket) :
    IsNDCEquilibrium m.v (pNDC m.v) (pNDC m.v) ∧
    (∀ p : ℝ, IsNDCEquilibrium m.v p p → p = pNDC m.v) ∧ 0 < rNDC m.v ∧ 0 < piNDC m.v m.γ ∧
    piNDC m.v m.γ = (1 - m.γ) * rNDC m.v ∧ coverageNDC m.v = min m.v 1 :=
  ⟨isNDCEquilibrium_pNDC m.hv, fun _ hp ↦ eq_pNDC_of_isNDCEquilibrium_symm m.hv hp, rNDC_pos m.hv,
    mul_pos m.one_sub_γ_pos (rNDC_pos m.hv), piNDC_def m.v m.γ, coverageNDC_def m.v⟩

end NDCBenchmark

end Papers.arxiv_2610_22864

end
