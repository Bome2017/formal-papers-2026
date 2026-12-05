module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TradeOffFunction
public import PaperLib.InformationTheory.Renyi.Divergence
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Privacy Accounting Foundations for the 2020 U.S. Census DHC File

This module formalizes the differential privacy definitions, discrete Gaussian zCDP composition,
Table 1 Census DHC privacy budget allocation, and parallel composition rules from Sections 2 and 3
of Su, Su, and Wang (*A Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the
2020 U.S. Decennial Census*, `arXiv:2606.29835v1`):

1. **Differential privacy notions**: $(\varepsilon, \delta)$-DP (`IsApproxDP`), $\rho$-zCDP
   (`IsZCDP`) built on `InformationTheory.renyiDiv`, and $f$-DP via `InformationTheory.IsAdjFDP`.
2. **Discrete Gaussian zCDP & 2020 Census DHC allocation**: Rényi divergence bound for shifted
   discrete Gaussian laws, product zCDP for Census block-path mechanisms, and the 80-entry typical
   allocation `dhcTypicalAllocation` from Table 1 with exact sum `24811 / 5000 = 4.9622`.
3. **Parallel composition**: product-invariance of trade-off functions (`tradeOff_prod_right`),
   lower convex envelope closure (`prop_parallel_comp_fdp`), worst-case
   $(\max_{k,l} \varepsilon_{kl}, \delta)$ parallel composition (`prop_parallel_comp_eps_delta`),
   and concrete block-partitioned multi-path Census parallel composition
   (`censusBlockMechanism`, `BlockPairAdj`, `census_parallel_comp_fdp`,
   `census_parallel_comp_eps_delta`).

## Main declarations

- `Papers.arxiv_2606_29835.dhcTypicalNumerator`,
  `Papers.arxiv_2606_29835.dhcTypicalAllocation`,
  `Papers.arxiv_2606_29835.dhcTypicalAllocation_sum`
- `Papers.arxiv_2606_29835.IsApproxDP`, `Papers.arxiv_2606_29835.IsZCDP`,
  `Papers.arxiv_2606_29835.isZCDP_pi`
- `Papers.arxiv_2606_29835.discreteGaussian_renyiDiv_le`,
  `Papers.arxiv_2606_29835.censusPair_isZCDP`
- `Papers.arxiv_2606_29835.tradeOff_prod_right`, `Papers.arxiv_2606_29835.overallTradeOff`,
  `Papers.arxiv_2606_29835.prop_parallel_comp_fdp`,
  `Papers.arxiv_2606_29835.prop_parallel_comp_eps_delta`,
  `Papers.arxiv_2606_29835.censusBlockMechanism`, `Papers.arxiv_2606_29835.BlockPairAdj`,
  `Papers.arxiv_2606_29835.pairNullMeasure`, `Papers.arxiv_2606_29835.pairAltMeasure`,
  `Papers.arxiv_2606_29835.census_parallel_comp_fdp`,
  `Papers.arxiv_2606_29835.census_parallel_comp_eps_delta`

## Source correspondence

- `arxiv_sections/02_background.tex` (Definition of zCDP, Eq. `eq:dp_def`, `eqn:DG`--`eqn:noise`,
  Table `tab:PLB_typical`): `IsApproxDP`, `IsZCDP`, `discreteGaussian_renyiDiv_le`,
  `censusPair_isZCDP`, `dhcTypicalAllocation`, `dhcTypicalAllocation_sum`.
- `arxiv_sections/03_foundation.tex` (`eqn:hypo_test`, `prop:parallel_comp`):
  `tradeOff_prod_right`, `overallTradeOff`, `prop_parallel_comp_fdp`,
  `prop_parallel_comp_eps_delta`, `censusBlockMechanism`, `BlockPairAdj`, `pairNullMeasure`,
  `pairAltMeasure`, `census_parallel_comp_fdp`, `census_parallel_comp_eps_delta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_29835

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-! ### Explicit Table 1 Census DHC privacy budget allocation -/

/-- Numerators (scaled by `10000`) of the 80-entry privacy budget allocation from Table 1
(`tab:PLB_typical`) of the 2020 Census DHC File, indexed by row (`idx.1 / 8`) and geographic-level
column (`idx.1 % 8`). -/
def dhcTypicalNumerator (idx : Fin 80) : ℕ :=
  let row := idx.1 / 8
  match idx.1 % 8 with
  | 0 => 11
  | 1 => 430
  | 2 => if row < 8 then 310 else 1240
  | 3 => if row < 9 then 478 else 1912
  | 4 => if row < 9 then 999 else 3996
  | 5 => if row < 8 then 868 else 3472
  | 6 => if row < 9 then 478 else 1912
  | _ => if row < 9 then 73 else 292

/-- Every entry of `dhcTypicalNumerator` is strictly positive. -/
theorem dhcTypicalNumerator_pos (i : Fin 80) : 0 < dhcTypicalNumerator i := by
  fin_cases i <;> decide

/-- Sum of `dhcTypicalNumerator` equals `49622`. -/
theorem dhcTypicalNumerator_sum : ∑ i : Fin 80, dhcTypicalNumerator i = 49622 := by
  decide

/-- Explicit 80-entry rational privacy budget allocation from Table 1 (`tab:PLB_typical`) of the
2020 Census DHC File: `dhcTypicalNumerator idx / 10000`. -/
def dhcTypicalAllocation (idx : Fin 80) : ℚ :=
  (dhcTypicalNumerator idx : ℚ) / 10000

/-- Every entry of `dhcTypicalAllocation` is strictly positive. -/
theorem dhcTypicalAllocation_pos (i : Fin 80) : 0 < dhcTypicalAllocation i :=
  div_pos (Nat.cast_pos.mpr (dhcTypicalNumerator_pos i)) (by norm_num)

/-- Exact rational sum of the Table 1 allocation:
$\sum_{i=1}^{80} \rho_i = 24811 / 5000 = 4.9622$. -/
theorem dhcTypicalAllocation_sum : ∑ i : Fin 80, dhcTypicalAllocation i = 24811 / 5000 := by
  unfold dhcTypicalAllocation
  rw [← Finset.sum_div]
  norm_cast
  rw [dhcTypicalNumerator_sum]
  norm_num

/-- Real-cast version of `dhcTypicalAllocation_sum`:
$\sum_{i=1}^{80} (\rho_i : \mathbb{R}) = 4.9622$. -/
theorem dhcTypicalAllocation_sum_real :
    ∑ i : Fin 80, (dhcTypicalAllocation i : ℝ) = (4.9622 : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) dhcTypicalAllocation_sum
  push_cast at h
  linarith

noncomputable section

/-! ### Differential privacy, zCDP, and $f$-DP formulations -/

section DPNotions

/-- A randomized mechanism $M : D \to \mathrm{Measure}\,X$ satisfies $(\varepsilon, \delta)$-DP
with respect to dataset adjacency `Adj` if `M d` and `M d'` are
$(\varepsilon, \delta)$-indistinguishable for every adjacent pair `Adj d d'`. -/
def IsApproxDP {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) (ε δ : ℝ) : Prop :=
  ∀ d d' : D, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d')

/-- Definitional unfolding of `IsApproxDP`. -/
lemma isApproxDP_def {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) (ε δ : ℝ) :
    IsApproxDP Adj M ε δ =
      (∀ d d' : D, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d')) :=
  rfl

/-- Characterization of `IsApproxDP`. -/
@[simp, grind =] lemma isApproxDP_iff {D X : Type*} [MeasurableSpace X]
    {Adj : D → D → Prop} {M : D → Measure X} {ε δ : ℝ} :
    IsApproxDP Adj M ε δ ↔
      ∀ d d' : D, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d') :=
  Iff.rfl

/-- Bridge between `IsApproxDP` on `Fin n → Z` with `AdjacentDatasets` and
`InformationTheory.IsDifferentiallyPrivate`. -/
theorem isApproxDP_iff_isDifferentiallyPrivate {Z X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : (Fin n → Z) → Measure X) (ε δ : ℝ) :
    IsApproxDP AdjacentDatasets M ε δ ↔ IsDifferentiallyPrivate M ε δ := by
  simp only [isApproxDP_iff, isDifferentiallyPrivate_iff]

/-- Equivalence between `IsApproxDP` and $f_{\varepsilon,\delta}$-DP for probability mechanisms. -/
theorem isApproxDP_iff_isAdjFDP {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) [∀ d, IsProbabilityMeasure (M d)] (ε δ : ℝ) :
    IsApproxDP Adj M ε δ ↔ IsAdjFDP Adj M (epsDeltaTradeOff ε δ) := by
  simp only [isApproxDP_iff, isAdjFDP_iff, isApproxIndistinguishable_iff_tradeOff]

/-- A randomized mechanism $M : D \to \mathrm{Measure}\,X$ satisfies $\rho$-zCDP with respect to
dataset adjacency `Adj` if $D_\alpha(M(d) \Vert M(d')) \le \rho \alpha$ for all adjacent `d, d'`
and all Rényi orders $\alpha > 1$. -/
def IsZCDP {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) (ρ : ℝ) : Prop :=
  ∀ d d' : D, Adj d d' → ∀ α : ℝ, 1 < α →
    renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ ENNReal.ofReal (ρ * α)

/-- Definitional unfolding of `IsZCDP`. -/
lemma isZCDP_def {D X : Type*} [MeasurableSpace X]
    (Adj : D → D → Prop) (M : D → Measure X) (ρ : ℝ) :
    IsZCDP Adj M ρ = (∀ d d' : D, Adj d d' → ∀ α : ℝ, 1 < α →
      renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ ENNReal.ofReal (ρ * α)) :=
  rfl

/-- Characterization of `IsZCDP`. -/
@[simp, grind =] lemma isZCDP_iff {D X : Type*} [MeasurableSpace X]
    {Adj : D → D → Prop} {M : D → Measure X} {ρ : ℝ} :
    IsZCDP Adj M ρ ↔ ∀ d d' : D, Adj d d' → ∀ α : ℝ, 1 < α →
      renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ ENNReal.ofReal (ρ * α) :=
  Iff.rfl

/-- Sequential composition of $\rho_i$-zCDP probability mechanisms over a finite index set yields
$(\sum_i \rho_i)$-zCDP under the independent product mechanism. -/
theorem isZCDP_pi {ι D : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (Adj : D → D → Prop) (M : ∀ i, D → Measure (X i))
    [∀ i d, IsProbabilityMeasure (M i d)] (ρ : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hM : ∀ i, IsZCDP Adj (M i) (ρ i)) :
    IsZCDP Adj (fun d ↦ Measure.pi fun i ↦ M i d) (∑ i, ρ i) := by
  intro d d' hAdj α hα
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα)).ne'
  rw [renyiDiv_pi (fun i ↦ M i d) (fun i ↦ M i d') hα0]
  calc
    ∑ i, renyiDiv (ENNReal.ofReal α) (M i d) (M i d')
        ≤ ∑ i, ENNReal.ofReal (ρ i * α) :=
      Finset.sum_le_sum fun i _ ↦ hM i d d' hAdj α hα
    _ = ENNReal.ofReal (∑ i, ρ i * α) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hρ i) (zero_lt_one.trans hα).le]
    _ = ENNReal.ofReal ((∑ i, ρ i) * α) := by rw [Finset.sum_mul]

end DPNotions

/-! ### Discrete Gaussian Rényi divergence and zCDP -/

section DiscreteGaussianZCDP

private lemma discreteGaussian_ac_of_pos {c₁ c₂ σ : ℝ} (hσ : 0 < σ) :
    discreteGaussianMeasure c₁ σ ≪ discreteGaussianMeasure c₂ σ := by
  intro s hs
  by_cases hne : s.Nonempty
  · obtain ⟨k, hk⟩ := hne
    have h0 : discreteGaussianMeasure c₂ σ {k} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hk) hs
    exact absurd h0 (discreteGaussianMeasure_singleton_pos c₂ hσ k).ne'
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- **Rényi divergence bound for integer-shifted discrete Gaussians**: for integer centers
$c_1, c_2 \in \mathbb{Z}$, width $\sigma > 0$, and order $\alpha > 1$,
$$D_\alpha\bigl(\mathcal{N}_{\mathbb{Z}}(c_1, \sigma^2) \Vert
\mathcal{N}_{\mathbb{Z}}(c_2, \sigma^2)\bigr) \le \frac{\alpha (c_1 - c_2)^2}{2\sigma^2}.$$ -/
theorem discreteGaussian_renyiDiv_le (c₁ c₂ : ℤ) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (discreteGaussianMeasure c₁ σ) (discreteGaussianMeasure c₂ σ) ≤
      ENNReal.ofReal (α * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure (c₁ : ℝ) hσ
  have := isProbabilityMeasure_discreteGaussianMeasure (c₂ : ℝ) hσ
  have hac := discreteGaussian_ac_of_pos (c₁ := (c₁ : ℝ)) (c₂ := (c₂ : ℝ)) hσ
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hZpos : 0 < Real.gaussianLatticeSum 0 σ := Real.gaussianLatticeSum_pos 0 hσ.ne'
  have hZc₁ : Real.gaussianLatticeSum (c₁ : ℝ) σ = Real.gaussianLatticeSum 0 σ := by
    simpa [zero_add] using Real.gaussianLatticeSum_add_intCast 0 c₁ σ
  have hZc₂ : Real.gaussianLatticeSum (c₂ : ℝ) σ = Real.gaussianLatticeSum 0 σ := by
    simpa [zero_add] using Real.gaussianLatticeSum_add_intCast 0 c₂ σ
  let cα : ℝ := α * (c₁ : ℝ) + (1 - α) * (c₂ : ℝ)
  let C : ℝ := Real.exp (α * (α - 1) * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2))
  have hterm : ∀ k : ℤ,
      ((discreteGaussianMeasure (c₁ : ℝ) σ).rnDeriv (discreteGaussianMeasure (c₂ : ℝ) σ) k) ^ α *
          (discreteGaussianMeasure (c₂ : ℝ) σ) {k} =
        ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp (-((k : ℝ) - cα) ^ 2 / (2 * σ ^ 2)) /
            Real.gaussianLatticeSum 0 σ) := by
    intro k
    have hq_ne : discreteGaussianMeasure (c₂ : ℝ) σ {k} ≠ 0 :=
      (discreteGaussianMeasure_singleton_pos (c₂ : ℝ) hσ k).ne'
    rw [Measure.rnDeriv_eq_measure_singleton_div hq_ne (measure_ne_top _ _),
      discreteGaussianMeasure_singleton (c₁ : ℝ) hσ k,
      discreteGaussianMeasure_singleton (c₂ : ℝ) hσ k,
      discreteGaussianWeight_def, discreteGaussianWeight_def]
    have hw1 := discreteGaussianWeightReal_pos (c₁ : ℝ) hσ.ne' k
    have hw2 := discreteGaussianWeightReal_pos (c₂ : ℝ) hσ.ne' k
    rw [← ENNReal.ofReal_div_of_pos hw2, ENNReal.ofReal_rpow_of_pos (div_pos hw1 hw2),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hw1 hw2).le α),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Real.div_rpow hw1.le hw2.le, div_eq_mul_inv, mul_assoc,
      show discreteGaussianWeightReal (c₂ : ℝ) σ k ^ α =
        discreteGaussianWeightReal (c₂ : ℝ) σ k ^ (α - 1 + 1) by congr 1; ring,
      Real.rpow_add hw2, Real.rpow_one, mul_inv, mul_assoc, inv_mul_cancel₀ hw2.ne', mul_one,
      discreteGaussianWeightReal_def, discreteGaussianWeightReal_def, hZc₁, hZc₂,
      Real.div_rpow (Real.exp_pos _).le hZpos.le, Real.div_rpow (Real.exp_pos _).le hZpos.le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hZ_alg : Real.gaussianLatticeSum 0 σ ^ α / Real.gaussianLatticeSum 0 σ ^ (α - 1) =
        Real.gaussianLatticeSum 0 σ := by
      calc
        Real.gaussianLatticeSum 0 σ ^ α / Real.gaussianLatticeSum 0 σ ^ (α - 1)
            = (Real.gaussianLatticeSum 0 σ ^ (α - 1) * Real.gaussianLatticeSum 0 σ) /
                Real.gaussianLatticeSum 0 σ ^ (α - 1) := by
          rw [← Real.rpow_add_one hZpos.ne', sub_add_cancel]
        _ = Real.gaussianLatticeSum 0 σ :=
          mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hZpos _).ne'
    have hexp_alg : -((k : ℝ) - c₁) ^ 2 / (2 * σ ^ 2) * α -
        (-((k : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) * (α - 1)) =
        α * (α - 1) * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) +
          (-((k : ℝ) - cα) ^ 2 / (2 * σ ^ 2)) := by
      dsimp [cα]; field_simp [hσ.ne']; ring
    calc
      (Real.exp (-((k : ℝ) - c₁) ^ 2 / (2 * σ ^ 2) * α) / Real.gaussianLatticeSum 0 σ ^ α) *
          (Real.exp (-((k : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) * (α - 1)) /
            Real.gaussianLatticeSum 0 σ ^ (α - 1))⁻¹
          = (Real.exp (-((k : ℝ) - c₁) ^ 2 / (2 * σ ^ 2) * α) /
              Real.exp (-((k : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) * (α - 1))) /
              (Real.gaussianLatticeSum 0 σ ^ α / Real.gaussianLatticeSum 0 σ ^ (α - 1)) := by
            ring
      _ = Real.exp (-((k : ℝ) - c₁) ^ 2 / (2 * σ ^ 2) * α -
            (-((k : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) * (α - 1))) / Real.gaussianLatticeSum 0 σ := by
            rw [Real.exp_sub, hZ_alg]
      _ = C * (Real.exp (-((k : ℝ) - cα) ^ 2 / (2 * σ ^ 2)) / Real.gaussianLatticeSum 0 σ) := by
            rw [hexp_alg, Real.exp_add]; dsimp [C]; ring
  have hH : hellingerIntegral α (discreteGaussianMeasure c₁ σ) (discreteGaussianMeasure c₂ σ) ≤
      ENNReal.ofReal C := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hac, lintegral_countable' (fun k ↦
      ((discreteGaussianMeasure (c₁ : ℝ) σ).rnDeriv (discreteGaussianMeasure (c₂ : ℝ) σ) k) ^ α)]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    have hsum_cα : Summable fun k : ℤ ↦
        Real.exp (-((k : ℝ) - cα) ^ 2 / (2 * σ ^ 2)) / Real.gaussianLatticeSum 0 σ :=
      (Real.hasSum_gaussianLatticeSum cα hσ.ne').summable.div_const _
    have hsum_eq : (∑' k : ℤ,
        ENNReal.ofReal (Real.exp (-((k : ℝ) - cα) ^ 2 / (2 * σ ^ 2)) /
          Real.gaussianLatticeSum 0 σ)) =
        ENNReal.ofReal (Real.gaussianLatticeSum cα σ / Real.gaussianLatticeSum 0 σ) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_cα, tsum_div_const,
        (Real.hasSum_gaussianLatticeSum cα hσ.ne').tsum_eq]
    rw [hsum_eq]
    have hle1 : Real.gaussianLatticeSum cα σ / Real.gaussianLatticeSum 0 σ ≤ 1 :=
      (div_le_one hZpos).mpr (Real.gaussianLatticeSum_le_zero cα hσ.ne')
    calc
      ENNReal.ofReal C * ENNReal.ofReal (Real.gaussianLatticeSum cα σ / Real.gaussianLatticeSum 0 σ)
          ≤ ENNReal.ofReal C * ENNReal.ofReal 1 :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle1) (zero_le : 0 ≤ ENNReal.ofReal C)
      _ = ENNReal.ofReal C := by simp
  rw [renyiDiv_ofReal hα0 hα.ne']
  have hlog_le : ENNReal.log (hellingerIntegral α (discreteGaussianMeasure c₁ σ)
      (discreteGaussianMeasure c₂ σ)) ≤
      ((α * (α - 1) * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) : ℝ) : EReal) := by
    calc
      ENNReal.log (hellingerIntegral α (discreteGaussianMeasure c₁ σ)
          (discreteGaussianMeasure c₂ σ))
          ≤ ENNReal.log (ENNReal.ofReal C) := ENNReal.log_le_log_iff.mpr hH
      _ = ((Real.log C : ℝ) : EReal) := ENNReal.log_ofReal_of_pos (Real.exp_pos _)
      _ = _ := by dsimp [C]; rw [Real.log_exp]
  have hpos_inv : (0 : ℝ) ≤ (α - 1)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα).le
  have hmul : (((α - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (hellingerIntegral α (discreteGaussianMeasure c₁ σ)
        (discreteGaussianMeasure c₂ σ)) ≤
      ((α * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) : ℝ) : EReal) := by
    calc
      (((α - 1)⁻¹ : ℝ) : EReal) *
          ENNReal.log (hellingerIntegral α (discreteGaussianMeasure c₁ σ)
            (discreteGaussianMeasure c₂ σ))
          ≤ (((α - 1)⁻¹ : ℝ) : EReal) *
              ((α * (α - 1) * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr hpos_inv)
      _ = (((α - 1)⁻¹ * (α * (α - 1) * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2)) : ℝ) : EReal) := by
        rw [← EReal.coe_mul]
      _ = ((α * ((c₁ : ℝ) - c₂) ^ 2 / (2 * σ ^ 2) : ℝ) : EReal) := by
        congr 1; field_simp [(sub_pos.mpr hα).ne']
  simpa [ENNReal.ofReal] using EReal.toENNReal_le_toENNReal hmul

/-- A product discrete Gaussian mechanism on integer-valued counting queries with coordinate
sensitivity bound $\sum_i (M_i(d) - M_i(d'))^2 / (2\sigma_i^2) \le \rho$ satisfies $\rho$-zCDP. -/
theorem discreteGaussianMechanism_isZCDP {ι D : Type*} [Fintype ι]
    (Adj : D → D → Prop) (M : D → ι → ℤ) (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (ρ : ℝ)
    (hρ : ∀ d d' : D, Adj d d' →
      ∑ i, ((M d i : ℝ) - M d' i) ^ 2 / (2 * σ i ^ 2) ≤ ρ) :
    IsZCDP Adj (fun d ↦ Measure.pi fun i ↦ discreteGaussianMeasure (M d i : ℝ) (σ i)) ρ := by
  intro d d' hAdj α hα
  have := fun i ↦ isProbabilityMeasure_discreteGaussianMeasure (M d i : ℝ) (hσ i)
  have := fun i ↦ isProbabilityMeasure_discreteGaussianMeasure (M d' i : ℝ) (hσ i)
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα)).ne'
  rw [renyiDiv_pi (fun i ↦ discreteGaussianMeasure (M d i : ℝ) (σ i))
    (fun i ↦ discreteGaussianMeasure (M d' i : ℝ) (σ i)) hα0]
  calc
    ∑ i, renyiDiv (ENNReal.ofReal α) (discreteGaussianMeasure (M d i : ℝ) (σ i))
        (discreteGaussianMeasure (M d' i : ℝ) (σ i))
        ≤ ∑ i, ENNReal.ofReal (α * ((M d i : ℝ) - M d' i) ^ 2 / (2 * σ i ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ discreteGaussian_renyiDiv_le (M d i) (M d' i) (hσ i) hα
    _ = ENNReal.ofReal (∑ i, α * ((M d i : ℝ) - M d' i) ^ 2 / (2 * σ i ^ 2)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    _ = ENNReal.ofReal (α * ∑ i, ((M d i : ℝ) - M d' i) ^ 2 / (2 * σ i ^ 2)) := by
      congr 1; simp_rw [mul_div_assoc]; rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (ρ * α) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm α]
      exact mul_le_mul_of_nonneg_right (hρ d d' hAdj) (zero_lt_one.trans hα).le

/-- **Census pair zCDP**: concatenating two directed-path discrete Gaussian mechanisms with noise
parameters $\sigma_i^2 = 1 / \rho_i$, total pair budget $\sum_i \rho_i = 2\rho$, and bounded
sensitivity $|M_i(d) - M_i(d')| \le 1$ yields $\rho$-zCDP. -/
theorem censusPair_isZCDP {n : ℕ} {D : Type*} (Adj : D → D → Prop)
    (M : D → Fin (2 * n) → ℤ) (ρ_vec : Fin (2 * n) → ℝ) (σ : Fin (2 * n) → ℝ)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_eq : ∀ i, σ i ^ 2 = (ρ_vec i)⁻¹)
    (ρ : ℝ) (hsum : ∑ i, ρ_vec i = 2 * ρ)
    (hsens : ∀ d d' : D, Adj d d' → ∀ i, |(M d i : ℝ) - M d' i| ≤ 1) :
    IsZCDP Adj (fun d ↦ Measure.pi fun i ↦ discreteGaussianMeasure (M d i : ℝ) (σ i)) ρ := by
  refine discreteGaussianMechanism_isZCDP Adj M σ hσ_pos ρ fun d d' hAdj ↦ ?_
  calc
    ∑ i, ((M d i : ℝ) - M d' i) ^ 2 / (2 * σ i ^ 2)
        ≤ ∑ i, (1 : ℝ) / (2 * σ i ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : ((M d i : ℝ) - M d' i) ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp (hsens d d' hAdj i)]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    _ = ∑ i, ρ_vec i / 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hσ_eq i, div_eq_mul_inv, mul_inv, inv_inv]; ring
    _ = (∑ i, ρ_vec i) / 2 := by rw [Finset.sum_div]
    _ = ρ := by rw [hsum]; ring

end DiscreteGaussianZCDP

/-! ### Parallel composition (Section 3) -/

section ParallelComposition

/-- **Product-invariance of trade-off functions**: augmenting two probability distributions `P`
and `Q` with an independent common distribution `R` leaves the trade-off function unchanged:
$T(P \otimes R, Q \otimes R)(\alpha) = T(P, Q)(\alpha)$ for all $\alpha \ge 0$. -/
theorem tradeOff_prod_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (R : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {α : ℝ} (hα : 0 ≤ α) :
    tradeOff (P.prod R) (Q.prod R) α = tradeOff P Q α := by
  apply le_antisymm
  · calc
      tradeOff (P.prod R) (Q.prod R) α
          ≤ tradeOff ((P.prod R).map Prod.fst) ((Q.prod R).map Prod.fst) α :=
        tradeOff_le_tradeOff_map (P.prod R) (Q.prod R) measurable_fst hα
      _ = tradeOff P Q α := by simp [Measure.map_fst_prod]
  · rw [tradeOff_def, tradeOff_def]
    refine le_csInf ?_ ?_
    · refine ⟨1, fun _ ↦ 0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · simpa [testPower_def] using hα
      · simp [testPower_def]
    · rintro _ ⟨ψ, hψ, hψP, rfl⟩
      let φ : X → ℝ := fun x ↦ ∫ y, ψ (x, y) ∂R
      have hψ_int (μ : Measure X) [IsFiniteMeasure μ] : Integrable ψ (μ.prod R) :=
        hψ.integrable (μ.prod R)
      have hφ_meas : Measurable φ :=
        hψ.measurable.stronglyMeasurable.integral_prod_right'.measurable
      have hφ_mem : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
        have hint : Integrable (fun y ↦ ψ (x, y)) R :=
          (integrable_const (1 : ℝ)).mono'
            (hψ.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg (x, y))]
              exact hψ.le_one (x, y))
        exact ⟨integral_nonneg fun y ↦ hψ.nonneg (x, y),
          (integral_mono hint (integrable_const 1) fun y ↦ hψ.le_one (x, y)).trans_eq (by simp)⟩
      have hφ_rand : IsRandomizedTest φ := isRandomizedTest_iff.mpr ⟨hφ_meas, hφ_mem⟩
      have hpow (μ : Measure X) [IsFiniteMeasure μ] :
          testPower φ μ = testPower ψ (μ.prod R) := by
        simp only [testPower_def]
        exact (integral_prod ψ (hψ_int μ)).symm
      rw [← hpow P] at hψP
      rw [← hpow Q]
      exact csInf_le ⟨0, by rintro _ ⟨f, _, _, rfl⟩; exact sub_nonneg.mpr (by
        have := IsRandomizedTest.testPower_le_one (X := X) ‹_› Q; linarith)⟩
        ⟨φ, hφ_rand, hψP, rfl⟩

/-- The lower convex envelope $(\inf_{p} f_p)^{**}$ on $[0, 1]$ characterizing parallel
composition in $f$-DP (`prop:parallel_comp`). -/
def overallTradeOff {P : Type*} (f : P → ℝ → ℝ) (α : ℝ) : ℝ :=
  Convex.convexEnvelopeOf (Icc (0 : ℝ) 1) (fun α ↦ ⨅ p : P, f p α) α

/-- Definitional unfolding of `overallTradeOff`. -/
lemma overallTradeOff_def {P : Type*} (f : P → ℝ → ℝ) (α : ℝ) :
    overallTradeOff f α = Convex.convexEnvelopeOf (Icc (0 : ℝ) 1) (fun α ↦ ⨅ p : P, f p α) α :=
  rfl

/-- `overallTradeOff f` is a valid trade-off function whenever `P` is finite nonempty and each
`f p` is a valid trade-off function. -/
theorem isTradeOffFunction_overallTradeOff {P : Type*} [Finite P] [Nonempty P]
    {f : P → ℝ → ℝ} (hf : ∀ p : P, IsTradeOffFunction (f p)) :
    IsTradeOffFunction (overallTradeOff f) :=
  isTradeOffFunction_convexEnvelopeOf_iInf hf

/-- **Parallel composition in $f$-DP (`prop:parallel_comp`, part 1)**: if every adjacent dataset
pair `(d, d')` reduces in trade-off strength to some path-pair component `p : P` (for instance via
`tradeOff_prod_right` on unaffected census blocks), then the overall mechanism satisfies
`(overallTradeOff f)`-DP, and `overallTradeOff f` is the greatest convex minorant of
`α ↦ ⨅ p, f p α` on `[0, 1]`. -/
theorem prop_parallel_comp_fdp {D X P : Type*} [MeasurableSpace X] [Finite P] [Nonempty P]
    (Adj : D → D → Prop) (M : D → Measure X)
    (f : P → ℝ → ℝ) (hf : ∀ p : P, IsTradeOffFunction (f p))
    (hcover : ∀ d d' : D, Adj d d' →
      ∃ p : P, ∀ α ∈ Icc (0 : ℝ) 1, f p α ≤ tradeOff (M d) (M d') α) :
    IsAdjFDP Adj M (overallTradeOff f) ∧
      IsTradeOffFunction (overallTradeOff f) ∧
      ∀ g : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) g →
        (∀ p : P, ∀ α ∈ Icc (0 : ℝ) 1, g α ≤ f p α) →
        ∀ α ∈ Icc (0 : ℝ) 1, g α ≤ overallTradeOff f α := by
  have hb : BddBelow ((fun α ↦ ⨅ p : P, f p α) '' Icc (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨α, hα, rfl⟩; exact le_ciInf fun p ↦ (hf p).nonneg hα⟩
  have hconv_inf : ∀ p₀ : P, ∀ α ∈ Icc (0 : ℝ) 1, overallTradeOff f α ≤ f p₀ α := fun p₀ α hα ↦
    (Convex.convexEnvelopeOf_le_of_mem hb hα).trans (ciInf_le (Finite.bddBelow_range _) p₀)
  refine ⟨fun d d' hAdj α hα ↦ ?_, isTradeOffFunction_overallTradeOff hf, fun g hg hle α hα ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hcover d d' hAdj
    exact (hconv_inf p α hα).trans (hp α hα)
  · have hmin : Convex.IsConvexMinorantOf (Icc (0 : ℝ) 1) (fun α ↦ ⨅ p : P, f p α) g :=
      (Convex.isConvexMinorantOf_def _ _ _).mpr
        ⟨by simpa [convex_Icc (0 : ℝ) 1 |>.convexHull_eq] using hg,
         fun x hx ↦ le_ciInf fun p ↦ hle p x hx⟩
    exact Convex.le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ _ hα)

/-- **Parallel composition in $(\varepsilon, \delta)$-DP (`prop:parallel_comp`, part 2)**: if every
adjacent dataset pair `(d, d')` reduces to some path-pair component `p : P` satisfying
$(\varepsilon_p, \delta)$-indistinguishability, then the overall mechanism satisfies
$(\max_{p \in P} \varepsilon_p, \delta)$-DP. -/
theorem prop_parallel_comp_eps_delta {D X P : Type*} [MeasurableSpace X] [Fintype P] [Nonempty P]
    (Adj : D → D → Prop) (M : D → Measure X)
    (ε : P → ℝ) (δ : ℝ)
    (hcover : ∀ d d' : D, Adj d d' → ∃ p : P, IsApproxIndistinguishable (ε p) δ (M d) (M d')) :
    IsApproxDP Adj M (Finset.univ.sup' Finset.univ_nonempty ε) δ := by
  intro d d' hAdj
  obtain ⟨p, hp⟩ := hcover d d' hAdj
  have hp_le : ε p ≤ Finset.univ.sup' Finset.univ_nonempty ε :=
    Finset.le_sup' ε (Finset.mem_univ p)
  rw [isApproxIndistinguishable_iff] at hp ⊢
  refine ⟨hp.1, hp.2.1, fun E hE ↦ ?_⟩
  exact (hp.2.2 E hE).mono hp_le le_rfl ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-! ### Concrete block-partitioned multi-path Census parallel composition (`prop:parallel_comp`) -/

/-- Block-partitioned discrete Gaussian Census mechanism
$\bigotimes_{b \in \iota} \bigotimes_{j=1}^{n_b}
\mathcal{N}_{\mathbb{Z}}(q(d, b, j), \sigma_{b, j}^2)$
across geographic blocks / directed paths `b : ι` (`03_foundation.tex`). -/
def censusBlockMechanism {D ι : Type*} [Fintype ι] {n : ι → ℕ}
    (σ : ∀ b : ι, Fin (n b) → ℝ) (q : D → ∀ b : ι, Fin (n b) → ℤ) (d : D) :
    Measure (∀ b : ι, Fin (n b) → ℤ) :=
  Measure.pi fun b ↦ Measure.pi fun j ↦ discreteGaussianMeasure (q d b j : ℝ) (σ b j)

/-- Definitional unfolding of `censusBlockMechanism`. -/
lemma censusBlockMechanism_def {D ι : Type*} [Fintype ι] {n : ι → ℕ}
    (σ : ∀ b : ι, Fin (n b) → ℝ) (q : D → ∀ b : ι, Fin (n b) → ℤ) (d : D) :
    censusBlockMechanism σ q d =
      Measure.pi fun b ↦ Measure.pi fun j ↦ discreteGaussianMeasure (q d b j : ℝ) (σ b j) := rfl

/-- Single-record replacement adjacency across directed paths (`03_foundation.tex`): `d` and `d'`
are adjacent if there exist two directed paths `k, l : ι` such that all query answers outside
`{k, l}` are unchanged and each coordinate on paths `k` and `l` changes by at most `1`. -/
def BlockPairAdj {D ι : Type*} {n : ι → ℕ}
    (q : D → ∀ b : ι, Fin (n b) → ℤ) (d d' : D) : Prop :=
  ∃ k l : ι,
    (∀ b : ι, b ≠ k → b ≠ l → q d b = q d' b) ∧
    (∀ j : Fin (n k), |q d k j - q d' k j| ≤ 1) ∧
    (∀ j : Fin (n l), |q d l j - q d' l j| ≤ 1)

/-- Definitional unfolding of `BlockPairAdj`. -/
lemma blockPairAdj_def {D ι : Type*} {n : ι → ℕ}
    (q : D → ∀ b : ι, Fin (n b) → ℤ) (d d' : D) :
    BlockPairAdj q d d' =
      ∃ k l : ι,
        (∀ b : ι, b ≠ k → b ≠ l → q d b = q d' b) ∧
        (∀ j : Fin (n k), |q d k j - q d' k j| ≤ 1) ∧
        (∀ j : Fin (n l), |q d l j - q d' l j| ≤ 1) := rfl

/-- Equivalence characterization of `BlockPairAdj`. -/
@[simp]
lemma blockPairAdj_iff {D ι : Type*} {n : ι → ℕ}
    (q : D → ∀ b : ι, Fin (n b) → ℤ) (d d' : D) :
    BlockPairAdj q d d' ↔
      ∃ k l : ι,
        (∀ b : ι, b ≠ k → b ≠ l → q d b = q d' b) ∧
        (∀ j : Fin (n k), |q d k j - q d' k j| ≤ 1) ∧
        (∀ j : Fin (n l), |q d l j - q d' l j| ≤ 1) := Iff.rfl

/-- Null-hypothesis composed discrete Gaussian distribution $H_0$ on the concatenated
dimensions `Fin (n k) ⊕ Fin (n l)` of directed paths `k` and `l` (`eqn:hypo_test`). -/
def pairNullMeasure {ι : Type*} {n : ι → ℕ}
    (σ : ∀ b : ι, Fin (n b) → ℝ) (k l : ι) :
    Measure (Fin (n k) ⊕ Fin (n l) → ℤ) :=
  Measure.pi (Sum.elim (fun j ↦ discreteGaussianMeasure 0 (σ k j))
    (fun j ↦ discreteGaussianMeasure 0 (σ l j)))

/-- Definitional unfolding of `pairNullMeasure`. -/
lemma pairNullMeasure_def {ι : Type*} {n : ι → ℕ}
    (σ : ∀ b : ι, Fin (n b) → ℝ) (k l : ι) :
    pairNullMeasure σ k l =
      Measure.pi (Sum.elim (fun j ↦ discreteGaussianMeasure 0 (σ k j))
        (fun j ↦ discreteGaussianMeasure 0 (σ l j))) := rfl

/-- Alternative-hypothesis composed discrete Gaussian distribution $H_1$ with unit shift
$\mu = 1$ on the concatenated dimensions `Fin (n k) ⊕ Fin (n l)` (`eqn:hypo_test`). -/
def pairAltMeasure {ι : Type*} {n : ι → ℕ}
    (σ : ∀ b : ι, Fin (n b) → ℝ) (k l : ι) :
    Measure (Fin (n k) ⊕ Fin (n l) → ℤ) :=
  Measure.pi (Sum.elim (fun j ↦ discreteGaussianMeasure 1 (σ k j))
    (fun j ↦ discreteGaussianMeasure 1 (σ l j)))

/-- Definitional unfolding of `pairAltMeasure`. -/
lemma pairAltMeasure_def {ι : Type*} {n : ι → ℕ}
    (σ : ∀ b : ι, Fin (n b) → ℝ) (k l : ι) :
    pairAltMeasure σ k l =
      Measure.pi (Sum.elim (fun j ↦ discreteGaussianMeasure 1 (σ k j))
        (fun j ↦ discreteGaussianMeasure 1 (σ l j))) := rfl

private lemma discreteGaussianMeasure_map_add_int (c a : ℤ) (σ : ℝ) :
    (discreteGaussianMeasure (c : ℝ) σ).map (fun x : ℤ ↦ x + a) =
      discreteGaussianMeasure ((c + a : ℤ) : ℝ) σ := by
  simp [Int.cast_add]

private lemma discreteGaussianMeasure_map_sub_int (c a : ℤ) (σ : ℝ) :
    (discreteGaussianMeasure (c : ℝ) σ).map (fun x : ℤ ↦ a - x) =
      discreteGaussianMeasure ((a - c : ℤ) : ℝ) σ := by
  have hcomp : (fun x : ℤ ↦ a - x) = (fun x : ℤ ↦ x + a) ∘ Neg.neg := by
    ext x; simp [Function.comp, sub_eq_neg_add]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg,
    map_neg_discreteGaussianMeasure (c : ℝ) σ,
    map_add_const_discreteGaussianMeasure (-(c : ℝ)) σ a]
  congr 1
  push_cast
  ring

private def sensitivityShiftMap (a b : ℤ) (p : ℤ × ℤ) : ℤ :=
  if b - a = 1 then p.1 + a else if b - a = -1 then a - p.1 else p.2 + a

private lemma measurable_sensitivityShiftMap (a b : ℤ) :
    Measurable (sensitivityShiftMap a b) := by
  unfold sensitivityShiftMap
  split_ifs <;> fun_prop

private lemma map_sensitivityShiftMap_null {a b : ℤ} {σ : ℝ} (hσ : 0 < σ) :
    ((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).map
        (sensitivityShiftMap a b) = discreteGaussianMeasure (a : ℝ) σ := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  unfold sensitivityShiftMap
  split_ifs with h1 h2
  · change (((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).map
      ((fun x : ℤ ↦ x + a) ∘ Prod.fst)) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    change ((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).fst.map
      (fun x : ℤ ↦ x + a) = _
    rw [Measure.fst_prod]
    simp
  · change (((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).map
      ((fun x : ℤ ↦ a - x) ∘ Prod.fst)) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    change ((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).fst.map
      (fun x : ℤ ↦ a - x) = _
    rw [Measure.fst_prod]
    simpa using discreteGaussianMeasure_map_sub_int 0 a σ
  · change (((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).map
      ((fun x : ℤ ↦ x + a) ∘ Prod.snd)) = _
    rw [← Measure.map_map (by fun_prop) measurable_snd]
    change ((discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ)).snd.map
      (fun x : ℤ ↦ x + a) = _
    rw [Measure.snd_prod]
    simp

private lemma map_sensitivityShiftMap_alt {a b : ℤ} (hab : |a - b| ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    ((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).map
        (sensitivityShiftMap a b) = discreteGaussianMeasure (b : ℝ) σ := by
  have := isProbabilityMeasure_discreteGaussianMeasure 1 hσ
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  unfold sensitivityShiftMap
  split_ifs with h1 h2
  · change (((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).map
      ((fun x : ℤ ↦ x + a) ∘ Prod.fst)) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    change ((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).fst.map
      (fun x : ℤ ↦ x + a) = _
    have hb : 1 + a = b := by omega
    rw [Measure.fst_prod]
    have hmap := discreteGaussianMeasure_map_add_int 1 a σ
    simpa [hb] using hmap
  · change (((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).map
      ((fun x : ℤ ↦ a - x) ∘ Prod.fst)) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    change ((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).fst.map
      (fun x : ℤ ↦ a - x) = _
    have hb : a - 1 = b := by omega
    rw [Measure.fst_prod]
    have hmap := discreteGaussianMeasure_map_sub_int 1 a σ
    simpa [hb] using hmap
  · have hab0 : a = b := by
      have : -1 ≤ a - b ∧ a - b ≤ 1 := abs_le.mp hab
      omega
    change (((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).map
      ((fun x : ℤ ↦ x + a) ∘ Prod.snd)) = _
    rw [← Measure.map_map (by fun_prop) measurable_snd]
    change ((discreteGaussianMeasure 1 σ).prod (discreteGaussianMeasure 0 σ)).snd.map
      (fun x : ℤ ↦ x + a) = _
    rw [Measure.snd_prod]
    simp [hab0]

private lemma isApproxIndistinguishable_prod_right {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ε δ : ℝ} {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : IsApproxIndistinguishable ε δ P Q) (R : Measure Y) [IsProbabilityMeasure R] :
    IsApproxIndistinguishable ε δ (P.prod R) (Q.prod R) := by
  rw [isApproxIndistinguishable_iff]
  refine ⟨measure_ne_top _ _, measure_ne_top _ _, fun E hE ↦ ?_⟩
  let slice : Y → Set X := fun y ↦ {x : X | (x, y) ∈ E}
  have hslice_meas (y : Y) : MeasurableSet (slice y) := measurable_prodMk_right hE
  have hslice (y : Y) :
      P.real (slice y) ≤ Real.exp ε * Q.real (slice y) + δ ∧
        Q.real (slice y) ≤ Real.exp ε * P.real (slice y) + δ :=
    (approxIndistinguishableReal_iff _ _ _ _).mp (h.approxIndistinguishableReal (hslice_meas y))
  have hint_fn (μ : Measure X) [IsFiniteMeasure μ] :
      Integrable (fun y : Y ↦ μ.real (slice y)) R := by
    refine Integrable.mono' (integrable_const (μ.real Set.univ))
      (Measurable.ennreal_toReal (measurable_measure_prodMk_right hE)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.subset_univ _)
  have hprod_real (μ : Measure X) [IsFiniteMeasure μ] :
      (μ.prod R).real E = ∫ y : Y, μ.real (slice y) ∂R := by
    have hsm : StronglyMeasurable (fun y : Y ↦ μ.real (slice y)) :=
      (Measurable.ennreal_toReal (measurable_measure_prodMk_right hE)).stronglyMeasurable
    rw [Measure.real, Measure.prod_apply_symm hE]
    change (∫⁻ y : Y, μ (slice y) ∂R).toReal = ∫ y : Y, μ.real (slice y) ∂R
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
        hsm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [approxIndistinguishableReal_iff, hprod_real P, hprod_real Q]
  refine ⟨?_, ?_⟩
  · calc
      ∫ y : Y, P.real (slice y) ∂R
          ≤ ∫ y : Y, (Real.exp ε * Q.real (slice y) + δ) ∂R :=
        integral_mono (hint_fn P) ((hint_fn Q).const_mul _ |>.add (integrable_const δ))
          fun y ↦ (hslice y).1
      _ = Real.exp ε * (∫ y : Y, Q.real (slice y) ∂R) + δ := by
        rw [integral_add ((hint_fn Q).const_mul _) (integrable_const δ),
          integral_const_mul, integral_const, probReal_univ, one_smul]
  · calc
      ∫ y : Y, Q.real (slice y) ∂R
          ≤ ∫ y : Y, (Real.exp ε * P.real (slice y) + δ) ∂R :=
        integral_mono (hint_fn Q) ((hint_fn P).const_mul _ |>.add (integrable_const δ))
          fun y ↦ (hslice y).2
      _ = Real.exp ε * (∫ y : Y, P.real (slice y) ∂R) + δ := by
        rw [integral_add ((hint_fn P).const_mul _) (integrable_const δ),
          integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma pi_prod_eq_map_piProd {κ : Type*} [Fintype κ]
    (μ ν : κ → Measure ℤ) [∀ c, IsProbabilityMeasure (μ c)] [∀ c, IsProbabilityMeasure (ν c)] :
    Measure.pi (fun c ↦ (μ c).prod (ν c)) =
      ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : (κ → ℤ) × (κ → ℤ) ↦ fun c ↦ (p.1 c, p.2 c)) := by
  have hmeas : Measurable (fun p : (κ → ℤ) × (κ → ℤ) ↦ fun c ↦ (p.1 c, p.2 c)) := by
    fun_prop
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton f), Measure.pi_singleton]
  have hpre : (fun p : (κ → ℤ) × (κ → ℤ) ↦ fun c ↦ (p.1 c, p.2 c)) ⁻¹' {f} =
      ({fun c ↦ (f c).1} : Set (κ → ℤ)) ×ˢ ({fun c ↦ (f c).2} : Set (κ → ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, funext_iff, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨fun c ↦ (h c).1, fun c ↦ (h c).2⟩, fun ⟨h1, h2⟩ c ↦ ⟨h1 c, h2 c⟩⟩
  rw [hpre, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

private def reassembleBlocks {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (k l : ι)
    (p : (Fin (n k) ⊕ Fin (n l) → ℤ) × (∀ b : {b : ι // b ≠ k ∧ b ≠ l}, Fin (n b.1) → ℤ))
    (b : ι) : Fin (n b) → ℤ :=
  if hk : b = k then hk ▸ (p.1 ∘ Sum.inl)
  else if hl : b = l then hl ▸ (p.1 ∘ Sum.inr)
  else p.2 ⟨b, ⟨hk, hl⟩⟩

private lemma measurable_reassembleBlocks {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (k l : ι) :
    Measurable (reassembleBlocks (n := n) k l) := by
  refine Measurable.of_eval fun b ↦ ?_
  unfold reassembleBlocks
  split_ifs with hk hl
  · subst hk; fun_prop
  · subst hl; fun_prop
  · fun_prop

private lemma censusBlockMechanism_eq_map_reassemble {D ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {σ : ∀ b : ι, Fin (n b) → ℝ} (hσ : ∀ b j, 0 < σ b j)
    (q : D → ∀ b : ι, Fin (n b) → ℤ) (d : D) (k l : ι) :
    censusBlockMechanism σ q d =
      ((Measure.pi fun c : Fin (n k) ⊕ Fin (n l) ↦
          discreteGaussianMeasure ((Sum.elim (q d k) (q d l) c : ℤ) : ℝ)
            (Sum.elim (σ k) (σ l) c)).prod
        (Measure.pi fun b : {b : ι // b ≠ k ∧ b ≠ l} ↦
          Measure.pi fun j ↦ discreteGaussianMeasure (q d b.1 j : ℝ) (σ b.1 j))).map
        (reassembleBlocks (n := n) k l) := by
  have (b : ι) (j : Fin (n b)) :=
    isProbabilityMeasure_discreteGaussianMeasure (q d b j : ℝ) (hσ b j)
  have (c : Fin (n k) ⊕ Fin (n l)) :
      IsProbabilityMeasure (discreteGaussianMeasure ((Sum.elim (q d k) (q d l) c : ℤ) : ℝ)
        (Sum.elim (σ k) (σ l) c)) :=
    Sum.casesOn c (fun j ↦ isProbabilityMeasure_discreteGaussianMeasure _ (hσ k j))
      (fun j ↦ isProbabilityMeasure_discreteGaussianMeasure _ (hσ l j))
  have (b : {b : ι // b ≠ k ∧ b ≠ l}) :
      IsProbabilityMeasure (Measure.pi fun j ↦ discreteGaussianMeasure (q d b.1 j : ℝ) (σ b.1 j)) :=
    Measure.pi.instIsProbabilityMeasure _
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply (measurable_reassembleBlocks k l) (measurableSet_singleton x),
    censusBlockMechanism_def, Measure.pi_singleton]
  by_cases hkl : k = l
  · subst hkl
    have hpre : reassembleBlocks (n := n) k k ⁻¹' {x} =
        (Set.univ.pi (Sum.elim (fun j : Fin (n k) ↦ ({x k j} : Set ℤ))
          (fun _ : Fin (n k) ↦ Set.univ))) ×ˢ
        {fun b : {b : ι // b ≠ k ∧ b ≠ k} ↦ x b.1} := by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left, Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff,
        reassembleBlocks]
      constructor
      · intro h
        refine ⟨⟨fun j ↦ ?_, fun _ ↦ trivial⟩, fun b j ↦ ?_⟩
        · simpa using h k j
        · simpa [b.2.1] using h b.1 j
      · rintro ⟨⟨hy, _⟩, hz⟩ b j
        split_ifs with hk
        · subst hk; simpa using hy j
        · exact hz ⟨b, ⟨hk, hk⟩⟩ j
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_singleton, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, measure_univ, Finset.prod_const_one, mul_one,
      Measure.pi_singleton]
    have hprod_eq : (∏ x_1 : {b : ι // b ≠ k ∧ b ≠ k},
          ∏ j : Fin (n x_1.1), discreteGaussianMeasure (q d x_1.1 j : ℝ) (σ x_1.1 j) {x x_1.1 j}) =
        ∏ b ∈ Finset.univ.erase k,
          ∏ j : Fin (n b), discreteGaussianMeasure (q d b j : ℝ) (σ b j) {x b j} := by
      refine Finset.prod_bij (fun b _ ↦ b.1)
        (fun b _ ↦ Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp hb).1⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  · have hpre : reassembleBlocks (n := n) k l ⁻¹' {x} =
        {Sum.elim (x k) (x l)} ×ˢ {fun b : {b : ι // b ≠ k ∧ b ≠ l} ↦ x b.1} := by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, funext_iff,
        reassembleBlocks, Sum.forall, Sum.elim_inl, Sum.elim_inr]
      constructor
      · intro h
        refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun b j ↦ ?_⟩
        · simpa using h k j
        · simpa [Ne.symm hkl] using h l j
        · simpa [b.2.1, b.2.2] using h b.1 j
      · rintro ⟨⟨hy1, hy2⟩, hz⟩ b j
        split_ifs with hk hl
        · subst hk; simpa using hy1 j
        · subst hl; simpa using hy2 j
        · exact hz ⟨b, ⟨hk, hl⟩⟩ j
    rw [hpre, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton,
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Measure.pi_singleton]
    have hprod_eq : (∏ x_1 : {b : ι // b ≠ k ∧ b ≠ l},
          ∏ j : Fin (n x_1.1), discreteGaussianMeasure (q d x_1.1 j : ℝ) (σ x_1.1 j) {x x_1.1 j}) =
        ∏ b ∈ (Finset.univ.erase k).erase l,
          ∏ j : Fin (n b), discreteGaussianMeasure (q d b j : ℝ) (σ b j) {x b j} := by
      refine Finset.prod_bij (fun b _ ↦ b.1)
        (fun b _ ↦ Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
          (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
    ring

private lemma blockPair_reduction {D ι : Type*} [Fintype ι]
    {n : ι → ℕ} {σ : ∀ b : ι, Fin (n b) → ℝ} (hσ : ∀ b j, 0 < σ b j)
    {q : D → ∀ b : ι, Fin (n b) → ℤ} {d d' : D} (hAdj : BlockPairAdj q d d') :
    ∃ p : ι × ι,
      (∀ α ∈ Icc (0 : ℝ) 1,
        tradeOff (pairNullMeasure σ p.1 p.2) (pairAltMeasure σ p.1 p.2) α ≤
          tradeOff (censusBlockMechanism σ q d) (censusBlockMechanism σ q d') α) ∧
      (∀ ε δ : ℝ,
        IsApproxIndistinguishable ε δ (pairNullMeasure σ p.1 p.2) (pairAltMeasure σ p.1 p.2) →
          IsApproxIndistinguishable ε δ
            (censusBlockMechanism σ q d) (censusBlockMechanism σ q d')) := by
  classical
  obtain ⟨k, l, hout, hsk, hsl⟩ := hAdj
  refine ⟨(k, l), ?_⟩
  let κ := Fin (n k) ⊕ Fin (n l)
  let σp : κ → ℝ := Sum.elim (σ k) (σ l)
  let ad : κ → ℤ := Sum.elim (q d k) (q d l)
  let ad' : κ → ℤ := Sum.elim (q d' k) (q d' l)
  have hσp : ∀ c : κ, 0 < σp c := fun c ↦ Sum.casesOn c (hσ k) (hσ l)
  have hsens : ∀ c : κ, |ad c - ad' c| ≤ 1 := fun c ↦ Sum.casesOn c hsk hsl
  have (c : κ) := isProbabilityMeasure_discreteGaussianMeasure 0 (hσp c)
  have (c : κ) := isProbabilityMeasure_discreteGaussianMeasure 1 (hσp c)
  have (c : κ) := isProbabilityMeasure_discreteGaussianMeasure (ad c : ℝ) (hσp c)
  have (c : κ) := isProbabilityMeasure_discreteGaussianMeasure (ad' c : ℝ) (hσp c)
  have hprob_null : IsProbabilityMeasure (pairNullMeasure σ k l) := by
    unfold pairNullMeasure
    have (c : κ) : IsProbabilityMeasure (Sum.elim (fun j ↦ discreteGaussianMeasure 0 (σ k j))
        (fun j ↦ discreteGaussianMeasure 0 (σ l j)) c) :=
      Sum.casesOn c (fun j ↦ isProbabilityMeasure_discreteGaussianMeasure 0 (hσ k j))
        (fun j ↦ isProbabilityMeasure_discreteGaussianMeasure 0 (hσ l j))
    exact Measure.pi.instIsProbabilityMeasure _
  have hprob_alt : IsProbabilityMeasure (pairAltMeasure σ k l) := by
    unfold pairAltMeasure
    have (c : κ) : IsProbabilityMeasure (Sum.elim (fun j ↦ discreteGaussianMeasure 1 (σ k j))
        (fun j ↦ discreteGaussianMeasure 1 (σ l j)) c) :=
      Sum.casesOn c (fun j ↦ isProbabilityMeasure_discreteGaussianMeasure 1 (hσ k j))
        (fun j ↦ isProbabilityMeasure_discreteGaussianMeasure 1 (hσ l j))
    exact Measure.pi.instIsProbabilityMeasure _
  let Φ : (κ → ℤ × ℤ) → (κ → ℤ) := fun u c ↦ sensitivityShiftMap (ad c) (ad' c) (u c)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.of_eval fun c ↦ ?_
    exact (measurable_sensitivityShiftMap (ad c) (ad' c)).comp (measurable_pi_apply c)
  have hΦ_null :
      (Measure.pi fun c : κ ↦
          (discreteGaussianMeasure 0 (σp c)).prod (discreteGaussianMeasure 0 (σp c))).map Φ =
        Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad c : ℝ) (σp c) := by
    rw [Measure.pi_map_pi fun c ↦ (measurable_sensitivityShiftMap (ad c) (ad' c)).aemeasurable]
    exact congrArg Measure.pi (funext fun c ↦ map_sensitivityShiftMap_null (hσp c))
  have hΦ_alt :
      (Measure.pi fun c : κ ↦
          (discreteGaussianMeasure 1 (σp c)).prod (discreteGaussianMeasure 0 (σp c))).map Φ =
        Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad' c : ℝ) (σp c) := by
    rw [Measure.pi_map_pi fun c ↦ (measurable_sensitivityShiftMap (ad c) (ad' c)).aemeasurable]
    exact congrArg Measure.pi (funext fun c ↦ map_sensitivityShiftMap_alt (hsens c) (hσp c))
  let ψ : (κ → ℤ) × (κ → ℤ) → (κ → ℤ × ℤ) := fun p c ↦ (p.1 c, p.2 c)
  have hψ_meas : Measurable ψ := by fun_prop
  have hpi_null :
      ((pairNullMeasure σ k l).prod (pairNullMeasure σ k l)).map ψ =
        Measure.pi fun c : κ ↦
          (discreteGaussianMeasure 0 (σp c)).prod (discreteGaussianMeasure 0 (σp c)) := by
    have hnull_eq : pairNullMeasure σ k l =
        Measure.pi fun c : κ ↦ discreteGaussianMeasure 0 (σp c) :=
      congrArg Measure.pi (funext fun c ↦ Sum.casesOn c (fun _ ↦ rfl) (fun _ ↦ rfl))
    rw [hnull_eq, ← pi_prod_eq_map_piProd]
  have hpi_alt :
      ((pairAltMeasure σ k l).prod (pairNullMeasure σ k l)).map ψ =
        Measure.pi fun c : κ ↦
          (discreteGaussianMeasure 1 (σp c)).prod (discreteGaussianMeasure 0 (σp c)) := by
    have hnull_eq : pairNullMeasure σ k l =
        Measure.pi fun c : κ ↦ discreteGaussianMeasure 0 (σp c) :=
      congrArg Measure.pi (funext fun c ↦ Sum.casesOn c (fun _ ↦ rfl) (fun _ ↦ rfl))
    have halt_eq : pairAltMeasure σ k l =
        Measure.pi fun c : κ ↦ discreteGaussianMeasure 1 (σp c) :=
      congrArg Measure.pi (funext fun c ↦ Sum.casesOn c (fun _ ↦ rfl) (fun _ ↦ rfl))
    rw [halt_eq, hnull_eq, ← pi_prod_eq_map_piProd]
  let R := Measure.pi fun b : {b : ι // b ≠ k ∧ b ≠ l} ↦
    Measure.pi fun j ↦ discreteGaussianMeasure (q d b.1 j : ℝ) (σ b.1 j)
  have (b : {b : ι // b ≠ k ∧ b ≠ l}) (j : Fin (n b.1)) :=
    isProbabilityMeasure_discreteGaussianMeasure (q d b.1 j : ℝ) (hσ b.1 j)
  have (b : {b : ι // b ≠ k ∧ b ≠ l}) :
      IsProbabilityMeasure (Measure.pi fun j ↦ discreteGaussianMeasure (q d b.1 j : ℝ) (σ b.1 j)) :=
    Measure.pi.instIsProbabilityMeasure _
  have hRd' :
      (Measure.pi fun b : {b : ι // b ≠ k ∧ b ≠ l} ↦
        Measure.pi fun j ↦ discreteGaussianMeasure (q d' b.1 j : ℝ) (σ b.1 j)) = R := by
    congr 1; ext b; rw [hout b.1 b.2.1 b.2.2]
  rw [censusBlockMechanism_eq_map_reassemble hσ q d k l,
    censusBlockMechanism_eq_map_reassemble hσ q d' k l, hRd']
  refine ⟨fun α hα ↦ ?_, fun ε δ hdp ↦ ?_⟩
  · calc
      tradeOff (pairNullMeasure σ k l) (pairAltMeasure σ k l) α
          = tradeOff ((pairNullMeasure σ k l).prod (pairNullMeasure σ k l))
              ((pairAltMeasure σ k l).prod (pairNullMeasure σ k l)) α :=
            (tradeOff_prod_right _ _ _ hα.1).symm
      _ ≤ tradeOff (((pairNullMeasure σ k l).prod (pairNullMeasure σ k l)).map ψ)
            (((pairAltMeasure σ k l).prod (pairNullMeasure σ k l)).map ψ) α :=
            tradeOff_le_tradeOff_map _ _ hψ_meas hα.1
      _ ≤ tradeOff (Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad c : ℝ) (σp c))
            (Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad' c : ℝ) (σp c)) α := by
            rw [hpi_null, hpi_alt, ← hΦ_null, ← hΦ_alt]
            exact tradeOff_le_tradeOff_map _ _ hΦ_meas hα.1
      _ = tradeOff ((Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad c : ℝ) (σp c)).prod R)
            ((Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad' c : ℝ) (σp c)).prod R) α :=
            (tradeOff_prod_right _ _ R hα.1).symm
      _ ≤ tradeOff
            (((Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad c : ℝ) (σp c)).prod R).map
              (reassembleBlocks (n := n) k l))
            (((Measure.pi fun c : κ ↦ discreteGaussianMeasure (ad' c : ℝ) (σp c)).prod R).map
              (reassembleBlocks (n := n) k l)) α :=
            tradeOff_le_tradeOff_map _ _ (measurable_reassembleBlocks k l) hα.1
  · have h1 := isApproxIndistinguishable_prod_right hdp (pairNullMeasure σ k l)
    have h2 := h1.map hψ_meas
    rw [hpi_null, hpi_alt] at h2
    have h3 := h2.map hΦ_meas
    rw [hΦ_null, hΦ_alt] at h3
    exact (isApproxIndistinguishable_prod_right h3 R).map (measurable_reassembleBlocks k l)

/-- **Concrete multi-path Census parallel composition in $f$-DP (`prop:parallel_comp`, part 1)**:
for a block-partitioned discrete Gaussian Census mechanism `censusBlockMechanism σ q` under
single-record replacement adjacency `BlockPairAdj q`, if each composed block pair `(k, l)`
(`pairNullMeasure` vs `pairAltMeasure`) satisfies $f_{kl}$-DP, then the full mechanism satisfies
`(overallTradeOff f)`-DP, and `overallTradeOff f` is the greatest convex minorant of
`α ↦ ⨅ p, f p α` on `[0, 1]`. -/
theorem census_parallel_comp_fdp {D ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {σ : ∀ b : ι, Fin (n b) → ℝ} (hσ : ∀ b j, 0 < σ b j)
    (q : D → ∀ b : ι, Fin (n b) → ℤ)
    (f : ι × ι → ℝ → ℝ) (hf : ∀ p : ι × ι, IsTradeOffFunction (f p))
    (hpair : ∀ p : ι × ι, ∀ α ∈ Icc (0 : ℝ) 1,
      f p α ≤ tradeOff (pairNullMeasure σ p.1 p.2) (pairAltMeasure σ p.1 p.2) α) :
    IsAdjFDP (BlockPairAdj q) (censusBlockMechanism σ q) (overallTradeOff f) ∧
      IsTradeOffFunction (overallTradeOff f) ∧
      ∀ g : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) g →
        (∀ p : ι × ι, ∀ α ∈ Icc (0 : ℝ) 1, g α ≤ f p α) →
        ∀ α ∈ Icc (0 : ℝ) 1, g α ≤ overallTradeOff f α := by
  refine prop_parallel_comp_fdp (BlockPairAdj q) (censusBlockMechanism σ q) f hf ?_
  intro d d' hAdj
  obtain ⟨p, hp, _⟩ := blockPair_reduction hσ hAdj
  exact ⟨p, fun α hα ↦ (hpair p α hα).trans (hp α hα)⟩

/-- **Concrete multi-path Census parallel composition in $(\varepsilon, \delta)$-DP
(`prop:parallel_comp`, part 2)**: if each composed block pair `(k, l)` satisfies
$(\varepsilon_{kl}, \delta)$-indistinguishability, then the full block-partitioned discrete
Gaussian Census mechanism satisfies $(\max_{k, l} \varepsilon_{kl}, \delta)$-DP. -/
theorem census_parallel_comp_eps_delta {D ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {σ : ∀ b : ι, Fin (n b) → ℝ} (hσ : ∀ b j, 0 < σ b j)
    (q : D → ∀ b : ι, Fin (n b) → ℤ)
    (ε : ι × ι → ℝ) (δ : ℝ)
    (hpair : ∀ p : ι × ι,
      IsApproxIndistinguishable (ε p) δ
        (pairNullMeasure σ p.1 p.2) (pairAltMeasure σ p.1 p.2)) :
    IsApproxDP (BlockPairAdj q) (censusBlockMechanism σ q)
      (Finset.univ.sup' Finset.univ_nonempty ε) δ := by
  refine prop_parallel_comp_eps_delta (BlockPairAdj q) (censusBlockMechanism σ q) ε δ ?_
  intro d d' hAdj
  obtain ⟨p, _, hp⟩ := blockPair_reduction hσ hAdj
  exact ⟨p, hp (ε p) δ (hpair p)⟩

end ParallelComposition

end

end Papers.arxiv_2606_29835
