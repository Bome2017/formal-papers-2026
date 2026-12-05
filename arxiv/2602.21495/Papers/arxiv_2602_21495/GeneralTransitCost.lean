module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Xuan Di, Adam N.
   Elmachtoub, "Simple vs. Optimal Congestion Pricing", arXiv:2602.21495 (v3),
   https://arxiv.org/abs/2602.21495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21495.Defs
public import Papers.arxiv_2602_21495.BottleneckEquilibrium
public import Papers.arxiv_2602_21495.DynamicBottleneck
public import Papers.arxiv_2602_21495.SystemCost
public import Papers.arxiv_2602_21495.SystemCostBounds
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robustness to General Transit Crowding Costs (Appendix E.1)

This module formalizes Appendix E.1 (`apdx:general-transit-cost`,
`arxiv_oct2026.tex:2794-2907`) of `arXiv:2602.21495v3`, extending the `1 / 2` static-vs-dynamic
revenue guarantee to arbitrary non-decreasing ridership-dependent transit costs `z_T : [0, Λ] → ℝ`
and establishing the general `G / m_g` and linear factor-`3` system cost guarantees.

## Main declarations
- `Papers.arxiv_2602_21495.transitCongestionShare`,
  `Papers.arxiv_2602_21495.queueElimTransitMass`,
  `Papers.arxiv_2602_21495.normTransitCostGap`,
  `Papers.arxiv_2602_21495.normTransitCostGapFull`,
  `Papers.arxiv_2602_21495.generalStaticRevNorm`,
  `Papers.arxiv_2602_21495.generalDynamicRevNorm`,
  `Papers.arxiv_2602_21495.generalUnderutilRevNorm`: normalized revenue functions `S_g(f)`,
  `D_g(f)`, and `U(y)`.
- `Papers.arxiv_2602_21495.generalStaticRevNorm_eq_staticTollEq_revenue`,
  `Papers.arxiv_2602_21495.generalDynamicRevNorm_eq_dynamicRevOfFrac`,
  `Papers.arxiv_2602_21495.generalStaticSystemCost_eq_staticTrapezoidalEq`,
  `Papers.arxiv_2602_21495.generalMinSystemCost_eq_minSystemCost_of_const`: bridge theorems
  connecting the ridership-dependent model to canonical `staticTollEq`, `dynamicRevOfFrac`,
  `staticTrapezoidalEq`, and `minSystemCost` on `Bottleneck`.
- `Papers.arxiv_2602_21495.general_transit_revenue_guarantee`: `R_s^* ≥ (1 / 2) R_d^*` for
  arbitrary non-decreasing `z_T ≥ z_C` (`thm:general-transit-revenue`).
- `Papers.arxiv_2602_21495.general_transit_system_cost_bound`,
  `Papers.arxiv_2602_21495.general_transit_system_cost_zero_gap`,
  `Papers.arxiv_2602_21495.general_transit_linear_sc_ratio_le_three`: system cost guarantees
  `SC_s ≤ z_C Λ + Λ T_C q G`, `SC_s / SC^* ≤ G / m_g`, the `G = 0` ratio-`1` case, and the
  linear factor-`3` specialization (`thm:general-transit-sc`).
- `Papers.arxiv_2602_21495.generalTransit_linear_witness`,
  `Papers.arxiv_2602_21495.generalTransit_zeroGap_witness`: unconditional non-vacuity
  witnesses for `β > 0` (`q = 1/2`, `δ = 1/2`, `η = 1/4`) and `G = 0`.

## Source correspondence
Formalizes Appendix `apdx:general-transit-cost` (`thm:general-transit-revenue`,
`thm:general-transit-sc`, `arxiv_oct2026.tex:2794-2907`) of `arXiv:2602.21495v3`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes
In `thm:general-transit-sc` (`arxiv_oct2026.tex:2870`), the source writes
`U(y) < U(q) for all y ∈ [q, 1]`, which cannot hold at the left endpoint `y = q` (`U(q) < U(q)`
is contradictory). The intended condition ruling out strictly higher-revenue outcomes above `H`
(`arxiv_oct2026.tex:2886, 2907`) is `∀ y ∈ Set.Ioc q 1, U(y) < U(q)` (strictly `q < y ≤ 1`)
when `G > 0`, and `G = 0` is handled cleanly in `general_transit_system_cost_zero_gap`.
-/

public section

namespace Papers.arxiv_2602_21495

/-! ### Normalized Ridership Functions and Objectives -/

/-- Congested transit share `q = 1 - μ / λ`. -/
noncomputable def transitCongestionShare (B : Bottleneck) : ℝ :=
  1 - B.capacityRatio

lemma transitCongestionShare_def (B : Bottleneck) :
    transitCongestionShare B = 1 - B.capacityRatio := by rfl

lemma transitCongestionShare_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < transitCongestionShare B :=
  B.one_sub_capacityRatio_pos hc

lemma transitCongestionShare_lt_one (B : Bottleneck) :
    transitCongestionShare B < 1 := by
  rw [transitCongestionShare_def]; linarith [B.capacityRatio_pos]

/-- Queue-eliminating transit ridership `H = Λ q = Λ (1 - μ / λ)`. -/
noncomputable def queueElimTransitMass (B : Bottleneck) : ℝ :=
  B.totalDemand * transitCongestionShare B

lemma queueElimTransitMass_def (B : Bottleneck) :
    queueElimTransitMass B = B.totalDemand * transitCongestionShare B := by rfl

lemma queueElimTransitMass_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < queueElimTransitMass B :=
  mul_pos B.hDemand_pos (transitCongestionShare_pos B hc)

lemma queueElimTransitMass_le_totalDemand (B : Bottleneck) :
    queueElimTransitMass B ≤ B.totalDemand := by
  rw [queueElimTransitMass_def]
  exact mul_le_of_le_one_right B.hDemand_pos.le (transitCongestionShare_lt_one B).le

/-- Normalized transit-car cost gap `g(f) = (z_T(H f) - z_C) / T_C` for `f ∈ [0, 1]`. -/
noncomputable def normTransitCostGap (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  (zT (queueElimTransitMass B * f) - B.carCost) / B.maxWaitNoOutside

lemma normTransitCostGap_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    normTransitCostGap B zT f =
      (zT (queueElimTransitMass B * f) - B.carCost) / B.maxWaitNoOutside := by rfl

/-- Normalized transit-car cost gap `g̃(y) = (z_T(Λ y) - z_C) / T_C` for `y ∈ [q, 1]`. -/
noncomputable def normTransitCostGapFull (B : Bottleneck) (zT : ℝ → ℝ) (y : ℝ) : ℝ :=
  (zT (B.totalDemand * y) - B.carCost) / B.maxWaitNoOutside

lemma normTransitCostGapFull_def (B : Bottleneck) (zT : ℝ → ℝ) (y : ℝ) :
    normTransitCostGapFull B zT y =
      (zT (B.totalDemand * y) - B.carCost) / B.maxWaitNoOutside := by rfl

lemma normTransitCostGapFull_at_share (B : Bottleneck) (zT : ℝ → ℝ) :
    normTransitCostGapFull B zT (transitCongestionShare B) = normTransitCostGap B zT 1 := by
  rw [normTransitCostGapFull_def, normTransitCostGap_def, queueElimTransitMass_def, mul_one]

/-- Normalized static toll revenue `S_g(f) = (g(f) - (1 - f)) (1 - q f)` (`eq:general-revenues`). -/
noncomputable def generalStaticRevNorm (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  (normTransitCostGap B zT f - (1 - f)) * (1 - transitCongestionShare B * f)

lemma generalStaticRevNorm_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    generalStaticRevNorm B zT f =
      (normTransitCostGap B zT f - (1 - f)) * (1 - transitCongestionShare B * f) := by rfl

/-- Normalized dynamic toll revenue `D_g(f) = g(f)(1 - q f) - (1 - f)^2 / 2`
(`eq:general-revenues`). -/
noncomputable def generalDynamicRevNorm (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  normTransitCostGap B zT f * (1 - transitCongestionShare B * f) - (1 - f) ^ 2 / 2

lemma generalDynamicRevNorm_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    generalDynamicRevNorm B zT f =
      normTransitCostGap B zT f * (1 - transitCongestionShare B * f) - (1 - f) ^ 2 / 2 := by rfl

/-- Normalized under-utilized road revenue `U(y) = g̃(y)(1 - y)` for `y ∈ [q, 1]`
(`eq:underutilized-revenue`). -/
noncomputable def generalUnderutilRevNorm (B : Bottleneck) (zT : ℝ → ℝ) (y : ℝ) : ℝ :=
  normTransitCostGapFull B zT y * (1 - y)

lemma generalUnderutilRevNorm_def (B : Bottleneck) (zT : ℝ → ℝ) (y : ℝ) :
    generalUnderutilRevNorm B zT y = normTransitCostGapFull B zT y * (1 - y) := by rfl

lemma generalUnderutilRevNorm_at_share (B : Bottleneck) (zT : ℝ → ℝ) :
    generalUnderutilRevNorm B zT (transitCongestionShare B) = generalStaticRevNorm B zT 1 := by
  rw [generalUnderutilRevNorm_def, generalStaticRevNorm_def, normTransitCostGapFull_at_share]
  ring

lemma generalDynamicRevNorm_one (B : Bottleneck) (zT : ℝ → ℝ) :
    generalDynamicRevNorm B zT 1 = generalStaticRevNorm B zT 1 := by
  rw [generalDynamicRevNorm_def, generalStaticRevNorm_def]; ring

/-- Nonnegative-toll feasibility set `{f ∈ [0, 1] | 1 - f ≤ g(f)}` (`eq:feasibility-g`). -/
def generalStaticFeasible (B : Bottleneck) (zT : ℝ → ℝ) : Set ℝ :=
  {f ∈ Set.Icc 0 1 | 1 - f ≤ normTransitCostGap B zT f}

lemma mem_generalStaticFeasible_iff (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    f ∈ generalStaticFeasible B zT ↔ f ∈ Set.Icc 0 1 ∧ 1 - f ≤ normTransitCostGap B zT f :=
  Iff.rfl

/-- Optimal static toll revenue `R_s^*` across both queue-present `[0, H]` and under-utilized
`[H, Λ]` transit ridership regimes. -/
noncomputable def generalStaticOptRev (B : Bottleneck) (zT : ℝ → ℝ) : ℝ :=
  B.totalDemand * B.maxWaitNoOutside *
    sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
      (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1))

lemma generalStaticOptRev_def (B : Bottleneck) (zT : ℝ → ℝ) :
    generalStaticOptRev B zT =
      B.totalDemand * B.maxWaitNoOutside *
        sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
          (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) := by rfl

/-- Optimal dynamic toll revenue `R_d^*` across both queue-present `[0, H]` and under-utilized
`[H, Λ]` transit ridership regimes. -/
noncomputable def generalDynamicOptRev (B : Bottleneck) (zT : ℝ → ℝ) : ℝ :=
  B.totalDemand * B.maxWaitNoOutside *
    sSup ((generalDynamicRevNorm B zT '' generalStaticFeasible B zT) ∪
      (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1))

lemma generalDynamicOptRev_def (B : Bottleneck) (zT : ℝ → ℝ) :
    generalDynamicOptRev B zT =
      B.totalDemand * B.maxWaitNoOutside *
        sSup ((generalDynamicRevNorm B zT '' generalStaticFeasible B zT) ∪
          (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) := by rfl

/-- Normalized excess static system cost `C_s(f) = q f g(f) + (1 - q) f (1 - f) +
((1 + q) / 2)(1 - f)^2` (`arxiv_oct2026.tex:2892`). -/
noncomputable def generalStaticSystemCostNorm (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  transitCongestionShare B * f * normTransitCostGap B zT f +
    (1 - transitCongestionShare B) * f * (1 - f) +
    (1 + transitCongestionShare B) / 2 * (1 - f) ^ 2

lemma generalStaticSystemCostNorm_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    generalStaticSystemCostNorm B zT f =
      transitCongestionShare B * f * normTransitCostGap B zT f +
        (1 - transitCongestionShare B) * f * (1 - f) +
        (1 + transitCongestionShare B) / 2 * (1 - f) ^ 2 := by rfl

lemma generalStaticSystemCostNorm_one (B : Bottleneck) (zT : ℝ → ℝ) :
    generalStaticSystemCostNorm B zT 1 =
      transitCongestionShare B * normTransitCostGap B zT 1 := by
  rw [generalStaticSystemCostNorm_def]; ring

/-- Static toll system cost `SC_s(f) = z_C Λ + Λ T_C C_s(f)` for `f ∈ [0, 1]`. -/
noncomputable def generalStaticSystemCost (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  B.carCost * B.totalDemand +
    B.totalDemand * B.maxWaitNoOutside * generalStaticSystemCostNorm B zT f

lemma generalStaticSystemCost_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    generalStaticSystemCost B zT f =
      B.carCost * B.totalDemand +
        B.totalDemand * B.maxWaitNoOutside * generalStaticSystemCostNorm B zT f := by rfl

/-- Under-utilized (`n = Λ y ≥ H`) system cost `z_C Λ + Λ y (z_T(Λ y) - z_C)`. -/
noncomputable def generalUnderutilSystemCost (B : Bottleneck) (zT : ℝ → ℝ) (y : ℝ) : ℝ :=
  B.carCost * B.totalDemand + B.totalDemand * y * (zT (B.totalDemand * y) - B.carCost)

lemma generalUnderutilSystemCost_def (B : Bottleneck) (zT : ℝ → ℝ) (y : ℝ) :
    generalUnderutilSystemCost B zT y =
      B.carCost * B.totalDemand + B.totalDemand * y * (zT (B.totalDemand * y) - B.carCost) := by
  rfl

/-- Planner objective `h_g(f) = f g(f) + (1 - f)^2 / 2` on `[0, 1]`. -/
noncomputable def generalMinSystemCostObj (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  f * normTransitCostGap B zT f + (1 - f) ^ 2 / 2

lemma generalMinSystemCostObj_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    generalMinSystemCostObj B zT f =
      f * normTransitCostGap B zT f + (1 - f) ^ 2 / 2 := by rfl

/-- Minimum normalized excess system cost factor `m_g = inf_{f ∈ [0, 1]} h_g(f)`. -/
noncomputable def generalMinSystemCostFactor (B : Bottleneck) (zT : ℝ → ℝ) : ℝ :=
  sInf (generalMinSystemCostObj B zT '' Set.Icc 0 1)

lemma generalMinSystemCostFactor_def (B : Bottleneck) (zT : ℝ → ℝ) :
    generalMinSystemCostFactor B zT = sInf (generalMinSystemCostObj B zT '' Set.Icc 0 1) := by rfl

/-- Planner system cost `z_C Λ + Λ T_C q h_g(f)` for transit ridership `H f` (`f ∈ [0, 1]`). -/
noncomputable def generalPlannerSystemCost (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) : ℝ :=
  B.carCost * B.totalDemand +
    B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
      generalMinSystemCostObj B zT f

lemma generalPlannerSystemCost_def (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    generalPlannerSystemCost B zT f =
      B.carCost * B.totalDemand +
        B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
          generalMinSystemCostObj B zT f := by rfl

/-- Minimum achievable system cost `SC^*` across all transit ridership choices `n ∈ [0, Λ]`. -/
noncomputable def generalMinSystemCost (B : Bottleneck) (zT : ℝ → ℝ) : ℝ :=
  sInf ((generalPlannerSystemCost B zT '' Set.Icc 0 1) ∪
    (generalUnderutilSystemCost B zT '' Set.Icc (transitCongestionShare B) 1))

lemma generalMinSystemCost_def (B : Bottleneck) (zT : ℝ → ℝ) :
    generalMinSystemCost B zT =
      sInf ((generalPlannerSystemCost B zT '' Set.Icc 0 1) ∪
        (generalUnderutilSystemCost B zT '' Set.Icc (transitCongestionShare B) 1)) := by rfl

/-! ### Bridge Theorems to Canonical `Bottleneck` Equilibria -/

lemma generalStatic_Bf_congested (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (f : ℝ) :
    ({ B with transitCost := zT (queueElimTransitMass B * f) } : Bottleneck).IsCongested := by
  simpa [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def] using hc

lemma generalStatic_toll_lo (B : Bottleneck) (zT : ℝ → ℝ) {f : ℝ}
    (hf : f ∈ generalStaticFeasible B zT) :
    let Bf : Bottleneck := { B with transitCost := zT (queueElimTransitMass B * f) }
    max 0 (Bf.costDiff - Bf.maxWaitNoOutside) ≤
      B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f)) := by
  intro Bf
  have hTC : B.maxWaitNoOutside ≠ 0 := B.maxWaitNoOutside_pos.ne'
  have h0 : 0 ≤ B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f)) :=
    mul_nonneg B.maxWaitNoOutside_pos.le (sub_nonneg.mpr hf.2)
  have h1 : Bf.costDiff - Bf.maxWaitNoOutside ≤
      B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f)) := by
    have hid : Bf.costDiff - B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f)) =
        B.maxWaitNoOutside * (1 - f) := by
      dsimp only [Bf]; rw [Bottleneck.costDiff_def, normTransitCostGap_def]; field_simp; ring
    have hle : B.maxWaitNoOutside * (1 - f) ≤ B.maxWaitNoOutside :=
      mul_le_of_le_one_right B.maxWaitNoOutside_pos.le (by linarith [hf.1.1])
    have hT : Bf.maxWaitNoOutside = B.maxWaitNoOutside := by
      rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.maxWaitNoOutside_def]
    linarith
  exact max_le h0 h1

lemma generalStatic_toll_hi (B : Bottleneck) (zT : ℝ → ℝ) {f : ℝ}
    (hf : f ∈ generalStaticFeasible B zT) :
    let Bf : Bottleneck := { B with transitCost := zT (queueElimTransitMass B * f) }
    B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f)) ≤ Bf.costDiff := by
  intro Bf
  have hTC : B.maxWaitNoOutside ≠ 0 := B.maxWaitNoOutside_pos.ne'
  have hid : Bf.costDiff - B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f)) =
      B.maxWaitNoOutside * (1 - f) := by
    dsimp only [Bf]; rw [Bottleneck.costDiff_def, normTransitCostGap_def]; field_simp; ring
  have hnn : 0 ≤ B.maxWaitNoOutside * (1 - f) :=
    mul_nonneg B.maxWaitNoOutside_pos.le (sub_nonneg.mpr hf.1.2)
  linarith

/-- **Bridge Theorem (Static Revenue):** At transit ridership `n = H f`
(`f ∈ generalStaticFeasible`), `Λ T_C S_g(f)` equals the exact equilibrium integral revenue of
`staticTollEq` on `B_f := { B with transitCost := zT (H f) }` under static toll
`τ = T_C (g(f) - (1 - f))`. -/
theorem generalStaticRevNorm_eq_staticTollEq_revenue (B : Bottleneck) (zT : ℝ → ℝ)
    (hc : B.IsCongested) {f : ℝ} (hf : f ∈ generalStaticFeasible B zT) :
    let Bf : Bottleneck := { B with transitCost := zT (queueElimTransitMass B * f) }
    let τ : ℝ := B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f))
    have hc' : Bf.IsCongested := generalStatic_Bf_congested B zT hc f
    have hτ_lo : max 0 (Bf.costDiff - Bf.maxWaitNoOutside) ≤ τ :=
      generalStatic_toll_lo B zT hf
    have hτ_hi : τ ≤ Bf.costDiff := generalStatic_toll_hi B zT hf
    B.totalDemand * B.maxWaitNoOutside * generalStaticRevNorm B zT f =
      (staticTollEq Bf τ hc' hτ_lo hτ_hi).revenue ∧
    B.totalDemand * B.maxWaitNoOutside * generalStaticRevNorm B zT f =
      staticRevenue Bf τ := by
  intro Bf τ hc' hτ_lo hτ_hi
  rw [← staticRevenue_eq_staticTollEq_revenue Bf τ hc' hτ_lo hτ_hi]
  have hlo : Bf.costDiff - Bf.maxWaitNoOutside ≤ τ := le_trans (le_max_right _ _) hτ_lo
  rw [staticRevenue_of_mem Bf hlo hτ_hi]
  have hTC : B.maxWaitNoOutside ≠ 0 := B.maxWaitNoOutside_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hid1 : Bf.costDiff - τ = B.maxWaitNoOutside * (1 - f) := by
    dsimp only [Bf, τ]; rw [Bottleneck.costDiff_def, normTransitCostGap_def]; field_simp; ring
  have hT : Bf.maxWaitNoOutside = B.maxWaitNoOutside := by
    rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.maxWaitNoOutside_def]
  have harr : Bf.arrivalRate = B.arrivalRate := by
    rw [Bottleneck.arrivalRate_def, Bottleneck.arrivalRate_def]
  rw [transitUsers_def, hT, hid1, show Bf.totalDemand = B.totalDemand from rfl,
    show Bf.capacity = B.capacity from rfl, harr, generalStaticRevNorm_def,
    transitCongestionShare_def, Bottleneck.capacityRatio_def]
  dsimp only [τ]
  simp only [and_self]
  field_simp; ring

/-- **Bridge Theorem (Dynamic Revenue):** At transit ridership `n = H f`, `Λ T_C D_g(f)` equals
`dynamicRevOfFrac { B with transitCost := zT (H f) } f`. -/
theorem generalDynamicRevNorm_eq_dynamicRevOfFrac (B : Bottleneck) (zT : ℝ → ℝ) (f : ℝ) :
    let Bf : Bottleneck := { B with transitCost := zT (queueElimTransitMass B * f) }
    B.totalDemand * B.maxWaitNoOutside * generalDynamicRevNorm B zT f =
      dynamicRevOfFrac Bf f := by
  intro Bf
  have hD := B.hDemand_pos.ne'; have hTC := B.maxWaitNoOutside_pos.ne'
  have hμ := B.hCapacity_pos.ne'; have hlam := B.arrivalRate_pos.ne'
  have hs := B.schedCoeff_pos.ne'
  have hsh : Bf.schedCoeff = B.schedCoeff := by
    rw [Bottleneck.schedCoeff_def, Bottleneck.schedCoeff_def]
  have hrat : Bf.capacityRatio = B.capacityRatio := by
    rw [Bottleneck.capacityRatio_def, Bottleneck.capacityRatio_def,
      Bottleneck.arrivalRate_def, Bottleneck.arrivalRate_def]
  rw [dynamicRevOfFrac_def, show Bf.totalDemand = B.totalDemand from rfl,
    show Bf.capacity = B.capacity from rfl, hsh, hrat, Bottleneck.costDiff_def]
  dsimp only [Bf]
  rw [generalDynamicRevNorm_def, normTransitCostGap_def, transitCongestionShare_def,
    B.maxWaitNoOutside_eq_mul_schedCoeff, Bottleneck.capacityRatio_def]
  field_simp; ring

/-- **Bridge Theorem (Static System Cost):** At transit ridership `n = H f`
(`f ∈ generalStaticFeasible`), `generalStaticSystemCost B zT f` equals the equilibrium
`systemCost` of `staticTrapezoidalEq` on `B_f := { B with transitCost := zT (H f) }` under static
toll `τ = T_C (g(f) - (1 - f))`. -/
theorem generalStaticSystemCost_eq_staticTrapezoidalEq (B : Bottleneck) (zT : ℝ → ℝ)
    (hc : B.IsCongested) {f : ℝ} (hf : f ∈ generalStaticFeasible B zT) :
    let Bf : Bottleneck := { B with transitCost := zT (queueElimTransitMass B * f) }
    let τ : ℝ := B.maxWaitNoOutside * (normTransitCostGap B zT f - (1 - f))
    have hc' : Bf.IsCongested := generalStatic_Bf_congested B zT hc f
    have hτ_lo : max 0 (Bf.costDiff - Bf.maxWaitNoOutside) ≤ τ :=
      generalStatic_toll_lo B zT hf
    have hτ_hi : τ ≤ Bf.costDiff := generalStatic_toll_hi B zT hf
    generalStaticSystemCost B zT f =
      (staticTrapezoidalEq Bf τ hc' hτ_lo hτ_hi).systemCost := by
  intro Bf τ hc' hτ_lo hτ_hi
  rw [staticTrapezoidalEq_systemCost_eq_mixed Bf τ hc' hτ_lo hτ_hi,
    mixedStaticSystemCost_eq_normalized]
  have hD := B.hDemand_pos.ne'; have hμ := B.hCapacity_pos.ne'
  have hlam := B.arrivalRate_pos.ne'; have he := B.hEarly_pos.ne'
  have hL := B.hLate_pos.ne'; have heL := B.early_add_late_pos.ne'
  have hTC := B.maxWaitNoOutside_pos.ne'
  have hid : Bf.costDiff - τ = B.maxWaitNoOutside * (1 - f) := by
    dsimp only [Bf, τ]; rw [Bottleneck.costDiff_def, normTransitCostGap_def]
    field_simp; ring
  have hT : Bf.maxWaitNoOutside = B.maxWaitNoOutside := by
    rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.maxWaitNoOutside_def]
  have harr : Bf.arrivalRate = B.arrivalRate := by
    rw [Bottleneck.arrivalRate_def, Bottleneck.arrivalRate_def]
  rw [hid, hT, show Bf.totalDemand = B.totalDemand from rfl,
    show Bf.capacity = B.capacity from rfl, harr, show Bf.carCost = B.carCost from rfl,
    show Bf.earlyPenalty = B.earlyPenalty from rfl, show Bf.latePenalty = B.latePenalty from rfl,
    show Bf.transitCost = zT (queueElimTransitMass B * f) from rfl, generalStaticSystemCost_def,
    generalStaticSystemCostNorm_def, normTransitCostGap_def, transitCongestionShare_def,
    Bottleneck.capacityRatio_def, Bottleneck.maxWaitNoOutside_def]
  field_simp; ring

/-- **Bridge Theorem (Minimum System Cost):** For constant transit cost `zT ≡ B.transitCost`
with `0 ≤ B.costDiff`, `generalMinSystemCost B zT` recovers `minSystemCost B` from
`SystemCostBounds.lean`. -/
theorem generalMinSystemCost_eq_minSystemCost_of_const (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    generalMinSystemCost B (fun _ ↦ B.transitCost) = minSystemCost B := by
  set zT : ℝ → ℝ := fun _ ↦ B.transitCost
  have hTC := B.maxWaitNoOutside_pos
  have hq := transitCongestionShare_pos B hc
  have hq1 := transitCongestionShare_lt_one B
  have hg_const : ∀ f : ℝ, normTransitCostGap B zT f = B.costDiff / B.maxWaitNoOutside := by
    intro f; rw [normTransitCostGap_def, Bottleneck.costDiff_def]
  have hgd_eq : ∀ f : ℝ,
      generalPlannerSystemCost B zT f = gonzalesDaganzoObj B (f * B.rushDuration) := by
    intro f
    rw [generalPlannerSystemCost_def, generalMinSystemCostObj_def, hg_const,
      gonzalesDaganzoObj_def, transitCongestionShare_def, Bottleneck.capacityRatio_def,
      B.maxWaitNoOutside_eq_mul_schedCoeff, ← B.demand_div_arrivalRate]
    have hD := B.hDemand_pos.ne'; have hμ := B.hCapacity_pos.ne'
    have hlam := B.arrivalRate_pos.ne'; have hs := B.schedCoeff_pos.ne'
    rw [Bottleneck.costDiff_def]; field_simp; ring
  have hset_ne : ((generalPlannerSystemCost B zT '' Set.Icc 0 1) ∪
      (generalUnderutilSystemCost B zT '' Set.Icc (transitCongestionShare B) 1)).Nonempty :=
    ⟨_, Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  have htr_sub : 0 ≤ B.transitCost - B.carCost := by rwa [← Bottleneck.costDiff_def]
  apply le_antisymm
  · refine csInf_le ?_ ?_
    · refine ⟨B.carCost * B.totalDemand, ?_⟩
      rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
      · rw [generalPlannerSystemCost_def, generalMinSystemCostObj_def, hg_const]
        have hnn := mul_nonneg (mul_nonneg (mul_nonneg B.hDemand_pos.le hTC.le) hq.le)
          (add_nonneg (mul_nonneg hf.1 (div_nonneg hdiff hTC.le)) (div_nonneg (sq_nonneg (1 - f))
            two_pos.le))
        linarith
      · rw [generalUnderutilSystemCost_def]
        have hy0 : 0 ≤ y := hq.le.trans hy.1
        have hnn := mul_nonneg (mul_nonneg B.hDemand_pos.le hy0) htr_sub
        linarith
    · left
      have hopt_mem := optTransitWindow_mem B
      refine ⟨optTransitWindow B / B.rushDuration,
        ⟨div_nonneg hopt_mem.1 B.rushDuration_pos.le,
          (div_le_one B.rushDuration_pos).mpr hopt_mem.2⟩, ?_⟩
      rw [hgd_eq, div_mul_cancel₀ _ B.rushDuration_pos.ne',
        gonzalesDaganzoObj_optTransitWindow B hdiff]
  · refine le_csInf hset_ne ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [hgd_eq]
      exact minSystemCost_le_gonzalesDaganzo B hc
        ⟨mul_nonneg hf.1 B.rushDuration_pos.le,
          mul_le_of_le_one_left B.rushDuration_pos.le hf.2⟩
    · have h1 : generalPlannerSystemCost B zT 1 ≤ generalUnderutilSystemCost B zT y := by
        rw [generalPlannerSystemCost_def, generalMinSystemCostObj_def, hg_const,
          generalUnderutilSystemCost_def]
        have hrew : B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
            (1 * (B.costDiff / B.maxWaitNoOutside) + (1 - 1) ^ 2 / 2) =
            B.totalDemand * transitCongestionShare B * (B.transitCost - B.carCost) := by
          rw [Bottleneck.costDiff_def]; field_simp [hTC.ne']; ring
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hy.1 (mul_nonneg B.hDemand_pos.le htr_sub)
        linarith
      have hmin1 : minSystemCost B ≤ generalPlannerSystemCost B zT 1 := by
        rw [hgd_eq, one_mul]
        exact minSystemCost_le_gonzalesDaganzo B hc ⟨B.rushDuration_pos.le, le_rfl⟩
      exact hmin1.trans h1

/-! ### Revenue Guarantee under Non-Decreasing Transit Costs (`thm:general-transit-revenue`) -/

private lemma normTransitCostGap_monotoneOn (B : Bottleneck) (zT : ℝ → ℝ)
    (hc : B.IsCongested) (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand)) :
    MonotoneOn (normTransitCostGap B zT) (Set.Icc 0 1) := by
  intro f₁ hf₁ f₂ hf₂ hle
  have hH_nn := (queueElimTransitMass_pos B hc).le
  have hH_le := queueElimTransitMass_le_totalDemand B
  have hm₁ : queueElimTransitMass B * f₁ ∈ Set.Icc 0 B.totalDemand :=
    ⟨mul_nonneg hH_nn hf₁.1, (mul_le_of_le_one_right hH_nn hf₁.2).trans hH_le⟩
  have hm₂ : queueElimTransitMass B * f₂ ∈ Set.Icc 0 B.totalDemand :=
    ⟨mul_nonneg hH_nn hf₂.1, (mul_le_of_le_one_right hH_nn hf₂.2).trans hH_le⟩
  rw [normTransitCostGap_def, normTransitCostGap_def]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (hzT_mono hm₁ hm₂ (mul_le_mul_of_nonneg_left hle hH_nn)) B.carCost)
    B.maxWaitNoOutside_pos.le

private lemma normTransitCostGap_nonneg (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n) {f : ℝ} (hf : f ∈ Set.Icc 0 1) :
    0 ≤ normTransitCostGap B zT f := by
  have hH_nn := (queueElimTransitMass_pos B hc).le
  have hH_le := queueElimTransitMass_le_totalDemand B
  have hm : queueElimTransitMass B * f ∈ Set.Icc 0 B.totalDemand :=
    ⟨mul_nonneg hH_nn hf.1, (mul_le_of_le_one_right hH_nn hf.2).trans hH_le⟩
  rw [normTransitCostGap_def]
  exact div_nonneg (sub_nonneg.mpr (hzT_ge _ hm)) B.maxWaitNoOutside_pos.le

private lemma normTransitCostGapFull_nonneg (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n)
    {y : ℝ} (hy : y ∈ Set.Icc (transitCongestionShare B) 1) :
    0 ≤ normTransitCostGapFull B zT y := by
  have hq := (transitCongestionShare_pos B hc).le
  have hm : B.totalDemand * y ∈ Set.Icc 0 B.totalDemand :=
    ⟨mul_nonneg B.hDemand_pos.le (hq.trans hy.1), mul_le_of_le_one_right B.hDemand_pos.le hy.2⟩
  rw [normTransitCostGapFull_def]
  exact div_nonneg (sub_nonneg.mpr (hzT_ge _ hm)) B.maxWaitNoOutside_pos.le

private lemma one_mem_generalStaticFeasible (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n) :
    (1 : ℝ) ∈ generalStaticFeasible B zT := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [sub_self]
  exact normTransitCostGap_nonneg B zT hc hzT_ge ⟨zero_le_one, le_rfl⟩

private lemma generalRevSets_bddAbove (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n) :
    BddAbove ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
        (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) ∧
      BddAbove ((generalDynamicRevNorm B zT '' generalStaticFeasible B zT) ∪
        (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) := by
  set M := (zT B.totalDemand - B.carCost) / B.maxWaitNoOutside
  have hM_nn : 0 ≤ M :=
    div_nonneg (sub_nonneg.mpr (hzT_ge B.totalDemand ⟨B.hDemand_pos.le, le_rfl⟩))
      B.maxWaitNoOutside_pos.le
  have hq_nn := (transitCongestionShare_pos B hc).le
  have hq_lt := transitCongestionShare_lt_one B
  have hg_le_M : ∀ f ∈ Set.Icc 0 1, normTransitCostGap B zT f ≤ M := by
    intro f hf
    have hH_nn := (queueElimTransitMass_pos B hc).le
    have hH_le := queueElimTransitMass_le_totalDemand B
    have hm : queueElimTransitMass B * f ∈ Set.Icc 0 B.totalDemand :=
      ⟨mul_nonneg hH_nn hf.1, (mul_le_of_le_one_right hH_nn hf.2).trans hH_le⟩
    rw [normTransitCostGap_def]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (hzT_mono hm ⟨B.hDemand_pos.le, le_rfl⟩ hm.2) B.carCost)
      B.maxWaitNoOutside_pos.le
  have hgT_le_M : ∀ y ∈ Set.Icc (transitCongestionShare B) 1,
      normTransitCostGapFull B zT y ≤ M := by
    intro y hy
    have hm : B.totalDemand * y ∈ Set.Icc 0 B.totalDemand :=
      ⟨mul_nonneg B.hDemand_pos.le (hq_nn.trans hy.1),
        mul_le_of_le_one_right B.hDemand_pos.le hy.2⟩
    rw [normTransitCostGapFull_def]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (hzT_mono hm ⟨B.hDemand_pos.le, le_rfl⟩ hm.2) B.carCost)
      B.maxWaitNoOutside_pos.le
  have hU_le_M : ∀ y ∈ Set.Icc (transitCongestionShare B) 1,
      generalUnderutilRevNorm B zT y ≤ M := by
    intro y hy
    rw [generalUnderutilRevNorm_def]
    calc normTransitCostGapFull B zT y * (1 - y)
        ≤ M * 1 := mul_le_mul (hgT_le_M y hy) (by linarith [hq_nn, hy.1])
          (sub_nonneg.mpr hy.2) hM_nn
      _ = M := mul_one M
  have h1qf : ∀ f ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 1 - transitCongestionShare B * f ∧ 1 - transitCongestionShare B * f ≤ 1 :=
    fun f hf ↦ ⟨by nlinarith [hf.1, hf.2, hq_nn, hq_lt], by nlinarith [hf.1, hq_nn]⟩
  constructor
  · refine ⟨M, ?_⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [generalStaticRevNorm_def]
      calc (normTransitCostGap B zT f - (1 - f)) * (1 - transitCongestionShare B * f)
          ≤ M * 1 := mul_le_mul (by linarith [hg_le_M f hf.1, hf.1.2])
            (h1qf f hf.1).2 (h1qf f hf.1).1 hM_nn
        _ = M := mul_one M
    · exact hU_le_M y hy
  · refine ⟨M, ?_⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [generalDynamicRevNorm_def]
      have hprod : normTransitCostGap B zT f * (1 - transitCongestionShare B * f) ≤ M := by
        calc normTransitCostGap B zT f * (1 - transitCongestionShare B * f)
            ≤ M * 1 := mul_le_mul (hg_le_M f hf.1) (h1qf f hf.1).2 (h1qf f hf.1).1 hM_nn
          _ = M := mul_one M
      linarith [div_nonneg (sq_nonneg (1 - f)) two_pos.le]
    · exact hU_le_M y hy

/-- **Theorem `thm:general-transit-revenue` (Revenue Guarantee under General Transit Costs):**
Suppose `μ < λ` and `z_T` is non-decreasing on `[0, Λ]` with `z_T(n) ≥ z_C` for all `n ∈ [0, Λ]`.
Then `R_s^* ≥ (1 / 2) R_d^*`. -/
theorem general_transit_revenue_guarantee (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n) :
    (1 / 2 : ℝ) * generalDynamicOptRev B zT ≤ generalStaticOptRev B zT := by
  have h1_mem := one_mem_generalStaticFeasible B zT hc hzT_ge
  have hbds := generalRevSets_bddAbove B zT hc hzT_mono hzT_ge
  have hne_stat : ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
      (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)).Nonempty :=
    ⟨_, Or.inl ⟨1, h1_mem, rfl⟩⟩
  have hne_dyn : ((generalDynamicRevNorm B zT '' generalStaticFeasible B zT) ∪
      (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)).Nonempty :=
    ⟨_, Or.inl ⟨1, h1_mem, rfl⟩⟩
  have hsup_le : (1 / 2 : ℝ) *
      sSup ((generalDynamicRevNorm B zT '' generalStaticFeasible B zT) ∪
        (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) ≤
      sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
        (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) := by
    suffices h2 :
        sSup ((generalDynamicRevNorm B zT '' generalStaticFeasible B zT) ∪
          (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) ≤
        2 * sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
          (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) by linarith
    refine csSup_le hne_dyn ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
    · set fHat : ℝ := (1 + f) / 2
      have hfHat_mem_icc : fHat ∈ Set.Icc 0 1 :=
        ⟨by dsimp only [fHat]; linarith [hf.1.1], by dsimp only [fHat]; linarith [hf.1.2]⟩
      have hf_le_fHat : f ≤ fHat := by dsimp only [fHat]; linarith [hf.1.2]
      have hg_mono := normTransitCostGap_monotoneOn B zT hc hzT_mono hf.1 hfHat_mem_icc hf_le_fHat
      have hfHat_feas : fHat ∈ generalStaticFeasible B zT :=
        ⟨hfHat_mem_icc, by dsimp only [fHat]; linarith [hf.2, hf.1.2]⟩
      have hS_le : generalStaticRevNorm B zT fHat ≤
          sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
            (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) :=
        le_csSup hbds.1 (Or.inl ⟨fHat, hfHat_feas, rfl⟩)
      have hdiff_id :
          generalStaticRevNorm B zT fHat - (1 / 2 : ℝ) * generalDynamicRevNorm B zT f =
            (normTransitCostGap B zT fHat - normTransitCostGap B zT f) *
                (1 - transitCongestionShare B * fHat) +
              (1 - transitCongestionShare B) / 4 *
                ((1 - f) ^ 2 - 2 * (1 - f) + 2 * normTransitCostGap B zT f) := by
        rw [generalStaticRevNorm_def, generalDynamicRevNorm_def]
        dsimp only [fHat]; ring
      have hq_pos := transitCongestionShare_pos B hc
      have hq_lt := transitCongestionShare_lt_one B
      have h1qf : 0 ≤ 1 - transitCongestionShare B * fHat := by
        nlinarith [hfHat_mem_icc.1, hfHat_mem_icc.2, hq_pos, hq_lt]
      have hterm1 : 0 ≤ (normTransitCostGap B zT fHat - normTransitCostGap B zT f) *
          (1 - transitCongestionShare B * fHat) :=
        mul_nonneg (sub_nonneg.mpr hg_mono) h1qf
      have hterm2 : 0 ≤ (1 - transitCongestionShare B) / 4 *
          ((1 - f) ^ 2 - 2 * (1 - f) + 2 * normTransitCostGap B zT f) := by
        refine mul_nonneg (div_nonneg (sub_nonneg.mpr hq_lt.le) (by norm_num)) ?_
        have hsq : 0 ≤ (1 - f) ^ 2 := sq_nonneg _
        linarith [hf.2]
      linarith
    · have hU_nn : 0 ≤ generalUnderutilRevNorm B zT y := by
        rw [generalUnderutilRevNorm_def]
        exact mul_nonneg (normTransitCostGapFull_nonneg B zT hc hzT_ge hy) (sub_nonneg.mpr hy.2)
      have hU_le : generalUnderutilRevNorm B zT y ≤
          sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
            (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) :=
        le_csSup hbds.1 (Or.inr ⟨y, hy, rfl⟩)
      linarith
  rw [generalDynamicOptRev_def, generalStaticOptRev_def]
  have hcoef : 0 ≤ B.totalDemand * B.maxWaitNoOutside :=
    mul_nonneg B.hDemand_pos.le B.maxWaitNoOutside_pos.le
  calc (1 / 2 : ℝ) * (B.totalDemand * B.maxWaitNoOutside * _)
      = B.totalDemand * B.maxWaitNoOutside * ((1 / 2 : ℝ) * _) := by ring
    _ ≤ B.totalDemand * B.maxWaitNoOutside * _ := mul_le_mul_of_nonneg_left hsup_le hcoef

/-! ### System Cost Guarantees (`thm:general-transit-sc`) -/

private lemma normTransitCostGap_continuousOn (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B))) :
    ContinuousOn (normTransitCostGap B zT) (Set.Icc 0 1) := by
  have hzT_cont : ContinuousOn zT (Set.Icc 0 (queueElimTransitMass B)) := hzT_diff.continuousOn
  have hH_nn := (queueElimTransitMass_pos B hc).le
  have hmap : Set.MapsTo (fun f : ℝ ↦ queueElimTransitMass B * f) (Set.Icc 0 1)
      (Set.Icc 0 (queueElimTransitMass B)) := by
    intro f hf
    exact ⟨mul_nonneg hH_nn hf.1, mul_le_of_le_one_right hH_nn hf.2⟩
  have hcomp : ContinuousOn (fun f : ℝ ↦ zT (queueElimTransitMass B * f)) (Set.Icc 0 1) :=
    hzT_cont.comp (continuous_const.mul continuous_id).continuousOn hmap
  exact (hcomp.sub continuousOn_const).div_const B.maxWaitNoOutside

private lemma generalStaticRevNorm_continuousOn (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B))) :
    ContinuousOn (generalStaticRevNorm B zT) (Set.Icc 0 1) := by
  have hg := normTransitCostGap_continuousOn B zT hc hzT_diff
  have h1 : ContinuousOn (fun f : ℝ ↦ normTransitCostGap B zT f - (1 - f)) (Set.Icc 0 1) :=
    hg.sub (continuous_const.sub continuous_id).continuousOn
  have h2 : ContinuousOn (fun f : ℝ ↦ 1 - transitCongestionShare B * f) (Set.Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  exact h1.mul h2

private lemma generalMinSystemCostObj_continuousOn (B : Bottleneck) (zT : ℝ → ℝ)
    (hc : B.IsCongested)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B))) :
    ContinuousOn (generalMinSystemCostObj B zT) (Set.Icc 0 1) := by
  have hg := normTransitCostGap_continuousOn B zT hc hzT_diff
  have h1 : ContinuousOn (fun f : ℝ ↦ f * normTransitCostGap B zT f) (Set.Icc 0 1) :=
    continuousOn_id.mul hg
  have h2 : ContinuousOn (fun f : ℝ ↦ (1 - f) ^ 2 / 2) (Set.Icc 0 1) :=
    (((continuous_const.sub continuous_id).pow 2).div_const 2).continuousOn
  exact h1.add h2

private lemma generalStaticFeasible_isCompact (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B))) :
    IsCompact (generalStaticFeasible B zT) := by
  have hg := normTransitCostGap_continuousOn B zT hc hzT_diff
  have hcont : ContinuousOn (fun f : ℝ ↦ normTransitCostGap B zT f - (1 - f)) (Set.Icc 0 1) :=
    hg.sub (continuous_const.sub continuous_id).continuousOn
  have hclosed_in : IsClosed {f : Set.Icc (0 : ℝ) 1 |
      0 ≤ normTransitCostGap B zT f.1 - (1 - f.1)} :=
    isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hcont)
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcomp_in : IsCompact {f : Set.Icc (0 : ℝ) 1 |
      0 ≤ normTransitCostGap B zT f.1 - (1 - f.1)} :=
    hclosed_in.isCompact
  have hpre : generalStaticFeasible B zT =
      Subtype.val '' {f : Set.Icc (0 : ℝ) 1 |
        0 ≤ normTransitCostGap B zT f.1 - (1 - f.1)} := by
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_generalStaticFeasible_iff]
    constructor
    · intro hf; exact ⟨hf.1, sub_nonneg.mpr hf.2⟩
    · rintro ⟨hf, hsub⟩; exact ⟨hf, sub_nonneg.mp hsub⟩
  rw [hpre]
  exact hcomp_in.image continuous_subtype_val

private lemma generalMinSystemCostFactor_pos_and_le (B : Bottleneck) (zT : ℝ → ℝ)
    (hc : B.IsCongested)
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B)))
    (hG_pos : 0 < normTransitCostGap B zT 1) :
    0 < generalMinSystemCostFactor B zT ∧
      generalMinSystemCostFactor B zT ≤ normTransitCostGap B zT 1 := by
  have hcont := generalMinSystemCostObj_continuousOn B zT hc hzT_diff
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨1, zero_le_one, le_rfl⟩
  obtain ⟨f_min, hf_mem, hf_isMin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hm_eq : generalMinSystemCostFactor B zT = generalMinSystemCostObj B zT f_min := by
    rw [generalMinSystemCostFactor_def]
    apply le_antisymm
    · exact csInf_le (isCompact_Icc.image_of_continuousOn hcont).bddBelow ⟨f_min, hf_mem, rfl⟩
    · refine le_csInf ⟨generalMinSystemCostObj B zT f_min, f_min, hf_mem, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hf_isMin hf
  have hpos : 0 < generalMinSystemCostObj B zT f_min := by
    rw [generalMinSystemCostObj_def]
    have hg_nn := normTransitCostGap_nonneg B zT hc hzT_ge hf_mem
    have h1 := mul_nonneg hf_mem.1 hg_nn
    have h2 : 0 ≤ (1 - f_min) ^ 2 / 2 := div_nonneg (sq_nonneg _) two_pos.le
    by_cases hf1 : f_min = 1
    · rw [hf1, one_mul, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
      exact hG_pos
    · have h2_pos : 0 < (1 - f_min) ^ 2 / 2 :=
        div_pos (sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne hf_mem.2 hf1))) two_pos
      linarith
  have hle_G : generalMinSystemCostObj B zT f_min ≤ normTransitCostGap B zT 1 := by
    have h1 : generalMinSystemCostObj B zT f_min ≤ generalMinSystemCostObj B zT 1 :=
      hf_isMin ⟨zero_le_one, le_rfl⟩
    have h2 : generalMinSystemCostObj B zT 1 = normTransitCostGap B zT 1 := by
      rw [generalMinSystemCostObj_def, one_mul, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
    linarith
  rw [hm_eq]
  exact ⟨hpos, hle_G⟩

private lemma generalMinSystemCost_ge_factor (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B))) :
    B.carCost * B.totalDemand +
        B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
          generalMinSystemCostFactor B zT ≤
      generalMinSystemCost B zT := by
  have hq_pos := transitCongestionShare_pos B hc
  have hTC_pos := B.maxWaitNoOutside_pos
  have hcont := generalMinSystemCostObj_continuousOn B zT hc hzT_diff
  have hbd_obj : BddBelow (generalMinSystemCostObj B zT '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddBelow
  have hm_le_h : ∀ f ∈ Set.Icc 0 1,
      generalMinSystemCostFactor B zT ≤ generalMinSystemCostObj B zT f := by
    intro f hf
    rw [generalMinSystemCostFactor_def]
    exact csInf_le hbd_obj ⟨f, hf, rfl⟩
  have hm_le_G : generalMinSystemCostFactor B zT ≤ normTransitCostGap B zT 1 := by
    have h1 := hm_le_h 1 ⟨zero_le_one, le_rfl⟩
    rw [generalMinSystemCostObj_def, one_mul, sub_self, zero_pow two_ne_zero, zero_div,
      add_zero] at h1
    exact h1
  have hne_sc : ((generalPlannerSystemCost B zT '' Set.Icc 0 1) ∪
      (generalUnderutilSystemCost B zT '' Set.Icc (transitCongestionShare B) 1)).Nonempty :=
    ⟨_, Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  rw [generalMinSystemCost_def]
  refine le_csInf hne_sc ?_
  rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
  · rw [generalPlannerSystemCost_def]
    have hmul := mul_le_mul_of_nonneg_left (hm_le_h f hf)
      (mul_nonneg (mul_nonneg B.hDemand_pos.le hTC_pos.le) hq_pos.le)
    linarith
  · rw [generalUnderutilSystemCost_def]
    have hH_le : queueElimTransitMass B ≤ B.totalDemand := queueElimTransitMass_le_totalDemand B
    have hH_nn := (queueElimTransitMass_pos B hc).le
    have hHy : queueElimTransitMass B ≤ B.totalDemand * y := by
      rw [queueElimTransitMass_def]
      exact mul_le_mul_of_nonneg_left hy.1 B.hDemand_pos.le
    have hm1 : queueElimTransitMass B ∈ Set.Icc 0 B.totalDemand := ⟨hH_nn, hH_le⟩
    have hm2 : B.totalDemand * y ∈ Set.Icc 0 B.totalDemand :=
      ⟨hH_nn.trans hHy, mul_le_of_le_one_right B.hDemand_pos.le hy.2⟩
    have hz_le : zT (queueElimTransitMass B) - B.carCost ≤ zT (B.totalDemand * y) - B.carCost :=
      sub_le_sub_right (hzT_mono hm1 hm2 hHy) B.carCost
    have hz_nn : 0 ≤ zT (queueElimTransitMass B) - B.carCost :=
      sub_nonneg.mpr (hzT_ge _ hm1)
    have hq_y : transitCongestionShare B * (zT (queueElimTransitMass B) - B.carCost) ≤
        y * (zT (B.totalDemand * y) - B.carCost) :=
      mul_le_mul hy.1 hz_le hz_nn (hq_pos.le.trans hy.1)
    have hG_eq : B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
          normTransitCostGap B zT 1 =
        B.totalDemand * transitCongestionShare B * (zT (queueElimTransitMass B) - B.carCost) := by
      rw [normTransitCostGap_def, mul_one]; field_simp [hTC_pos.ne']
    have hm_mul := mul_le_mul_of_nonneg_left hm_le_G
      (mul_nonneg (mul_nonneg B.hDemand_pos.le hTC_pos.le) hq_pos.le)
    have hdem_mul := mul_le_mul_of_nonneg_left hq_y B.hDemand_pos.le
    linarith

private lemma normTransitCostGap_interior_deriv_props (B : Bottleneck) (zT : ℝ → ℝ)
    (hc : B.IsCongested)
    (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_conv : ConvexOn ℝ (Set.Icc 0 (queueElimTransitMass B)) zT)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B)))
    {f : ℝ} (hf : f ∈ Set.Ioo 0 1) :
    let g' : ℝ := queueElimTransitMass B / B.maxWaitNoOutside *
      deriv zT (queueElimTransitMass B * f)
    HasDerivAt (normTransitCostGap B zT) g' f ∧
      0 ≤ g' ∧
      normTransitCostGap B zT f + (1 - f) * g' ≤ normTransitCostGap B zT 1 := by
  intro g'
  have hH_pos := queueElimTransitMass_pos B hc
  have hTC_pos := B.maxWaitNoOutside_pos
  have hHf_mem : queueElimTransitMass B * f ∈ Set.Ioo 0 (queueElimTransitMass B) :=
    ⟨mul_pos hH_pos hf.1, mul_lt_of_lt_one_right hH_pos hf.2⟩
  have hnhds : Set.Icc 0 (queueElimTransitMass B) ∈ nhds (queueElimTransitMass B * f) :=
    Icc_mem_nhds hHf_mem.1 hHf_mem.2
  have hdiff_at : DifferentiableAt ℝ zT (queueElimTransitMass B * f) :=
    (hzT_diff (queueElimTransitMass B * f) ⟨hHf_mem.1.le, hHf_mem.2.le⟩).differentiableAt hnhds
  have hderiv_zT : HasDerivAt zT (deriv zT (queueElimTransitMass B * f))
      (queueElimTransitMass B * f) := hdiff_at.hasDerivAt
  have hlin : HasDerivAt (fun x : ℝ ↦ queueElimTransitMass B * x)
      (queueElimTransitMass B) f := by
    simpa using (hasDerivAt_id f).const_mul (queueElimTransitMass B)
  have hcomp : HasDerivAt (fun x : ℝ ↦ zT (queueElimTransitMass B * x))
      (deriv zT (queueElimTransitMass B * f) * queueElimTransitMass B) f :=
    hderiv_zT.comp f hlin
  have hg : HasDerivAt (normTransitCostGap B zT) g' f := by
    have hsub := hcomp.sub_const B.carCost
    have hdiv := hsub.div_const B.maxWaitNoOutside
    refine hdiv.congr_deriv ?_
    dsimp only [g']; ring
  have hg_mono := normTransitCostGap_monotoneOn B zT hc hzT_mono
  have hslope_tend : Filter.Tendsto (fun t : ℝ ↦ (normTransitCostGap B zT (f + t) -
      normTransitCostGap B zT f) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g') := by
    have htend_add : Filter.Tendsto (fun t : ℝ ↦ f + t) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin f {f}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun t : ℝ ↦ f + t) := continuous_const.add continuous_id
        have htend0 : Filter.Tendsto (fun t : ℝ ↦ f + t) (nhds (0 : ℝ)) (nhds f) := by
          simpa only [add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
        exact htend0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [Set.mem_compl_iff, ht.ne']
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).comp htend_add
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_def, slope_def_field, add_sub_cancel_left]
  have hge0 : 0 ≤ g' := by
    refine ge_of_tendsto hslope_tend ?_
    have hmem : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f + t ∈ Set.Icc 0 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hf.2))] with t (ht1 : 0 < t)
          (ht2 : t < 1 - f)
      exact ⟨by linarith [hf.1], by linarith⟩
    filter_upwards [self_mem_nhdsWithin, hmem] with t (ht_pos : 0 < t) ht_icc
    have hle_diff : 0 ≤ normTransitCostGap B zT (f + t) - normTransitCostGap B zT f :=
      sub_nonneg.mpr (hg_mono ⟨hf.1.le, hf.2.le⟩ ht_icc (by linarith))
    exact div_nonneg hle_diff ht_pos.le
  have hconv_tend : Filter.Tendsto
      (fun t : ℝ ↦ (normTransitCostGap B zT (f + t * (1 - f)) -
        normTransitCostGap B zT f) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - f) * g')) := by
    have haff := ((hasDerivAt_id (0 : ℝ)).mul_const (1 - f)).const_add f
    have hf0 : f + 0 * (1 - f) = f := by ring
    have hcomp_t := ((hf0.symm ▸ hg).comp 0 haff).congr_deriv
      (show g' * (1 * (1 - f)) = (1 - f) * g' by ring)
    refine ((hasDerivAt_iff_tendsto_slope.mp hcomp_t).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field]
  have hconv_bound : normTransitCostGap B zT f + (1 - f) * g' ≤ normTransitCostGap B zT 1 := by
    have hle_tend : (1 - f) * g' ≤ normTransitCostGap B zT 1 - normTransitCostGap B zT f := by
      refine le_of_tendsto hconv_tend ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
      have ht_pos : 0 < t := ht0
      have ht_le : t ≤ 1 := le_of_lt ht1
      have hcomb_eq : queueElimTransitMass B * (f + t * (1 - f)) =
          (1 - t) • (queueElimTransitMass B * f) + t • queueElimTransitMass B := by
        simp only [smul_eq_mul]; ring
      have hc_zT := hzT_conv.2 ⟨hHf_mem.1.le, hHf_mem.2.le⟩ ⟨hH_pos.le, le_rfl⟩
        (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
      rw [← hcomb_eq] at hc_zT
      have hgf_le : normTransitCostGap B zT (f + t * (1 - f)) ≤
          (1 - t) * normTransitCostGap B zT f + t * normTransitCostGap B zT 1 := by
        rw [normTransitCostGap_def, normTransitCostGap_def, normTransitCostGap_def, mul_one]
        rw [div_le_iff₀ hTC_pos]
        have h1 : (1 - t) * ((zT (queueElimTransitMass B * f) - B.carCost) /
            B.maxWaitNoOutside) + t * ((zT (queueElimTransitMass B) - B.carCost) /
            B.maxWaitNoOutside) =
            ((1 - t) * zT (queueElimTransitMass B * f) + t * zT (queueElimTransitMass B) -
              B.carCost) / B.maxWaitNoOutside := by
          field_simp [hTC_pos.ne']; ring
        rw [h1, div_mul_cancel₀ _ hTC_pos.ne']
        exact sub_le_sub_right (by simpa [smul_eq_mul] using hc_zT) B.carCost
      rw [div_le_iff₀ ht_pos]
      linarith
    linarith
  exact ⟨hg, hge0, hconv_bound⟩

private lemma static_opt_C_s_le_q_G (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_conv : ConvexOn ℝ (Set.Icc 0 (queueElimTransitMass B)) zT)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B)))
    (hG_pos : 0 < normTransitCostGap B zT 1) (hG_le : normTransitCostGap B zT 1 ≤ 1)
    {fStar : ℝ} (hf_mem : fStar ∈ generalStaticFeasible B zT)
    (hf_max : IsMaxOn (generalStaticRevNorm B zT) (generalStaticFeasible B zT) fStar) :
    generalStaticSystemCostNorm B zT fStar ≤
      transitCongestionShare B * normTransitCostGap B zT 1 := by
  have hq_pos := transitCongestionShare_pos B hc
  have hq_lt := transitCongestionShare_lt_one B
  set q := transitCongestionShare B
  set G := normTransitCostGap B zT 1
  rcases eq_or_lt_of_le hf_mem.1.2 with hf1 | hf_lt1
  · rw [hf1, generalStaticSystemCostNorm_one]
  · have hS1_pos : 0 < generalStaticRevNorm B zT 1 := by
      rw [generalStaticRevNorm_def, sub_self, sub_zero, mul_one]
      exact mul_pos hG_pos (sub_pos.mpr hq_lt)
    have hS0_le : generalStaticRevNorm B zT 0 ≤ 0 := by
      rw [generalStaticRevNorm_def, sub_zero, mul_zero, sub_zero, mul_one]
      have hg0_le : normTransitCostGap B zT 0 ≤ G :=
        normTransitCostGap_monotoneOn B zT hc hzT_mono ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩ zero_le_one
      linarith
    have h1_mem : (1 : ℝ) ∈ generalStaticFeasible B zT :=
      ⟨⟨zero_le_one, le_rfl⟩, by rw [sub_self]; exact hG_pos.le⟩
    have hmax1 : generalStaticRevNorm B zT 1 ≤ generalStaticRevNorm B zT fStar := hf_max h1_mem
    have hf_gt0 : 0 < fStar := by
      by_contra h0
      push Not at h0
      have hf0 : fStar = 0 := le_antisymm h0 hf_mem.1.1
      rw [hf0] at hmax1
      linarith
    have hstrict_feas : 1 - fStar < normTransitCostGap B zT fStar := by
      rcases eq_or_lt_of_le hf_mem.2 with heq | hlt
      · have hS0 : generalStaticRevNorm B zT fStar = 0 := by
          rw [generalStaticRevNorm_def, ← heq, sub_self, zero_mul]
        linarith
      · exact hlt
    have hf_ioo : fStar ∈ Set.Ioo 0 1 := ⟨hf_gt0, hf_lt1⟩
    obtain ⟨hg_deriv, hg_nonneg, hconv_ineq⟩ :=
      normTransitCostGap_interior_deriv_props B zT hc hzT_mono hzT_conv hzT_diff hf_ioo
    set g' := queueElimTransitMass B / B.maxWaitNoOutside *
      deriv zT (queueElimTransitMass B * fStar)
    have hopen : IsOpen {f : ℝ | f ∈ Set.Ioo 0 1 ∧ 1 - f < normTransitCostGap B zT f} := by
      have hg_cont : ContinuousOn (normTransitCostGap B zT) (Set.Ioo 0 1) :=
        (normTransitCostGap_continuousOn B zT hc hzT_diff).mono Set.Ioo_subset_Icc_self
      have hcont_diff : ContinuousOn (fun f : ℝ ↦ normTransitCostGap B zT f - (1 - f))
          (Set.Ioo 0 1) :=
        hg_cont.sub (continuous_const.sub continuous_id).continuousOn
      have his := hcont_diff.isOpen_inter_preimage isOpen_Ioo
        (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))
      have heq : Set.Ioo (0 : ℝ) 1 ∩
          (fun f : ℝ ↦ normTransitCostGap B zT f - (1 - f)) ⁻¹' Set.Ioi 0 =
          {f : ℝ | f ∈ Set.Ioo 0 1 ∧ 1 - f < normTransitCostGap B zT f} := by
        ext f
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq,
          sub_pos]
      rwa [heq] at his
    have hlocMax : IsLocalMax (generalStaticRevNorm B zT) fStar := by
      refine IsMaxOn.isLocalMax hf_max ?_
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨hf_ioo, hstrict_feas⟩) ?_
      intro f hf
      exact ⟨⟨hf.1.1.le, hf.1.2.le⟩, hf.2.le⟩
    have hS_deriv : HasDerivAt (generalStaticRevNorm B zT)
        ((g' + 1) * (1 - q * fStar) +
          (normTransitCostGap B zT fStar - (1 - fStar)) * (-q)) fStar := by
      have h1 := hg_deriv.sub ((hasDerivAt_const fStar (1 : ℝ)).sub (hasDerivAt_id fStar))
      have h2 := (hasDerivAt_const fStar (1 : ℝ)).sub ((hasDerivAt_id fStar).const_mul q)
      have h12 := (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine h12.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    have hFermat : (g' + 1) * (1 - q * fStar) +
        (normTransitCostGap B zT fStar - (1 - fStar)) * (-q) = 0 :=
      hlocMax.hasDerivAt_eq_zero hS_deriv
    set a := 1 - fStar
    set c := 1 - q * fStar
    set u := normTransitCostGap B zT fStar - a
    have ha_pos : 0 < a := sub_pos.mpr hf_lt1
    have hc_eq : c = (1 - q) + q * a := by dsimp only [c, a]; ring
    have hc_pos : 0 < c := by nlinarith [hq_pos, hq_lt, ha_pos]
    have hfoc : (g' + 1) * c = q * u := by linarith
    have hc_le_qu : c ≤ q * u := by
      have : c ≤ (g' + 1) * c := le_mul_of_one_le_left hc_pos.le (by linarith)
      linarith
    have hG_ge : u + a * (q * u / c) ≤ G := by
      have hmul : a * g' + a = a * (q * u / c) := by
        have h1 : g' + 1 = q * u / c := eq_div_of_mul_eq hc_pos.ne' hfoc
        calc a * g' + a = a * (g' + 1) := by ring
          _ = a * (q * u / c) := by rw [h1]
      dsimp only [u, a] at hmul ⊢
      linarith [hconv_ineq]
    have hC_id : generalStaticSystemCostNorm B zT fStar =
        q * u - q * a * u + a - (1 - q) / 2 * a ^ 2 := by
      rw [generalStaticSystemCostNorm_def]
      have hf_eq : fStar = 1 - a := by dsimp only [a]; ring
      have hg_eq : normTransitCostGap B zT fStar = u + a := by dsimp only [u]; ring
      rw [hg_eq, hf_eq]
      dsimp only [q]
      ring
    have hq_u_step : c + q ≤ q * u * (1 + q / c) := by
      have hid : c * (1 + q / c) = c + q := by field_simp [hc_pos.ne']
      rw [← hid]
      exact mul_le_mul_of_nonneg_right hc_le_qu
        (add_nonneg zero_le_one (div_nonneg hq_pos.le hc_pos.le))
    have hgap1 : a * (q * u * (1 + q / c) - 1 + (1 - q) * a / 2) ≤ q * G -
        generalStaticSystemCostNorm B zT fStar := by
      have hid : q * (u + a * (q * u / c)) - (q * u - q * a * u + a - (1 - q) / 2 * a ^ 2) =
          a * (q * u * (1 + q / c) - 1 + (1 - q) * a / 2) := by
        field_simp [hc_pos.ne']; ring
      rw [hC_id, ← hid]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hG_ge hq_pos.le) _
    have hgap2 : (1 + q) / 2 * a ^ 2 ≤ a * (q * u * (1 + q / c) - 1 + (1 - q) * a / 2) := by
      have hid : a * (c + q - 1 + (1 - q) * a / 2) = (1 + q) / 2 * a ^ 2 := by
        rw [hc_eq]; ring
      rw [← hid]
      exact mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
    have hnn : 0 ≤ (1 + q) / 2 * a ^ 2 :=
      mul_nonneg (div_nonneg (by linarith [hq_pos]) two_pos.le) (sq_nonneg a)
    linarith

/-- **Theorem `thm:general-transit-sc` (General Transit Crowding System Cost Guarantee, `G > 0`):**
Suppose `μ < λ`, `0 ≤ z_C`, `z_T` is non-decreasing on `[0, Λ]` with `z_T(n) ≥ z_C`, `z_T` is
differentiable and convex on `[0, H]`, `0 < G = g(1) ≤ 1`, and `U(y) < U(q)` for all
`y ∈ (q, 1]` (`Set.Ioc q 1`, correcting the left endpoint `y = q` typo in
`arxiv_oct2026.tex:2870`). Then:
1. A global static revenue maximizer `f_opt ∈ generalStaticFeasible B zT` exists (and no
   `y ∈ (q, 1]` achieves maximum static revenue).
2. `0 < m_g` and `0 < SC^*`.
3. For any static revenue maximizer `f_opt ∈ generalStaticFeasible B zT`,
   `SC_s(f_opt) ≤ z_C Λ + Λ T_C q G` and `SC_s(f_opt) / SC^* ≤ G / m_g`. -/
theorem general_transit_system_cost_bound (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n)
    (hzT_conv : ConvexOn ℝ (Set.Icc 0 (queueElimTransitMass B)) zT)
    (hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B)))
    (hG_pos : 0 < normTransitCostGap B zT 1) (hG_le : normTransitCostGap B zT 1 ≤ 1)
    (hU_lt : ∀ y ∈ Set.Ioc (transitCongestionShare B) 1,
      generalUnderutilRevNorm B zT y < generalUnderutilRevNorm B zT (transitCongestionShare B)) :
    (∃ f_opt ∈ generalStaticFeasible B zT,
        IsMaxOn (generalStaticRevNorm B zT) (generalStaticFeasible B zT) f_opt ∧
        generalStaticOptRev B zT =
          B.totalDemand * B.maxWaitNoOutside * generalStaticRevNorm B zT f_opt) ∧
      0 < generalMinSystemCostFactor B zT ∧
      0 < generalMinSystemCost B zT ∧
      (∀ y ∈ Set.Ioc (transitCongestionShare B) 1,
        B.totalDemand * B.maxWaitNoOutside * generalUnderutilRevNorm B zT y <
          generalStaticOptRev B zT) ∧
      ∀ f_opt ∈ generalStaticFeasible B zT,
        IsMaxOn (generalStaticRevNorm B zT) (generalStaticFeasible B zT) f_opt →
          generalStaticSystemCost B zT f_opt ≤
              B.carCost * B.totalDemand +
                B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
                  normTransitCostGap B zT 1 ∧
            generalStaticSystemCost B zT f_opt / generalMinSystemCost B zT ≤
              normTransitCostGap B zT 1 / generalMinSystemCostFactor B zT := by
  have h1_mem := one_mem_generalStaticFeasible B zT hc hzT_ge
  have hcomp := generalStaticFeasible_isCompact B zT hc hzT_diff
  have hS_cont : ContinuousOn (generalStaticRevNorm B zT) (generalStaticFeasible B zT) :=
    (generalStaticRevNorm_continuousOn B zT hc hzT_diff).mono (fun _ hf ↦ hf.1)
  obtain ⟨f_star, hf_star_mem, hf_star_max⟩ :=
    hcomp.exists_isMaxOn ⟨1, h1_mem⟩ hS_cont
  have hbds := generalRevSets_bddAbove B zT hc hzT_mono hzT_ge
  have hsup_eq :
      sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
          (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) =
        generalStaticRevNorm B zT f_star := by
    apply le_antisymm
    · refine csSup_le ⟨_, Or.inl ⟨f_star, hf_star_mem, rfl⟩⟩ ?_
      rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hf_star_max hf
      · rcases eq_or_lt_of_le hy.1 with hqy | hlt
        · rw [← hqy, generalUnderutilRevNorm_at_share]
          exact hf_star_max h1_mem
        · exact (hU_lt y ⟨hlt, hy.2⟩).le.trans
            (by rw [generalUnderutilRevNorm_at_share]; exact hf_star_max h1_mem)
    · exact le_csSup hbds.1 (Or.inl ⟨f_star, hf_star_mem, rfl⟩)
  have hopt_eq : generalStaticOptRev B zT =
      B.totalDemand * B.maxWaitNoOutside * generalStaticRevNorm B zT f_star := by
    rw [generalStaticOptRev_def, hsup_eq]
  obtain ⟨hm_pos, hm_le_G⟩ := generalMinSystemCostFactor_pos_and_le B zT hc hzT_ge hzT_diff hG_pos
  have hsc_ge := generalMinSystemCost_ge_factor B zT hc hzT_mono hzT_ge hzT_diff
  have hq_pos := transitCongestionShare_pos B hc
  have hTC_pos := B.maxWaitNoOutside_pos
  have hcoef_pos : 0 < B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B :=
    mul_pos (mul_pos B.hDemand_pos hTC_pos) hq_pos
  have hsc_pos : 0 < generalMinSystemCost B zT := by
    have hcar_nn : 0 ≤ B.carCost * B.totalDemand := mul_nonneg hcar B.hDemand_pos.le
    linarith [mul_pos hcoef_pos hm_pos]
  refine ⟨⟨f_star, hf_star_mem, hf_star_max, hopt_eq⟩, hm_pos, hsc_pos, ?_, ?_⟩
  · intro y hy
    rw [hopt_eq]
    have h1 : generalUnderutilRevNorm B zT y < generalStaticRevNorm B zT f_star := by
      calc generalUnderutilRevNorm B zT y
          < generalUnderutilRevNorm B zT (transitCongestionShare B) := hU_lt y hy
        _ = generalStaticRevNorm B zT 1 := generalUnderutilRevNorm_at_share B zT
        _ ≤ generalStaticRevNorm B zT f_star := hf_star_max h1_mem
    exact mul_lt_mul_of_pos_left h1 (mul_pos B.hDemand_pos hTC_pos)
  · intro f_opt hf_opt_mem hf_opt_max
    have hC_le := static_opt_C_s_le_q_G B zT hc hzT_mono hzT_conv hzT_diff hG_pos hG_le
      hf_opt_mem hf_opt_max
    have hSC_le : generalStaticSystemCost B zT f_opt ≤
        B.carCost * B.totalDemand +
          B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
            normTransitCostGap B zT 1 := by
      rw [generalStaticSystemCost_def]
      linarith [mul_le_mul_of_nonneg_left hC_le (mul_nonneg B.hDemand_pos.le hTC_pos.le)]
    have hdiv_le : generalStaticSystemCost B zT f_opt / generalMinSystemCost B zT ≤
        normTransitCostGap B zT 1 / generalMinSystemCostFactor B zT := by
      have hden_pos : 0 < B.carCost * B.totalDemand +
          B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
            generalMinSystemCostFactor B zT := by
        linarith [mul_nonneg hcar B.hDemand_pos.le, mul_pos hcoef_pos hm_pos]
      have hnum_nn : 0 ≤ B.carCost * B.totalDemand +
          B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
            normTransitCostGap B zT 1 := by
        linarith [mul_nonneg hcar B.hDemand_pos.le, mul_pos hcoef_pos hG_pos]
      have h1 : generalStaticSystemCost B zT f_opt / generalMinSystemCost B zT ≤
          (B.carCost * B.totalDemand +
            B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
              normTransitCostGap B zT 1) /
          (B.carCost * B.totalDemand +
            B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
              generalMinSystemCostFactor B zT) :=
        div_le_div₀ hnum_nn hSC_le hden_pos hsc_ge
      have h2 :
          (B.carCost * B.totalDemand +
            B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
              normTransitCostGap B zT 1) /
          (B.carCost * B.totalDemand +
            B.totalDemand * B.maxWaitNoOutside * transitCongestionShare B *
              generalMinSystemCostFactor B zT) ≤
          normTransitCostGap B zT 1 / generalMinSystemCostFactor B zT := by
        rw [div_le_div_iff₀ hden_pos hm_pos]
        have hcar_nn : 0 ≤ B.carCost * B.totalDemand := mul_nonneg hcar B.hDemand_pos.le
        have hdiff_nn : 0 ≤ normTransitCostGap B zT 1 - generalMinSystemCostFactor B zT :=
          sub_nonneg.mpr hm_le_G
        nlinarith
      exact h1.trans h2
    exact ⟨hSC_le, hdiv_le⟩

/-- **Theorem `thm:general-transit-sc` (`G = 0` Case):** When `G = g(1) = 0`, `z_T(n) = z_C`
throughout `[0, H]`, so `f = 1` (`τ = 0`) achieves `SC_s(1) = SC^* = z_C Λ` (ratio `1` when
`0 < z_C`), and when `U(y) ≤ U(q)` on `(q, 1]` it also attains `generalStaticOptRev B zT = 0`. -/
theorem general_transit_system_cost_zero_gap (B : Bottleneck) (zT : ℝ → ℝ) (hc : B.IsCongested)
    (hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand))
    (hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n)
    (hG0 : normTransitCostGap B zT 1 = 0) :
    generalMinSystemCost B zT = B.carCost * B.totalDemand ∧
      generalStaticSystemCost B zT 1 = generalMinSystemCost B zT ∧
      (0 < B.carCost →
        generalStaticSystemCost B zT 1 / generalMinSystemCost B zT = 1) ∧
      ((∀ y ∈ Set.Ioc (transitCongestionShare B) 1,
          generalUnderutilRevNorm B zT y ≤
            generalUnderutilRevNorm B zT (transitCongestionShare B)) →
        generalStaticOptRev B zT = 0 ∧
          generalStaticOptRev B zT =
            B.totalDemand * B.maxWaitNoOutside * generalStaticRevNorm B zT 1) := by
  have h1_mem := one_mem_generalStaticFeasible B zT hc hzT_ge
  have hq_nn := (transitCongestionShare_pos B hc).le
  have hTC_pos := B.maxWaitNoOutside_pos
  have hzH : zT (queueElimTransitMass B) = B.carCost := by
    have h := hG0
    rw [normTransitCostGap_def, mul_one, div_eq_zero_iff] at h
    rcases h with hsub | hTC0
    · linarith
    · exact absurd hTC0 hTC_pos.ne'
  have hmin_eq : generalMinSystemCost B zT = B.carCost * B.totalDemand := by
    have hne_sc : ((generalPlannerSystemCost B zT '' Set.Icc 0 1) ∪
        (generalUnderutilSystemCost B zT '' Set.Icc (transitCongestionShare B) 1)).Nonempty :=
      ⟨_, Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
    have hlb : ∀ x ∈ (generalPlannerSystemCost B zT '' Set.Icc 0 1) ∪
        (generalUnderutilSystemCost B zT '' Set.Icc (transitCongestionShare B) 1),
        B.carCost * B.totalDemand ≤ x := by
      rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
      · rw [generalPlannerSystemCost_def, generalMinSystemCostObj_def]
        have hg_nn := normTransitCostGap_nonneg B zT hc hzT_ge hf
        have hnn := mul_nonneg (mul_nonneg (mul_nonneg B.hDemand_pos.le hTC_pos.le) hq_nn)
          (add_nonneg (mul_nonneg hf.1 hg_nn) (div_nonneg (sq_nonneg (1 - f)) two_pos.le))
        linarith
      · rw [generalUnderutilSystemCost_def]
        have hm : B.totalDemand * y ∈ Set.Icc 0 B.totalDemand :=
          ⟨mul_nonneg B.hDemand_pos.le (hq_nn.trans hy.1),
            mul_le_of_le_one_right B.hDemand_pos.le hy.2⟩
        have hnn := mul_nonneg (mul_nonneg B.hDemand_pos.le (hq_nn.trans hy.1))
          (sub_nonneg.mpr (hzT_ge _ hm))
        linarith
    rw [generalMinSystemCost_def]
    apply le_antisymm
    · refine csInf_le ⟨B.carCost * B.totalDemand, hlb⟩ (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩)
      rw [generalPlannerSystemCost_def, generalMinSystemCostObj_def, hG0]
      ring
    · exact le_csInf hne_sc hlb
  have hsc1 : generalStaticSystemCost B zT 1 = generalMinSystemCost B zT := by
    rw [hmin_eq, generalStaticSystemCost_def, generalStaticSystemCostNorm_one, hG0]
    ring
  refine ⟨hmin_eq, hsc1, fun hcar_pos ↦ ?_, fun hU_le ↦ ?_⟩
  · rw [hsc1, hmin_eq, div_self (mul_pos hcar_pos B.hDemand_pos).ne']
  · have hS1 : generalStaticRevNorm B zT 1 = 0 := by
      rw [generalStaticRevNorm_def, hG0]; ring
    have hS_le : ∀ f ∈ generalStaticFeasible B zT, generalStaticRevNorm B zT f ≤ 0 := by
      intro f hf
      have hg_le := normTransitCostGap_monotoneOn B zT hc hzT_mono hf.1 ⟨zero_le_one, le_rfl⟩ hf.1.2
      rw [hG0] at hg_le
      have hg0 : normTransitCostGap B zT f = 0 :=
        le_antisymm hg_le (normTransitCostGap_nonneg B zT hc hzT_ge hf.1)
      have hf1 : f = 1 := by
        have := hf.2; rw [hg0] at this; linarith [hf.1.2]
      rw [hf1, hS1]
    have hsup0 :
        sSup ((generalStaticRevNorm B zT '' generalStaticFeasible B zT) ∪
          (generalUnderutilRevNorm B zT '' Set.Icc (transitCongestionShare B) 1)) = 0 := by
      have hbds := generalRevSets_bddAbove B zT hc hzT_mono hzT_ge
      apply le_antisymm
      · refine csSup_le ⟨_, Or.inl ⟨1, h1_mem, rfl⟩⟩ ?_
        rintro _ (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact hS_le f hf
        · rcases eq_or_lt_of_le hy.1 with hqy | hlt
          · rw [← hqy, generalUnderutilRevNorm_at_share, hS1]
          · exact (hU_le y ⟨hlt, hy.2⟩).trans
              (by rw [generalUnderutilRevNorm_at_share, hS1])
      · rw [← hS1]
        exact le_csSup hbds.1 (Or.inl ⟨1, h1_mem, rfl⟩)
    rw [generalStaticOptRev_def, hsup0, hS1, mul_zero]
    exact ⟨rfl, rfl⟩

/-! ### Linear Transit Cost Specialization (`Γ_lin ≤ 3`) -/

/-- **Theorem `thm:general-transit-sc` (Linear Transit Cost Factor-`3` Specialization):**
When `z_T(n) = z_0 + β n` with `0 ≤ β`, `z_C ≤ z_0`, `0 ≤ z_C`, `δ = (z_0 - z_C) / T_C`,
`η = β H / T_C`, `0 < δ + η ≤ 1`, and `U(y) < U(q)` on `(q, 1]`, we have `g(f) = δ + η f`,
`m_g = (δ + η - δ^2 / 2) / (1 + 2 η) > 0`, and
`SC_s / SC^* ≤ (δ + η)(1 + 2 η) / (δ + η - δ^2 / 2) ≤ 3`. -/
theorem general_transit_linear_sc_ratio_le_three (B : Bottleneck) (z0 β : ℝ)
    (hc : B.IsCongested) (hcar : 0 ≤ B.carCost) (hz0 : B.carCost ≤ z0) (hβ : 0 ≤ β)
    (hG_pos : 0 < (z0 - B.carCost) / B.maxWaitNoOutside +
      β * queueElimTransitMass B / B.maxWaitNoOutside)
    (hG_le : (z0 - B.carCost) / B.maxWaitNoOutside +
      β * queueElimTransitMass B / B.maxWaitNoOutside ≤ 1)
    (hU_lt : ∀ y ∈ Set.Ioc (transitCongestionShare B) 1,
      generalUnderutilRevNorm B (fun n ↦ z0 + β * n) y <
        generalUnderutilRevNorm B (fun n ↦ z0 + β * n) (transitCongestionShare B)) :
    let zT : ℝ → ℝ := fun n ↦ z0 + β * n
    let δ : ℝ := (z0 - B.carCost) / B.maxWaitNoOutside
    let η : ℝ := β * queueElimTransitMass B / B.maxWaitNoOutside
    (∀ f, normTransitCostGap B zT f = δ + η * f) ∧
      0 < δ + η - δ ^ 2 / 2 ∧
      generalMinSystemCostFactor B zT = (δ + η - δ ^ 2 / 2) / (1 + 2 * η) ∧
      (δ + η) * (1 + 2 * η) / (δ + η - δ ^ 2 / 2) ≤ 3 ∧
      ∀ f_opt ∈ generalStaticFeasible B zT,
        IsMaxOn (generalStaticRevNorm B zT) (generalStaticFeasible B zT) f_opt →
          generalStaticSystemCost B zT f_opt / generalMinSystemCost B zT ≤
            (δ + η) * (1 + 2 * η) / (δ + η - δ ^ 2 / 2) ∧
          generalStaticSystemCost B zT f_opt / generalMinSystemCost B zT ≤ 3 := by
  intro zT δ η
  have hTC_pos := B.maxWaitNoOutside_pos
  have hH_pos := queueElimTransitMass_pos B hc
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hz0) hTC_pos.le
  have hη_nn : 0 ≤ η := div_nonneg (mul_nonneg hβ hH_pos.le) hTC_pos.le
  have hg_lin : ∀ f, normTransitCostGap B zT f = δ + η * f := by
    intro f; dsimp only [zT, δ, η]; rw [normTransitCostGap_def]; field_simp [hTC_pos.ne']; ring
  have hG_eq : normTransitCostGap B zT 1 = δ + η := by rw [hg_lin 1, mul_one]
  have hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand) := by
    intro x _ y _ hxy; dsimp only [zT]; nlinarith
  have hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n := by
    intro n hn; dsimp only [zT]; nlinarith [hn.1]
  have hzT_conv : ConvexOn ℝ (Set.Icc 0 (queueElimTransitMass B)) zT := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    dsimp only [zT, smul_eq_mul]
    calc z0 + β * (a * x + b * y)
        = (a + b) * z0 + β * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (z0 + β * x) + b * (z0 + β * y) := by ring
  have hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B)) :=
    ((differentiable_const z0).add (differentiable_id.const_mul β)).differentiableOn
  have hobj_id : ∀ f : ℝ,
      generalMinSystemCostObj B zT f =
        (1 + 2 * η) / 2 * (f - (1 - δ) / (1 + 2 * η)) ^ 2 +
          (δ + η - δ ^ 2 / 2) / (1 + 2 * η) := by
    intro f
    rw [generalMinSystemCostObj_def, hg_lin f]
    have h12η : (1 + 2 * η) ≠ 0 := by linarith
    field_simp; ring
  have hf_min_mem : (1 - δ) / (1 + 2 * η) ∈ Set.Icc 0 1 := by
    have h12η : 0 < 1 + 2 * η := by linarith
    constructor
    · exact div_nonneg (by linarith) h12η.le
    · rw [div_le_one h12η]; linarith
  have hm_eq : generalMinSystemCostFactor B zT = (δ + η - δ ^ 2 / 2) / (1 + 2 * η) := by
    rw [generalMinSystemCostFactor_def]
    apply le_antisymm
    · have hcont := generalMinSystemCostObj_continuousOn B zT hc hzT_diff
      have h1 := csInf_le (isCompact_Icc.image_of_continuousOn hcont).bddBelow
        ⟨(1 - δ) / (1 + 2 * η), hf_min_mem, rfl⟩
      rw [hobj_id, sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at h1
      exact h1
    · refine le_csInf ⟨generalMinSystemCostObj B zT 1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨f, _, rfl⟩
      rw [hobj_id]
      have hsq : 0 ≤ (1 + 2 * η) / 2 * (f - (1 - δ) / (1 + 2 * η)) ^ 2 :=
        mul_nonneg (div_nonneg (by linarith) two_pos.le) (sq_nonneg _)
      linarith
  have hden_pos : 0 < δ + η - δ ^ 2 / 2 := by
    have hδ_le1 : δ ≤ 1 := by linarith
    have hδ2 : δ ^ 2 / 2 ≤ δ / 2 := by nlinarith
    linarith
  have hlin_le_three : (δ + η) * (1 + 2 * η) / (δ + η - δ ^ 2 / 2) ≤ 3 := by
    rw [div_le_iff₀ hden_pos]
    have hid : 3 * (δ + η - δ ^ 2 / 2) - (δ + η) * (1 + 2 * η) =
        2 * (δ + η) * (1 - δ - η) + δ ^ 2 / 2 + 2 * δ * η := by ring
    have hnn : 0 ≤ 2 * (δ + η) * (1 - δ - η) + δ ^ 2 / 2 + 2 * δ * η := by
      have h1 : 0 ≤ 2 * (δ + η) * (1 - δ - η) :=
        mul_nonneg (mul_nonneg two_pos.le (by linarith)) (by linarith)
      have h2 : 0 ≤ δ ^ 2 / 2 := div_nonneg (sq_nonneg _) two_pos.le
      have h3 : 0 ≤ 2 * δ * η := mul_nonneg (mul_nonneg two_pos.le hδ_nn) hη_nn
      linarith
    linarith
  have hsc := general_transit_system_cost_bound B zT hc hcar hzT_mono hzT_ge hzT_conv hzT_diff
    (by rwa [hG_eq]) (by rwa [hG_eq]) hU_lt
  refine ⟨hg_lin, hden_pos, hm_eq, hlin_le_three, fun f_opt hf_mem hf_max ↦ ?_⟩
  have hbd := (hsc.2.2.2.2 f_opt hf_mem hf_max).2
  have hratio_eq : normTransitCostGap B zT 1 / generalMinSystemCostFactor B zT =
      (δ + η) * (1 + 2 * η) / (δ + η - δ ^ 2 / 2) := by
    rw [hG_eq, hm_eq, div_div_eq_mul_div]
  rw [hratio_eq] at hbd
  exact ⟨hbd, hbd.trans hlin_le_three⟩

/-! ### Unconditional Non-Vacuity Witnesses -/

/-- Unconditional non-vacuity witness for Appendix E.1 (`thm:general-transit-revenue` and
`thm:general-transit-sc`) with strictly positive crowding slope `β = 1/8 > 0`, `q = 1/2`,
`δ = 1/2`, `η = 1/4`, `G = 3/4 ≤ 1`, and `∀ y ∈ Set.Ioc q 1, U(y) < U(q)`. -/
theorem generalTransit_linear_witness :
    let B : Bottleneck := {
      t₁ := 0, t₂ := 1, totalDemand := 2, capacity := 1,
      earlyPenalty := 1 / 2, latePenalty := 1 / 2, carCost := 1, transitCost := 5 / 4,
      ht_lt := by norm_num, hDemand_pos := by norm_num, hCapacity_pos := by norm_num,
      hEarly_pos := by norm_num, hEarly_lt_one := by norm_num, hLate_pos := by norm_num }
    let zT : ℝ → ℝ := fun n ↦ 5 / 4 + (1 / 8) * n
    let q := transitCongestionShare B
    B.IsCongested ∧ 0 ≤ B.carCost ∧
      q = 1 / 2 ∧ B.maxWaitNoOutside = 1 / 2 ∧
      (∀ f, normTransitCostGap B zT f = 1 / 2 + (1 / 4) * f) ∧
      (∀ y ∈ Set.Ioc q 1,
        generalUnderutilRevNorm B zT y < generalUnderutilRevNorm B zT q) ∧
      (1 / 2 : ℝ) * generalDynamicOptRev B zT ≤ generalStaticOptRev B zT ∧
      ∃ f_opt ∈ generalStaticFeasible B zT,
        generalStaticOptRev B zT =
          B.totalDemand * B.maxWaitNoOutside * generalStaticRevNorm B zT f_opt ∧
        generalStaticSystemCost B zT f_opt / generalMinSystemCost B zT ≤ 3 := by
  intro B zT q
  have hc : B.IsCongested := by
    rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]; norm_num [B]
  have hcar : 0 ≤ B.carCost := by norm_num [B]
  have hq : q = 1 / 2 := by
    dsimp only [q]; rw [transitCongestionShare_def, Bottleneck.capacityRatio_def,
      Bottleneck.arrivalRate_def]; norm_num [B]
  have hTC : B.maxWaitNoOutside = 1 / 2 := by
    rw [Bottleneck.maxWaitNoOutside_def]; norm_num [B]
  have hH : queueElimTransitMass B = 1 := by
    rw [queueElimTransitMass_def, ← show q = transitCongestionShare B from rfl, hq]
    norm_num [B]
  have hU_lt : ∀ y ∈ Set.Ioc q 1,
      generalUnderutilRevNorm B zT y < generalUnderutilRevNorm B zT q := by
    intro y hy
    rw [hq] at hy ⊢
    rw [generalUnderutilRevNorm_def, generalUnderutilRevNorm_def, normTransitCostGapFull_def,
      normTransitCostGapFull_def, hTC]
    have hcar_eq : B.carCost = 1 := rfl
    have hdem_eq : B.totalDemand = 2 := rfl
    rw [hcar_eq, hdem_eq]
    dsimp only [zT]
    have h1 : (5 / 4 + 1 / 8 * (2 * y) - 1) / (1 / 2) * (1 - y) = (1 - y ^ 2) / 2 := by ring
    have h2 : (5 / 4 + 1 / 8 * (2 * (1 / 2 : ℝ)) - 1) / (1 / 2) * (1 - 1 / 2) = 3 / 8 := by
      norm_num
    rw [h1, h2]
    nlinarith [hy.1, hy.2]
  have hzT_mono : MonotoneOn zT (Set.Icc 0 B.totalDemand) := by
    intro x _ y _ hxy; dsimp only [zT]; linarith
  have hzT_ge : ∀ n ∈ Set.Icc 0 B.totalDemand, B.carCost ≤ zT n := by
    intro n hn; dsimp only [zT]; have : B.carCost = 1 := rfl; linarith [hn.1]
  have hzT_conv : ConvexOn ℝ (Set.Icc 0 (queueElimTransitMass B)) zT := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp only [zT, smul_eq_mul]; nlinarith
  have hzT_diff : DifferentiableOn ℝ zT (Set.Icc 0 (queueElimTransitMass B)) :=
    ((differentiable_const _).add (differentiable_id.const_mul _)).differentiableOn
  have hG_pos : 0 < normTransitCostGap B zT 1 := by
    rw [normTransitCostGap_def, hH, hTC]; norm_num [B, zT]
  have hG_le : normTransitCostGap B zT 1 ≤ 1 := by
    rw [normTransitCostGap_def, hH, hTC]; norm_num [B, zT]
  have hrev := general_transit_revenue_guarantee B zT hc hzT_mono hzT_ge
  have hsc := general_transit_system_cost_bound B zT hc hcar hzT_mono hzT_ge hzT_conv hzT_diff
    hG_pos hG_le hU_lt
  have hlin := general_transit_linear_sc_ratio_le_three B (5 / 4) (1 / 8) hc hcar
    (by norm_num [B]) (by norm_num) (by rw [hH, hTC]; norm_num [B])
    (by rw [hH, hTC]; norm_num [B]) hU_lt
  obtain ⟨f_opt, hf_mem, hf_max, hf_opt_eq⟩ := hsc.1
  have hratio3 := (hlin.2.2.2.2 f_opt hf_mem hf_max).2
  refine ⟨hc, hcar, hq, hTC, ?_, hU_lt, hrev, ⟨f_opt, hf_mem, hf_opt_eq, hratio3⟩⟩
  intro f
  have := hlin.1 f
  rw [hH, hTC] at this
  norm_num [B] at this ⊢
  exact this

/-- Unconditional non-vacuity witness for the `G = 0` case of Theorem
`thm:general-transit-sc`: constant transit cost `z_T(n) = z_C = 1` achieves `SC_s = SC^*` and
ratio `SC_s / SC^* = 1`. -/
theorem generalTransit_zeroGap_witness :
    let B : Bottleneck := {
      t₁ := 0, t₂ := 1, totalDemand := 2, capacity := 1,
      earlyPenalty := 1 / 2, latePenalty := 1 / 2, carCost := 1, transitCost := 1,
      ht_lt := by norm_num, hDemand_pos := by norm_num, hCapacity_pos := by norm_num,
      hEarly_pos := by norm_num, hEarly_lt_one := by norm_num, hLate_pos := by norm_num }
    let zT : ℝ → ℝ := fun _ ↦ 1
    B.IsCongested ∧ 0 < B.carCost ∧ normTransitCostGap B zT 1 = 0 ∧
      generalStaticOptRev B zT = 0 ∧
      generalStaticSystemCost B zT 1 / generalMinSystemCost B zT = 1 := by
  intro B zT
  have hc : B.IsCongested := by
    rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]; norm_num [B]
  have hcar_pos : 0 < B.carCost := by norm_num [B]
  have hG0 : normTransitCostGap B zT 1 = 0 := by
    rw [normTransitCostGap_def]; norm_num [B, zT]
  have h0 := general_transit_system_cost_zero_gap B zT hc
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num [B, zT]) hG0
  have hU_le : ∀ y ∈ Set.Ioc (transitCongestionShare B) 1,
      generalUnderutilRevNorm B zT y ≤ generalUnderutilRevNorm B zT (transitCongestionShare B) := by
    intro y _
    rw [generalUnderutilRevNorm_def, generalUnderutilRevNorm_def, normTransitCostGapFull_def,
      normTransitCostGapFull_def]
    norm_num [B, zT]
  exact ⟨hc, hcar_pos, hG0, (h0.2.2.2 hU_le).1, h0.2.2.1 hcar_pos⟩

end Papers.arxiv_2602_21495

end
