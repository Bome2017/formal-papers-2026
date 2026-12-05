module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueshan Lin, Wei Feng, Yunfei Chen, Yongxu
   Zhu, Ning Ge, Shi Jin, "Latency-Constrained Resource Synergization for Mission-Oriented 6G
   Non-Terrestrial Networks", arXiv:2603.14812 (v1), https://arxiv.org/abs/2603.14812v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2603_14812.OptimalScheduling

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Communication and Computing Resource Configuration (Theorems 2–5)

Formalizes the nested optimization problems `(P1)`–`(P5)` for fixed EIH location `(h_x, h_y)`,
the five-case flow-balancing projection of Table III, the closed-form optimal bandwidth
allocation `B_u^* = R_u^{-1}(D_u / T_req)`, the threshold-based optimal satellite rate and CPU
frequency configuration `(R^{S,*}_total, F^*_total)`, and the end-to-end global optimality of
the closed-form configuration for `(P1)`.

## Main declarations

- `resourceCost`: weighted sum objective `a₁ B_total + a₂ R^S_total + a₃ F_total + a₄ V_total`.
- `FeasibleP1`, `IsOptimalP1`, `FeasibleP2`, `IsOptimalP2`, `FeasibleP3`, `IsOptimalP3`,
  `FeasibleP4`, `IsOptimalP4`, `FeasibleP5`, `IsOptimalP5`: feasibility and global optimality
  predicates for `(P1)`–`(P5)`.
- `p2_optimal_to_p1_optimal`: Theorem 2 establishing equivalence between `(P1)` and `(P2)`.
- `projectToP3`, `p3_optimal_to_p2_optimal`: Theorem 3 and Table III reduction from `(P2)` to
  `(P3)`.
- `optBandwidth`, `optTotalBandwidth`, `optimal_bandwidth_p4`: Theorem 4 proving closed-form
  optimal user-EIH bandwidth configuration in `(P4)`.
- `optSatRate`, `optTotalSatRate`, `optTotalCpuFreq`, `optimal_rate_cpu_p5`: Theorem 5 proving
  threshold-based closed-form optimal to-satellite rate and CPU frequency in `(P5)`.
- `closed_form_optimal_p1`, `closed_form_optimal_p1_ergodic`: end-to-end global optimality of the
  closed-form resource configuration for `(P1)` at fixed EIH coordinates, including concrete
  specialization to `userErgodicRate` and `ergodicRateInv`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2603.14812v1`), Sections IV-A and IV-B:
  Problems `(P1)`–`(P5)`, Theorems `theo 1`, `theo 2`, `theorem B opt`, `theorem R^S F opt`,
  Table `B R_S F 2`, and Appendices B, C, and D.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_14812

open scoped BigOperators ENNReal

/-! ### Weighted Resource Cost and Optimization Problems `(P1)`–`(P5)` -/

/-- Overall weighted resource cost `a₁ B_total + a₂ R^S_total + a₃ F_total + a₄ V_total`. -/
def resourceCost (a₁ a₂ a₃ a₄ Btot RStot Ftot Vtot : ℝ) : ℝ :=
  a₁ * Btot + a₂ * RStot + a₃ * Ftot + a₄ * Vtot

/-- Evaluation lemma for `resourceCost`. -/
@[simp]
theorem resourceCost_apply (a₁ a₂ a₃ a₄ Btot RStot Ftot Vtot : ℝ) :
    resourceCost a₁ a₂ a₃ a₄ Btot RStot Ftot Vtot =
      a₁ * Btot + a₂ * RStot + a₃ * Ftot + a₄ * Vtot :=
  rfl

/-- Feasibility predicate for problem `(P1)` (Eqs. `(7b)`–`(7i)`). -/
def FeasibleP1 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq : ℝ) (R : ι → ℝ → ℝ)
    (Btot RStot Ftot Vtot : ℝ) (B RS F η : ι → ℝ) : Prop :=
  (∀ u, uploadLatency (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) (η u) ≤
    ENNReal.ofReal Treq) ∧
  (∑ u : ι, minStorage (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) (η u) ≤ Vtot) ∧
  (∑ u : ι, B u ≤ Btot) ∧
  (∑ u : ι, RS u ≤ RStot) ∧
  (∑ u : ι, F u ≤ Ftot) ∧
  (∀ u, 0 ≤ B u ∧ 0 < RS u ∧ 0 ≤ F u) ∧
  (∀ u, 0 ≤ η u ∧ η u ≤ 1) ∧
  (0 ≤ Btot ∧ 0 ≤ RStot ∧ 0 ≤ Ftot ∧ 0 ≤ Vtot)

/-- Global optimality predicate for problem `(P1)`. -/
def IsOptimalP1 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq a₁ a₂ a₃ a₄ : ℝ)
    (R : ι → ℝ → ℝ) (BtotStar RStotStar FtotStar VtotStar : ℝ)
    (BStar RSStar FStar ηStar : ι → ℝ) : Prop :=
  FeasibleP1 D ρ ζ Treq R BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar ηStar ∧
  ∀ Btot RStot Ftot Vtot B RS F η,
    FeasibleP1 D ρ ζ Treq R Btot RStot Ftot Vtot B RS F η →
      resourceCost a₁ a₂ a₃ a₄ BtotStar RStotStar FtotStar VtotStar ≤
        resourceCost a₁ a₂ a₃ a₄ Btot RStot Ftot Vtot

/-- Feasibility predicate for problem `(P2)` (Eqs. `(10b)`–`(10d)`). -/
def FeasibleP2 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq : ℝ) (R : ι → ℝ → ℝ)
    (Btot RStot Ftot Vtot : ℝ) (B RS F : ι → ℝ) : Prop :=
  (∀ u, optUploadLatency (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) ≤ ENNReal.ofReal Treq) ∧
  (∑ u : ι, optMinStorage (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) ≤ Vtot) ∧
  (∑ u : ι, B u ≤ Btot) ∧
  (∑ u : ι, RS u ≤ RStot) ∧
  (∑ u : ι, F u ≤ Ftot) ∧
  (∀ u, 0 ≤ B u ∧ 0 < RS u ∧ 0 ≤ F u) ∧
  (0 ≤ Btot ∧ 0 ≤ RStot ∧ 0 ≤ Ftot ∧ 0 ≤ Vtot)

/-- Global optimality predicate for problem `(P2)`. -/
def IsOptimalP2 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq a₁ a₂ a₃ a₄ : ℝ)
    (R : ι → ℝ → ℝ) (BtotStar RStotStar FtotStar VtotStar : ℝ)
    (BStar RSStar FStar : ι → ℝ) : Prop :=
  FeasibleP2 D ρ ζ Treq R BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar ∧
  ∀ Btot RStot Ftot Vtot B RS F,
    FeasibleP2 D ρ ζ Treq R Btot RStot Ftot Vtot B RS F →
      resourceCost a₁ a₂ a₃ a₄ BtotStar RStotStar FtotStar VtotStar ≤
        resourceCost a₁ a₂ a₃ a₄ Btot RStot Ftot Vtot

/-- Feasibility predicate for problem `(P3)` (Eqs. `(11b)`–`(11d)`). -/
def FeasibleP3 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq : ℝ) (R : ι → ℝ → ℝ)
    (Btot RStot Ftot Vtot : ℝ) (B RS F : ι → ℝ) : Prop :=
  FeasibleP2 D ρ ζ Treq R Btot RStot Ftot Vtot B RS F ∧
  (∀ u, RS u ≤ R u (B u) ∧ R u (B u) ≤ RS u / ζ u) ∧
  (∀ u, F u = ρ u * ((R u (B u) - RS u) / (1 - ζ u)))

/-- Global optimality predicate for problem `(P3)`. -/
def IsOptimalP3 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq a₁ a₂ a₃ a₄ : ℝ)
    (R : ι → ℝ → ℝ) (BtotStar RStotStar FtotStar VtotStar : ℝ)
    (BStar RSStar FStar : ι → ℝ) : Prop :=
  FeasibleP3 D ρ ζ Treq R BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar ∧
  ∀ Btot RStot Ftot Vtot B RS F,
    FeasibleP3 D ρ ζ Treq R Btot RStot Ftot Vtot B RS F →
      resourceCost a₁ a₂ a₃ a₄ BtotStar RStotStar FtotStar VtotStar ≤
        resourceCost a₁ a₂ a₃ a₄ Btot RStot Ftot Vtot

/-- Feasibility predicate for problem `(P4)` (Eqs. `(12b)`–`(12d)`). -/
def FeasibleP4 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq : ℝ) (R : ι → ℝ → ℝ)
    (Btot RStot Ftot : ℝ) (B RS F : ι → ℝ) : Prop :=
  (∀ u, D u / R u (B u) ≤ Treq) ∧
  (∀ u, RS u ≤ R u (B u) ∧ R u (B u) ≤ RS u / ζ u) ∧
  (∀ u, F u = ρ u * ((R u (B u) - RS u) / (1 - ζ u))) ∧
  (∑ u : ι, B u ≤ Btot) ∧
  (∑ u : ι, RS u ≤ RStot) ∧
  (∑ u : ι, F u ≤ Ftot) ∧
  (∀ u, 0 ≤ B u ∧ 0 < RS u ∧ 0 ≤ F u) ∧
  (0 ≤ Btot ∧ 0 ≤ RStot ∧ 0 ≤ Ftot)

/-- Global optimality predicate for problem `(P4)`. -/
def IsOptimalP4 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq a₁ a₂ a₃ : ℝ)
    (R : ι → ℝ → ℝ) (BtotStar RStotStar FtotStar : ℝ)
    (BStar RSStar FStar : ι → ℝ) : Prop :=
  FeasibleP4 D ρ ζ Treq R BtotStar RStotStar FtotStar BStar RSStar FStar ∧
  ∀ Btot RStot Ftot B RS F,
    FeasibleP4 D ρ ζ Treq R Btot RStot Ftot B RS F →
      resourceCost a₁ a₂ a₃ 0 BtotStar RStotStar FtotStar 0 ≤
        resourceCost a₁ a₂ a₃ 0 Btot RStot Ftot 0

/-- Feasibility predicate for the linear program `(P5)` (Eqs. `(14b)`–`(14e)`). -/
def FeasibleP5 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq : ℝ)
    (RStot Ftot : ℝ) (RS : ι → ℝ) : Prop :=
  (∑ u : ι, RS u ≤ RStot) ∧
  (∑ u : ι, ρ u * ((D u / Treq - RS u) / (1 - ζ u)) ≤ Ftot) ∧
  (∀ u, ζ u * (D u / Treq) ≤ RS u ∧ RS u ≤ D u / Treq) ∧
  (0 ≤ RStot ∧ 0 ≤ Ftot)

/-- Global optimality predicate for problem `(P5)`. -/
def IsOptimalP5 {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ) (Treq a₁ a₂ a₃ BtotStar : ℝ)
    (RStotStar FtotStar : ℝ) (RSStar : ι → ℝ) : Prop :=
  FeasibleP5 D ρ ζ Treq RStotStar FtotStar RSStar ∧
  ∀ RStot Ftot RS,
    FeasibleP5 D ρ ζ Treq RStot Ftot RS →
      a₂ * RStotStar + a₃ * FtotStar + a₁ * BtotStar ≤
        a₂ * RStot + a₃ * Ftot + a₁ * BtotStar

/-! ### Equivalence of `(P1)` and `(P2)` (Theorem 2) -/

/-- **Theorem 2**: if `(B^*_total, R^{S,*}_total, F^*_total, V^*_total,
B^*, R^{S,*}, F^*)` is optimal for `(P2)`, then attaching `η_u^opt(B_u^*, R_u^{S,*}, F_u^*)`
yields an optimal solution to `(P1)`. -/
theorem p2_optimal_to_p1_optimal {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ} {Treq a₁ a₂ a₃ a₄ : ℝ}
    {R : ι → ℝ → ℝ} {BtotStar RStotStar FtotStar VtotStar : ℝ}
    {BStar RSStar FStar : ι → ℝ}
    (hD : ∀ u, 0 < D u) (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hR_pos : ∀ u, 0 < R u (BStar u))
    (hopt2 : IsOptimalP2 D ρ ζ Treq a₁ a₂ a₃ a₄ R
      BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar) :
    IsOptimalP1 D ρ ζ Treq a₁ a₂ a₃ a₄ R
      BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar
      (fun u ↦ optEta (ρ u) (ζ u) (R u (BStar u)) (RSStar u) (FStar u)) := by
  rcases hopt2 with ⟨⟨hT2, hV2, hB2, hRS2, hF2, hpos2, htot2⟩, hmin2⟩
  refine ⟨⟨?_, ?_, hB2, hRS2, hF2, hpos2,
    fun u ↦ optEta_mem_Icc (hρ u) (hζ0 u) (hζ1 u) (hR_pos u) (hpos2 u).2.1 (hpos2 u).2.2,
    htot2⟩, ?_⟩
  · intro u
    rw [uploadLatency_optEta_eq (hD u) (hρ u) (hζ0 u) (hζ1 u)
      (hR_pos u) (hpos2 u).2.1 (hpos2 u).2.2]
    exact hT2 u
  · refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hV2
    rw [minStorage_optEta_eq (hD u) (hρ u) (hζ0 u) (hζ1 u)
      (hR_pos u) (hpos2 u).2.1 (hpos2 u).2.2]
  · intro Btot RStot Ftot Vtot B RS F η ⟨hT1, hV1, hB1, hRS1, hF1, hpos1, hη1, htot1⟩
    apply hmin2 Btot RStot Ftot Vtot B RS F
    have hR_pos1 : ∀ u, 0 < R u (B u) := by
      intro u
      by_contra hle
      push Not at hle
      have hT_inf : uploadLatency (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) (η u) = ⊤ := by
        rcases flowCond_exhaustive (ρ u) (ζ u) (R u (B u)) (RS u) (F u) (η u) (hη1 u).1 with
          hc1 | hc2 | hc3 | hc4 | hc5
        · exfalso
          have h1 := hc1.1
          have h2 : 0 ≤ F u / ρ u := div_nonneg (hpos1 u).2.2 (hρ u).le
          have h3 : η u * R u (B u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hη1 u).1 hle
          have heq0 : F u = 0 := by
            have : F u / ρ u = 0 := by linarith
            exact (div_eq_zero_iff.mp this).resolve_right (hρ u).ne'
          have h4 : (1 - η u) * R u (B u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hη1 u).2) hle
          have h5 : ζ u * (F u / ρ u) = 0 := by simp [heq0]
          linarith [hc1.2.2.1, (hpos1 u).2.1]
        · exfalso
          have h2 : 0 ≤ F u / ρ u := div_nonneg (hpos1 u).2.2 (hρ u).le
          have h4 : η u * R u (B u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hη1 u).1 hle
          have hFu0 : F u / ρ u = 0 := le_antisymm (le_trans hc2.1 h4) h2
          have h5 : ζ u * (F u / ρ u) = 0 := by rw [hFu0, mul_zero]
          have h6 : (1 - η u) * R u (B u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hη1 u).2) hle
          linarith [hc2.2.2.1, (hpos1 u).2.1]
        · have h2 : 0 ≤ F u / ρ u := div_nonneg (hpos1 u).2.2 (hρ u).le
          have h3 : η u * R u (B u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hη1 u).1 hle
          have hFu0 : F u / ρ u = 0 := le_antisymm (le_trans hc3.1 h3) h2
          have heq0 : F u = 0 := (div_eq_zero_iff.mp hFu0).resolve_right (hρ u).ne'
          rw [uploadLatency_of_cond3 hc3, heq0, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr
              (mul_pos (mul_pos hc3.2.2 (hD u)) (hρ u))).ne']
        · exfalso
          have hα : 0 < ζ u * η u + 1 - η u := by nlinarith [hζ0 u, hζ1 u, (hη1 u).2]
          have h2 : (ζ u * η u + 1 - η u) * R u (B u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hα.le hle
          linarith [hc4.2, (hpos1 u).2.1]
        · rw [uploadLatency_of_cond5 hc5, ENNReal.ofReal_eq_zero.mpr hle,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hD u)).ne']
      have hle_req := hT1 u
      rw [hT_inf] at hle_req
      exact not_le_of_gt ENNReal.ofReal_lt_top hle_req
    refine ⟨?_, ?_, hB1, hRS1, hF1, hpos1, htot1⟩
    · intro u
      exact le_trans (uploadLatency_optEta_le (hD u) (hρ u) (hζ0 u) (hζ1 u)
        (hR_pos1 u) (hpos1 u).2.1 (hpos1 u).2.2 (hη1 u).1 (hη1 u).2) (hT1 u)
    · refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hV1
      exact minStorage_optEta_eq (hD u) (hρ u) (hζ0 u) (hζ1 u)
        (hR_pos1 u) (hpos1 u).2.1 (hpos1 u).2.2 ▸
        minStorage_optEta_le (hD u) (hρ u) (hζ0 u) (hζ1 u)
          (hR_pos1 u) (hpos1 u).2.1 (hpos1 u).2.2 (hη1 u).1 (hη1 u).2

/-! ### Flow-Balance Reduction from `(P2)` to `(P3)` (Theorem 3 and Table III) -/

/-- Five-branch projection `(B^{(1)}, R^{S,(1)}, F^{(1)}) ↦ (B^{(2)}, R^{S,(2)}, F^{(2)})`
from Table III onto the flow-balance manifold of `(P3)`. -/
noncomputable def projectToP3 (ρ ζ : ℝ) (R RInv : ℝ → ℝ) (B₁ RS₁ F₁ : ℝ) : ℝ × ℝ × ℝ := by
  classical
  exact if R B₁ < RS₁ then
    (B₁, R B₁, 0)
  else if R B₁ < RS₁ / ζ then
    if F₁ / ρ < (R B₁ - RS₁) / (1 - ζ) then
      (RInv (RS₁ + (1 - ζ) * F₁ / ρ), RS₁, F₁)
    else
      (B₁, RS₁, ρ * ((R B₁ - RS₁) / (1 - ζ)))
  else if F₁ / ρ < RS₁ / ζ then
    (RInv (RS₁ + (1 - ζ) * F₁ / ρ), RS₁, F₁)
  else
    (RInv (RS₁ / ζ), RS₁, ρ * (RS₁ / ζ))

private lemma projectToP3_props {D ρ ζ B₁ RS₁ F₁ : ℝ} {R RInv : ℝ → ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hB₁0 : 0 ≤ B₁) (hRS₁0 : 0 < RS₁) (hF₁0 : 0 ≤ F₁) (hR₁0 : 0 < R B₁)
    (hR_mono : StrictMonoOn R (Set.Ici 0))
    (hR_inv : ∀ y, 0 ≤ y → 0 ≤ RInv y ∧ R (RInv y) = y) :
    let p := projectToP3 ρ ζ R RInv B₁ RS₁ F₁
    0 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2 ∧
    p.1 ≤ B₁ ∧ p.2.1 ≤ RS₁ ∧ p.2.2 ≤ F₁ ∧
    p.2.1 ≤ R p.1 ∧ R p.1 ≤ p.2.1 / ζ ∧
    p.2.2 = ρ * ((R p.1 - p.2.1) / (1 - ζ)) ∧
    optUploadLatency D ρ ζ (R p.1) p.2.1 p.2.2 = optUploadLatency D ρ ζ (R B₁) RS₁ F₁ ∧
    optMinStorage D ρ ζ (R p.1) p.2.1 p.2.2 = 0 := by
  classical
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hInv_le : ∀ y, 0 ≤ y → y ≤ R B₁ → RInv y ≤ B₁ := by
    intro y hy0 hyR
    by_contra hlt
    push Not at hlt
    have := hR_mono hB₁0 (le_trans hB₁0 hlt.le) hlt
    rw [(hR_inv y hy0).2] at this
    linarith
  by_cases h1 : R B₁ < RS₁
  · simp only [projectToP3, h1, ↓reduceIte]
    have hR_le_div : R B₁ ≤ R B₁ / ζ := (le_div_iff₀ hζ0).mpr (by nlinarith)
    refine ⟨hB₁0, hR₁0, le_rfl, le_rfl, h1.le, hF₁0, le_rfl, hR_le_div, by simp, ?_, ?_⟩
    · have hlt : R B₁ < R B₁ / ζ := (lt_div_iff₀ hζ0).mpr (by nlinarith)
      rw [optUploadLatency_row3 le_rfl hlt (by simp), optUploadLatency_row1 h1]
    · have hlt : R B₁ < R B₁ / ζ := (lt_div_iff₀ hζ0).mpr (by nlinarith)
      rw [optMinStorage_row3 le_rfl hlt (by simp)]
  · push Not at h1
    by_cases h2 : R B₁ < RS₁ / ζ
    · by_cases h3 : F₁ / ρ < (R B₁ - RS₁) / (1 - ζ)
      · simp only [projectToP3, not_lt_of_ge h1, h2, h3, ↓reduceIte]
        set y := RS₁ + (1 - ζ) * F₁ / ρ
        have hy0 : 0 ≤ y := by positivity
        have hy_lt : y < R B₁ := by
          have h3' := (lt_div_iff₀ h1ζ).mp h3
          have hmul : (1 - ζ) * F₁ / ρ = F₁ / ρ * (1 - ζ) := by ring
          dsimp [y]
          linarith
        have hRy : R (RInv y) = y := (hR_inv y hy0).2
        have hRS_le : RS₁ ≤ R (RInv y) := by
          rw [hRy]
          dsimp [y]
          linarith [div_nonneg (mul_nonneg h1ζ.le hF₁0) hρ.le]
        have hR_lt_div : R (RInv y) < RS₁ / ζ := by linarith
        have hF_eq : F₁ = ρ * ((R (RInv y) - RS₁) / (1 - ζ)) := by
          rw [hRy]
          dsimp [y]
          field_simp [hρ.ne', h1ζ.ne']
          ring
        have hF_le : (R (RInv y) - RS₁) / (1 - ζ) ≤ F₁ / ρ := by
          rw [hF_eq]
          have heq : ρ * ((R (RInv y) - RS₁) / (1 - ζ)) / ρ = (R (RInv y) - RS₁) / (1 - ζ) := by
            field_simp [hρ.ne']
          rw [heq]
        refine ⟨(hR_inv y hy0).1, hRS₁0, hF₁0, hInv_le y hy0 hy_lt.le, le_rfl, le_rfl,
          hRS_le, hR_lt_div.le, hF_eq, ?_, ?_⟩
        · rw [optUploadLatency_row3 hRS_le hR_lt_div hF_le, optUploadLatency_row2 h1 h2 h3,
            hRy, ← ENNReal.ofReal_div_of_pos (by positivity : 0 < y),
            ← ENNReal.ofReal_div_of_pos (by positivity : 0 < F₁ * (1 - ζ) + ρ * RS₁)]
          congr 1
          dsimp [y]
          field_simp [hρ.ne']
          ring
        · exact optMinStorage_row3 hRS_le hR_lt_div hF_le
      · push Not at h3
        simp only [projectToP3, not_lt_of_ge h1, h2, not_lt_of_ge h3, ↓reduceIte]
        set F₂ := ρ * ((R B₁ - RS₁) / (1 - ζ))
        have hF₂0 : 0 ≤ F₂ := by
          dsimp [F₂]
          exact mul_nonneg hρ.le (div_nonneg (sub_nonneg.mpr h1) h1ζ.le)
        have hF₂_le : F₂ ≤ F₁ := by
          dsimp [F₂]
          calc
            ρ * ((R B₁ - RS₁) / (1 - ζ)) ≤ ρ * (F₁ / ρ) :=
                mul_le_mul_of_nonneg_left h3 hρ.le
            _ = F₁ := mul_div_cancel₀ F₁ hρ.ne'
        have hF₂_div : (R B₁ - RS₁) / (1 - ζ) ≤ F₂ / ρ := by
          dsimp [F₂]
          have heq : ρ * ((R B₁ - RS₁) / (1 - ζ)) / ρ = (R B₁ - RS₁) / (1 - ζ) := by
            field_simp [hρ.ne']
          rw [heq]
        refine ⟨hB₁0, hRS₁0, hF₂0, le_rfl, le_rfl, hF₂_le, h1, h2.le, trivial, ?_, ?_⟩
        · rw [optUploadLatency_row3 h1 h2 hF₂_div, optUploadLatency_row3 h1 h2 h3]
        · exact optMinStorage_row3 h1 h2 hF₂_div
    · push Not at h2
      by_cases h3 : F₁ / ρ < RS₁ / ζ
      · simp only [projectToP3, not_lt_of_ge h1, not_lt_of_ge h2, h3, ↓reduceIte]
        set y := RS₁ + (1 - ζ) * F₁ / ρ
        have hy0 : 0 ≤ y := by positivity
        have hy_lt_div : y < RS₁ / ζ := by
          have h1' : (1 - ζ) * (F₁ / ρ) < (1 - ζ) * (RS₁ / ζ) :=
            mul_lt_mul_of_pos_left h3 h1ζ
          have h2' : RS₁ + (1 - ζ) * (RS₁ / ζ) = RS₁ / ζ := by
            field_simp [hζ0.ne']
            ring
          have h3' : (1 - ζ) * F₁ / ρ = (1 - ζ) * (F₁ / ρ) := by ring
          dsimp [y]
          linarith
        have hRy : R (RInv y) = y := (hR_inv y hy0).2
        have hRS_le : RS₁ ≤ R (RInv y) := by
          rw [hRy]
          dsimp [y]
          linarith [div_nonneg (mul_nonneg h1ζ.le hF₁0) hρ.le]
        have hR_lt_div : R (RInv y) < RS₁ / ζ := by linarith
        have hF_eq : F₁ = ρ * ((R (RInv y) - RS₁) / (1 - ζ)) := by
          rw [hRy]
          dsimp [y]
          field_simp [hρ.ne', h1ζ.ne']
          ring
        have hF_le : (R (RInv y) - RS₁) / (1 - ζ) ≤ F₁ / ρ := by
          rw [hF_eq]
          have heq : ρ * ((R (RInv y) - RS₁) / (1 - ζ)) / ρ = (R (RInv y) - RS₁) / (1 - ζ) := by
            field_simp [hρ.ne']
          rw [heq]
        refine ⟨(hR_inv y hy0).1, hRS₁0, hF₁0,
          hInv_le y hy0 (le_trans hy_lt_div.le h2),
          le_rfl, le_rfl, hRS_le, hR_lt_div.le, hF_eq, ?_, ?_⟩
        · rw [optUploadLatency_row3 hRS_le hR_lt_div hF_le,
            optUploadLatency_row4 hζ0 hζ1 hRS₁0 h2 h3,
            hRy, ← ENNReal.ofReal_div_of_pos (by positivity : 0 < y),
            ← ENNReal.ofReal_div_of_pos (by positivity : 0 < F₁ * (1 - ζ) + ρ * RS₁)]
          congr 1
          dsimp [y]
          field_simp [hρ.ne']
          ring
        · exact optMinStorage_row3 hRS_le hR_lt_div hF_le
      · push Not at h3
        simp only [projectToP3, not_lt_of_ge h1, not_lt_of_ge h2, not_lt_of_ge h3, ↓reduceIte]
        set y := RS₁ / ζ
        have hy0 : 0 ≤ y := by positivity
        have hRy : R (RInv y) = y := (hR_inv y hy0).2
        have hRS_le : RS₁ ≤ R (RInv y) := by
          rw [hRy]
          exact (le_div_iff₀ hζ0).mpr (by nlinarith)
        have hR_eq : R (RInv y) = RS₁ / ζ := hRy
        have hF_eq : ρ * (RS₁ / ζ) = ρ * ((R (RInv y) - RS₁) / (1 - ζ)) := by
          rw [hR_eq]
          field_simp [hζ0.ne', h1ζ.ne']
        have hF_le : ρ * (RS₁ / ζ) ≤ F₁ := by
          have := (le_div_iff₀ hρ).mp (show RS₁ / ζ ≤ F₁ / ρ from h3)
          linarith
        have hFdiv_eq : (ρ * (RS₁ / ζ)) / ρ = RS₁ / ζ := by field_simp [hρ.ne']
        have hdiv_le : RS₁ / ζ ≤ (ρ * (RS₁ / ζ)) / ρ := by rw [hFdiv_eq]
        refine ⟨(hR_inv y hy0).1, hRS₁0, by positivity, hInv_le y hy0 (by simpa [y] using h2),
          le_rfl, hF_le, hRS_le, by rw [hR_eq], hF_eq, ?_, ?_⟩
        · have heqR : RS₁ / ζ ≤ R (RInv y) := by rw [hR_eq]
          rw [optUploadLatency_row56 hζ0 hζ1 hRS₁0 heqR hdiv_le,
            optUploadLatency_row56 hζ0 hζ1 hRS₁0 h2 h3]
        · have heqR : RS₁ / ζ ≤ R (RInv y) := by rw [hR_eq]
          have hleF : R (RInv y) ≤ (ρ * (RS₁ / ζ)) / ρ := by rw [hR_eq, hFdiv_eq]
          rw [optMinStorage_row6 hζ0 hζ1 hRS₁0 heqR hdiv_le hleF, hR_eq]
          simp [mul_div_cancel₀ _ hζ0.ne']

/-- **Theorem 3** (`\label{theo 2}`, Table III and Appendix B): if `(B^*, R^{S,*}, F^*)` is
optimal for `(P3)`, then it is also an optimal solution to `(P2)`. -/
theorem p3_optimal_to_p2_optimal {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ} {Treq a₁ a₂ a₃ a₄ : ℝ}
    {R RInv : ι → ℝ → ℝ} {BtotStar RStotStar FtotStar VtotStar : ℝ}
    {BStar RSStar FStar : ι → ℝ}
    (hD : ∀ u, 0 < D u) (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hR0 : ∀ u, R u 0 = 0)
    (hR_mono : ∀ u, StrictMonoOn (R u) (Set.Ici 0))
    (hR_inv : ∀ u y, 0 ≤ y → 0 ≤ RInv u y ∧ R u (RInv u y) = y)
    (hopt3 : IsOptimalP3 D ρ ζ Treq a₁ a₂ a₃ a₄ R
      BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar) :
    IsOptimalP2 D ρ ζ Treq a₁ a₂ a₃ a₄ R
      BtotStar RStotStar FtotStar VtotStar BStar RSStar FStar := by
  rcases hopt3 with ⟨⟨h2Star, _, _⟩, hmin3⟩
  refine ⟨h2Star, fun Btot RStot Ftot Vtot B₁ RS₁ F₁ ⟨hT1, hV1, hB1, hRS1, hF1, hpos1, htot1⟩ ↦ ?_⟩
  have hR₁_pos : ∀ u, 0 < R u (B₁ u) := by
    intro u
    by_contra hle
    push Not at hle
    have hR0' : 0 ≤ R u (B₁ u) := by
      rw [← hR0 u]
      exact (hR_mono u).monotoneOn (by simp) (hpos1 u).1 (hpos1 u).1
    have hReq0 : R u (B₁ u) = 0 := le_antisymm hle hR0'
    have hT_inf : optUploadLatency (D u) (ρ u) (ζ u) (R u (B₁ u)) (RS₁ u) (F₁ u) = ⊤ := by
      rw [optUploadLatency_row1 (by rw [hReq0]; exact (hpos1 u).2.1), hReq0,
        ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hD u)).ne']
    have hle_req := hT1 u
    rw [hT_inf] at hle_req
    exact not_le_of_gt ENNReal.ofReal_lt_top hle_req
  let B₂ : ι → ℝ := fun u ↦ (projectToP3 (ρ u) (ζ u) (R u) (RInv u) (B₁ u) (RS₁ u) (F₁ u)).1
  let RS₂ : ι → ℝ := fun u ↦ (projectToP3 (ρ u) (ζ u) (R u) (RInv u) (B₁ u) (RS₁ u) (F₁ u)).2.1
  let F₂ : ι → ℝ := fun u ↦ (projectToP3 (ρ u) (ζ u) (R u) (RInv u) (B₁ u) (RS₁ u) (F₁ u)).2.2
  have hp : ∀ u, 0 ≤ B₂ u ∧ 0 < RS₂ u ∧ 0 ≤ F₂ u ∧
      B₂ u ≤ B₁ u ∧ RS₂ u ≤ RS₁ u ∧ F₂ u ≤ F₁ u ∧
      RS₂ u ≤ R u (B₂ u) ∧ R u (B₂ u) ≤ RS₂ u / ζ u ∧
      F₂ u = ρ u * ((R u (B₂ u) - RS₂ u) / (1 - ζ u)) ∧
      optUploadLatency (D u) (ρ u) (ζ u) (R u (B₂ u)) (RS₂ u) (F₂ u) =
        optUploadLatency (D u) (ρ u) (ζ u) (R u (B₁ u)) (RS₁ u) (F₁ u) ∧
      optMinStorage (D u) (ρ u) (ζ u) (R u (B₂ u)) (RS₂ u) (F₂ u) = 0 :=
    fun u ↦ projectToP3_props (hD u) (hρ u) (hζ0 u) (hζ1 u)
      (hpos1 u).1 (hpos1 u).2.1 (hpos1 u).2.2 (hR₁_pos u) (hR_mono u) (hR_inv u)
  apply hmin3 Btot RStot Ftot Vtot B₂ RS₂ F₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, htot1⟩, ?_, ?_⟩
  · intro u
    rw [(hp u).2.2.2.2.2.2.2.2.2.1]
    exact hT1 u
  · have hV2_0 : ∑ u : ι, optMinStorage (D u) (ρ u) (ζ u) (R u (B₂ u)) (RS₂ u) (F₂ u) = 0 := by
      simp [fun u ↦ (hp u).2.2.2.2.2.2.2.2.2.2]
    rw [hV2_0]
    exact htot1.2.2.2
  · exact le_trans (Finset.sum_le_sum fun u _ ↦ (hp u).2.2.2.1) hB1
  · exact le_trans (Finset.sum_le_sum fun u _ ↦ (hp u).2.2.2.2.1) hRS1
  · exact le_trans (Finset.sum_le_sum fun u _ ↦ (hp u).2.2.2.2.2.1) hF1
  · exact fun u ↦ ⟨(hp u).1, (hp u).2.1, (hp u).2.2.1⟩
  · exact fun u ↦ ⟨(hp u).2.2.2.2.2.2.1, (hp u).2.2.2.2.2.2.2.1⟩
  · exact fun u ↦ (hp u).2.2.2.2.2.2.2.2.1

/-! ### Reduction of `(P3)` to `(P4)` and Closed-Form Bandwidth `(B_u^*, B_total^*)` (Theorem 4) -/

/-- Passing from `(P4)` to `(P3)` with zero storage (`V_total^* = 0`) preserves global optimality
when storage weight `a₄ ≥ 0`. -/
theorem p4_optimal_to_p3_optimal {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ}
    {Treq a₁ a₂ a₃ a₄ : ℝ} {R : ι → ℝ → ℝ}
    {BtotStar RStotStar FtotStar : ℝ} {BStar RSStar FStar : ι → ℝ}
    (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hTreq : 0 < Treq) (ha₄ : 0 ≤ a₄)
    (hopt4 : IsOptimalP4 D ρ ζ Treq a₁ a₂ a₃ R BtotStar RStotStar FtotStar BStar RSStar FStar) :
    IsOptimalP3 D ρ ζ Treq a₁ a₂ a₃ a₄ R BtotStar RStotStar FtotStar 0 BStar RSStar FStar := by
  have p3_eval : ∀ {B RS F : ι → ℝ},
      (∀ u, 0 < RS u) →
      (∀ u, RS u ≤ R u (B u) ∧ R u (B u) ≤ RS u / ζ u) →
      (∀ u, F u = ρ u * ((R u (B u) - RS u) / (1 - ζ u))) →
      ∀ u, optUploadLatency (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) =
          ENNReal.ofReal (D u / R u (B u)) ∧
        optMinStorage (D u) (ρ u) (ζ u) (R u (B u)) (RS u) (F u) = 0 := by
    intro B RS F hRSpos hband hFeq u
    have h1ζ : 0 < 1 - ζ u := sub_pos.mpr (hζ1 u)
    have hRpos : 0 < R u (B u) := lt_of_lt_of_le (hRSpos u) (hband u).1
    have hFdiv : (R u (B u) - RS u) / (1 - ζ u) ≤ F u / ρ u := by
      rw [hFeq u]
      have heq : ρ u * ((R u (B u) - RS u) / (1 - ζ u)) / ρ u =
          (R u (B u) - RS u) / (1 - ζ u) := by
        field_simp [(hρ u).ne']
      rw [heq]
    by_cases heq : R u (B u) = RS u / ζ u
    · have hge : RS u / ζ u ≤ R u (B u) := heq.ge
      have hFdiv' : RS u / ζ u ≤ F u / ρ u := by
        rw [hFeq u, heq]
        field_simp [(hρ u).ne', (hζ0 u).ne', h1ζ.ne']
        ring_nf
        exact le_rfl
      have hle : R u (B u) ≤ F u / ρ u := by linarith
      refine ⟨?_, ?_⟩
      · rw [optUploadLatency_row56 (hζ0 u) (hζ1 u) (hRSpos u) hge hFdiv', heq,
          ← ENNReal.ofReal_div_of_pos (hRSpos u)]
        congr 1
        field_simp [(hζ0 u).ne', (hRSpos u).ne']
      · rw [optMinStorage_row6 (hζ0 u) (hζ1 u) (hRSpos u) hge hFdiv' hle, heq]
        simp [mul_div_cancel₀ _ (hζ0 u).ne']
    · have hlt : R u (B u) < RS u / ζ u := lt_of_le_of_ne (hband u).2 heq
      refine ⟨?_, optMinStorage_row3 (hband u).1 hlt hFdiv⟩
      rw [optUploadLatency_row3 (hband u).1 hlt hFdiv, ENNReal.ofReal_div_of_pos hRpos]
  rcases hopt4 with ⟨⟨hT4, hband4, hFeq4, hB4, hRS4, hF4, hpos4, htot4⟩, hmin4⟩
  refine ⟨⟨⟨?_, ?_, hB4, hRS4, hF4, hpos4, ⟨htot4.1, htot4.2.1, htot4.2.2, le_rfl⟩⟩,
    hband4, hFeq4⟩, ?_⟩
  · intro u
    rw [(p3_eval (fun i ↦ (hpos4 i).2.1) hband4 hFeq4 u).1]
    exact ENNReal.ofReal_le_ofReal (hT4 u)
  · have hV : ∑ u : ι, optMinStorage (D u) (ρ u) (ζ u) (R u (BStar u)) (RSStar u) (FStar u) =
        0 := by
      simp [fun u ↦ (p3_eval (fun i ↦ (hpos4 i).2.1) hband4 hFeq4 u).2]
    rw [hV]
  · intro Btot RStot Ftot Vtot B RS F ⟨⟨hT3, hV3, hB3, hRS3, hF3, hpos3, htot3⟩, hband3, hFeq3⟩
    have hT3' : ∀ u, D u / R u (B u) ≤ Treq := by
      intro u
      have hlat := hT3 u
      rw [(p3_eval (fun i ↦ (hpos3 i).2.1) hband3 hFeq3 u).1] at hlat
      exact (ENNReal.ofReal_le_ofReal_iff hTreq.le).mp hlat
    have hle := hmin4 Btot RStot Ftot B RS F
      ⟨hT3', hband3, hFeq3, hB3, hRS3, hF3, hpos3, ⟨htot3.1, htot3.2.1, htot3.2.2.1⟩⟩
    simp only [resourceCost_apply, mul_zero, add_zero] at hle ⊢
    nlinarith [htot3.2.2.2]

/-- Closed-form optimal user-EIH bandwidth `B_u^* = R_u^{-1}(D_u / T_req)`. -/
noncomputable def optBandwidth (D Treq : ℝ) (RInv : ℝ → ℝ) : ℝ :=
  RInv (D / Treq)

/-- Unfolding lemma for `optBandwidth`. -/
theorem optBandwidth_def (D Treq : ℝ) (RInv : ℝ → ℝ) :
    optBandwidth D Treq RInv = RInv (D / Treq) :=
  rfl

/-- Closed-form total configured user-EIH bandwidth `B_total^* = ∑_u R_u^{-1}(D_u / T_req)`. -/
noncomputable def optTotalBandwidth {ι : Type*} [Fintype ι] (D : ι → ℝ) (Treq : ℝ)
    (RInv : ι → ℝ → ℝ) : ℝ :=
  ∑ u : ι, optBandwidth (D u) Treq (RInv u)

/-- Unfolding lemma for `optTotalBandwidth`. -/
theorem optTotalBandwidth_def {ι : Type*} [Fintype ι] (D : ι → ℝ) (Treq : ℝ) (RInv : ι → ℝ → ℝ) :
    optTotalBandwidth D Treq RInv = ∑ u : ι, optBandwidth (D u) Treq (RInv u) :=
  rfl

/-- **Theorem 4** (`\label{theorem B opt}`, Eqs. `(13a)`–`(13b)` and Appendix C):
for strictly increasing `R_u`, there exists an optimal solution `(B_total^*, R^{S,*}_total,
F^*_total, B^*, R^{S,*}, F^*)` to `(P4)` with `B_u^* = R_u^{-1}(D_u / T_req)` and
`B_total^* = ∑_u B_u^*` derived from any `(P4)`-optimal solution. -/
theorem optimal_bandwidth_p4 {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ} {Treq a₁ a₂ a₃ : ℝ}
    {R RInv : ι → ℝ → ℝ}
    (hD : ∀ u, 0 < D u) (hTreq : 0 < Treq)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hR_mono : ∀ u, StrictMonoOn (R u) (Set.Ici 0))
    (hR_inv : ∀ u y, 0 ≤ y → 0 ≤ RInv u y ∧ R u (RInv u y) = y)
    {Btot1 RStot1 Ftot1 : ℝ} {B1 RS1 F1 : ι → ℝ}
    (hopt1 : IsOptimalP4 D ρ ζ Treq a₁ a₂ a₃ R Btot1 RStot1 Ftot1 B1 RS1 F1) :
    let BStar : ι → ℝ := fun u ↦ optBandwidth (D u) Treq (RInv u)
    let BtotStar : ℝ := optTotalBandwidth D Treq RInv
    ∃ RStotStar FtotStar RSStar FStar,
      IsOptimalP4 D ρ ζ Treq a₁ a₂ a₃ R BtotStar RStotStar FtotStar BStar RSStar FStar := by
  intro BStar BtotStar
  rcases hopt1 with ⟨⟨hT1, hband1, hFeq1, hB1, hRS1, hF1, hpos1, htot1⟩, hmin1⟩
  have hBStar_pos : ∀ u, 0 ≤ BStar u := fun u ↦
    (hR_inv u (D u / Treq) (div_nonneg (hD u).le hTreq.le)).1
  have hRBStar : ∀ u, R u (BStar u) = D u / Treq := fun u ↦
    (hR_inv u (D u / Treq) (div_nonneg (hD u).le hTreq.le)).2
  have hR1_ge : ∀ u, D u / Treq ≤ R u (B1 u) := by
    intro u
    have hRu_pos : 0 < R u (B1 u) := lt_of_lt_of_le (hpos1 u).2.1 (hband1 u).1
    have hmul : D u ≤ Treq * R u (B1 u) := (div_le_iff₀ hRu_pos).mp (hT1 u)
    exact (div_le_iff₀ hTreq).mpr (by linarith)
  have hB_le : ∀ u, BStar u ≤ B1 u := by
    intro u
    by_contra hlt
    push Not at hlt
    have := hR_mono u (hpos1 u).1 (hBStar_pos u) hlt
    rw [hRBStar u] at this
    linarith [hR1_ge u]
  let ratio : ι → ℝ := fun u ↦ (D u / Treq) / R u (B1 u)
  let RS₂ : ι → ℝ := fun u ↦ ratio u * RS1 u
  let F₂ : ι → ℝ := fun u ↦ ratio u * F1 u
  let RStot₂ : ℝ := ∑ u : ι, RS₂ u
  let Ftot₂ : ℝ := ∑ u : ι, F₂ u
  have hR1_pos : ∀ u, 0 < R u (B1 u) := fun u ↦ lt_of_lt_of_le (hpos1 u).2.1 (hband1 u).1
  have hratio_pos : ∀ u, 0 < ratio u := fun u ↦
    div_pos (div_pos (hD u) hTreq) (hR1_pos u)
  have hratio_le_one : ∀ u, ratio u ≤ 1 := fun u ↦
    (div_le_one (hR1_pos u)).mpr (hR1_ge u)
  have hFeas2 : FeasibleP4 D ρ ζ Treq R BtotStar RStot₂ Ftot₂ BStar RS₂ F₂ := by
    refine ⟨?_, ?_, ?_, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
    · intro u
      rw [hRBStar u, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hD u).ne']
    · intro u
      have h1 : ratio u * R u (B1 u) = D u / Treq :=
        div_mul_cancel₀ _ (hR1_pos u).ne'
      have hle1 : RS₂ u ≤ D u / Treq := by
        dsimp [RS₂]
        calc
          ratio u * RS1 u ≤ ratio u * R u (B1 u) :=
              mul_le_mul_of_nonneg_left (hband1 u).1 (hratio_pos u).le
          _ = D u / Treq := h1
      have hle2 : D u / Treq ≤ RS₂ u / ζ u := by
        dsimp [RS₂]
        rw [mul_div_assoc, ← h1]
        exact mul_le_mul_of_nonneg_left (hband1 u).2 (hratio_pos u).le
      rw [hRBStar u]
      exact ⟨hle1, hle2⟩
    · intro u
      dsimp [F₂, RS₂]
      have h1 : ratio u * R u (B1 u) = D u / Treq :=
        div_mul_cancel₀ _ (hR1_pos u).ne'
      rw [hFeq1 u, hRBStar u, ← h1]
      ring
    · exact fun u ↦ ⟨hBStar_pos u, mul_pos (hratio_pos u) (hpos1 u).2.1,
        mul_nonneg (hratio_pos u).le (hpos1 u).2.2⟩
    · exact ⟨Finset.sum_nonneg fun u _ ↦ hBStar_pos u,
        Finset.sum_nonneg fun u _ ↦ mul_nonneg (hratio_pos u).le (hpos1 u).2.1.le,
        Finset.sum_nonneg fun u _ ↦ mul_nonneg (hratio_pos u).le (hpos1 u).2.2⟩
  refine ⟨RStot₂, Ftot₂, RS₂, F₂, hFeas2, fun Btot RStot Ftot B RS F hFeas ↦ ?_⟩
  have hBtot_le : BtotStar ≤ Btot1 :=
    le_trans (Finset.sum_le_sum fun u _ ↦ hB_le u) hB1
  have hRStot_le : RStot₂ ≤ RStot1 := by
    refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hRS1
    dsimp [RS₂]
    exact mul_le_of_le_one_left (hpos1 u).2.1.le (hratio_le_one u)
  have hFtot_le : Ftot₂ ≤ Ftot1 := by
    refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hF1
    dsimp [F₂]
    exact mul_le_of_le_one_left (hpos1 u).2.2 (hratio_le_one u)
  have hcost : resourceCost a₁ a₂ a₃ 0 BtotStar RStot₂ Ftot₂ 0 ≤
      resourceCost a₁ a₂ a₃ 0 Btot1 RStot1 Ftot1 0 := by
    simp only [resourceCost_apply, mul_zero, add_zero]
    gcongr
  exact le_trans hcost (hmin1 Btot RStot Ftot B RS F hFeas)

/-! ### Reduction from `(P4)` to Linear Program `(P5)` and Threshold Solution (Theorem 5) -/

/-- Lifting an optimal solution of the linear program `(P5)` with `B_u^* = R_u^{-1}(D_u / T_req)`
produces a globally optimal solution to `(P4)`. -/
theorem p5_optimal_to_p4_optimal {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ} {Treq a₁ a₂ a₃ : ℝ}
    {R RInv : ι → ℝ → ℝ}
    (hD : ∀ u, 0 < D u) (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hTreq : 0 < Treq) (ha₁ : 0 ≤ a₁)
    (hR_mono : ∀ u, StrictMonoOn (R u) (Set.Ici 0))
    (hR_inv : ∀ u y, 0 ≤ y → 0 ≤ RInv u y ∧ R u (RInv u y) = y)
    {RStotStar FtotStar : ℝ} {RSStar : ι → ℝ}
    (hopt5 : IsOptimalP5 D ρ ζ Treq a₁ a₂ a₃ (optTotalBandwidth D Treq RInv)
      RStotStar FtotStar RSStar) :
    let BStar : ι → ℝ := fun u ↦ optBandwidth (D u) Treq (RInv u)
    let FStar : ι → ℝ := fun u ↦ ρ u * ((D u / Treq - RSStar u) / (1 - ζ u))
    IsOptimalP4 D ρ ζ Treq a₁ a₂ a₃ R
      (optTotalBandwidth D Treq RInv) RStotStar FtotStar BStar RSStar FStar := by
  intro BStar FStar
  rcases hopt5 with ⟨⟨hRS5, hF5, hbox5, htot5⟩, hmin5⟩
  have hBStar_pos : ∀ u, 0 ≤ BStar u := fun u ↦
    (hR_inv u (D u / Treq) (div_nonneg (hD u).le hTreq.le)).1
  have hRBStar : ∀ u, R u (BStar u) = D u / Treq := fun u ↦
    (hR_inv u (D u / Treq) (div_nonneg (hD u).le hTreq.le)).2
  have hBtot_nonneg : 0 ≤ optTotalBandwidth D Treq RInv :=
    Finset.sum_nonneg fun u _ ↦ hBStar_pos u
  have hFStar_nonneg : ∀ u, 0 ≤ FStar u := fun u ↦
    mul_nonneg (hρ u).le (div_nonneg (sub_nonneg.mpr (hbox5 u).2) (sub_pos.mpr (hζ1 u)).le)
  have hRSStar_pos : ∀ u, 0 < RSStar u := fun u ↦
    lt_of_lt_of_le (mul_pos (hζ0 u) (div_pos (hD u) hTreq)) (hbox5 u).1
  have hFeas4 : FeasibleP4 D ρ ζ Treq R
      (optTotalBandwidth D Treq RInv) RStotStar FtotStar BStar RSStar FStar := by
    refine ⟨?_, ?_, ?_, le_rfl, hRS5, hF5, ?_, ⟨hBtot_nonneg, htot5.1, htot5.2⟩⟩
    · intro u
      rw [hRBStar u, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hD u).ne']
    · intro u
      rw [hRBStar u]
      exact ⟨(hbox5 u).2, (le_div_iff₀ (hζ0 u)).mpr (by linarith [(hbox5 u).1])⟩
    · intro u
      rw [hRBStar u]
    · exact fun u ↦ ⟨hBStar_pos u, hRSStar_pos u, hFStar_nonneg u⟩
  refine ⟨hFeas4, fun Btot RStot Ftot B RS F ⟨hT, hband, hFeq, hB, hRS, hF, hpos, htot⟩ ↦ ?_⟩
  have hR_ge : ∀ u, D u / Treq ≤ R u (B u) := by
    intro u
    have hRu_pos : 0 < R u (B u) := lt_of_lt_of_le (hpos u).2.1 (hband u).1
    have hmul : D u ≤ Treq * R u (B u) := (div_le_iff₀ hRu_pos).mp (hT u)
    exact (div_le_iff₀ hTreq).mpr (by linarith)
  have hB_ge : ∀ u, BStar u ≤ B u := by
    intro u
    by_contra hlt
    push Not at hlt
    have := hR_mono u (hpos u).1 (hBStar_pos u) hlt
    rw [hRBStar u] at this
    linarith [hR_ge u]
  have hBtot_ge : optTotalBandwidth D Treq RInv ≤ Btot :=
    le_trans (Finset.sum_le_sum fun u _ ↦ hB_ge u) hB
  let ratio : ι → ℝ := fun u ↦ (D u / Treq) / R u (B u)
  let RS₂ : ι → ℝ := fun u ↦ ratio u * RS u
  have hR_pos : ∀ u, 0 < R u (B u) := fun u ↦ lt_of_lt_of_le (hpos u).2.1 (hband u).1
  have hratio_pos : ∀ u, 0 < ratio u := fun u ↦ div_pos (div_pos (hD u) hTreq) (hR_pos u)
  have hratio_le_one : ∀ u, ratio u ≤ 1 := fun u ↦ (div_le_one (hR_pos u)).mpr (hR_ge u)
  have hbox2 : ∀ u, ζ u * (D u / Treq) ≤ RS₂ u ∧ RS₂ u ≤ D u / Treq := by
    intro u
    have h1 : ratio u * R u (B u) = D u / Treq := div_mul_cancel₀ _ (hR_pos u).ne'
    refine ⟨?_, ?_⟩
    · dsimp [RS₂]
      rw [← h1]
      have hle : R u (B u) * ζ u ≤ RS u := (le_div_iff₀ (hζ0 u)).mp (hband u).2
      have hmul := mul_le_mul_of_nonneg_left hle (hratio_pos u).le
      linarith
    · dsimp [RS₂]
      calc
        ratio u * RS u ≤ ratio u * R u (B u) :=
            mul_le_mul_of_nonneg_left (hband u).1 (hratio_pos u).le
        _ = D u / Treq := h1
  have hRS_le : ∑ u : ι, RS₂ u ≤ RStot := by
    refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hRS
    dsimp [RS₂]
    exact mul_le_of_le_one_left (hpos u).2.1.le (hratio_le_one u)
  have hF_le : ∑ u : ι, ρ u * ((D u / Treq - RS₂ u) / (1 - ζ u)) ≤ Ftot := by
    refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) hF
    have h1 : ratio u * R u (B u) = D u / Treq := div_mul_cancel₀ _ (hR_pos u).ne'
    have heq : ρ u * ((D u / Treq - RS₂ u) / (1 - ζ u)) = ratio u * F u := by
      dsimp [RS₂]
      rw [hFeq u, ← h1]
      ring
    rw [heq]
    exact mul_le_of_le_one_left (hpos u).2.2 (hratio_le_one u)
  have hcost5 := hmin5 RStot Ftot RS₂ ⟨hRS_le, hF_le, hbox2, ⟨htot.2.1, htot.2.2⟩⟩
  simp only [resourceCost_apply, mul_zero, add_zero]
  have ha1_le : a₁ * optTotalBandwidth D Treq RInv ≤ a₁ * Btot :=
    mul_le_mul_of_nonneg_left hBtot_ge ha₁
  linarith

/-- Closed-form optimal user to-satellite rate `R_u^{S,*}` from Eq. `(15a)`. -/
noncomputable def optSatRate (D ρ ζ Treq a₂ a₃ : ℝ) : ℝ := by
  classical
  exact (D / Treq) * (1 - (1 - ζ) * if ρ / (1 - ζ) ≤ a₂ / a₃ then 1 else 0)

/-- Closed-form total configured to-satellite rate `R^{S,*}_total` from Eq. `(15b)`. -/
noncomputable def optTotalSatRate {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ)
    (Treq a₂ a₃ : ℝ) : ℝ :=
  ∑ u : ι, optSatRate (D u) (ρ u) (ζ u) Treq a₂ a₃

/-- Closed-form total configured CPU frequency `F^*_total` from Eq. `(15c)`. -/
noncomputable def optTotalCpuFreq {ι : Type*} [Fintype ι] (D ρ ζ : ι → ℝ)
    (Treq a₂ a₃ : ℝ) : ℝ := by
  classical
  exact ∑ u : ι, ρ u * (D u / Treq) * if ρ u / (1 - ζ u) ≤ a₂ / a₃ then 1 else 0

/-- **Theorem 5** (`\label{theorem R^S F opt}`, Eqs. `(15a)`–`(15c)` and Appendix D):
the threshold-based closed-form `(R^{S,*}_total, F^*_total, R^{S,*})` globally optimizes
linear program `(P5)`. -/
theorem optimal_rate_cpu_p5 {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ}
    {Treq a₁ a₂ a₃ BtotStar : ℝ}
    (hD : ∀ u, 0 < D u) (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hTreq : 0 < Treq) (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) :
    IsOptimalP5 D ρ ζ Treq a₁ a₂ a₃ BtotStar
      (optTotalSatRate D ρ ζ Treq a₂ a₃)
      (optTotalCpuFreq D ρ ζ Treq a₂ a₃)
      (fun u ↦ optSatRate (D u) (ρ u) (ζ u) Treq a₂ a₃) := by
  classical
  have h1ζ : ∀ u, 0 < 1 - ζ u := fun u ↦ sub_pos.mpr (hζ1 u)
  let RSStar : ι → ℝ := fun u ↦ optSatRate (D u) (ρ u) (ζ u) Treq a₂ a₃
  have hFeq : ∀ u, ρ u * ((D u / Treq - RSStar u) / (1 - ζ u)) =
      ρ u * (D u / Treq) * if ρ u / (1 - ζ u) ≤ a₂ / a₃ then 1 else 0 := by
    intro u
    dsimp [RSStar, optSatRate]
    by_cases hcond : ρ u / (1 - ζ u) ≤ a₂ / a₃
    · simp only [hcond, ↓reduceIte, mul_one]
      field_simp [(h1ζ u).ne']
      ring
    · simp only [hcond, ↓reduceIte, mul_zero, sub_zero, mul_one, sub_self, zero_div]
  have hFeas : FeasibleP5 D ρ ζ Treq (optTotalSatRate D ρ ζ Treq a₂ a₃)
      (optTotalCpuFreq D ρ ζ Treq a₂ a₃) RSStar := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp only [optTotalCpuFreq]
      exact (Finset.sum_congr rfl fun u _ ↦ hFeq u).le
    · intro u
      dsimp [RSStar, optSatRate]
      have hpos : 0 ≤ D u / Treq := div_nonneg (hD u).le hTreq.le
      by_cases hcond : ρ u / (1 - ζ u) ≤ a₂ / a₃
      · simp only [hcond, ↓reduceIte, mul_one]
        have h1z : 1 - (1 - ζ u) = ζ u := by ring
        rw [h1z]
        exact ⟨le_of_eq (mul_comm (ζ u) (D u / Treq)),
          mul_le_of_le_one_right hpos (hζ1 u).le⟩
      · simp only [hcond, ↓reduceIte, mul_zero, sub_zero, mul_one]
        exact ⟨mul_le_of_le_one_left hpos (hζ1 u).le, le_rfl⟩
    · refine ⟨Finset.sum_nonneg fun u _ ↦ ?_, Finset.sum_nonneg fun u _ ↦ ?_⟩
      · dsimp [optSatRate]
        by_cases hcond : ρ u / (1 - ζ u) ≤ a₂ / a₃
        · simp only [hcond, ↓reduceIte, mul_one]
          have h1z : 1 - (1 - ζ u) = ζ u := by ring
          rw [h1z]
          exact mul_nonneg (div_nonneg (hD u).le hTreq.le) (hζ0 u).le
        · simp only [hcond, ↓reduceIte, mul_zero, sub_zero, mul_one]
          exact div_nonneg (hD u).le hTreq.le
      · by_cases hcond : ρ u / (1 - ζ u) ≤ a₂ / a₃
        · simp only [hcond, ↓reduceIte, mul_one]
          exact mul_nonneg (hρ u).le (div_nonneg (hD u).le hTreq.le)
        · simp only [hcond, ↓reduceIte, mul_zero, le_rfl]
  refine ⟨hFeas, fun RStot Ftot RS ⟨hRS, hF, hbox, htot⟩ ↦ ?_⟩
  have hsum_F : a₃ * (∑ u : ι, ρ u * ((D u / Treq - RS u) / (1 - ζ u))) ≤ a₃ * Ftot :=
    mul_le_mul_of_nonneg_left hF ha₃.le
  have hsum_RS : a₂ * (∑ u : ι, RS u) ≤ a₂ * RStot :=
    mul_le_mul_of_nonneg_left hRS ha₂
  have hopt_term : ∀ u, a₂ * RSStar u + a₃ * (ρ u * ((D u / Treq - RSStar u) / (1 - ζ u))) ≤
      a₂ * RS u + a₃ * (ρ u * ((D u / Treq - RS u) / (1 - ζ u))) := by
    intro u
    have hcoeff : ∀ x : ℝ, a₂ * x + a₃ * (ρ u * ((D u / Treq - x) / (1 - ζ u))) =
        (a₂ - a₃ * (ρ u / (1 - ζ u))) * x + a₃ * (ρ u / (1 - ζ u)) * (D u / Treq) := by
      intro x
      field_simp [(h1ζ u).ne']
      ring
    rw [hcoeff (RSStar u), hcoeff (RS u)]
    by_cases hcond : ρ u / (1 - ζ u) ≤ a₂ / a₃
    · have hslope : 0 ≤ a₂ - a₃ * (ρ u / (1 - ζ u)) := by
        have h1 := (le_div_iff₀ ha₃).mp hcond
        linarith [mul_comm (ρ u / (1 - ζ u)) a₃]
      have hRS_eq : RSStar u = ζ u * (D u / Treq) := by
        dsimp [RSStar, optSatRate]
        simp only [hcond, ↓reduceIte, mul_one]
        ring
      rw [hRS_eq]
      nlinarith [(hbox u).1]
    · push Not at hcond
      have hslope : a₂ - a₃ * (ρ u / (1 - ζ u)) < 0 := by
        have h1 := (div_lt_iff₀ ha₃).mp hcond
        linarith [mul_comm (ρ u / (1 - ζ u)) a₃]
      have hRS_eq : RSStar u = D u / Treq := by
        dsimp [RSStar, optSatRate]
        simp only [not_le_of_gt hcond, ↓reduceIte, mul_zero, sub_zero, mul_one]
      rw [hRS_eq]
      nlinarith [(hbox u).2]
  have hFStar_eq : optTotalCpuFreq D ρ ζ Treq a₂ a₃ =
      ∑ u : ι, ρ u * ((D u / Treq - RSStar u) / (1 - ζ u)) := by
    simp only [optTotalCpuFreq]
    exact Finset.sum_congr rfl fun u _ ↦ (hFeq u).symm
  have hRSStar_eq : optTotalSatRate D ρ ζ Treq a₂ a₃ = ∑ u : ι, RSStar u := rfl
  have hsum_cmp := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hopt_term u
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_cmp
  rw [hFStar_eq, hRSStar_eq]
  linarith

/-! ### End-to-End Global Optimality for `(P1)` -/

/-- Combined global optimality of the closed-form resource configuration `(B_total^*, R^{S,*}_total,
F^*_total, 0, B^*, R^{S,*}, F^*, η^opt)` for `(P1)` at fixed EIH coordinates (Theorems 1–5). -/
theorem closed_form_optimal_p1 {ι : Type*} [Fintype ι] {D ρ ζ : ι → ℝ} {Treq a₁ a₂ a₃ a₄ : ℝ}
    {R RInv : ι → ℝ → ℝ}
    (hD : ∀ u, 0 < D u) (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hTreq : 0 < Treq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) (ha₄ : 0 ≤ a₄)
    (hR0 : ∀ u, R u 0 = 0)
    (hR_mono : ∀ u, StrictMonoOn (R u) (Set.Ici 0))
    (hR_inv : ∀ u y, 0 ≤ y → 0 ≤ RInv u y ∧ R u (RInv u y) = y) :
    let BStar : ι → ℝ := fun u ↦ optBandwidth (D u) Treq (RInv u)
    let RSStar : ι → ℝ := fun u ↦ optSatRate (D u) (ρ u) (ζ u) Treq a₂ a₃
    let FStar : ι → ℝ := fun u ↦ ρ u * ((D u / Treq - RSStar u) / (1 - ζ u))
    let ηStar : ι → ℝ := fun u ↦ optEta (ρ u) (ζ u) (R u (BStar u)) (RSStar u) (FStar u)
    IsOptimalP1 D ρ ζ Treq a₁ a₂ a₃ a₄ R
      (optTotalBandwidth D Treq RInv)
      (optTotalSatRate D ρ ζ Treq a₂ a₃)
      (optTotalCpuFreq D ρ ζ Treq a₂ a₃)
      0 BStar RSStar FStar ηStar := by
  intro BStar RSStar FStar ηStar
  have h5 := optimal_rate_cpu_p5 (ι := ι) (a₁ := a₁) (BtotStar := optTotalBandwidth D Treq RInv)
    hD hρ hζ0 hζ1 hTreq ha₂ ha₃
  have h4 := p5_optimal_to_p4_optimal hD hρ hζ0 hζ1 hTreq ha₁ hR_mono hR_inv h5
  have h3 := p4_optimal_to_p3_optimal hρ hζ0 hζ1 hTreq ha₄ h4
  have h2 := p3_optimal_to_p2_optimal hD hρ hζ0 hζ1 hR0 hR_mono hR_inv h3
  have hR_pos : ∀ u, 0 < R u (BStar u) := fun u ↦ by
    dsimp [BStar, optBandwidth]
    rw [(hR_inv u (D u / Treq) (div_nonneg (hD u).le hTreq.le)).2]
    exact div_pos (hD u) hTreq
  exact p2_optimal_to_p1_optimal hD hρ hζ0 hζ1 hR_pos h2

/-- Specialization of `closed_form_optimal_p1` to the concrete Rayleigh ergodic user-EIH rate
`userErgodicRate` and inverse `ergodicRateInv` at fixed EIH horizontal coordinates `(hx, hy)`. -/
theorem closed_form_optimal_p1_ergodic {ι : Type*} [Fintype ι]
    {hux huy D ρ ζ p σSq : ι → ℝ} {Treq a₁ a₂ a₃ a₄ H c f ηLoS ηNLoS a b hx hy : ℝ}
    (hD : ∀ u, 0 < D u) (hρ : ∀ u, 0 < ρ u) (hζ0 : ∀ u, 0 < ζ u) (hζ1 : ∀ u, ζ u < 1)
    (hp : ∀ u, 0 < p u) (hσ : ∀ u, 0 < σSq u)
    (hTreq : 0 < Treq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃) (ha₄ : 0 ≤ a₄)
    (hH : 0 < H) (hc : 0 < c) (hf : 0 < f) :
    let γ : ι → ℝ := fun u ↦
      rayleighErgodicCoeff (p u) (σSq u)
        (largeScaleGain c f ηLoS ηNLoS a b hx hy (hux u) (huy u) H)
    let R : ι → ℝ → ℝ := fun u B ↦ ergodicRate (γ u) B
    let RInv : ι → ℝ → ℝ := fun u y ↦ ergodicRateInv (γ u) y
    let BStar : ι → ℝ := fun u ↦ optBandwidth (D u) Treq (RInv u)
    let RSStar : ι → ℝ := fun u ↦ optSatRate (D u) (ρ u) (ζ u) Treq a₂ a₃
    let FStar : ι → ℝ := fun u ↦ ρ u * ((D u / Treq - RSStar u) / (1 - ζ u))
    let ηStar : ι → ℝ := fun u ↦ optEta (ρ u) (ζ u) (R u (BStar u)) (RSStar u) (FStar u)
    IsOptimalP1 D ρ ζ Treq a₁ a₂ a₃ a₄ R
      (optTotalBandwidth D Treq RInv)
      (optTotalSatRate D ρ ζ Treq a₂ a₃)
      (optTotalCpuFreq D ρ ζ Treq a₂ a₃)
      0 BStar RSStar FStar ηStar := by
  intro γ R RInv
  have hγ : ∀ u, 0 < γ u := fun u ↦
    rayleighErgodicCoeff_pos (hp u) (hσ u) (largeScaleGain_pos hc hf hH)
  exact closed_form_optimal_p1 hD hρ hζ0 hζ1 hTreq ha₁ ha₂ ha₃ ha₄
    (fun u ↦ ergodicRate_zero (γ u))
    (fun u ↦ (ergodicRate_strictMono (hγ u)).strictMonoOn _)
    (fun u _ hy0 ↦ ergodicRateInv_spec (hγ u) hy0)

example : ∃ D ρ ζ : Fin 2 → ℝ, ∃ Treq a₁ a₂ a₃ a₄ H c f ηLoS ηNLoS a b hx hy : ℝ,
    ∃ R : Fin 2 → ℝ → ℝ, ∃ Btot RS_tot Ftot Vtot : ℝ, ∃ B RS F η : Fin 2 → ℝ,
      0 < Treq ∧ 0 < H ∧ 0 < c ∧ 0 < f ∧
      (∀ u, 0 < D u ∧ 0 < ρ u ∧ 0 < ζ u ∧ ζ u < 1) ∧
      (∀ u x, R u x = userErgodicRate c f ηLoS ηNLoS a b H hx hy
        (if u = 0 then 100 else -100) 0 1 1 x) ∧
      IsOptimalP1 D ρ ζ Treq a₁ a₂ a₃ a₄ R Btot RS_tot Ftot Vtot B RS F η := by
  let D : Fin 2 → ℝ := fun _ ↦ 10
  let ρ : Fin 2 → ℝ := fun u ↦ if u = 0 then 1 else 10
  let ζ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let hux : Fin 2 → ℝ := fun u ↦ if u = 0 then 100 else -100
  let huy : Fin 2 → ℝ := fun _ ↦ 0
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let σSq : Fin 2 → ℝ := fun _ ↦ 1
  let γ : Fin 2 → ℝ := fun u ↦
    rayleighErgodicCoeff (p u) (σSq u)
      (largeScaleGain 3e8 5.8e9 0.1 21 4.88 0.429 0 0 (hux u) (huy u) 1000)
  let R : Fin 2 → ℝ → ℝ := fun u B ↦ ergodicRate (γ u) B
  let RInv : Fin 2 → ℝ → ℝ := fun u y ↦ ergodicRateInv (γ u) y
  let BStar : Fin 2 → ℝ := fun u ↦ optBandwidth (D u) 10 (RInv u)
  let RSStar : Fin 2 → ℝ := fun u ↦ optSatRate (D u) (ρ u) (ζ u) 10 3 1
  let FStar : Fin 2 → ℝ := fun u ↦ ρ u * ((D u / 10 - RSStar u) / (1 - ζ u))
  let ηStar : Fin 2 → ℝ := fun u ↦ optEta (ρ u) (ζ u) (R u (BStar u)) (RSStar u) (FStar u)
  refine ⟨D, ρ, ζ, 10, 1, 3, 1, 1, 1000, 3e8, 5.8e9, 0.1, 21, 4.88, 0.429, 0, 0,
    R, optTotalBandwidth D 10 RInv, optTotalSatRate D ρ ζ 10 3 1,
    optTotalCpuFreq D ρ ζ 10 3 1, 0, BStar, RSStar, FStar, ηStar,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun u ↦ ?_, fun _ _ ↦ rfl, ?_⟩
  · fin_cases u <;> norm_num [D, ρ, ζ]
  · exact closed_form_optimal_p1_ergodic (fun _ ↦ by norm_num)
      (fun u ↦ by fin_cases u <;> norm_num [ρ])
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2603_14812
