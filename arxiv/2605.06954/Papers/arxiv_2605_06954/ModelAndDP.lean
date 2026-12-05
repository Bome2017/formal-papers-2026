module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinyang He, Yonatan Mintz, "Prescriptive
   Optimization for Adaptive Auto-insurance Pricing with Telematics Data", arXiv:2605.06954,
   https://arxiv.org/abs/2605.06954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact

/-!
# Driver Behavioral Dynamics, Sensitivity Learning, and Dual Decomposition

This module formalizes Sections II, III, and III-A of Qinyang He and Yonatan Mintz, *"Prescriptive
Optimization for Adaptive Auto-insurance Pricing with Telematics Data"* (`arXiv:2605.06954v1`),
proved under standard Lean axioms. Uniform-grid bilinear interpolation and the Proposition 1
discretization bound of Section III-B live in `Papers.arxiv_2605_06954.GridDP`, which imports this
module.

## Main declarations

- **Section II-A (Behavioral dynamics)**: `DriverParams`, `DriverParams.IsAdmissible`, `probStep`,
  `amountStep`, `stateStep`, `stateDomain`, `stateStep_mem_stateDomain`, `norm_stateStep_sub_le`,
  `stateTraj`, `continuous_stateTraj`, `stateTraj_mem_stateDomain`.
- **Section II-B (Sensitivity learning)**: `sensitivityLoss`, `SensitivityBox`,
  `SensitivityBox.IsValid`, `sensitivityFeasibleSet`, `exists_isMinOn_sensitivityLoss`,
  `sensitivityLoss_eq_zero_of_exact`, `stateTraj_eq_obs_of_isMinOn_sensitivityLoss`.
- **Section III-A (Portfolio primal & Lagrangian dual)**: `controlBox`, `stageCost`, `driverCost`,
  `budgetUsage`, `primalFeasibleSet`, `primalObj`, `optimalPrimalCost`,
  `exists_isMinOn_primalObj`, `singleDriverLagrangian`, `singleDriverDual`, `pricingLagrangian`,
  `pricingDualFun`, `pricingDualFun_eq_decompose`, `dualCone`, `optimalDualCost`,
  `optimalDualCost_le_optimalPrimalCost`, `dualSubgradientStep`,
  `pricingDualFun_sub_le_sum_budgetViolation`.

## Source correspondence

- `main.tex`:
  - Section II-A (Eqs. (1)–(2)): `DriverParams`, `DriverParams.IsAdmissible`, `probStep`,
    `amountStep`, `stateStep`, `stateDomain`, `stateTraj`.
  - Section II-B (Eqs. (3a)–(3d)): `sensitivityLoss`, `SensitivityBox`, `sensitivityFeasibleSet`,
    `exists_isMinOn_sensitivityLoss`.
  - Section III (Eqs. (4a)–(4e)) and Section III-A (Algorithm 1): `stageCost`, `driverCost`,
    `budgetUsage`, `primalFeasibleSet`, `primalObj`, `optimalPrimalCost`, `pricingLagrangian`,
    `pricingDualFun`, `optimalDualCost`, `dualSubgradientStep`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06954

/-! ### Section II-A: Driver Behavioral Dynamics -/

/-- Individual driver baseline and behavioral sensitivity parameters over `ℝ`,
bundling base premium, baseline risk/amount, discount sensitivities, and mean-reversion rates. -/
@[ext]
structure DriverParams where
  /-- Full un-discounted policy premium `B_i`. -/
  basePremium : ℝ
  /-- Baseline claim probability `P_i ∈ [0, 1]`. -/
  baselineProb : ℝ
  /-- Baseline expected claim amount `Y_i ∈ [0, Y_max]`. -/
  baselineAmount : ℝ
  /-- Discount sensitivity `β_i^p` for claim probability. -/
  betaProb : ℝ
  /-- Discount sensitivity `β_i^y` for claim amount. -/
  betaAmount : ℝ
  /-- Mean-reversion rate `θ_i^p ∈ (0, 1]` for claim probability. -/
  thetaProb : ℝ
  /-- Mean-reversion rate `θ_i^y ∈ (0, 1]` for claim amount. -/
  thetaAmount : ℝ

/-- Standing admissibility conditions on `d : DriverParams` for max discount `η` and amount cap
`Y_max`, ensuring forward invariance of `[0, 1] × [0, Y_max]` and `1`-Lipschitz non-expansivity. -/
def DriverParams.IsAdmissible (d : DriverParams) (η Y_max : ℝ) : Prop :=
  0 ≤ d.basePremium ∧ (0 ≤ d.baselineProb ∧ d.baselineProb ≤ 1) ∧
    (0 ≤ d.baselineAmount ∧ d.baselineAmount ≤ Y_max) ∧
    (0 ≤ d.betaProb ∧ 0 ≤ d.betaAmount) ∧ (0 < d.thetaProb ∧ d.thetaProb ≤ 1) ∧
    (0 < d.thetaAmount ∧ d.thetaAmount ≤ 1) ∧
    d.betaProb * η ≤ d.thetaProb ∧ d.betaAmount * η ≤ d.thetaAmount

lemma DriverParams.isAdmissible_def (d : DriverParams) (η Y_max : ℝ) :
    d.IsAdmissible η Y_max =
      (0 ≤ d.basePremium ∧ (0 ≤ d.baselineProb ∧ d.baselineProb ≤ 1) ∧
        (0 ≤ d.baselineAmount ∧ d.baselineAmount ≤ Y_max) ∧
        (0 ≤ d.betaProb ∧ 0 ≤ d.betaAmount) ∧ (0 < d.thetaProb ∧ d.thetaProb ≤ 1) ∧
        (0 < d.thetaAmount ∧ d.thetaAmount ≤ 1) ∧
        d.betaProb * η ≤ d.thetaProb ∧ d.betaAmount * η ≤ d.thetaAmount) := rfl

@[simp, grind =]
lemma DriverParams.isAdmissible_iff (d : DriverParams) (η Y_max : ℝ) :
    d.IsAdmissible η Y_max ↔
      0 ≤ d.basePremium ∧ (0 ≤ d.baselineProb ∧ d.baselineProb ≤ 1) ∧
        (0 ≤ d.baselineAmount ∧ d.baselineAmount ≤ Y_max) ∧
        (0 ≤ d.betaProb ∧ 0 ≤ d.betaAmount) ∧ (0 < d.thetaProb ∧ d.thetaProb ≤ 1) ∧
        (0 < d.thetaAmount ∧ d.thetaAmount ≤ 1) ∧
        d.betaProb * η ≤ d.thetaProb ∧ d.betaAmount * η ≤ d.thetaAmount := Iff.rfl

lemma DriverParams.IsAdmissible.amountMax_nonneg {d : DriverParams} {η Y_max : ℝ}
    (hd : d.IsAdmissible η Y_max) : 0 ≤ Y_max :=
  hd.2.2.1.1.trans hd.2.2.1.2

/-- Single-period claim-probability transition map `p' = -β^p c p + θ^p (p - P) + P`. -/
def probStep (d : DriverParams) (c p : ℝ) : ℝ :=
  -d.betaProb * c * p + d.thetaProb * (p - d.baselineProb) + d.baselineProb

lemma probStep_def (d : DriverParams) :
    probStep d = fun c p ↦
      -d.betaProb * c * p + d.thetaProb * (p - d.baselineProb) + d.baselineProb := rfl

@[simp, grind =]
lemma probStep_apply (d : DriverParams) (c p : ℝ) :
    probStep d c p =
      -d.betaProb * c * p + d.thetaProb * (p - d.baselineProb) + d.baselineProb := rfl

lemma probStep_eq_linear (d : DriverParams) (c p : ℝ) :
    probStep d c p = (d.thetaProb - d.betaProb * c) * p + (1 - d.thetaProb) * d.baselineProb := by
  rw [probStep_apply]; ring

/-- Single-period expected claim-amount transition map `y' = -β^y c y + θ^y (y - Y) + Y`. -/
def amountStep (d : DriverParams) (c y : ℝ) : ℝ :=
  -d.betaAmount * c * y + d.thetaAmount * (y - d.baselineAmount) + d.baselineAmount

lemma amountStep_def (d : DriverParams) :
    amountStep d = fun c y ↦
      -d.betaAmount * c * y + d.thetaAmount * (y - d.baselineAmount) + d.baselineAmount := rfl

@[simp, grind =]
lemma amountStep_apply (d : DriverParams) (c y : ℝ) :
    amountStep d c y =
      -d.betaAmount * c * y + d.thetaAmount * (y - d.baselineAmount) + d.baselineAmount := rfl

lemma amountStep_eq_linear (d : DriverParams) (c y : ℝ) :
    amountStep d c y =
      (d.thetaAmount - d.betaAmount * c) * y + (1 - d.thetaAmount) * d.baselineAmount := by
  rw [amountStep_apply]; ring

/-- Joint two-dimensional state transition `(p, y) ↦ (probStep d c p, amountStep d c y)`. -/
def stateStep (d : DriverParams) (c : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (probStep d c s.1, amountStep d c s.2)

lemma stateStep_def (d : DriverParams) :
    stateStep d = fun c s ↦ (probStep d c s.1, amountStep d c s.2) := rfl

@[simp, grind =]
lemma stateStep_apply (d : DriverParams) (c : ℝ) (s : ℝ × ℝ) :
    stateStep d c s = (probStep d c s.1, amountStep d c s.2) := rfl

@[simp, grind =]
lemma stateStep_fst (d : DriverParams) (c : ℝ) (s : ℝ × ℝ) :
    (stateStep d c s).1 = probStep d c s.1 := rfl

@[simp, grind =]
lemma stateStep_snd (d : DriverParams) (c : ℝ) (s : ℝ × ℝ) :
    (stateStep d c s).2 = amountStep d c s.2 := rfl

/-- Compact state domain `[0, 1] × [0, Y_max]` for `(p, y)`. -/
def stateDomain (Y_max : ℝ) : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Y_max

lemma stateDomain_def (Y_max : ℝ) :
    stateDomain Y_max = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Y_max := rfl

@[simp, grind =]
lemma mem_stateDomain {Y_max : ℝ} {s : ℝ × ℝ} :
    s ∈ stateDomain Y_max ↔ s.1 ∈ Set.Icc (0 : ℝ) 1 ∧ s.2 ∈ Set.Icc (0 : ℝ) Y_max := Iff.rfl

lemma isCompact_stateDomain (Y_max : ℝ) : IsCompact (stateDomain Y_max) :=
  isCompact_Icc.prod isCompact_Icc

lemma isClosed_stateDomain (Y_max : ℝ) : IsClosed (stateDomain Y_max) :=
  isClosed_Icc.prod isClosed_Icc

lemma nonempty_stateDomain {Y_max : ℝ} (hY : 0 ≤ Y_max) : (stateDomain Y_max).Nonempty :=
  ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hY⟩⟩

lemma convex_stateDomain (Y_max : ℝ) : Convex ℝ (stateDomain Y_max) :=
  (convex_Icc 0 1).prod (convex_Icc 0 Y_max)

lemma probStep_mem_Icc {d : DriverParams} {η Y_max c p : ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c ∈ Set.Icc 0 η) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    probStep d c p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [probStep_eq_linear]
  have hbc : d.betaProb * c ≤ d.thetaProb :=
    (mul_le_mul_of_nonneg_left hc.2 hd.2.2.2.1.1).trans hd.2.2.2.2.2.2.1
  have hcoef0 : 0 ≤ d.thetaProb - d.betaProb * c := sub_nonneg.mpr hbc
  have hcoef1 : 0 ≤ 1 - d.thetaProb := sub_nonneg.mpr hd.2.2.2.2.1.2
  have hp0 : 0 ≤ p := hp.1
  have hP0 : 0 ≤ d.baselineProb := hd.2.1.1
  have hbc0 : 0 ≤ d.betaProb * c := mul_nonneg hd.2.2.2.1.1 hc.1
  refine ⟨by positivity, ?_⟩
  calc (d.thetaProb - d.betaProb * c) * p + (1 - d.thetaProb) * d.baselineProb
    _ ≤ d.thetaProb * 1 + (1 - d.thetaProb) * 1 :=
        add_le_add (mul_le_mul (by linarith) hp.2 hp0 hd.2.2.2.2.1.1.le)
          (mul_le_mul_of_nonneg_left hd.2.1.2 hcoef1)
    _ = 1 := by ring

lemma amountStep_mem_Icc {d : DriverParams} {η Y_max c y : ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c ∈ Set.Icc 0 η) (hy : y ∈ Set.Icc (0 : ℝ) Y_max) :
    amountStep d c y ∈ Set.Icc (0 : ℝ) Y_max := by
  rw [amountStep_eq_linear]
  have hbc : d.betaAmount * c ≤ d.thetaAmount :=
    (mul_le_mul_of_nonneg_left hc.2 hd.2.2.2.1.2).trans hd.2.2.2.2.2.2.2
  have hcoef0 : 0 ≤ d.thetaAmount - d.betaAmount * c := sub_nonneg.mpr hbc
  have hcoef1 : 0 ≤ 1 - d.thetaAmount := sub_nonneg.mpr hd.2.2.2.2.2.1.2
  have hy0 : 0 ≤ y := hy.1
  have hY0 : 0 ≤ d.baselineAmount := hd.2.2.1.1
  have hbc0 : 0 ≤ d.betaAmount * c := mul_nonneg hd.2.2.2.1.2 hc.1
  refine ⟨by positivity, ?_⟩
  calc (d.thetaAmount - d.betaAmount * c) * y + (1 - d.thetaAmount) * d.baselineAmount
    _ ≤ d.thetaAmount * Y_max + (1 - d.thetaAmount) * Y_max :=
        add_le_add (mul_le_mul (by linarith) hy.2 hy0 hd.2.2.2.2.2.1.1.le)
          (mul_le_mul_of_nonneg_left hd.2.2.1.2 hcoef1)
    _ = Y_max := by ring

/-- Forward invariance of `stateDomain Y_max` under `stateStep`. -/
theorem stateStep_mem_stateDomain {d : DriverParams} {η Y_max c : ℝ} {s : ℝ × ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c ∈ Set.Icc 0 η) (hs : s ∈ stateDomain Y_max) :
    stateStep d c s ∈ stateDomain Y_max :=
  ⟨probStep_mem_Icc hd hc hs.1, amountStep_mem_Icc hd hc hs.2⟩

lemma stateStep_zero_mem_stateDomain {d : DriverParams} {η Y_max : ℝ} {s : ℝ × ℝ}
    (hd : d.IsAdmissible η Y_max) (hs : s ∈ stateDomain Y_max) :
    stateStep d 0 s ∈ stateDomain Y_max := by
  have hθp0 : 0 ≤ d.thetaProb := hd.2.2.2.2.1.1.le
  have hθp1 : 0 ≤ 1 - d.thetaProb := sub_nonneg.mpr hd.2.2.2.2.1.2
  have hθy0 : 0 ≤ d.thetaAmount := hd.2.2.2.2.2.1.1.le
  have hθy1 : 0 ≤ 1 - d.thetaAmount := sub_nonneg.mpr hd.2.2.2.2.2.1.2
  have hs1 : 0 ≤ s.1 := hs.1.1
  have hP0 : 0 ≤ d.baselineProb := hd.2.1.1
  have hs2 : 0 ≤ s.2 := hs.2.1
  have hY0 : 0 ≤ d.baselineAmount := hd.2.2.1.1
  refine ⟨?_, ?_⟩
  · rw [stateStep_fst, probStep_eq_linear, mul_zero, sub_zero]
    refine ⟨by positivity, ?_⟩
    calc d.thetaProb * s.1 + (1 - d.thetaProb) * d.baselineProb
      _ ≤ d.thetaProb * 1 + (1 - d.thetaProb) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hs.1.2 hθp0)
            (mul_le_mul_of_nonneg_left hd.2.1.2 hθp1)
      _ = 1 := by ring
  · rw [stateStep_snd, amountStep_eq_linear, mul_zero, sub_zero]
    refine ⟨by positivity, ?_⟩
    calc d.thetaAmount * s.2 + (1 - d.thetaAmount) * d.baselineAmount
      _ ≤ d.thetaAmount * Y_max + (1 - d.thetaAmount) * Y_max :=
          add_le_add (mul_le_mul_of_nonneg_left hs.2.2 hθy0)
            (mul_le_mul_of_nonneg_left hd.2.2.1.2 hθy1)
      _ = Y_max := by ring

/-- Non-expansivity of `stateStep` in the `ℓ_∞` norm when partial derivatives lie in `[-1, 1]`. -/
theorem norm_stateStep_sub_le_of_abs_le_one {d : DriverParams} {c : ℝ}
    (hp : |d.thetaProb - d.betaProb * c| ≤ 1) (hy : |d.thetaAmount - d.betaAmount * c| ≤ 1)
    (s₁ s₂ : ℝ × ℝ) :
    ‖stateStep d c s₁ - stateStep d c s₂‖ ≤ ‖s₁ - s₂‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, stateStep_fst, stateStep_snd, Real.norm_eq_abs]
  have hp_diff : probStep d c s₁.1 - probStep d c s₂.1 =
      (d.thetaProb - d.betaProb * c) * (s₁.1 - s₂.1) := by
    rw [probStep_eq_linear, probStep_eq_linear]; ring
  have hy_diff : amountStep d c s₁.2 - amountStep d c s₂.2 =
      (d.thetaAmount - d.betaAmount * c) * (s₁.2 - s₂.2) := by
    rw [amountStep_eq_linear, amountStep_eq_linear]; ring
  rw [hp_diff, hy_diff, abs_mul, abs_mul]
  exact max_le
    (((mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (one_mul _)).trans (le_max_left _ _))
    (((mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans_eq (one_mul _)).trans (le_max_right _ _))

/-- `1`-Lipschitz non-expansivity of `stateStep` in `ℓ_∞` for admissible drivers (`c ∈ [0, η]`). -/
theorem norm_stateStep_sub_le {d : DriverParams} {η Y_max c : ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c ∈ Set.Icc 0 η) (s₁ s₂ : ℝ × ℝ) :
    ‖stateStep d c s₁ - stateStep d c s₂‖ ≤ ‖s₁ - s₂‖ := by
  have hp0 : 0 ≤ d.thetaProb - d.betaProb * c :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hc.2 hd.2.2.2.1.1).trans hd.2.2.2.2.2.2.1)
  have hp1 : d.thetaProb - d.betaProb * c ≤ 1 := by
    linarith [hd.2.2.2.2.1.2, mul_nonneg hd.2.2.2.1.1 hc.1]
  have hy0 : 0 ≤ d.thetaAmount - d.betaAmount * c :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hc.2 hd.2.2.2.1.2).trans hd.2.2.2.2.2.2.2)
  have hy1 : d.thetaAmount - d.betaAmount * c ≤ 1 := by
    linarith [hd.2.2.2.2.2.1.2, mul_nonneg hd.2.2.2.1.2 hc.1]
  exact norm_stateStep_sub_le_of_abs_le_one (abs_le.mpr ⟨by linarith, hp1⟩)
    (abs_le.mpr ⟨by linarith, hy1⟩) s₁ s₂

lemma lipschitzWith_stateStep {d : DriverParams} {η Y_max c : ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c ∈ Set.Icc 0 η) :
    LipschitzWith 1 (stateStep d c) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact norm_stateStep_sub_le hd hc s₁ s₂

/-- Multi-period deterministic state trajectory over `M` periods (`t = 0` through `t = M`). -/
def stateTraj (d : DriverParams) (s₀ : ℝ × ℝ) :
    {M : ℕ} → (Fin M → ℝ) → Fin (M + 1) → ℝ × ℝ
  | 0, _, _ => s₀
  | _ + 1, c, t =>
    Fin.cases s₀ (fun j ↦ stateTraj d (stateStep d (c 0) s₀) (Fin.tail c) j) t

@[simp, grind =]
lemma stateTraj_zero (d : DriverParams) (s₀ : ℝ × ℝ) {M : ℕ} (c : Fin M → ℝ) :
    stateTraj d s₀ c 0 = s₀ := by cases M <;> rfl

lemma stateTraj_succ_cons (d : DriverParams) (s₀ : ℝ × ℝ) {m : ℕ}
    (c : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    stateTraj d s₀ c j.succ = stateTraj d (stateStep d (c 0) s₀) (Fin.tail c) j := rfl

@[simp, grind =]
lemma stateTraj_succ (d : DriverParams) (s₀ : ℝ × ℝ) {M : ℕ} (c : Fin M → ℝ) (t : Fin M) :
    stateTraj d s₀ c t.succ = stateStep d (c t) (stateTraj d s₀ c t.castSucc) := by
  induction M generalizing s₀ with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · rw [stateTraj_succ_cons, stateTraj_zero, Fin.castSucc_zero, stateTraj_zero]
    · have hcs : (j.succ).castSucc = (j.castSucc).succ := by ext; simp
      rw [stateTraj_succ_cons, ih (stateStep d (c 0) s₀) (Fin.tail c) j, hcs,
        stateTraj_succ_cons]
      rfl

/-- Continuity of `c ↦ stateTraj d s₀ c t` for every fixed `d`, `s₀`, and `t`. -/
theorem continuous_stateTraj (d : DriverParams) (s₀ : ℝ × ℝ) {M : ℕ} (t : Fin (M + 1)) :
    Continuous (fun c : Fin M → ℝ ↦ stateTraj d s₀ c t) := by
  induction t using Fin.induction with
  | zero => simp only [stateTraj_zero]; exact continuous_const
  | succ j ih =>
    have hstep : Continuous (fun c : Fin M → ℝ ↦
        stateStep d (c j) (stateTraj d s₀ c j.castSucc)) := by
      simp only [stateStep_apply, probStep_apply, amountStep_apply]
      have h1 : Continuous (fun c : Fin M → ℝ ↦ (stateTraj d s₀ c j.castSucc).1) :=
        continuous_fst.comp ih
      have h2 : Continuous (fun c : Fin M → ℝ ↦ (stateTraj d s₀ c j.castSucc).2) :=
        continuous_snd.comp ih
      have hcj : Continuous (fun c : Fin M → ℝ ↦ c j) := continuous_apply j
      fun_prop
    simpa only [stateTraj_succ] using hstep

/-- Forward invariance of `stateDomain Y_max` along `stateTraj`. -/
theorem stateTraj_mem_stateDomain {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ} {M : ℕ}
    {c : Fin M → ℝ} (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max)
    (hc : ∀ t : Fin M, c t ∈ Set.Icc 0 η) (t : Fin (M + 1)) :
    stateTraj d s₀ c t ∈ stateDomain Y_max := by
  induction t using Fin.induction with
  | zero => simpa only [stateTraj_zero] using hs₀
  | succ j ih => rw [stateTraj_succ]; exact stateStep_mem_stateDomain hd (hc j) ih

lemma stateTraj_zero_control_mem_stateDomain {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ}
    {M : ℕ} (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max) (t : Fin (M + 1)) :
    stateTraj d s₀ (0 : Fin M → ℝ) t ∈ stateDomain Y_max := by
  induction t using Fin.induction with
  | zero => simpa only [stateTraj_zero] using hs₀
  | succ j ih => rw [stateTraj_succ, Pi.zero_apply]; exact stateStep_zero_mem_stateDomain hd ih

/-! ### Section II-B: Absolute-Loss Price Sensitivity Learning -/

/-- Coordinate embedding of `DriverParams` into `ℝ^7` inducing its product topology. -/
def DriverParams.toTuple (d : DriverParams) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (d.basePremium, d.baselineProb, d.baselineAmount, d.betaProb, d.betaAmount, d.thetaProb,
    d.thetaAmount)

/-- Inverse of `DriverParams.toTuple`. -/
def DriverParams.ofTuple (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : DriverParams :=
  ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩

/-- Product topology on `DriverParams` induced by its coordinate embedding `toTuple`. -/
instance instTopologicalSpaceDriverParams : TopologicalSpace DriverParams :=
  TopologicalSpace.induced DriverParams.toTuple inferInstance

private lemma continuous_toTuple : Continuous DriverParams.toTuple :=
  continuous_induced_dom

private lemma continuous_ofTuple : Continuous DriverParams.ofTuple :=
  continuous_induced_rng.mpr continuous_id

/-- Weighted absolute-loss objective `∑_t (|p_{t+1} - p̃_t| + λ |y_{t+1} - ỹ_t|)`. -/
def sensitivityLoss (lam : ℝ) {T : ℕ} (pObs yObs : Fin T → ℝ)
    (traj : Fin (T + 1) → ℝ × ℝ) : ℝ :=
  ∑ t : Fin T, (|(traj t.succ).1 - pObs t| + lam * |(traj t.succ).2 - yObs t|)

lemma sensitivityLoss_def (lam : ℝ) {T : ℕ} (pObs yObs : Fin T → ℝ) :
    sensitivityLoss lam pObs yObs = fun traj ↦
      ∑ t : Fin T, (|(traj t.succ).1 - pObs t| + lam * |(traj t.succ).2 - yObs t|) := rfl

@[simp, grind =]
lemma sensitivityLoss_apply (lam : ℝ) {T : ℕ} (pObs yObs : Fin T → ℝ)
    (traj : Fin (T + 1) → ℝ × ℝ) :
    sensitivityLoss lam pObs yObs traj =
      ∑ t : Fin T, (|(traj t.succ).1 - pObs t| + lam * |(traj t.succ).2 - yObs t|) := rfl

lemma sensitivityLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {T : ℕ} (pObs yObs : Fin T → ℝ)
    (traj : Fin (T + 1) → ℝ × ℝ) :
    0 ≤ sensitivityLoss lam pObs yObs traj := by
  rw [sensitivityLoss_apply]
  exact Finset.sum_nonneg fun t _ ↦ by positivity

/-- Zero-loss exact recovery when observations match a trajectory generated by `(d, s₀)`. -/
theorem sensitivityLoss_eq_zero_of_exact (lam : ℝ) {T : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (cHist pObs yObs : Fin T → ℝ)
    (hp : ∀ t : Fin T, pObs t = (stateTraj d s₀ cHist t.succ).1)
    (hy : ∀ t : Fin T, yObs t = (stateTraj d s₀ cHist t.succ).2) :
    sensitivityLoss lam pObs yObs (stateTraj d s₀ cHist) = 0 := by
  rw [sensitivityLoss_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [hp t, hy t, sub_self, abs_zero, sub_self, abs_zero, mul_zero, add_zero]

/-- Compact parameter-and-state box bounds for the individual sensitivity estimation problem. -/
@[ext]
structure SensitivityBox where
  /-- Known full un-discounted premium `B_i`. -/
  basePremium : ℝ
  /-- Upper bound on probability sensitivity `β^p`. -/
  betaProbMax : ℝ
  /-- Upper bound on claim-amount sensitivity `β^y`. -/
  betaAmountMax : ℝ
  /-- Lower bound on probability mean-reversion rate `θ^p`. -/
  thetaProbMin : ℝ
  /-- Upper bound on probability mean-reversion rate `θ^p`. -/
  thetaProbMax : ℝ
  /-- Lower bound on claim-amount mean-reversion rate `θ^y`. -/
  thetaAmountMin : ℝ
  /-- Upper bound on claim-amount mean-reversion rate `θ^y`. -/
  thetaAmountMax : ℝ
  /-- Upper bound `Y_max` on baseline/initial expected claim amount. -/
  amountMax : ℝ

/-- Non-emptiness and ordering admissibility conditions for a `SensitivityBox`. -/
def SensitivityBox.IsValid (box : SensitivityBox) : Prop :=
  0 ≤ box.basePremium ∧ 0 ≤ box.betaProbMax ∧ 0 ≤ box.betaAmountMax ∧
    0 < box.thetaProbMin ∧ box.thetaProbMin ≤ box.thetaProbMax ∧ box.thetaProbMax ≤ 1 ∧
    0 < box.thetaAmountMin ∧ box.thetaAmountMin ≤ box.thetaAmountMax ∧ box.thetaAmountMax ≤ 1 ∧
    0 ≤ box.amountMax

lemma SensitivityBox.isValid_def (box : SensitivityBox) :
    box.IsValid =
      (0 ≤ box.basePremium ∧ 0 ≤ box.betaProbMax ∧ 0 ≤ box.betaAmountMax ∧
        0 < box.thetaProbMin ∧ box.thetaProbMin ≤ box.thetaProbMax ∧ box.thetaProbMax ≤ 1 ∧
        0 < box.thetaAmountMin ∧ box.thetaAmountMin ≤ box.thetaAmountMax ∧
        box.thetaAmountMax ≤ 1 ∧ 0 ≤ box.amountMax) := rfl

@[simp, grind =]
lemma SensitivityBox.isValid_iff (box : SensitivityBox) :
    box.IsValid ↔
      0 ≤ box.basePremium ∧ 0 ≤ box.betaProbMax ∧ 0 ≤ box.betaAmountMax ∧
        0 < box.thetaProbMin ∧ box.thetaProbMin ≤ box.thetaProbMax ∧ box.thetaProbMax ≤ 1 ∧
        0 < box.thetaAmountMin ∧ box.thetaAmountMin ≤ box.thetaAmountMax ∧
        box.thetaAmountMax ≤ 1 ∧ 0 ≤ box.amountMax := Iff.rfl

/-- Feasible parameter-and-initial-state set `(d, s₀)` for individual sensitivity estimation. -/
def sensitivityFeasibleSet (box : SensitivityBox) {T : ℕ} (cHist : Fin T → ℝ) :
    Set (DriverParams × (ℝ × ℝ)) :=
  {q | q.1.basePremium = box.basePremium ∧
    q.1.baselineProb ∈ Set.Icc 0 1 ∧ q.1.baselineAmount ∈ Set.Icc 0 box.amountMax ∧
    q.1.betaProb ∈ Set.Icc 0 box.betaProbMax ∧ q.1.betaAmount ∈ Set.Icc 0 box.betaAmountMax ∧
    q.1.thetaProb ∈ Set.Icc box.thetaProbMin box.thetaProbMax ∧
    q.1.thetaAmount ∈ Set.Icc box.thetaAmountMin box.thetaAmountMax ∧
    ∀ t : Fin (T + 1), stateTraj q.1 q.2 cHist t ∈ stateDomain box.amountMax}

lemma sensitivityFeasibleSet_def (box : SensitivityBox) {T : ℕ} (cHist : Fin T → ℝ) :
    sensitivityFeasibleSet box cHist =
      {q | q.1.basePremium = box.basePremium ∧
        q.1.baselineProb ∈ Set.Icc 0 1 ∧ q.1.baselineAmount ∈ Set.Icc 0 box.amountMax ∧
        q.1.betaProb ∈ Set.Icc 0 box.betaProbMax ∧ q.1.betaAmount ∈ Set.Icc 0 box.betaAmountMax ∧
        q.1.thetaProb ∈ Set.Icc box.thetaProbMin box.thetaProbMax ∧
        q.1.thetaAmount ∈ Set.Icc box.thetaAmountMin box.thetaAmountMax ∧
        ∀ t : Fin (T + 1), stateTraj q.1 q.2 cHist t ∈ stateDomain box.amountMax} := rfl

@[simp, grind =]
lemma mem_sensitivityFeasibleSet {box : SensitivityBox} {T : ℕ} {cHist : Fin T → ℝ}
    {q : DriverParams × (ℝ × ℝ)} :
    q ∈ sensitivityFeasibleSet box cHist ↔
      q.1.basePremium = box.basePremium ∧
        q.1.baselineProb ∈ Set.Icc 0 1 ∧ q.1.baselineAmount ∈ Set.Icc 0 box.amountMax ∧
        q.1.betaProb ∈ Set.Icc 0 box.betaProbMax ∧ q.1.betaAmount ∈ Set.Icc 0 box.betaAmountMax ∧
        q.1.thetaProb ∈ Set.Icc box.thetaProbMin box.thetaProbMax ∧
        q.1.thetaAmount ∈ Set.Icc box.thetaAmountMin box.thetaAmountMax ∧
        ∀ t : Fin (T + 1), stateTraj q.1 q.2 cHist t ∈ stateDomain box.amountMax := Iff.rfl

private lemma continuous_stateTraj_joint {T : ℕ} (cHist : Fin T → ℝ) (t : Fin (T + 1)) :
    Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ stateTraj q.1 q.2 cHist t) := by
  induction t using Fin.induction with
  | zero => simp only [stateTraj_zero]; exact continuous_snd
  | succ j ih =>
    have htup : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.toTuple) :=
      continuous_toTuple.comp continuous_fst
    have hbp : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.baselineProb) :=
      continuous_fst.comp (continuous_snd.comp htup)
    have hba : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.baselineAmount) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp htup))
    have hbetap : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.betaProb) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp htup)))
    have hbetay : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.betaAmount) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp htup))))
    have hthetap : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.thetaProb) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp htup)))))
    have hthetay : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ q.1.thetaAmount) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp htup)))))
    have h1 : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦
        (stateTraj q.1 q.2 cHist j.castSucc).1) := continuous_fst.comp ih
    have h2 : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦
        (stateTraj q.1 q.2 cHist j.castSucc).2) := continuous_snd.comp ih
    have hstep : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦
        stateStep q.1 (cHist j) (stateTraj q.1 q.2 cHist j.castSucc)) := by
      simp only [stateStep_apply, probStep_apply, amountStep_apply]; fun_prop
    simpa only [stateTraj_succ] using hstep

/-- Continuity of the sensitivity loss along the parameter-to-trajectory map. -/
theorem continuous_sensitivityLoss_stateTraj (lam : ℝ) {T : ℕ} (cHist pObs yObs : Fin T → ℝ) :
    Continuous (fun q : DriverParams × (ℝ × ℝ) ↦
      sensitivityLoss lam pObs yObs (stateTraj q.1 q.2 cHist)) := by
  simp only [sensitivityLoss_apply]
  refine continuous_finsetSum _ fun t _ ↦ ?_
  have ht := continuous_stateTraj_joint cHist t.succ
  have h1 : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ (stateTraj q.1 q.2 cHist t.succ).1) :=
    continuous_fst.comp ht
  have h2 : Continuous (fun q : DriverParams × (ℝ × ℝ) ↦ (stateTraj q.1 q.2 cHist t.succ).2) :=
    continuous_snd.comp ht
  fun_prop

/-- Compactness of `sensitivityFeasibleSet box cHist` in `DriverParams × (ℝ × ℝ)`. -/
theorem isCompact_sensitivityFeasibleSet (box : SensitivityBox) {T : ℕ} (cHist : Fin T → ℝ) :
    IsCompact (sensitivityFeasibleSet box cHist) := by
  let rawCube : Set ((ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc box.basePremium box.basePremium ×ˢ
      (Set.Icc 0 1 ×ˢ (Set.Icc 0 box.amountMax ×ˢ (Set.Icc 0 box.betaProbMax ×ˢ
        (Set.Icc 0 box.betaAmountMax ×ˢ (Set.Icc box.thetaProbMin box.thetaProbMax ×ˢ
          Set.Icc box.thetaAmountMin box.thetaAmountMax)))))) ×ˢ stateDomain box.amountMax
  have hCubeCompact : IsCompact rawCube :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))).prod
      (isCompact_stateDomain box.amountMax)
  let paramBox : Set (DriverParams × (ℝ × ℝ)) :=
    (fun r : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ (DriverParams.ofTuple r.1, r.2)) '' rawCube
  have hParamCompact : IsCompact paramBox :=
    hCubeCompact.image ((continuous_ofTuple.comp continuous_fst).prodMk continuous_snd)
  let trajClosed : Set (DriverParams × (ℝ × ℝ)) :=
    ⋂ t : Fin (T + 1), (fun q : DriverParams × (ℝ × ℝ) ↦ stateTraj q.1 q.2 cHist t) ⁻¹'
      stateDomain box.amountMax
  have hTrajClosed : IsClosed trajClosed :=
    isClosed_iInter fun t ↦ (isClosed_stateDomain box.amountMax).preimage
      (continuous_stateTraj_joint cHist t)
  have hEq : sensitivityFeasibleSet box cHist = paramBox ∩ trajClosed := by
    ext ⟨d, s₀⟩
    simp only [mem_sensitivityFeasibleSet, Set.mem_inter_iff, Set.mem_image, Set.mem_iInter,
      Set.mem_preimage, paramBox, rawCube, trajClosed]
    constructor
    · rintro ⟨hB, hP, hY, hbp, hby, htp, hty, htraj⟩
      refine ⟨⟨(d.toTuple, s₀), ?_, rfl⟩, htraj⟩
      exact ⟨⟨⟨hB.ge, hB.le⟩, hP, hY, hbp, hby, htp, hty⟩, by simpa using htraj 0⟩
    · rintro ⟨⟨⟨tup, s₀'⟩, ⟨⟨hB, hP, hY, hbp, hby, htp, hty⟩, _⟩, hpair⟩, htraj⟩
      cases hpair
      exact ⟨le_antisymm hB.2 hB.1, hP, hY, hbp, hby, htp, hty, htraj⟩
  rw [hEq]
  exact hParamCompact.inter_right hTrajClosed

/-- Non-emptiness of `sensitivityFeasibleSet box cHist` when `box.IsValid`. -/
theorem nonempty_sensitivityFeasibleSet {box : SensitivityBox} (hbox : box.IsValid) {T : ℕ}
    (cHist : Fin T → ℝ) :
    (sensitivityFeasibleSet box cHist).Nonempty := by
  let d₀ : DriverParams :=
    ⟨box.basePremium, 0, 0, 0, 0, box.thetaProbMin, box.thetaAmountMin⟩
  refine ⟨(d₀, (0, 0)), ?_⟩
  rw [mem_sensitivityFeasibleSet]
  refine ⟨rfl, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hbox.2.2.2.2.2.2.2.2.2⟩,
    ⟨le_rfl, hbox.2.1⟩, ⟨le_rfl, hbox.2.2.1⟩, ⟨le_rfl, hbox.2.2.2.2.1⟩,
    ⟨le_rfl, hbox.2.2.2.2.2.2.2.1⟩, fun t ↦ ?_⟩
  have hzero : stateTraj d₀ (0, 0) cHist t = (0, 0) := by
    induction t using Fin.induction with
    | zero => simp
    | succ j ih => simp [stateTraj_succ, ih, d₀]
  rw [hzero]
  exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hbox.2.2.2.2.2.2.2.2.2⟩⟩

/-- Existence of an optimal parameter-state pair minimizing `sensitivityLoss` over
`sensitivityFeasibleSet box cHist`. -/
theorem exists_isMinOn_sensitivityLoss {box : SensitivityBox} (hbox : box.IsValid) (lam : ℝ)
    {T : ℕ} (cHist pObs yObs : Fin T → ℝ) :
    ∃ q ∈ sensitivityFeasibleSet box cHist,
      IsMinOn (fun r : DriverParams × (ℝ × ℝ) ↦
        sensitivityLoss lam pObs yObs (stateTraj r.1 r.2 cHist))
        (sensitivityFeasibleSet box cHist) q :=
  (isCompact_sensitivityFeasibleSet box cHist).exists_isMinOn
    (nonempty_sensitivityFeasibleSet hbox cHist)
    (continuous_sensitivityLoss_stateTraj lam cHist pObs yObs).continuousOn

/-- Exact trajectory recovery by any minimizer of `sensitivityLoss` on noiseless observations when
`0 < lam`. -/
theorem stateTraj_eq_obs_of_isMinOn_sensitivityLoss {box : SensitivityBox} {lam : ℝ}
    (hlam : 0 < lam) {T : ℕ} {cHist pObs yObs : Fin T → ℝ} {qTrue qHat : DriverParams × (ℝ × ℝ)}
    (hqTrue : qTrue ∈ sensitivityFeasibleSet box cHist)
    (hp : ∀ t : Fin T, pObs t = (stateTraj qTrue.1 qTrue.2 cHist t.succ).1)
    (hy : ∀ t : Fin T, yObs t = (stateTraj qTrue.1 qTrue.2 cHist t.succ).2)
    (hMin : IsMinOn (fun r : DriverParams × (ℝ × ℝ) ↦
      sensitivityLoss lam pObs yObs (stateTraj r.1 r.2 cHist))
      (sensitivityFeasibleSet box cHist) qHat) :
    ∀ t : Fin T, stateTraj qHat.1 qHat.2 cHist t.succ = (pObs t, yObs t) := by
  have hle : sensitivityLoss lam pObs yObs (stateTraj qHat.1 qHat.2 cHist) ≤ 0 := by
    calc sensitivityLoss lam pObs yObs (stateTraj qHat.1 qHat.2 cHist)
      _ ≤ sensitivityLoss lam pObs yObs (stateTraj qTrue.1 qTrue.2 cHist) := hMin hqTrue
      _ = 0 := sensitivityLoss_eq_zero_of_exact lam qTrue.1 qTrue.2 cHist pObs yObs hp hy
  have hzero : sensitivityLoss lam pObs yObs (stateTraj qHat.1 qHat.2 cHist) = 0 :=
    le_antisymm hle (sensitivityLoss_nonneg hlam.le pObs yObs _)
  rw [sensitivityLoss_apply, Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ by positivity)] at hzero
  intro t
  have ht := hzero t (Finset.mem_univ t)
  have habs1 : |(stateTraj qHat.1 qHat.2 cHist t.succ).1 - pObs t| = 0 := by
    nlinarith [abs_nonneg ((stateTraj qHat.1 qHat.2 cHist t.succ).1 - pObs t),
      abs_nonneg ((stateTraj qHat.1 qHat.2 cHist t.succ).2 - yObs t)]
  have habs2 : |(stateTraj qHat.1 qHat.2 cHist t.succ).2 - yObs t| = 0 := by
    nlinarith [abs_nonneg ((stateTraj qHat.1 qHat.2 cHist t.succ).2 - yObs t)]
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp habs1)) (sub_eq_zero.mp (abs_eq_zero.mp habs2))

/-! ### Section III-A: Multi-Period Premium Optimization and Dual Lagrangian Relaxation -/

/-- Single-driver discount control box `[0, η]^M`. -/
def controlBox (M : ℕ) (η : ℝ) : Set (Fin M → ℝ) := {c | ∀ t : Fin M, c t ∈ Set.Icc 0 η}

lemma controlBox_def (M : ℕ) (η : ℝ) :
    controlBox M η = {c | ∀ t : Fin M, c t ∈ Set.Icc 0 η} := rfl

@[simp, grind =]
lemma mem_controlBox {M : ℕ} {η : ℝ} {c : Fin M → ℝ} :
    c ∈ controlBox M η ↔ ∀ t : Fin M, c t ∈ Set.Icc 0 η := Iff.rfl

lemma controlBox_eq_pi (M : ℕ) (η : ℝ) :
    controlBox M η = Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc 0 η) := by
  ext c; simp only [mem_controlBox, Set.mem_pi, Set.mem_univ, forall_const]

lemma isCompact_controlBox (M : ℕ) (η : ℝ) : IsCompact (controlBox M η) := by
  rw [controlBox_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma isClosed_controlBox (M : ℕ) (η : ℝ) : IsClosed (controlBox M η) :=
  (isCompact_controlBox M η).isClosed

lemma convex_controlBox (M : ℕ) (η : ℝ) : Convex ℝ (controlBox M η) := by
  rw [controlBox_eq_pi]; exact convex_pi fun _ _ ↦ convex_Icc 0 η

lemma zero_mem_controlBox {M : ℕ} {η : ℝ} (hη : 0 ≤ η) : (0 : Fin M → ℝ) ∈ controlBox M η :=
  fun _ ↦ ⟨le_rfl, hη⟩

lemma nonempty_controlBox {M : ℕ} {η : ℝ} (hη : 0 ≤ η) : (controlBox M η).Nonempty :=
  ⟨0, zero_mem_controlBox hη⟩

/-- Immediate Lagrangian stage cost `(1 + λ_t) B_i c_t + p_{t+1} y_{t+1}`. -/
def stageCost (d : DriverParams) (lam_t : ℝ) (s : ℝ × ℝ) (c_t : ℝ) : ℝ :=
  (1 + lam_t) * d.basePremium * c_t + (stateStep d c_t s).1 * (stateStep d c_t s).2

lemma stageCost_def (d : DriverParams) (lam_t : ℝ) :
    stageCost d lam_t = fun s c_t ↦
      (1 + lam_t) * d.basePremium * c_t + (stateStep d c_t s).1 * (stateStep d c_t s).2 := rfl

@[simp, grind =]
lemma stageCost_apply (d : DriverParams) (lam_t : ℝ) (s : ℝ × ℝ) (c_t : ℝ) :
    stageCost d lam_t s c_t =
      (1 + lam_t) * d.basePremium * c_t + (stateStep d c_t s).1 * (stateStep d c_t s).2 := rfl

lemma stageCost_zero_mul (d : DriverParams) (s : ℝ × ℝ) (c_t : ℝ) :
    stageCost d 0 s c_t =
      d.basePremium * c_t + (stateStep d c_t s).1 * (stateStep d c_t s).2 := by
  simp [stageCost_apply]

lemma continuous_stageCost (d : DriverParams) (lam_t : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ stageCost d lam_t p.1 p.2) := by
  simp only [stageCost_apply, stateStep_apply, probStep_apply, amountStep_apply]
  have hs1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := continuous_fst.comp continuous_fst
  have hs2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.2) := continuous_snd
  fun_prop

/-- Uniform `(Y_max + 1)`-Lipschitz bound on `stageCost d lam_t · c_t` on `stateDomain Y_max`. -/
theorem abs_stageCost_sub_le {d : DriverParams} {η Y_max lam_t c_t : ℝ} {s₁ s₂ : ℝ × ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c_t ∈ Set.Icc 0 η)
    (hs₁ : s₁ ∈ stateDomain Y_max) (hs₂ : s₂ ∈ stateDomain Y_max) :
    |stageCost d lam_t s₁ c_t - stageCost d lam_t s₂ c_t| ≤ (Y_max + 1) * ‖s₁ - s₂‖ := by
  have hs₁' := stateStep_mem_stateDomain hd hc hs₁
  have hs₂' := stateStep_mem_stateDomain hd hc hs₂
  have hnonexp := norm_stateStep_sub_le hd hc s₁ s₂
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs] at hnonexp
  have hp_le : |(stateStep d c_t s₁).1 - (stateStep d c_t s₂).1| ≤ ‖s₁ - s₂‖ :=
    (le_max_left _ _).trans hnonexp
  have hy_le : |(stateStep d c_t s₁).2 - (stateStep d c_t s₂).2| ≤ ‖s₁ - s₂‖ :=
    (le_max_right _ _).trans hnonexp
  have hdiff : stageCost d lam_t s₁ c_t - stageCost d lam_t s₂ c_t =
      ((stateStep d c_t s₁).1 - (stateStep d c_t s₂).1) * (stateStep d c_t s₁).2 +
        (stateStep d c_t s₂).1 * ((stateStep d c_t s₁).2 - (stateStep d c_t s₂).2) := by
    simp only [stageCost_apply]; ring
  have hY : 0 ≤ Y_max := hd.amountMax_nonneg
  have hy1_abs : |(stateStep d c_t s₁).2| ≤ Y_max :=
    abs_le.mpr ⟨by linarith [hs₁'.2.1], hs₁'.2.2⟩
  have hp2_abs : |(stateStep d c_t s₂).1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hs₂'.1.1], hs₂'.1.2⟩
  calc |stageCost d lam_t s₁ c_t - stageCost d lam_t s₂ c_t|
    _ = |((stateStep d c_t s₁).1 - (stateStep d c_t s₂).1) * (stateStep d c_t s₁).2 +
          (stateStep d c_t s₂).1 * ((stateStep d c_t s₁).2 - (stateStep d c_t s₂).2)| := by
        rw [hdiff]
    _ ≤ |((stateStep d c_t s₁).1 - (stateStep d c_t s₂).1) * (stateStep d c_t s₁).2| +
          |(stateStep d c_t s₂).1 * ((stateStep d c_t s₁).2 - (stateStep d c_t s₂).2)| :=
        abs_add_le _ _
    _ = |(stateStep d c_t s₁).1 - (stateStep d c_t s₂).1| * |(stateStep d c_t s₁).2| +
          |(stateStep d c_t s₂).1| * |(stateStep d c_t s₁).2 - (stateStep d c_t s₂).2| := by
        rw [abs_mul, abs_mul]
    _ ≤ ‖s₁ - s₂‖ * Y_max + 1 * ‖s₁ - s₂‖ := by gcongr
    _ = (Y_max + 1) * ‖s₁ - s₂‖ := by ring

lemma lipschitzOnWith_stageCost {d : DriverParams} {η Y_max lam_t c_t : ℝ}
    (hd : d.IsAdmissible η Y_max) (hc : c_t ∈ Set.Icc 0 η) :
    LipschitzOnWith ⟨Y_max + 1, by linarith [hd.amountMax_nonneg]⟩
      (fun s ↦ stageCost d lam_t s c_t) (stateDomain Y_max) := by
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  simp only [dist_eq_norm, Real.norm_eq_abs]
  exact abs_stageCost_sub_le hd hc hs₁ hs₂

/-- Total `M`-period primal cost `f_i(c_i) = ∑_t (B_i c_{i,t} + p_{i,t+1} y_{i,t+1})`. -/
def driverCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (c : Fin M → ℝ) : ℝ :=
  ∑ t : Fin M, (d.basePremium * c t + (stateTraj d s₀ c t.succ).1 * (stateTraj d s₀ c t.succ).2)

lemma driverCost_def {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) :
    driverCost d s₀ = fun c : Fin M → ℝ ↦
      ∑ t : Fin M,
        (d.basePremium * c t + (stateTraj d s₀ c t.succ).1 * (stateTraj d s₀ c t.succ).2) := rfl

@[simp, grind =]
lemma driverCost_apply {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (c : Fin M → ℝ) :
    driverCost d s₀ c =
      ∑ t : Fin M,
        (d.basePremium * c t + (stateTraj d s₀ c t.succ).1 * (stateTraj d s₀ c t.succ).2) := rfl

/-- Continuity of `driverCost (M := M) d s₀` in the control sequence. -/
theorem continuous_driverCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) :
    Continuous (driverCost (M := M) d s₀) := by
  rw [driverCost_def]
  refine continuous_finsetSum _ fun t _ ↦ ?_
  have ht := continuous_stateTraj d s₀ t.succ
  have h1 : Continuous (fun c : Fin M → ℝ ↦ (stateTraj d s₀ c t.succ).1) := continuous_fst.comp ht
  have h2 : Continuous (fun c : Fin M → ℝ ↦ (stateTraj d s₀ c t.succ).2) := continuous_snd.comp ht
  have hct : Continuous (fun c : Fin M → ℝ ↦ c t) := continuous_apply t
  fun_prop

/-- Non-negativity of `driverCost d s₀ c` for admissible drivers, domain states, and `[0, η]^M`
controls. -/
theorem driverCost_nonneg {M : ℕ} {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ} {c : Fin M → ℝ}
    (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max) (hc : c ∈ controlBox M η) :
    0 ≤ driverCost d s₀ c := by
  rw [driverCost_apply]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have htraj := stateTraj_mem_stateDomain hd hs₀ hc t.succ
  have hB : 0 ≤ d.basePremium := hd.1
  have hct : 0 ≤ c t := (hc t).1
  have hp : 0 ≤ (stateTraj d s₀ c t.succ).1 := htraj.1.1
  have hy : 0 ≤ (stateTraj d s₀ c t.succ).2 := htraj.2.1
  positivity

/-- Zero-discount cost upper bound `driverCost d s₀ 0 ≤ M * Y_max`. -/
theorem driverCost_zero_le {M : ℕ} {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ}
    (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max) :
    driverCost d s₀ (0 : Fin M → ℝ) ≤ (M : ℝ) * Y_max := by
  rw [driverCost_apply]
  calc ∑ t : Fin M, (d.basePremium * (0 : Fin M → ℝ) t +
        (stateTraj d s₀ (0 : Fin M → ℝ) t.succ).1 * (stateTraj d s₀ (0 : Fin M → ℝ) t.succ).2)
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin M)), Y_max := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have htraj := stateTraj_zero_control_mem_stateDomain hd hs₀ t.succ
        simp only [Pi.zero_apply, mul_zero, zero_add]
        exact (mul_le_mul htraj.1.2 htraj.2.2 htraj.2.1 zero_le_one).trans_eq (one_mul _)
    _ = (M : ℝ) * Y_max := by simp

/-- General admissible cost upper bound `driverCost d s₀ c ≤ M * (B_i * η + Y_max)`. -/
theorem driverCost_le {M : ℕ} {d : DriverParams} {η Y_max : ℝ} {s₀ : ℝ × ℝ} {c : Fin M → ℝ}
    (hd : d.IsAdmissible η Y_max) (hs₀ : s₀ ∈ stateDomain Y_max) (hc : c ∈ controlBox M η) :
    driverCost d s₀ c ≤ (M : ℝ) * (d.basePremium * η + Y_max) := by
  rw [driverCost_apply]
  calc ∑ t : Fin M,
        (d.basePremium * c t + (stateTraj d s₀ c t.succ).1 * (stateTraj d s₀ c t.succ).2)
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin M)), (d.basePremium * η + Y_max) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have htraj := stateTraj_mem_stateDomain hd hs₀ hc t.succ
        have h1 : d.basePremium * c t ≤ d.basePremium * η :=
          mul_le_mul_of_nonneg_left (hc t).2 hd.1
        have h2 : (stateTraj d s₀ c t.succ).1 * (stateTraj d s₀ c t.succ).2 ≤ Y_max :=
          (mul_le_mul htraj.1.2 htraj.2.2 htraj.2.1 zero_le_one).trans_eq (one_mul _)
        linarith
    _ = (M : ℝ) * (d.basePremium * η + Y_max) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Single-driver per-period budget consumption `g_{i,t}(c_i) = c_{i,t} * B_i`. -/
def budgetUsage {M : ℕ} (d : DriverParams) (c : Fin M → ℝ) (t : Fin M) : ℝ :=
  c t * d.basePremium

lemma budgetUsage_def {M : ℕ} (d : DriverParams) :
    budgetUsage (M := M) d = fun c t ↦ c t * d.basePremium := rfl

@[simp, grind =]
lemma budgetUsage_apply {M : ℕ} (d : DriverParams) (c : Fin M → ℝ) (t : Fin M) :
    budgetUsage d c t = c t * d.basePremium := rfl

@[simp, grind =]
lemma budgetUsage_zero {M : ℕ} (d : DriverParams) :
    budgetUsage d (0 : Fin M → ℝ) = 0 := by ext t; simp

lemma budgetUsage_add {M : ℕ} (d : DriverParams) (c₁ c₂ : Fin M → ℝ) :
    budgetUsage d (c₁ + c₂) = budgetUsage d c₁ + budgetUsage d c₂ := by ext t; simp [add_mul]

lemma budgetUsage_smul {M : ℕ} (d : DriverParams) (a : ℝ) (c : Fin M → ℝ) :
    budgetUsage d (a • c) = a • budgetUsage d c := by ext t; simp [mul_assoc]

/-- Portfolio primal feasible set over `N` drivers and `M` stages. -/
def primalFeasibleSet {N M : ℕ} (d : Fin N → DriverParams) (η B : ℝ) :
    Set (Fin N → Fin M → ℝ) :=
  {c | (∀ i : Fin N, c i ∈ controlBox M η) ∧
    ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) ≤ B}

lemma primalFeasibleSet_def {N M : ℕ} (d : Fin N → DriverParams) (η B : ℝ) :
    primalFeasibleSet (M := M) d η B =
      {c | (∀ i : Fin N, c i ∈ controlBox M η) ∧
        ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) ≤ B} := rfl

@[simp, grind =]
lemma mem_primalFeasibleSet {N M : ℕ} {d : Fin N → DriverParams} {η B : ℝ}
    {c : Fin N → Fin M → ℝ} :
    c ∈ primalFeasibleSet d η B ↔
      (∀ i : Fin N, c i ∈ controlBox M η) ∧
        ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) ≤ B := Iff.rfl

lemma zero_mem_primalFeasibleSet {N M : ℕ} (d : Fin N → DriverParams) {η B : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B) :
    (0 : Fin N → Fin M → ℝ) ∈ primalFeasibleSet d η B :=
  ⟨fun _ ↦ zero_mem_controlBox hη, fun _ ↦ by simp [hB]⟩

lemma nonempty_primalFeasibleSet {N M : ℕ} (d : Fin N → DriverParams) {η B : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B) :
    (primalFeasibleSet (M := M) d η B).Nonempty :=
  ⟨0, zero_mem_primalFeasibleSet d hη hB⟩

/-- Compactness of `primalFeasibleSet (M := M) d η B`. -/
theorem isCompact_primalFeasibleSet {N M : ℕ} (d : Fin N → DriverParams) (η B : ℝ) :
    IsCompact (primalFeasibleSet (M := M) d η B) := by
  have hCube : IsCompact (Set.pi Set.univ (fun _ : Fin N ↦ controlBox M η)) :=
    isCompact_univ_pi fun _ ↦ isCompact_controlBox M η
  have hBudClosed : IsClosed {c : Fin N → Fin M → ℝ |
      ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) ≤ B} := by
    have hEq : {c : Fin N → Fin M → ℝ |
        ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) ≤ B} =
        ⋂ t : Fin M, (fun c : Fin N → Fin M → ℝ ↦ ∑ i : Fin N, c i t * (d i).basePremium) ⁻¹'
          Set.Iic B := by ext c; simp
    rw [hEq]
    refine isClosed_iInter fun t ↦ isClosed_Iic.preimage (continuous_finsetSum _ fun i _ ↦ ?_)
    have hci : Continuous (fun c : Fin N → Fin M → ℝ ↦ c i t) :=
      (continuous_apply t).comp (continuous_apply i)
    fun_prop
  have hSetEq : primalFeasibleSet (M := M) d η B =
      Set.pi Set.univ (fun _ : Fin N ↦ controlBox M η) ∩
        {c | ∀ t : Fin M, (∑ i : Fin N, budgetUsage (d i) (c i) t) ≤ B} := by
    ext c; simp [primalFeasibleSet]
  rw [hSetEq]
  exact hCube.inter_right hBudClosed

/-- Convexity of `primalFeasibleSet (M := M) d η B`. -/
theorem convex_primalFeasibleSet {N M : ℕ} (d : Fin N → DriverParams) (η B : ℝ) :
    Convex ℝ (primalFeasibleSet (M := M) d η B) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  refine ⟨fun i ↦ convex_controlBox M η (hc₁.1 i) (hc₂.1 i) ha hb hab, fun t ↦ ?_⟩
  calc ∑ i : Fin N, budgetUsage (d i) ((a • c₁ + b • c₂) i) t
    _ = a * (∑ i : Fin N, budgetUsage (d i) (c₁ i) t) +
          b * (∑ i : Fin N, budgetUsage (d i) (c₂ i) t) := by
        simp only [Pi.add_apply, Pi.smul_apply, budgetUsage_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left (hc₁.2 t) ha)
          (mul_le_mul_of_nonneg_left (hc₂.2 t) hb)
    _ = (a + b) * B := by ring
    _ = B := by rw [hab, one_mul]

/-- Aggregate portfolio primal objective `∑_{i=1}^N f_i(c_i)`. -/
def primalObj {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (c : Fin N → Fin M → ℝ) : ℝ :=
  ∑ i : Fin N, driverCost (d i) (s₀ i) (c i)

lemma primalObj_def {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) :
    primalObj (M := M) d s₀ = fun c ↦ ∑ i : Fin N, driverCost (d i) (s₀ i) (c i) := rfl

@[simp, grind =]
lemma primalObj_apply {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (c : Fin N → Fin M → ℝ) :
    primalObj d s₀ c = ∑ i : Fin N, driverCost (d i) (s₀ i) (c i) := rfl

lemma primalObj_eq_sum_time {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (c : Fin N → Fin M → ℝ) :
    primalObj d s₀ c = ∑ t : Fin M, ∑ i : Fin N,
      ((d i).basePremium * c i t +
        (stateTraj (d i) (s₀ i) (c i) t.succ).1 * (stateTraj (d i) (s₀ i) (c i) t.succ).2) := by
  simp only [primalObj_apply, driverCost_apply]
  exact Finset.sum_comm

lemma continuous_primalObj {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) :
    Continuous (primalObj (M := M) d s₀) := by
  rw [primalObj_def]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_driverCost (d i) (s₀ i)).comp (continuous_apply i)

/-- Optimal portfolio primal value `J^*_N = inf_{c ∈ primalFeasibleSet} primalObj(c)`. -/
def optimalPrimalCost {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) : ℝ :=
  sInf (primalObj (M := M) d s₀ '' primalFeasibleSet (M := M) d η B)

lemma optimalPrimalCost_def {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) :
    optimalPrimalCost (M := M) d s₀ η B =
      sInf (primalObj (M := M) d s₀ '' primalFeasibleSet (M := M) d η B) := rfl

lemma bddBelow_image_primalObj {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) :
    BddBelow (primalObj (M := M) d s₀ '' primalFeasibleSet (M := M) d η B) :=
  ((isCompact_primalFeasibleSet (M := M) d η B).image (continuous_primalObj d s₀)).bddBelow

lemma optimalPrimalCost_le {N M : ℕ} {d : Fin N → DriverParams} {s₀ : Fin N → ℝ × ℝ}
    {η B : ℝ} {c : Fin N → Fin M → ℝ} (hc : c ∈ primalFeasibleSet (M := M) d η B) :
    optimalPrimalCost (M := M) d s₀ η B ≤ primalObj (M := M) d s₀ c :=
  csInf_le (bddBelow_image_primalObj (M := M) d s₀ η B) ⟨c, hc, rfl⟩

/-- Existence of a global minimizer attaining `optimalPrimalCost` when `0 ≤ η` and `0 ≤ B`. -/
theorem exists_isMinOn_primalObj {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    ∃ cStar ∈ primalFeasibleSet (M := M) d η B,
      IsMinOn (primalObj (M := M) d s₀) (primalFeasibleSet (M := M) d η B) cStar ∧
        primalObj (M := M) d s₀ cStar = optimalPrimalCost (M := M) d s₀ η B := by
  obtain ⟨cStar, hcStar, hMin⟩ := (isCompact_primalFeasibleSet (M := M) d η B).exists_isMinOn
    (nonempty_primalFeasibleSet d hη hB) (continuous_primalObj d s₀).continuousOn
  refine ⟨cStar, hcStar, hMin, le_antisymm ?_ (optimalPrimalCost_le hcStar)⟩
  exact le_csInf ((nonempty_primalFeasibleSet d hη hB).image _)
    (by rintro _ ⟨c, hc, rfl⟩; exact hMin hc)

/-- Single-driver Lagrangian objective `f_i(c_i) + ∑_t λ_t c_{i,t} B_i`. -/
def singleDriverLagrangian {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (lam c : Fin M → ℝ) : ℝ :=
  driverCost d s₀ c + ∑ t : Fin M, lam t * budgetUsage d c t

lemma singleDriverLagrangian_def {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (lam : Fin M → ℝ) :
    singleDriverLagrangian d s₀ lam = fun c ↦
      driverCost d s₀ c + ∑ t : Fin M, lam t * budgetUsage d c t := rfl

@[simp, grind =]
lemma singleDriverLagrangian_apply {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (lam c : Fin M → ℝ) :
    singleDriverLagrangian d s₀ lam c =
      driverCost d s₀ c + ∑ t : Fin M, lam t * budgetUsage d c t := rfl

lemma singleDriverLagrangian_eq_sum_stageCost {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (lam c : Fin M → ℝ) :
    singleDriverLagrangian d s₀ lam c =
      ∑ t : Fin M, stageCost d (lam t) (stateTraj d s₀ c t.castSucc) (c t) := by
  simp only [singleDriverLagrangian_apply, driverCost_apply, budgetUsage_apply, stageCost_apply,
    ← stateTraj_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; ring

lemma continuous_singleDriverLagrangian {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (lam : Fin M → ℝ) :
    Continuous (singleDriverLagrangian d s₀ lam) := by
  rw [singleDriverLagrangian_def]
  refine (continuous_driverCost d s₀).add (continuous_finsetSum _ fun t _ ↦ ?_)
  have hct : Continuous (fun c : Fin M → ℝ ↦ c t) := continuous_apply t
  simp only [budgetUsage_apply]; fun_prop

/-- Single-driver dual subproblem value `inf_{c_i ∈ [0, η]^M} singleDriverLagrangian(c_i)`. -/
def singleDriverDual {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) (lam : Fin M → ℝ) : ℝ :=
  sInf (singleDriverLagrangian d s₀ lam '' controlBox M η)

lemma singleDriverDual_def {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ) (η : ℝ) :
    singleDriverDual (M := M) d s₀ η = fun lam ↦
      sInf (singleDriverLagrangian d s₀ lam '' controlBox M η) := rfl

lemma bddBelow_image_singleDriverLagrangian {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    (η : ℝ) (lam : Fin M → ℝ) :
    BddBelow (singleDriverLagrangian d s₀ lam '' controlBox M η) :=
  ((isCompact_controlBox M η).image (continuous_singleDriverLagrangian d s₀ lam)).bddBelow

lemma singleDriverDual_le {M : ℕ} {d : DriverParams} {s₀ : ℝ × ℝ} {η : ℝ}
    {lam c : Fin M → ℝ} (hc : c ∈ controlBox M η) :
    singleDriverDual d s₀ η lam ≤ singleDriverLagrangian d s₀ lam c :=
  csInf_le (bddBelow_image_singleDriverLagrangian d s₀ η lam) ⟨c, hc, rfl⟩

/-- Existence of a minimizer attaining `singleDriverDual` on `controlBox M η` when `0 ≤ η`. -/
theorem exists_isMinOn_singleDriverLagrangian {M : ℕ} (d : DriverParams) (s₀ : ℝ × ℝ)
    {η : ℝ} (hη : 0 ≤ η) (lam : Fin M → ℝ) :
    ∃ cStar ∈ controlBox M η,
      IsMinOn (singleDriverLagrangian d s₀ lam) (controlBox M η) cStar ∧
        singleDriverLagrangian d s₀ lam cStar = singleDriverDual d s₀ η lam := by
  obtain ⟨cStar, hcStar, hMin⟩ := (isCompact_controlBox M η).exists_isMinOn
    (nonempty_controlBox hη) (continuous_singleDriverLagrangian d s₀ lam).continuousOn
  refine ⟨cStar, hcStar, hMin, le_antisymm ?_ (singleDriverDual_le hcStar)⟩
  exact le_csInf ((nonempty_controlBox hη).image _) (by rintro _ ⟨c, hc, rfl⟩; exact hMin hc)

/-- Portfolio Lagrangian relaxing the per-period global budget constraints via multipliers `lam`. -/
def pricingLagrangian {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) (B : ℝ)
    (c : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) : ℝ :=
  primalObj d s₀ c + ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B)

lemma pricingLagrangian_def {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) (B : ℝ) :
    pricingLagrangian (M := M) d s₀ B = fun c lam ↦
      primalObj d s₀ c + ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B) := rfl

@[simp, grind =]
lemma pricingLagrangian_apply {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) (B : ℝ)
    (c : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) :
    pricingLagrangian d s₀ B c lam =
      primalObj d s₀ c + ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B) := rfl

/-- Additive decomposition of `pricingLagrangian` across independent drivers. -/
theorem pricingLagrangian_eq_decompose {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) (B : ℝ) (c : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) :
    pricingLagrangian d s₀ B c lam =
      -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverLagrangian (d i) (s₀ i) lam (c i) := by
  simp only [pricingLagrangian_apply, primalObj_apply, singleDriverLagrangian_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t i ↦ lam t * budgetUsage (d i) (c i) t)]
  ring

lemma continuous_pricingLagrangian {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (B : ℝ) (lam : Fin M → ℝ) :
    Continuous (fun c : Fin N → Fin M → ℝ ↦ pricingLagrangian d s₀ B c lam) := by
  have hEq : (fun c : Fin N → Fin M → ℝ ↦ pricingLagrangian d s₀ B c lam) =
      fun c ↦ -(∑ t : Fin M, lam t * B) +
        ∑ i : Fin N, singleDriverLagrangian (d i) (s₀ i) lam (c i) := by
    ext c; exact pricingLagrangian_eq_decompose d s₀ B c lam
  rw [hEq]
  exact continuous_const.add (continuous_finsetSum _ fun i _ ↦
    (continuous_singleDriverLagrangian (d i) (s₀ i) lam).comp (continuous_apply i))

/-- Portfolio Lagrangian dual function `D(λ) = inf_{0 ≤ c_{i,t} ≤ η} L(c, λ)`. -/
def pricingDualFun {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) (lam : Fin M → ℝ) : ℝ :=
  sInf ((fun c ↦ pricingLagrangian d s₀ B c lam) '' {c | ∀ i : Fin N, c i ∈ controlBox M η})

lemma pricingDualFun_def {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) (η B : ℝ) :
    pricingDualFun (M := M) d s₀ η B = fun lam ↦
      sInf ((fun c ↦ pricingLagrangian d s₀ B c lam) ''
        {c | ∀ i : Fin N, c i ∈ controlBox M η}) := rfl

lemma bddBelow_image_pricingLagrangian {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) (lam : Fin M → ℝ) :
    BddBelow ((fun c ↦ pricingLagrangian d s₀ B c lam) ''
      {c : Fin N → Fin M → ℝ | ∀ i : Fin N, c i ∈ controlBox M η}) := by
  have hCube : IsCompact {c : Fin N → Fin M → ℝ | ∀ i : Fin N, c i ∈ controlBox M η} := by
    have hEq : {c : Fin N → Fin M → ℝ | ∀ i : Fin N, c i ∈ controlBox M η} =
        Set.pi Set.univ (fun _ : Fin N ↦ controlBox M η) := by ext c; simp
    rw [hEq]; exact isCompact_univ_pi fun _ ↦ isCompact_controlBox M η
  exact (hCube.image (continuous_pricingLagrangian d s₀ B lam)).bddBelow

lemma pricingDualFun_le_pricingLagrangian {N M : ℕ} {d : Fin N → DriverParams}
    {s₀ : Fin N → ℝ × ℝ} {η B : ℝ} {c : Fin N → Fin M → ℝ}
    (hc : ∀ i : Fin N, c i ∈ controlBox M η) (lam : Fin M → ℝ) :
    pricingDualFun d s₀ η B lam ≤ pricingLagrangian d s₀ B c lam :=
  csInf_le (bddBelow_image_pricingLagrangian d s₀ η B lam) ⟨c, hc, rfl⟩

/-- Exact dual decomposition: `D(λ) = -∑_t λ_t B + ∑_i singleDriverDual_i(λ)` when `0 ≤ η`. -/
theorem pricingDualFun_eq_decompose {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    {η : ℝ} (hη : 0 ≤ η) (B : ℝ) (lam : Fin M → ℝ) :
    pricingDualFun d s₀ η B lam =
      -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam := by
  have hChoice : ∀ i : Fin N, ∃ cStar ∈ controlBox M η,
      singleDriverLagrangian (d i) (s₀ i) lam cStar = singleDriverDual (d i) (s₀ i) η lam := by
    intro i
    obtain ⟨cStar, hcStar, _, hEq⟩ := exists_isMinOn_singleDriverLagrangian (d i) (s₀ i) hη lam
    exact ⟨cStar, hcStar, hEq⟩
  choose cStar hcStar hVal using hChoice
  apply le_antisymm
  · calc pricingDualFun d s₀ η B lam
      _ ≤ pricingLagrangian d s₀ B cStar lam := pricingDualFun_le_pricingLagrangian hcStar lam
      _ = -(∑ t : Fin M, lam t * B) + ∑ i : Fin N, singleDriverDual (d i) (s₀ i) η lam := by
          rw [pricingLagrangian_eq_decompose]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hVal i
  · refine le_csInf ⟨pricingLagrangian d s₀ B cStar lam, cStar, hcStar, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩; dsimp only; rw [pricingLagrangian_eq_decompose]
    gcongr with i; exact singleDriverDual_le (hc i)

/-- Nonnegative dual multiplier cone `{λ : Fin M → ℝ | ∀ t, 0 ≤ λ_t}`. -/
def dualCone (M : ℕ) : Set (Fin M → ℝ) := {lam | ∀ t : Fin M, 0 ≤ lam t}

lemma dualCone_def (M : ℕ) : dualCone M = {lam | ∀ t : Fin M, 0 ≤ lam t} := rfl

@[simp, grind =]
lemma mem_dualCone {M : ℕ} {lam : Fin M → ℝ} :
    lam ∈ dualCone M ↔ ∀ t : Fin M, 0 ≤ lam t := Iff.rfl

lemma zero_mem_dualCone (M : ℕ) : (0 : Fin M → ℝ) ∈ dualCone M := fun _ ↦ le_rfl

/-- Optimal Lagrangian dual value `J^D_N = sup_{λ ≥ 0} D(λ)`. -/
def optimalDualCost {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    (η B : ℝ) : ℝ :=
  sSup (pricingDualFun (M := M) d s₀ η B '' dualCone M)

lemma optimalDualCost_def {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) (η B : ℝ) :
    optimalDualCost (M := M) d s₀ η B =
      sSup (pricingDualFun (M := M) d s₀ η B '' dualCone M) := rfl

/-- Pointwise Lagrangian weak duality `D(λ) ≤ primalObj(c)` for feasible `c` and `λ ≥ 0`. -/
theorem pricingDualFun_le_primalObj {N M : ℕ} {d : Fin N → DriverParams} {s₀ : Fin N → ℝ × ℝ}
    {η B : ℝ} {c : Fin N → Fin M → ℝ} {lam : Fin M → ℝ}
    (hc : c ∈ primalFeasibleSet (M := M) d η B) (hlam : lam ∈ dualCone M) :
    pricingDualFun (M := M) d s₀ η B lam ≤ primalObj (M := M) d s₀ c := by
  calc pricingDualFun d s₀ η B lam
    _ ≤ pricingLagrangian d s₀ B c lam := pricingDualFun_le_pricingLagrangian hc.1 lam
    _ = primalObj d s₀ c + ∑ t : Fin M, lam t * ((∑ i : Fin N, budgetUsage (d i) (c i) t) - B) :=
        rfl
    _ ≤ primalObj d s₀ c + 0 := by
        gcongr
        exact Finset.sum_nonpos fun t _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hlam t) (sub_nonpos.mpr (hc.2 t))
    _ = primalObj d s₀ c := add_zero _

/-- Dual objective bound `D(λ) ≤ J^*_N` for `λ ∈ dualCone M`. -/
theorem pricingDualFun_le_optimalPrimalCost {N M : ℕ} {d : Fin N → DriverParams}
    {s₀ : Fin N → ℝ × ℝ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) {lam : Fin M → ℝ}
    (hlam : lam ∈ dualCone M) :
    pricingDualFun (M := M) d s₀ η B lam ≤ optimalPrimalCost (M := M) d s₀ η B := by
  refine le_csInf ((nonempty_primalFeasibleSet (M := M) d hη hB).image _) ?_
  rintro _ ⟨c, hc, rfl⟩; exact pricingDualFun_le_primalObj hc hlam

lemma bddAbove_image_pricingDualFun {N M : ℕ} (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ)
    {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    BddAbove (pricingDualFun (M := M) d s₀ η B '' dualCone M) :=
  ⟨optimalPrimalCost (M := M) d s₀ η B, by
    rintro _ ⟨lam, hlam, rfl⟩; exact pricingDualFun_le_optimalPrimalCost (M := M) hη hB hlam⟩

lemma le_optimalDualCost {N M : ℕ} {d : Fin N → DriverParams} {s₀ : Fin N → ℝ × ℝ}
    {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) {lam : Fin M → ℝ} (hlam : lam ∈ dualCone M) :
    pricingDualFun (M := M) d s₀ η B lam ≤ optimalDualCost (M := M) d s₀ η B :=
  le_csSup (bddAbove_image_pricingDualFun (M := M) d s₀ hη hB) ⟨lam, hlam, rfl⟩

/-- Weak Lagrangian duality `J^D_N ≤ J^*_N` when `0 ≤ η` and `0 ≤ B`. -/
theorem optimalDualCost_le_optimalPrimalCost {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    optimalDualCost (M := M) d s₀ η B ≤ optimalPrimalCost (M := M) d s₀ η B := by
  refine csSup_le ⟨pricingDualFun (M := M) d s₀ η B 0, 0, zero_mem_dualCone M, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩; exact pricingDualFun_le_optimalPrimalCost (M := M) hη hB hlam

/-- Non-negativity of `optimalDualCost` for admissible drivers and initial states in
`stateDomain Y_max`. -/
theorem optimalDualCost_nonneg {N M : ℕ} {d : Fin N → DriverParams} {s₀ : Fin N → ℝ × ℝ}
    {η Y_max B : ℝ} (hd : ∀ i : Fin N, (d i).IsAdmissible η Y_max)
    (hs₀ : ∀ i : Fin N, s₀ i ∈ stateDomain Y_max) (hη : 0 ≤ η) (hB : 0 ≤ B) :
    0 ≤ optimalDualCost (M := M) d s₀ η B := by
  calc (0 : ℝ)
    _ ≤ pricingDualFun (M := M) d s₀ η B 0 := by
        rw [pricingDualFun_eq_decompose d s₀ hη B 0]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        obtain ⟨cStar, hcStar, _, hEq⟩ := exists_isMinOn_singleDriverLagrangian (d i) (s₀ i) hη 0
        rw [← hEq, singleDriverLagrangian_apply]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        exact driverCost_nonneg (hd i) (hs₀ i) hcStar
    _ ≤ optimalDualCost (M := M) d s₀ η B := le_optimalDualCost hη hB (zero_mem_dualCone M)

/-- Projected subgradient ascent update:
`λ_t^{(k+1)} = max(0, λ_t^{(k)} + α * (∑_i c^*_{i,t} B_i - B))`. -/
def dualSubgradientStep (B α : ℝ) {N M : ℕ} (d : Fin N → DriverParams)
    (cStar : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) (t : Fin M) : ℝ :=
  max 0 (lam t + α * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B))

lemma dualSubgradientStep_def (B α : ℝ) {N M : ℕ} (d : Fin N → DriverParams)
    (cStar : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) :
    dualSubgradientStep B α d cStar lam = fun t ↦
      max 0 (lam t + α * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B)) := rfl

@[simp, grind =]
lemma dualSubgradientStep_apply (B α : ℝ) {N M : ℕ} (d : Fin N → DriverParams)
    (cStar : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) (t : Fin M) :
    dualSubgradientStep B α d cStar lam t =
      max 0 (lam t + α * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B)) := rfl

/-- Closure of `dualCone M` under `dualSubgradientStep`. -/
theorem dualSubgradientStep_mem_dualCone (B α : ℝ) {N M : ℕ} (d : Fin N → DriverParams)
    (cStar : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) :
    dualSubgradientStep B α d cStar lam ∈ dualCone M := fun _ ↦ le_max_left 0 _

lemma dualSubgradientStep_nonneg (B α : ℝ) {N M : ℕ} (d : Fin N → DriverParams)
    (cStar : Fin N → Fin M → ℝ) (lam : Fin M → ℝ) (t : Fin M) :
    0 ≤ dualSubgradientStep B α d cStar lam t := le_max_left 0 _

/-- Supergradient inequality for `pricingDualFun` at `lam`. -/
theorem pricingDualFun_sub_le_sum_budgetViolation {N M : ℕ} (d : Fin N → DriverParams)
    (s₀ : Fin N → ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) (B : ℝ)
    {cStar : Fin N → Fin M → ℝ} {lam : Fin M → ℝ}
    (hcStar : ∀ i : Fin N, cStar i ∈ controlBox M η)
    (hMin : ∀ i : Fin N,
      IsMinOn (singleDriverLagrangian (d i) (s₀ i) lam) (controlBox M η) (cStar i))
    (μ : Fin M → ℝ) :
    pricingDualFun d s₀ η B μ - pricingDualFun d s₀ η B lam ≤
      ∑ t : Fin M, (μ t - lam t) * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B) := by
  have hAtLam : pricingDualFun d s₀ η B lam = pricingLagrangian d s₀ B cStar lam := by
    rw [pricingDualFun_eq_decompose d s₀ hη B lam, pricingLagrangian_eq_decompose]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; symm
    refine le_antisymm ?_ (singleDriverDual_le (hcStar i))
    exact le_csInf ((nonempty_controlBox hη).image _) (by rintro _ ⟨c, hc, rfl⟩; exact hMin i hc)
  calc pricingDualFun d s₀ η B μ - pricingDualFun d s₀ η B lam
    _ ≤ pricingLagrangian d s₀ B cStar μ - pricingLagrangian d s₀ B cStar lam := by
        rw [hAtLam]; exact sub_le_sub_right (pricingDualFun_le_pricingLagrangian hcStar μ) _
    _ = ∑ t : Fin M, (μ t - lam t) * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B) := by
        simp only [pricingLagrangian_apply, budgetUsage_apply]
        have hsub : (primalObj d s₀ cStar +
              ∑ t : Fin M, μ t * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B)) -
            (primalObj d s₀ cStar +
              ∑ t : Fin M, lam t * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B)) =
            ∑ t : Fin M, (μ t * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B) -
              lam t * ((∑ i : Fin N, cStar i t * (d i).basePremium) - B)) := by
          rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
        rw [hsub]; refine Finset.sum_congr rfl fun t _ ↦ by ring

end Papers.arxiv_2605_06954

end
