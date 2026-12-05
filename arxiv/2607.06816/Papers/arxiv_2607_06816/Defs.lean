module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Store Quick-Commerce Staffing POMDP: Model, Dynamics, and Belief Updates

Canonical Lean 4 model of the single-store finite-horizon quick-commerce staffing partially
observable Markov decision process (POMDP) from Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal
Cavalheiro, Luiz Felipe Martins, and Matteo Giaretti, *Dynamic Driver Allocation Under Latent Demand
Regimes: Indexability of a Partially Observed Markov Decision Process*
(`main.tex`, `arXiv:2607.06816v1`, Sections 3.1–3.3, 4.1, and 6.1).

The belief space over `K` latent demand regimes is modeled on Mathlib's canonical simplex
`Convexity.StdSimplex ℝ (Fin K)`, the latent regime transition dynamics on
`Matrix (Fin K) (Fin K) ℝ`, and the finite staffing action space on `Finset.Icc aMin aMax`.
All declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Model carrier and Lagrangian price shift**:
  - `Papers.arxiv_2607_06816.StaffingModel`: single-store POMDP parameters, standing conditions
    (A1)–(A3), terminal penalty asymmetry `cb < cLost`, row-stochastic transition matrix `trans`,
    and time-indexed discrete emission distributions `emission` on `{0, ..., xMax}`.
  - `Papers.arxiv_2607_06816.StaffingModel.netMargin`,
    `Papers.arxiv_2607_06816.StaffingModel.kappa`,
    `Papers.arxiv_2607_06816.StaffingModel.actionSet`,
    `Papers.arxiv_2607_06816.StaffingModel.withShadowPrice`.
- **Single-period reward and backlog dynamics**:
  - `Papers.arxiv_2607_06816.periodRewardRaw`, `Papers.arxiv_2607_06816.periodReward`,
    `Papers.arxiv_2607_06816.nextBacklog`, together with the `(s + v, a + 1)` translation
    identities (`periodRewardRaw_add_v`, `periodReward_add_v`, `nextBacklog_add_v`), unit-backlog
    slope bound (`periodRewardRaw_sub_s_le`), and increasing-differences cross-difference bound
    (`periodRewardRaw_cross_diff_nonneg`).
- **Bayesian belief update and stationary prior on the simplex**:
  - `Papers.arxiv_2607_06816.mkBelief`, `Papers.arxiv_2607_06816.beliefDenom`,
    `Papers.arxiv_2607_06816.bayesCorrectVec`, `Papers.arxiv_2607_06816.bayesCorrect`,
    `Papers.arxiv_2607_06816.bayesPredictVec`, `Papers.arxiv_2607_06816.bayesPredict`,
    `Papers.arxiv_2607_06816.bayesUpdate`, the likelihood-normalizer cancellation identity
    `Papers.arxiv_2607_06816.beliefDenom_mul_bayesUpdate_eq`, interior preservation
    `Papers.arxiv_2607_06816.bayesUpdate_mem_interior_of_pos`, and stationary-belief predicate
    `Papers.arxiv_2607_06816.IsStationaryBelief` (`πᵀ T = πᵀ`,
    `Papers.arxiv_2607_06816.isStationaryBelief_iff_vecMul`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Section 3, Section 3.1: `Papers.arxiv_2607_06816.StaffingModel`,
  `Papers.arxiv_2607_06816.periodRewardRaw`, `Papers.arxiv_2607_06816.periodReward`,
  `Papers.arxiv_2607_06816.StaffingModel.netMargin`,
  `Papers.arxiv_2607_06816.StaffingModel.actionSet`.
- Section 3.2: `Papers.arxiv_2607_06816.nextBacklog`,
  `Papers.arxiv_2607_06816.beliefDenom`, `Papers.arxiv_2607_06816.bayesCorrect`,
  `Papers.arxiv_2607_06816.bayesPredict`, `Papers.arxiv_2607_06816.bayesUpdate`.
- Section 3.3 & Section 4.1 (`\label{sec:bellman}`, lines 279, 295, 484):
  `Papers.arxiv_2607_06816.beliefDenom_mul_bayesUpdate_eq`,
  `Papers.arxiv_2607_06816.IsStationaryBelief`,
  `Papers.arxiv_2607_06816.isStationaryBelief_iff_vecMul`.
- Section 6.1:
  `Papers.arxiv_2607_06816.StaffingModel.withShadowPrice`,
  `Papers.arxiv_2607_06816.periodReward_withShadowPrice`,
  `Papers.arxiv_2607_06816.bayesUpdate_withShadowPrice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Model structure and derived constants -/

/-- Canonical single-store finite-horizon quick-commerce staffing POMDP with `K` latent demand
regimes (`main.tex`, Sections 3.1–3.3). -/
@[ext]
structure StaffingModel (K : ℕ) where
  /-- Planning horizon length `T` (number of operating periods). -/
  T : ℕ
  /-- Positivity of the planning horizon (`0 < T`). -/
  hT : 0 < T
  /-- Revenue per fulfilled order. -/
  p : ℝ
  /-- Hourly wage per committed driver. -/
  cₐ : ℝ
  /-- Picking cost per fulfilled order. -/
  cₚ : ℝ
  /-- Per-order per-period backlog holding penalty. -/
  cb : ℝ
  /-- Terminal lost-sale penalty per leftover unfulfilled order at the end of the horizon. -/
  cLost : ℝ
  /-- Strict positivity of per-order revenue. -/
  hp : 0 < p
  /-- Strict positivity of driver wage. -/
  hca : 0 < cₐ
  /-- Strict positivity of picking cost. -/
  hcp : 0 < cₚ
  /-- Strict positivity of backlog penalty. -/
  hcb : 0 < cb
  /-- Strict positivity of terminal lost-sale penalty. -/
  hclost : 0 < cLost
  /-- Standing condition (A1): positive net per-order margin `p - cₚ > 0`. -/
  hq : 0 < p - cₚ
  /-- Standing condition (A2): backlog penalty exceeds net margin (`p - cₚ < cb`). -/
  hcb_gt : p - cₚ < cb
  /-- Terminal penalty asymmetry (`cb < cLost`). -/
  hclost_gt : cb < cLost
  /-- Maximum order capacity per driver per period. -/
  v : ℕ
  /-- Strict positivity of per-driver capacity (`0 < v`). -/
  hv : 0 < v
  /-- Minimum feasible number of committed drivers. -/
  aMin : ℕ
  /-- Maximum feasible number of committed drivers. -/
  aMax : ℕ
  /-- Ordering of the action bounds (`aMin ≤ aMax`). -/
  ha : aMin ≤ aMax
  /-- Truncation upper bound on realized per-period demand (`{0, ..., xMax}`). -/
  xMax : ℕ
  /-- Standing condition (A3): action-independent `K × K` regime transition matrix. -/
  trans : Matrix (Fin K) (Fin K) ℝ
  /-- Entrywise nonnegativity of the regime transition matrix. -/
  htrans_nonneg : ∀ i j, 0 ≤ trans i j
  /-- Row-stochasticity of the regime transition matrix (`∑ j, trans i j = 1`). -/
  htrans_rowSum : ∀ i, ∑ j : Fin K, trans i j = 1
  /-- Time- and regime-indexed emission probability mass `emission t k x` on `{0, ..., xMax}`. -/
  emission : ℕ → Fin K → ℕ → ℝ
  /-- Nonnegativity of emission masses on `{0, ..., xMax}` during active periods `t < T`. -/
  hemission_nonneg : ∀ t < T, ∀ k x, x ≤ xMax → 0 ≤ emission t k x
  /-- Normalization of emission distributions on `Finset.Iic xMax` for each `t < T` and regime
  `k`. -/
  hemission_sum : ∀ t < T, ∀ k, ∑ x ∈ Finset.Iic xMax, emission t k x = 1

namespace StaffingModel

section BasicAPI

variable {K : ℕ} (m : StaffingModel K)

/-- Net margin `q = p - cₚ` per fulfilled order. -/
def netMargin : ℝ := m.p - m.cₚ

/-- Definitional equality for `StaffingModel.netMargin`. -/
theorem netMargin_def : m.netMargin = m.p - m.cₚ := rfl

/-- Net margin `netMargin` is strictly positive by standing condition (A1). -/
theorem netMargin_pos : 0 < m.netMargin := m.hq

/-- Net margin `netMargin` is strictly below the backlog penalty `cb` by standing condition (A2). -/
theorem netMargin_lt_cb : m.netMargin < m.cb := m.hcb_gt

/-- Translation constant `κ = (q - cb) * v - cₐ` measuring the reward increment from adding one
driver and `v` units of backlog simultaneously. -/
def kappa : ℝ := (m.netMargin - m.cb) * (m.v : ℝ) - m.cₐ

/-- Definitional equality for `StaffingModel.kappa`. -/
theorem kappa_def : m.kappa = (m.netMargin - m.cb) * (m.v : ℝ) - m.cₐ := rfl

/-- The translation constant `κ` is strictly negative by (A2), `v > 0`, and `cₐ > 0`. -/
theorem kappa_neg : m.kappa < 0 := by
  rw [kappa_def, netMargin_def]
  have h1 : m.p - m.cₚ - m.cb < 0 := sub_neg.mpr m.hcb_gt
  have hv : (0 : ℝ) < (m.v : ℝ) := Nat.cast_pos.mpr m.hv
  have hmul : (m.p - m.cₚ - m.cb) * (m.v : ℝ) < 0 := mul_neg_of_neg_of_pos h1 hv
  linarith [m.hca]

/-- Finite integer interval of feasible staffing actions `Finset.Icc aMin aMax`. -/
def actionSet : Finset ℕ := Finset.Icc m.aMin m.aMax

/-- Definitional equality for `StaffingModel.actionSet`. -/
theorem actionSet_def : m.actionSet = Finset.Icc m.aMin m.aMax := rfl

/-- The action set `m.actionSet` is nonempty since `m.aMin ≤ m.aMax`. -/
theorem nonempty_actionSet : m.actionSet.Nonempty :=
  ⟨m.aMin, Finset.mem_Icc.mpr ⟨le_rfl, m.ha⟩⟩

/-- Membership characterization for `m.actionSet`. -/
@[simp, grind =]
theorem mem_actionSet_iff {a : ℕ} : a ∈ m.actionSet ↔ m.aMin ≤ a ∧ a ≤ m.aMax :=
  Finset.mem_Icc

/-- Replace the driver wage `cₐ` by the Lagrangian-augmented wage `cₐ + lam` for `lam ≥ 0`. -/
def withShadowPrice {lam : ℝ} (hlam : 0 ≤ lam) : StaffingModel K where
  T := m.T
  hT := m.hT
  p := m.p
  cₐ := m.cₐ + lam
  cₚ := m.cₚ
  cb := m.cb
  cLost := m.cLost
  hp := m.hp
  hca := add_pos_of_pos_of_nonneg m.hca hlam
  hcp := m.hcp
  hcb := m.hcb
  hclost := m.hclost
  hq := m.hq
  hcb_gt := m.hcb_gt
  hclost_gt := m.hclost_gt
  v := m.v
  hv := m.hv
  aMin := m.aMin
  aMax := m.aMax
  ha := m.ha
  xMax := m.xMax
  trans := m.trans
  htrans_nonneg := m.htrans_nonneg
  htrans_rowSum := m.htrans_rowSum
  emission := m.emission
  hemission_nonneg := m.hemission_nonneg
  hemission_sum := m.hemission_sum

@[simp, grind =] theorem withShadowPrice_T {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).T = m.T := rfl

@[simp, grind =] theorem withShadowPrice_p {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).p = m.p := rfl

@[simp, grind =] theorem withShadowPrice_cₐ {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).cₐ = m.cₐ + lam := rfl

@[simp, grind =] theorem withShadowPrice_cₚ {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).cₚ = m.cₚ := rfl

@[simp, grind =] theorem withShadowPrice_cb {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).cb = m.cb := rfl

@[simp, grind =] theorem withShadowPrice_cLost {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).cLost = m.cLost := rfl

@[simp, grind =] theorem withShadowPrice_v {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).v = m.v := rfl

@[simp, grind =] theorem withShadowPrice_aMin {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).aMin = m.aMin := rfl

@[simp, grind =] theorem withShadowPrice_aMax {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).aMax = m.aMax := rfl

@[simp, grind =] theorem withShadowPrice_xMax {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).xMax = m.xMax := rfl

@[simp, grind =] theorem withShadowPrice_trans {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).trans = m.trans := rfl

@[simp, grind =] theorem withShadowPrice_emission {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).emission = m.emission := rfl

@[simp, grind =] theorem withShadowPrice_netMargin {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).netMargin = m.netMargin := rfl

@[simp, grind =] theorem withShadowPrice_kappa {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).kappa = m.kappa - lam := by
  simp [kappa_def, netMargin_def]
  ring

@[simp, grind =] theorem withShadowPrice_actionSet {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.withShadowPrice hlam).actionSet = m.actionSet := rfl

@[simp] theorem withShadowPrice_zero : m.withShadowPrice (le_refl (0 : ℝ)) = m := by
  ext <;> simp

end BasicAPI

end StaffingModel

/-! ### Single-period reward and backlog transition -/

section PeriodRewardAndBacklog

/-- Raw single-period reward as a function of price/cost parameters `(p, cₐ, cₚ, cb)`, per-driver
capacity `v`, backlog `s`, committed drivers `a`, and realized demand `x`. -/
def periodRewardRaw (p cₐ cₚ cb : ℝ) (v s a x : ℕ) : ℝ :=
  p * (min (x + s) (v * a) : ℝ) - cₐ * (a : ℝ) - cₚ * (min (x + s) (v * a) : ℝ) - cb * (s : ℝ)

/-- Definitional equality for `periodRewardRaw`. -/
theorem periodRewardRaw_def (p cₐ cₚ cb : ℝ) (v s a x : ℕ) :
    periodRewardRaw p cₐ cₚ cb v s a x =
      p * (min (x + s) (v * a) : ℝ) - cₐ * (a : ℝ) -
        cₚ * (min (x + s) (v * a) : ℝ) - cb * (s : ℝ) :=
  rfl

/-- Single-period reward evaluated at the parameters of `m : StaffingModel K`. -/
def periodReward {K : ℕ} (m : StaffingModel K) (s a x : ℕ) : ℝ :=
  periodRewardRaw m.p m.cₐ m.cₚ m.cb m.v s a x

/-- Definitional equality for `periodReward`. -/
theorem periodReward_def {K : ℕ} (m : StaffingModel K) (s a x : ℕ) :
    periodReward m s a x = periodRewardRaw m.p m.cₐ m.cₚ m.cb m.v s a x := rfl

@[simp, grind =]
theorem periodReward_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (s a x : ℕ) :
    periodReward (m.withShadowPrice hlam) s a x = periodReward m s a x - lam * (a : ℝ) := by
  simp only [periodReward_def, periodRewardRaw_def, StaffingModel.withShadowPrice_p,
    StaffingModel.withShadowPrice_cₐ, StaffingModel.withShadowPrice_cₚ,
    StaffingModel.withShadowPrice_cb, StaffingModel.withShadowPrice_v]
  ring

/-- Net-margin form of `periodRewardRaw`:
`periodRewardRaw p cₐ cₚ cb v s a x = (p - cₚ) * min (x + s) (v * a) - cₐ * a - cb * s`. -/
theorem periodRewardRaw_eq_netMargin (p cₐ cₚ cb : ℝ) (v s a x : ℕ) :
    periodRewardRaw p cₐ cₚ cb v s a x =
      (p - cₚ) * (min (x + s) (v * a) : ℝ) - cₐ * (a : ℝ) - cb * (s : ℝ) := by
  rw [periodRewardRaw_def]
  ring

/-- Net-margin form of `periodReward`. -/
theorem periodReward_eq_netMargin {K : ℕ} (m : StaffingModel K) (s a x : ℕ) :
    periodReward m s a x =
      m.netMargin * (min (x + s) (m.v * a) : ℝ) - m.cₐ * (a : ℝ) - m.cb * (s : ℝ) := by
  rw [periodReward_def, periodRewardRaw_eq_netMargin, StaffingModel.netMargin_def]

/-- Translation identity for `periodRewardRaw`: simultaneously adding `v` backlog units and `1`
driver shifts the single-period reward by the constant `(p - cₚ - cb) * v - cₐ`. -/
theorem periodRewardRaw_add_v (p cₐ cₚ cb : ℝ) (v s a x : ℕ) :
    periodRewardRaw p cₐ cₚ cb v (s + v) (a + 1) x =
      periodRewardRaw p cₐ cₚ cb v s a x + ((p - cₚ - cb) * (v : ℝ) - cₐ) := by
  rw [periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin]
  push_cast
  have hmin : min ((x : ℝ) + ((s : ℝ) + (v : ℝ))) ((v : ℝ) * ((a : ℝ) + 1)) =
      min ((x : ℝ) + (s : ℝ)) ((v : ℝ) * (a : ℝ)) + (v : ℝ) := by
    rcases le_total ((x : ℝ) + s) (v * a) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
      ring
  rw [hmin]
  ring

/-- Translation identity for `periodReward` with increment `m.kappa`. -/
theorem periodReward_add_v {K : ℕ} (m : StaffingModel K) (s a x : ℕ) :
    periodReward m (s + m.v) (a + 1) x = periodReward m s a x + m.kappa := by
  rw [periodReward_def, periodReward_def, periodRewardRaw_add_v, StaffingModel.kappa_def,
    StaffingModel.netMargin_def]

/-- Unit-backlog reward slope bound: adding one unit of backlog increases single-period reward by
at most `(p - cₚ) - cb` whenever `0 ≤ p - cₚ`. -/
theorem periodRewardRaw_sub_s_le {p cₐ cₚ cb : ℝ} (hq : 0 ≤ p - cₚ) (v s a x : ℕ) :
    periodRewardRaw p cₐ cₚ cb v (s + 1) a x - periodRewardRaw p cₐ cₚ cb v s a x ≤
      (p - cₚ) - cb := by
  rw [periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin]
  push_cast
  have hdiff : min ((x : ℝ) + ((s : ℝ) + 1)) ((v : ℝ) * (a : ℝ)) -
      min ((x : ℝ) + (s : ℝ)) ((v : ℝ) * (a : ℝ)) ≤ 1 := by
    rcases le_total ((x : ℝ) + s) (v * a) with h1 | h1 <;>
      rcases le_total ((x : ℝ) + (s + 1)) (v * a) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith
    · rw [min_eq_left h1, min_eq_right h2]; linarith
    · linarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hq
  linarith

/-- Increasing-differences cross-difference for `periodRewardRaw` in `(s, a)` whenever
`0 ≤ p - cₚ`. -/
theorem periodRewardRaw_cross_diff_nonneg {p cₐ cₚ cb : ℝ} (hq : 0 ≤ p - cₚ)
    (v s a x : ℕ) :
    periodRewardRaw p cₐ cₚ cb v s (a + 1) x - periodRewardRaw p cₐ cₚ cb v s a x ≤
      periodRewardRaw p cₐ cₚ cb v (s + 1) (a + 1) x -
        periodRewardRaw p cₐ cₚ cb v (s + 1) a x := by
  have hnat :
      min (x + s) (v * (a + 1)) + min (x + (s + 1)) (v * a) ≤
        min (x + s) (v * a) + min (x + (s + 1)) (v * (a + 1)) := by
    have hva : v * a ≤ v * (a + 1) := Nat.mul_le_mul_left v (Nat.le_succ a)
    omega
  have hcast :
      (min (x + s) (v * (a + 1)) : ℝ) + (min (x + (s + 1)) (v * a) : ℝ) ≤
        (min (x + s) (v * a) : ℝ) + (min (x + (s + 1)) (v * (a + 1)) : ℝ) := by
    exact_mod_cast hnat
  have hreal :
      min ((x : ℝ) + (s : ℝ)) ((v : ℝ) * ((a : ℝ) + 1)) -
        min ((x : ℝ) + (s : ℝ)) ((v : ℝ) * (a : ℝ)) ≤
      min ((x : ℝ) + ((s : ℝ) + 1)) ((v : ℝ) * ((a : ℝ) + 1)) -
        min ((x : ℝ) + ((s : ℝ) + 1)) ((v : ℝ) * (a : ℝ)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hreal hq
  rw [periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin,
    periodRewardRaw_eq_netMargin, periodRewardRaw_eq_netMargin]
  push_cast
  linarith

/-- Deterministic next-period backlog `(x + s) - v * a` (truncated at `0` in `ℕ`). -/
def nextBacklog (v s x a : ℕ) : ℕ := (x + s) - v * a

/-- Definitional equality for `nextBacklog`. -/
theorem nextBacklog_def (v s x a : ℕ) : nextBacklog v s x a = (x + s) - v * a := rfl

/-- Integer-cast maximum form `(nextBacklog v s x a : ℤ) = max ((x : ℤ) + s - v * a) 0`. -/
theorem nextBacklog_eq_max_int (v s x a : ℕ) :
    (nextBacklog v s x a : ℤ) = max ((x : ℤ) + (s : ℤ) - (v : ℤ) * (a : ℤ)) 0 := by
  rw [nextBacklog_def]
  by_cases h : v * a ≤ x + s
  · have hz : (v : ℤ) * (a : ℤ) ≤ (x : ℤ) + (s : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (by omega)]
    push_cast
    ring
  · push Not at h
    have hz : (x : ℤ) + (s : ℤ) < (v : ℤ) * (a : ℤ) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, max_eq_right (by omega)]

/-- Adding `v` units of backlog and `1` driver leaves `nextBacklog` unchanged. -/
@[simp, grind =]
theorem nextBacklog_add_v (v s x a : ℕ) :
    nextBacklog v (s + v) x (a + 1) = nextBacklog v s x a := by
  rw [nextBacklog_def, nextBacklog_def, Nat.mul_add, mul_one]
  omega

/-- Increasing staffing by `1` driver reduces next backlog by at most `v`. -/
theorem nextBacklog_sub_le_v (v s x a : ℕ) :
    nextBacklog v s x a ≤ nextBacklog v s x (a + 1) + v := by
  rw [nextBacklog_def, nextBacklog_def, Nat.mul_add, mul_one]
  omega

/-- Increasing initial backlog by `1` increases next backlog by at most `1`. -/
theorem nextBacklog_succ_s_le (v s x a : ℕ) :
    nextBacklog v (s + 1) x a ≤ nextBacklog v s x a + 1 := by
  rw [nextBacklog_def, nextBacklog_def]
  omega

/-- Monotonicity of `nextBacklog` in the backlog `s`. -/
theorem nextBacklog_mono_s (v x a : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    nextBacklog v s₁ x a ≤ nextBacklog v s₂ x a := by
  rw [nextBacklog_def, nextBacklog_def]
  omega

/-- Antitonicity of `nextBacklog` in the staffing action `a`. -/
theorem nextBacklog_antitone_a (v s x : ℕ) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    nextBacklog v s x a₂ ≤ nextBacklog v s x a₁ := by
  have hmul : v * a₁ ≤ v * a₂ := Nat.mul_le_mul_left v ha
  rw [nextBacklog_def, nextBacklog_def]
  omega

end PeriodRewardAndBacklog

/-! ### Bayesian belief update and stationary prior on `Convexity.StdSimplex ℝ (Fin K)` -/

section BeliefUpdate

/-- Construct a belief on `Convexity.StdSimplex ℝ (Fin K)` from a nonnegative coordinate function
summing to `1`. -/
noncomputable def mkBelief {K : ℕ} (w : Fin K → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : ∑ k : Fin K, w k = 1) : Convexity.StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg k := by simpa using hw_nonneg k
  total := by simpa [Finsupp.sum_fintype] using hw_sum

/-- Coordinate evaluation of `mkBelief`. -/
@[simp, grind =]
theorem mkBelief_weights {K : ℕ} (w : Fin K → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : ∑ k : Fin K, w k = 1) (k : Fin K) :
    (mkBelief w hw_nonneg hw_sum).weights k = w k := rfl

/-- Prior predictive observation likelihood `∑ k, b.weights k * m.emission t k x`. -/
def beliefDenom {K : ℕ} (m : StaffingModel K) (t : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) : ℝ :=
  ∑ k : Fin K, b.weights k * m.emission t k x

/-- Definitional equality for `beliefDenom`. -/
theorem beliefDenom_def {K : ℕ} (m : StaffingModel K) (t : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) :
    beliefDenom m t b x = ∑ k : Fin K, b.weights k * m.emission t k x := rfl

/-- Nonnegativity of `beliefDenom` during active periods `t < m.T` and `x ≤ m.xMax`. -/
theorem beliefDenom_nonneg {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {x : ℕ} (hx : x ≤ m.xMax) :
    0 ≤ beliefDenom m t b x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (b.weights_nonneg k) (m.hemission_nonneg t ht k x hx)

@[simp, grind =]
theorem beliefDenom_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) :
    beliefDenom (m.withShadowPrice hlam) t b x = beliefDenom m t b x := rfl

/-- Coordinatewise posterior vector produced by the Bayesian correction step (falling back to `b`
if the marginal observation likelihood is zero). -/
noncomputable def bayesCorrectVec {K : ℕ} (m : StaffingModel K) (t : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (j : Fin K) : ℝ :=
  if 0 < beliefDenom m t b x then
    (b.weights j * m.emission t j x) / beliefDenom m t b x
  else
    b.weights j

/-- Definitional equality for `bayesCorrectVec`. -/
theorem bayesCorrectVec_def {K : ℕ} (m : StaffingModel K) (t : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (j : Fin K) :
    bayesCorrectVec m t b x j =
      if 0 < beliefDenom m t b x then
        (b.weights j * m.emission t j x) / beliefDenom m t b x
      else
        b.weights j := rfl

/-- Nonnegativity of `bayesCorrectVec` for `t < m.T` and `x ≤ m.xMax`. -/
theorem bayesCorrectVec_nonneg {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {x : ℕ} (hx : x ≤ m.xMax) (j : Fin K) :
    0 ≤ bayesCorrectVec m t b x j := by
  rw [bayesCorrectVec_def]
  split_ifs with hpos
  · exact div_nonneg (mul_nonneg (b.weights_nonneg j) (m.hemission_nonneg t ht j x hx)) hpos.le
  · exact b.weights_nonneg j

/-- Normalization of `bayesCorrectVec`: its coordinates sum to `1`. -/
theorem bayesCorrectVec_sum {K : ℕ} (m : StaffingModel K) (t : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) :
    ∑ j : Fin K, bayesCorrectVec m t b x j = 1 := by
  simp only [bayesCorrectVec_def]
  split_ifs with hpos
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← beliefDenom_def, mul_inv_cancel₀ hpos.ne']
  · exact b.total_of_fintype

@[simp, grind =]
theorem bayesCorrectVec_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (j : Fin K) :
    bayesCorrectVec (m.withShadowPrice hlam) t b x j = bayesCorrectVec m t b x j := rfl

/-- Bayesian correction step mapping prior `b` and observation `x` to the posterior belief
`b⁺ ∈ Convexity.StdSimplex ℝ (Fin K)`. -/
noncomputable def bayesCorrect {K : ℕ} (m : StaffingModel K) (t : ℕ) (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (hx : x ≤ m.xMax) :
    Convexity.StdSimplex ℝ (Fin K) :=
  mkBelief (bayesCorrectVec m t b x) (bayesCorrectVec_nonneg m ht b hx)
    (bayesCorrectVec_sum m t b x)

/-- Coordinate evaluation of `bayesCorrect`. -/
@[simp, grind =]
theorem bayesCorrect_weights {K : ℕ} (m : StaffingModel K) (t : ℕ) (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (hx : x ≤ m.xMax) (j : Fin K) :
    (bayesCorrect m t ht b x hx).weights j = bayesCorrectVec m t b x j := rfl

@[simp, grind =]
theorem bayesCorrect_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ℕ) (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K))
    (x : ℕ) (hx : x ≤ m.xMax) :
    bayesCorrect (m.withShadowPrice hlam) t ht b x hx = bayesCorrect m t ht b x hx := by
  ext j
  rfl

/-- Coordinatewise prediction step `j ↦ ∑ i, m.trans i j * b.weights i` (which equals
`Matrix.mulVec m.trans.transpose b.weights j`). -/
def bayesPredictVec {K : ℕ} (m : StaffingModel K)
    (b : Convexity.StdSimplex ℝ (Fin K)) (j : Fin K) : ℝ :=
  ∑ i : Fin K, m.trans i j * b.weights i

/-- Definitional equality for `bayesPredictVec`. -/
theorem bayesPredictVec_def {K : ℕ} (m : StaffingModel K) (b : Convexity.StdSimplex ℝ (Fin K))
    (j : Fin K) :
    bayesPredictVec m b j = ∑ i : Fin K, m.trans i j * b.weights i := rfl

/-- Matrix-vector product form
`bayesPredictVec m b j = Matrix.mulVec m.trans.transpose b.weights j`. -/
theorem bayesPredictVec_eq_mulVec {K : ℕ} (m : StaffingModel K)
    (b : Convexity.StdSimplex ℝ (Fin K)) (j : Fin K) :
    bayesPredictVec m b j = Matrix.mulVec m.trans.transpose b.weights j := by
  simp [bayesPredictVec_def, Matrix.mulVec, dotProduct]

/-- Nonnegativity of `bayesPredictVec`. -/
theorem bayesPredictVec_nonneg {K : ℕ} (m : StaffingModel K) (b : Convexity.StdSimplex ℝ (Fin K))
    (j : Fin K) :
    0 ≤ bayesPredictVec m b j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (m.htrans_nonneg i j) (b.weights_nonneg i)

/-- Normalization of `bayesPredictVec`: its coordinates sum to `1`. -/
theorem bayesPredictVec_sum {K : ℕ} (m : StaffingModel K) (b : Convexity.StdSimplex ℝ (Fin K)) :
    ∑ j : Fin K, bayesPredictVec m b j = 1 := by
  simp only [bayesPredictVec_def]
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin K, ∑ j : Fin K, m.trans i j * b.weights i
      = ∑ i : Fin K, (∑ j : Fin K, m.trans i j) * b.weights i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ∑ i : Fin K, b.weights i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [m.htrans_rowSum i, one_mul]
    _ = 1 := b.total_of_fintype

@[simp, grind =]
theorem bayesPredictVec_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (b : Convexity.StdSimplex ℝ (Fin K)) (j : Fin K) :
    bayesPredictVec (m.withShadowPrice hlam) b j = bayesPredictVec m b j := rfl

/-- Prediction step projecting a belief forward through `m.transᵀ`. -/
noncomputable def bayesPredict {K : ℕ} (m : StaffingModel K)
    (b : Convexity.StdSimplex ℝ (Fin K)) : Convexity.StdSimplex ℝ (Fin K) :=
  mkBelief (bayesPredictVec m b) (bayesPredictVec_nonneg m b) (bayesPredictVec_sum m b)

/-- Coordinate evaluation of `bayesPredict`. -/
@[simp, grind =]
theorem bayesPredict_weights {K : ℕ} (m : StaffingModel K) (b : Convexity.StdSimplex ℝ (Fin K))
    (j : Fin K) :
    (bayesPredict m b).weights j = bayesPredictVec m b j := rfl

@[simp, grind =]
theorem bayesPredict_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    bayesPredict (m.withShadowPrice hlam) b = bayesPredict m b := by
  ext j
  simp

/-- Full one-step Bayesian belief update (correct then predict) for period `t < m.T` and realized
demand `x ≤ m.xMax`. -/
noncomputable def bayesUpdate {K : ℕ} (m : StaffingModel K) (t : ℕ) (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (hx : x ≤ m.xMax) :
    Convexity.StdSimplex ℝ (Fin K) :=
  bayesPredict m (bayesCorrect m t ht b x hx)

/-- Definitional equality for `bayesUpdate`. -/
theorem bayesUpdate_def {K : ℕ} (m : StaffingModel K) (t : ℕ) (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (hx : x ≤ m.xMax) :
    bayesUpdate m t ht b x hx = bayesPredict m (bayesCorrect m t ht b x hx) := rfl

/-- Coordinate evaluation of `bayesUpdate`. -/
@[simp, grind =]
theorem bayesUpdate_weights {K : ℕ} (m : StaffingModel K) (t : ℕ) (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) (x : ℕ) (hx : x ≤ m.xMax) (j : Fin K) :
    (bayesUpdate m t ht b x hx).weights j =
      ∑ i : Fin K, m.trans i j * bayesCorrectVec m t b x i := rfl

@[simp, grind =]
theorem bayesUpdate_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ℕ) (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K))
    (x : ℕ) (hx : x ≤ m.xMax) :
    bayesUpdate (m.withShadowPrice hlam) t ht b x hx = bayesUpdate m t ht b x hx := by
  ext j
  rfl

/-- Equality of `bayesUpdate` across `m.withShadowPrice hlam` and `m` under heterogeneous period
and demand bound proofs. -/
theorem bayesUpdate_withShadowPrice_eq {K : ℕ} (m : StaffingModel K) {lam : ℝ}
    (hlam : 0 ≤ lam) {t₁ t₂ : ℕ} (ht_eq : t₁ = t₂)
    (ht₁ : t₁ < (m.withShadowPrice hlam).T) (ht₂ : t₂ < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {x : ℕ}
    (hx₁ : x ≤ (m.withShadowPrice hlam).xMax) (hx₂ : x ≤ m.xMax) :
    bayesUpdate (m.withShadowPrice hlam) t₁ ht₁ b x hx₁ = bayesUpdate m t₂ ht₂ b x hx₂ := by
  subst ht_eq
  ext j
  rfl

/-- Likelihood-normalizer cancellation identity: multiplying the updated belief by the marginal
likelihood `beliefDenom m t b x` cancels the denominator everywhere (including when
`beliefDenom = 0`, where both sides vanish). -/
theorem beliefDenom_mul_bayesUpdate_eq {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) {x : ℕ} (hx : x ≤ m.xMax) (j : Fin K) :
    beliefDenom m t b x * (bayesUpdate m t ht b x hx).weights j =
      ∑ i : Fin K, m.trans i j * (b.weights i * m.emission t i x) := by
  rw [bayesUpdate_weights]
  have hnonneg : 0 ≤ beliefDenom m t b x := beliefDenom_nonneg m ht b hx
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hsum_zero : ∑ i : Fin K, b.weights i * m.emission t i x = 0 := by
      simpa only [beliefDenom_def] using hzero.symm
    have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin K)), b.weights i * m.emission t i x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (b.weights_nonneg i) (m.hemission_nonneg t ht i x hx)).mp hsum_zero
    rw [← hzero, zero_mul]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hterm_zero i hi, mul_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bayesCorrectVec_def, ite_eq_left hpos]
    field_simp [hpos.ne']

/-- Interior preservation of `bayesUpdate`: if the prior belief, emissions, and transition matrix
are strictly positive, then the updated belief lies in the interior of the simplex. -/
theorem bayesUpdate_mem_interior_of_pos {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    {b : Convexity.StdSimplex ℝ (Fin K)} {x : ℕ} (hx : x ≤ m.xMax)
    (hb : ∀ i, 0 < b.weights i) (hf : ∀ i, 0 < m.emission t i x)
    (hT : ∀ i j, 0 < m.trans i j) (j : Fin K) :
    0 < (bayesUpdate m t ht b x hx).weights j := by
  have : Nonempty (Fin K) := b.nonempty
  have hdenom : 0 < beliefDenom m t b x :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hb k) (hf k)) Finset.univ_nonempty
  rw [bayesUpdate_weights]
  refine Finset.sum_pos (fun i _ ↦ mul_pos (hT i j) ?_) Finset.univ_nonempty
  rw [bayesCorrectVec_def, ite_eq_left hdenom]
  exact div_pos (mul_pos (hb i) (hf i)) hdenom

/-- Stationary belief predicate (`πᵀ T = πᵀ`): a simplex vector `π` is stationary for `m` if it is
fixed by the one-step transition prediction `bayesPredict m`. -/
def IsStationaryBelief {K : ℕ} (m : StaffingModel K) (π : Convexity.StdSimplex ℝ (Fin K)) : Prop :=
  bayesPredict m π = π

/-- Definitional equality for `IsStationaryBelief`. -/
theorem isStationaryBelief_def {K : ℕ} (m : StaffingModel K)
    (π : Convexity.StdSimplex ℝ (Fin K)) :
    IsStationaryBelief m π = (bayesPredict m π = π) := rfl

/-- Unfolding characterization of `IsStationaryBelief`. -/
@[simp, grind =]
theorem isStationaryBelief_iff {K : ℕ} (m : StaffingModel K)
    (π : Convexity.StdSimplex ℝ (Fin K)) :
    IsStationaryBelief m π ↔ bayesPredict m π = π := Iff.rfl

/-- Row-eigenvector characterization `πᵀ T = πᵀ` of `IsStationaryBelief` via `Matrix.vecMul`. -/
theorem isStationaryBelief_iff_vecMul {K : ℕ} (m : StaffingModel K)
    (π : Convexity.StdSimplex ℝ (Fin K)) :
    IsStationaryBelief m π ↔ Matrix.vecMul π.weights m.trans = π.weights := by
  rw [isStationaryBelief_iff]
  constructor
  · intro h
    ext j
    have hj := congrArg (fun b : Convexity.StdSimplex ℝ (Fin K) ↦ b.weights j) h
    simp only [bayesPredict_weights, bayesPredictVec_def] at hj
    simpa only [Matrix.vecMul, dotProduct, mul_comm] using hj
  · intro h
    ext j
    have hj := congrFun h j
    simp only [bayesPredict_weights, bayesPredictVec_def]
    simpa only [Matrix.vecMul, dotProduct, mul_comm] using hj

/-- Stationarity of a belief `π` is invariant under `withShadowPrice`. -/
theorem isStationaryBelief_withShadowPrice {K : ℕ} (m : StaffingModel K) {lam : ℝ}
    (hlam : 0 ≤ lam) (π : Convexity.StdSimplex ℝ (Fin K)) :
    IsStationaryBelief (m.withShadowPrice hlam) π ↔ IsStationaryBelief m π := by
  simp [isStationaryBelief_iff]

end BeliefUpdate

end Papers.arxiv_2607_06816
