module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Soft GRAND under Channel
   Switching and Drift", arXiv:2608.22685 (v2), https://arxiv.org/abs/2608.22685. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_22685.RankCollision
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Pilot Tracking under Block-to-Block Drift and Refresh-Period Optimization

Formalizes Section I and Section V (`\label{eq:est}`, Theorem 3 `\label{thm:pilot}` with
`\label{eq:track}`, and Corollary 2 `\label{cor:qstar}` with `\label{eq:fq}`) of Behrooz
Razeghi, *Soft GRAND under Channel Switching and Drift*
(`arXiv:2608.22685v2`):
1. Periodic refresh schedule $\mathcal{T}_q$, latest refresh block $t(b)$, and 1-indexed variants.
2. Total parameter variation $V_B$, pointwise tracking inequality, and double-sum drift bounds.
3. Theorem 3: posterior sensitivity, deterministic/Bochner bounds, and
   general-observation `IndepFun` / Fubini tracking and mismatch bounds.
4. Corollary 2: proxy $f(q)$, unique minimizer $q^\star$, finite
   admissible-set minimization ($v > 0$ and $v = 0$), and pilot symbol fraction.
5. Unconditional non-vacuity witness on $\Theta = \mathbb{R}$, $\theta_b = b / 2$, `Bool × Bool`.

## Main declarations

`Papers.arxiv_2608_22685.{isRefreshBlock, refreshBlockFinset, latestRefresh,
isGreatest_refresh_le, isRefreshBlockOneIdx, latestRefreshOneIdx, trackedEst,
totalParamVariation, norm_sub_trackedEst_le, sum_drift_from_latestRefresh_le,
expectedBlockPosLogMismatch, IsPosteriorSensitive, avgExpectedPosLogMismatch,
pilot_tracking_error_bound, pilot_mismatch_bound, pilot_tracking_and_mismatch_bound,
integral_pilot_tracking_and_mismatch_bound, pilot_tracking_and_mismatch_bound_of_indepFun,
trackingBoundProxy, tracking_rhs_le_trackingBoundProxy, optimalRefreshPeriod,
optimalTrackingBoundValue, trackingBoundProxy_optimalRefreshPeriod,
optimalRefreshPeriod_le_trackingBoundProxy, trackingBoundProxy_eq_optimal_iff,
min_trackingBoundProxy_nearest_le, trackingBoundProxy_zero_drift_strictAnti,
min_trackingBoundProxy_finset_nearest, exists_min_trackingBoundProxy_finset,
pilotSymbolFraction, pilotSymbolFraction_eq, pilotTracking_nonvacuity_witness}`.

## Source correspondence (`main_arXiv_v2.tex`)

- `\label{eq:intro-qstar}` (`89`), `\label{cor:qstar}` (`411–434`), `\label{eq:fq}` (`421`),
  `\label{eq:qstar}` (`429`): `trackingBoundProxy`, `tracking_rhs_le_trackingBoundProxy`,
  `optimalRefreshPeriod`, `optimalTrackingBoundValue`, `trackingBoundProxy_optimalRefreshPeriod`,
  `optimalRefreshPeriod_le_trackingBoundProxy`, `trackingBoundProxy_eq_optimal_iff`,
  `trackingBoundProxy_strictAntiOn`, `trackingBoundProxy_strictMonoOn`,
  `min_trackingBoundProxy_nearest_le`, `trackingBoundProxy_zero_drift_strictAnti`,
  `min_trackingBoundProxy_finset_nearest`, `exists_min_trackingBoundProxy_finset`,
  `pilotSymbolFraction`, `pilotSymbolFraction_eq`.
- `\label{eq:est}` (`360`), `\label{eq:VB}` (`367`), `\label{eq:sens}` (`375`), Theorem 3 /
  `\label{thm:pilot}` (`381–408`), `\label{eq:track}` (`387`), `\label{eq:pilotreg}` (`391`),
  `\label{eq:track-pointwise}` (`403`): `totalParamVariation`, `expectedBlockPosLogMismatch`,
  `IsPosteriorSensitive`, `norm_sub_trackedEst_le`, `sum_drift_from_latestRefresh_le`,
  `pilot_tracking_error_bound`, `pilot_mismatch_bound`, `pilot_tracking_and_mismatch_bound`,
  `integral_pilot_tracking_and_mismatch_bound`, `pilot_tracking_and_mismatch_bound_of_indepFun`.
-/

public section
noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Papers.arxiv_2608_22685

/-! ### 1. Periodic refresh schedule $\mathcal{T}_q$ and latest refresh block $t(b)$ -/

section RefreshSchedule

/-- 0-indexed pilot refresh block predicate `b % q = 0` for period `q`. -/
def isRefreshBlock (q b : ℕ) : Prop := b % q = 0
lemma isRefreshBlock_def (q b : ℕ) : isRefreshBlock q b ↔ b % q = 0 := by exact Iff.rfl
@[simp] theorem isRefreshBlock_zero (q : ℕ) : isRefreshBlock q 0 := by exact Nat.zero_mod q
@[simp] theorem isRefreshBlock_mul (q k : ℕ) : isRefreshBlock q (k * q) := by
  exact Nat.mul_mod_left k q

/-- Finite set $\mathcal{T}_q = \{0, q, 2q, \dots\} \cap \{0, \dots, B - 1\}$ of 0-indexed pilot
refresh blocks among the first `B` blocks. -/
def refreshBlockFinset (B q : ℕ) : Finset ℕ := (Finset.range B).filter fun b ↦ b % q = 0
@[simp, grind =] theorem mem_refreshBlockFinset {B q b : ℕ} :
    b ∈ refreshBlockFinset B q ↔ b < B ∧ isRefreshBlock q b := by
  simp [refreshBlockFinset, isRefreshBlock]

/-- Latest pilot refresh block $t(b) = \max\{t \in \mathcal{T}_q : t \le b\} = (b / q) \cdot q$. -/
def latestRefresh (q b : ℕ) : ℕ := (b / q) * q
lemma latestRefresh_def (q b : ℕ) : latestRefresh q b = (b / q) * q := by rfl
@[simp, grind =] theorem latestRefresh_zero (q : ℕ) : latestRefresh q 0 = 0 := by
  simp [latestRefresh]
@[simp] theorem latestRefresh_mod (q b : ℕ) : latestRefresh q b % q = 0 := by
  exact Nat.mul_mod_left (b / q) q
theorem isRefreshBlock_latestRefresh (q b : ℕ) : isRefreshBlock q (latestRefresh q b) := by
  exact latestRefresh_mod q b
theorem latestRefresh_le (q b : ℕ) : latestRefresh q b ≤ b := by exact Nat.div_mul_le_self b q
theorem latestRefresh_eq_self {q b : ℕ} (hb : isRefreshBlock q b) : latestRefresh q b = b := by
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)
theorem lt_latestRefresh_add {q : ℕ} (hq : 0 < q) (b : ℕ) : b < latestRefresh q b + q := by
  rw [latestRefresh_def]; have := Nat.div_add_mod' b q; have := Nat.mod_lt b hq; omega
theorem sub_latestRefresh_lt {q : ℕ} (hq : 0 < q) (b : ℕ) : b - latestRefresh q b < q := by
  have := lt_latestRefresh_add hq b; omega

theorem le_latestRefresh_of_isRefreshBlock {q t b : ℕ} (ht : isRefreshBlock q t) (htb : t ≤ b) :
    t ≤ latestRefresh q b := by
  by_cases hq : q = 0
  · subst hq; simp only [isRefreshBlock, Nat.mod_zero] at ht; subst ht; exact Nat.zero_le _
  · rw [← latestRefresh_eq_self ht, latestRefresh_def, latestRefresh_def]
    exact Nat.mul_le_mul_right q (Nat.div_le_div_right htb)

/-- `latestRefresh q b` is the greatest refresh block not exceeding `b`. -/
theorem isGreatest_refresh_le (q b : ℕ) :
    IsGreatest {t : ℕ | isRefreshBlock q t ∧ t ≤ b} (latestRefresh q b) :=
  ⟨⟨isRefreshBlock_latestRefresh q b, latestRefresh_le q b⟩,
    fun _ ⟨ht, htb⟩ ↦ le_latestRefresh_of_isRefreshBlock ht htb⟩
theorem mem_refreshBlockFinset_latestRefresh {B q b : ℕ} (hb : b < B) :
    latestRefresh q b ∈ refreshBlockFinset B q :=
  mem_refreshBlockFinset.mpr ⟨(latestRefresh_le q b).trans_lt hb, isRefreshBlock_latestRefresh q b⟩

/-- 1-indexed refresh block predicate matching $\mathcal{T}_q = \{1, 1 + q, 1 + 2q, \dots\}$. -/
def isRefreshBlockOneIdx (q t : ℕ) : Prop := 1 ≤ t ∧ (t - 1) % q = 0
/-- 1-indexed latest refresh block $t(b) = 1 + \lfloor (b - 1) / q \rfloor q$ for $b \ge 1$. -/
def latestRefreshOneIdx (q b : ℕ) : ℕ := 1 + latestRefresh q (b - 1)
@[simp] theorem isRefreshBlockOneIdx_succ_iff (q b : ℕ) :
    isRefreshBlockOneIdx q (b + 1) ↔ isRefreshBlock q b := by
  simp [isRefreshBlockOneIdx, isRefreshBlock]
@[simp] theorem latestRefreshOneIdx_succ (q b : ℕ) :
    latestRefreshOneIdx q (b + 1) = latestRefresh q b + 1 := by
  simp [latestRefreshOneIdx, Nat.add_comm]

end RefreshSchedule

/-! ### 2. Total parameter variation $V_B$ and pointwise tracking inequality -/

section PointwiseTracking

variable {Θ : Type*}

/-- Tracked parameter estimate $\widehat{\theta}_b = \widetilde{\theta}_{t(b)}$ in block `b`. -/
def trackedEst (q : ℕ) (θ_tilde : ℕ → Θ) (b : ℕ) : Θ := θ_tilde (latestRefresh q b)
lemma trackedEst_def (q : ℕ) (θ_tilde : ℕ → Θ) (b : ℕ) :
    trackedEst q θ_tilde b = θ_tilde (latestRefresh q b) := by rfl
theorem trackedEst_of_isRefreshBlock {q b : ℕ} (hb : isRefreshBlock q b) (θ_tilde : ℕ → Θ) :
    trackedEst q θ_tilde b = θ_tilde b := by rw [trackedEst_def, latestRefresh_eq_self hb]

variable [SeminormedAddCommGroup Θ]

/-- Total parameter variation $V_B = \sum_{j=0}^{B - 2} \|\theta_{j+1} -
\theta_j\|$ over `B` blocks. -/
def totalParamVariation (B : ℕ) (θ : ℕ → Θ) : ℝ :=
  ∑ j ∈ Finset.range (B - 1), ‖θ (j + 1) - θ j‖
lemma totalParamVariation_def (B : ℕ) (θ : ℕ → Θ) :
    totalParamVariation B θ = ∑ j ∈ Finset.range (B - 1), ‖θ (j + 1) - θ j‖ := by rfl
@[simp] theorem totalParamVariation_nonneg (B : ℕ) (θ : ℕ → Θ) :
    0 ≤ totalParamVariation B θ := by exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
@[simp, grind =] theorem totalParamVariation_zero (θ : ℕ → Θ) :
    totalParamVariation 0 θ = 0 := by simp [totalParamVariation]
@[simp, grind =] theorem totalParamVariation_one (θ : ℕ → Θ) :
    totalParamVariation 1 θ = 0 := by simp [totalParamVariation]
theorem totalParamVariation_const (B : ℕ) (θ₀ : Θ) :
    totalParamVariation B (fun _ ↦ θ₀) = 0 := by simp [totalParamVariation]

/-- Telescoping triangle inequality along a parameter path `θ : ℕ → Θ` for `t ≤ b`. -/
theorem norm_sub_le_norm_sub_add_sum (θ : ℕ → Θ) (θ_hat : Θ) {t b : ℕ} (htb : t ≤ b) :
    ‖θ b - θ_hat‖ ≤ ‖θ t - θ_hat‖ + ∑ j ∈ Finset.Ico t b, ‖θ (j + 1) - θ j‖ := by
  induction b, htb using Nat.le_induction with
  | base => simp
  | succ k htk ih =>
    rw [Finset.sum_Ico_succ_top htk, ← add_assoc]
    have htri : ‖θ (k + 1) - θ_hat‖ ≤ ‖θ k - θ_hat‖ + ‖θ (k + 1) - θ k‖ := by
      have heq : θ (k + 1) - θ_hat = (θ k - θ_hat) + (θ (k + 1) - θ k) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith

/-- **Pointwise tracking inequality**:
$\|\theta_b - \widehat{\theta}_b\| \le \|\theta_{t(b)} - \widetilde{\theta}_{t(b)}\| +
\sum_{j = t(b)}^{b - 1} \|\theta_{j+1} - \theta_j\|$. -/
theorem norm_sub_trackedEst_le (q : ℕ) (θ θ_tilde : ℕ → Θ) (b : ℕ) :
    ‖θ b - trackedEst q θ_tilde b‖ ≤
      ‖θ (latestRefresh q b) - θ_tilde (latestRefresh q b)‖ +
        ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖ :=
  norm_sub_le_norm_sub_add_sum θ (trackedEst q θ_tilde b) (latestRefresh_le q b)

private lemma mem_Ico_add_of_mem_Ico_latestRefresh {q B b j : ℕ} (hq : 0 < q) (hb : b < B)
    (hj : j ∈ Finset.Ico (latestRefresh q b) b) :
    j ∈ Finset.range (B - 1) ∧ b ∈ Finset.Ico (j + 1) (j + q) := by
  rw [Finset.mem_Ico] at hj; have :=
    lt_latestRefresh_add hq b; rw [Finset.mem_range, Finset.mem_Ico]; omega

private lemma card_blocks_containing_step_le {q B : ℕ} (hq : 0 < q) (j : ℕ) :
    ((Finset.range B).filter fun b ↦ j ∈ Finset.Ico (latestRefresh q b) b).card ≤ q - 1 := by
  have hsub : ((Finset.range B).filter fun b ↦ j ∈ Finset.Ico (latestRefresh q b) b) ⊆
      Finset.Ico (j + 1) (j + q) := fun b hb ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hb
    exact (mem_Ico_add_of_mem_Ico_latestRefresh hq hb.1 hb.2).2
  refine (Finset.card_le_card hsub).trans ?_; rw [Nat.card_Ico]; omega

/-- Sharp double-sum variation lemma: each step `j < B - 1` contributes to at most `q - 1`
blocks. -/
theorem sum_range_sum_Ico_latestRefresh_le_pred {q B : ℕ} (hq : 0 < q) {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) :
    (∑ b ∈ Finset.range B, ∑ j ∈ Finset.Ico (latestRefresh q b) b, d j) ≤
      ((q - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (B - 1), d j := by
  have hsub : ∀ b ∈ Finset.range B, (∑ j ∈ Finset.Ico (latestRefresh q b) b, d j) =
      ∑ j ∈ Finset.range (B - 1), if j ∈ Finset.Ico (latestRefresh q b) b then d j else 0 :=
    fun b hb ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext j
      simp only [Finset.mem_filter]
      exact ⟨fun hj ↦ ⟨(mem_Ico_add_of_mem_Ico_latestRefresh hq
        (Finset.mem_range.mp hb) hj).1, hj⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_blocks_containing_step_le hq j)) (hd j)

theorem sum_range_sum_Ico_latestRefresh_le {q B : ℕ} (hq : 0 < q) {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) :
    (∑ b ∈ Finset.range B, ∑ j ∈ Finset.Ico (latestRefresh q b) b, d j) ≤
      (q : ℝ) * ∑ j ∈ Finset.range (B - 1), d j :=
  (sum_range_sum_Ico_latestRefresh_le_pred hq hd).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le q 1)) (Finset.sum_nonneg fun j _ ↦ hd j))

/-- Total cumulative parameter drift over all `B` blocks from each block's latest pilot refresh
is at most $q V_B$. -/
theorem sum_drift_from_latestRefresh_le (B : ℕ) {q : ℕ} (hq : 0 < q) (θ : ℕ → Θ) :
    (∑ b ∈ Finset.range B, ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖) ≤
      (q : ℝ) * totalParamVariation B θ :=
  sum_range_sum_Ico_latestRefresh_le hq fun _ ↦ norm_nonneg _

end PointwiseTracking

/-! ### 3. Posterior sensitivity and Theorem 3 -/

section PilotTrackingTheorem

variable {Θ : Type*}

/-- Expected positive log-posterior mismatch in a single block when the true parameter is `θ` and
the decoder uses $Q = p_{\theta',n}$. -/
def expectedBlockPosLogMismatch {R E : Type*} [Fintype R] [Fintype E]
    (a : ℝ) (P p : Θ → R → E → ℝ) (θ θ' : Θ) : ℝ :=
  ∑ r : R, ∑ e : E, P θ r e * posLogMismatch a (p θ r) (p θ' r) e

@[simp, grind =] theorem expectedBlockPosLogMismatch_self {R E : Type*} [Fintype R] [Fintype E]
    (a : ℝ) (P p : Θ → R → E → ℝ) (θ : Θ) :
    expectedBlockPosLogMismatch a P p θ θ = 0 := by simp [expectedBlockPosLogMismatch]

theorem expectedBlockPosLogMismatch_nonneg {R E : Type*} [Fintype R] [Fintype E]
    (a : ℝ) {P : Θ → R → E → ℝ} (hP : ∀ θ r e, 0 ≤ P θ r e) (p : Θ → R → E → ℝ) (θ θ' : Θ) :
    0 ≤ expectedBlockPosLogMismatch a P p θ θ' := by
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun e _ ↦
    mul_nonneg (hP θ r e) (posLogMismatch_nonneg a (p θ r) (p θ' r) e)

/-- Time-averaged expected positive log-posterior mismatch per symbol across `B` blocks of length
`n`: $D_{B,n}^+ = \frac{1}{Bn} \sum_{b=0}^{B-1}
\mathbb{E}[\Delta_{b,n}^+]$. -/
def avgExpectedPosLogMismatch (B n : ℕ) (expDelta : ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.range B, expDelta b) / ((B : ℝ) * (n : ℝ))
lemma avgExpectedPosLogMismatch_def (B n : ℕ) (expDelta : ℕ → ℝ) :
    avgExpectedPosLogMismatch B n expDelta =
      (∑ b ∈ Finset.range B, expDelta b) / ((B : ℝ) * (n : ℝ)) := by rfl

variable [SeminormedAddCommGroup Θ]

/-- **Posterior-sensitivity condition**:
$\frac{1}{n} \mathbb{E}_\theta[\log_a(p_{\theta,n} / p_{\theta',n})]^+ \le L_{\mathrm{post}}
\|\theta - \theta'\|$ for all $\theta, \theta' \in \Theta$. -/
def IsPosteriorSensitive {R E : Type*} [Fintype R] [Fintype E]
    (a : ℝ) (n : ℕ) (P p : Θ → R → E → ℝ) (L_post : ℝ) : Prop :=
  ∀ θ θ' : Θ, expectedBlockPosLogMismatch a P p θ θ' / (n : ℝ) ≤ L_post * ‖θ - θ'‖

/-- **Theorem 3, Part 1**: time-averaged parameter
tracking bound $\frac{1}{B} \sum_{b=1}^B \mathbb{E}\|\theta_b - \widehat{\theta}_b\| \le
\varepsilon_m + q V_B / B$. -/
theorem pilot_tracking_error_bound {B q : ℕ} (hB : 0 < B) (hq : 0 < q) (θ : ℕ → Θ)
    {errTrack errRefresh : ℕ → ℝ} {ε_m : ℝ}
    (htrack : ∀ b < B, errTrack b ≤
      errRefresh (latestRefresh q b) +
        ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖)
    (hest : ∀ t ∈ refreshBlockFinset B q, errRefresh t ≤ ε_m) :
    (∑ b ∈ Finset.range B, errTrack b) / (B : ℝ) ≤
      ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hsum : (∑ b ∈ Finset.range B, errTrack b) ≤
      (B : ℝ) * ε_m + (q : ℝ) * totalParamVariation B θ := calc
    (∑ b ∈ Finset.range B, errTrack b)
      ≤ ∑ b ∈ Finset.range B, (errRefresh (latestRefresh q b) +
          ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖) :=
        Finset.sum_le_sum fun b hb ↦ htrack b (Finset.mem_range.mp hb)
    _ = (∑ b ∈ Finset.range B, errRefresh (latestRefresh q b)) +
          ∑ b ∈ Finset.range B, ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖ :=
        Finset.sum_add_distrib
    _ ≤ (B : ℝ) * ε_m + (q : ℝ) * totalParamVariation B θ := by
        rw [show (B : ℝ) * ε_m = ∑ _b ∈ Finset.range B, ε_m by simp]
        exact add_le_add (Finset.sum_le_sum fun b hb ↦
          hest _ (mem_refreshBlockFinset_latestRefresh (Finset.mem_range.mp hb)))
          (sum_drift_from_latestRefresh_le B hq θ)
  calc (∑ b ∈ Finset.range B, errTrack b) / (B : ℝ)
    ≤ ((B : ℝ) * ε_m + (q : ℝ) * totalParamVariation B θ) / (B : ℝ) :=
        div_le_div_of_nonneg_right hsum hB_pos.le
    _ = ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ ε_m hB_pos.ne']

/-- **Theorem 3, Part 2**: time-averaged positive
log-posterior mismatch bound $D_{B,n}^+ \le L_{\mathrm{post}} (\varepsilon_m + q V_B / B)$. -/
theorem pilot_mismatch_bound {B n q : ℕ} (hB : 0 < B) (hq : 0 < q) (θ : ℕ → Θ)
    {errTrack errRefresh expDelta : ℕ → ℝ} {ε_m L_post : ℝ} (hL : 0 ≤ L_post)
    (htrack : ∀ b < B, errTrack b ≤
      errRefresh (latestRefresh q b) +
        ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖)
    (hest : ∀ t ∈ refreshBlockFinset B q, errRefresh t ≤ ε_m)
    (hsens : ∀ b < B, expDelta b / (n : ℝ) ≤ L_post * errTrack b) :
    avgExpectedPosLogMismatch B n expDelta ≤
      L_post * (ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ)) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [show avgExpectedPosLogMismatch B n expDelta =
      (∑ b ∈ Finset.range B, expDelta b / (n : ℝ)) / (B : ℝ) by
    rw [avgExpectedPosLogMismatch_def, mul_comm (B : ℝ) (n : ℝ), ← div_div, Finset.sum_div]]
  calc (∑ b ∈ Finset.range B, expDelta b / (n : ℝ)) / (B : ℝ)
    ≤ (∑ b ∈ Finset.range B, L_post * errTrack b) / (B : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun b hb ↦ hsens b (Finset.mem_range.mp hb)) hB_pos.le
    _ = L_post * ((∑ b ∈ Finset.range B, errTrack b) / (B : ℝ)) := by
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ L_post * (ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (pilot_tracking_error_bound hB hq θ htrack hest) hL

/-- **Theorem 3**: combined
periodic pilot refresh tracking and positive log-posterior mismatch bounds. -/
theorem pilot_tracking_and_mismatch_bound {B n q : ℕ} (hB : 0 < B) (hq : 0 < q)
    (θ : ℕ → Θ) {errTrack errRefresh expDelta : ℕ → ℝ} {ε_m L_post : ℝ} (hL : 0 ≤ L_post)
    (htrack : ∀ b < B, errTrack b ≤
      errRefresh (latestRefresh q b) +
        ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖)
    (hest : ∀ t ∈ refreshBlockFinset B q, errRefresh t ≤ ε_m)
    (hsens : ∀ b < B, expDelta b / (n : ℝ) ≤ L_post * errTrack b) :
    (∑ b ∈ Finset.range B, errTrack b) / (B : ℝ) ≤
        ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ) ∧
      avgExpectedPosLogMismatch B n expDelta ≤
        L_post * (ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ)) :=
  ⟨pilot_tracking_error_bound hB hq θ htrack hest,
    pilot_mismatch_bound hB hq θ hL htrack hest hsens⟩

private lemma integral_track_le_refresh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q b : ℕ) (θ : ℕ → Θ) (θ_tilde : ℕ → Ω → Θ)
    (hint_t : Integrable (fun ω ↦ ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖) μ)
    (hint_r : Integrable (fun ω ↦ ‖θ (latestRefresh q b) - θ_tilde (latestRefresh q b) ω‖) μ) :
    (∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ) ≤
      (∫ ω, ‖θ (latestRefresh q b) - θ_tilde (latestRefresh q b) ω‖ ∂μ) +
        ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖ := by
  let c : ℝ := ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖
  have hle : (∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ) ≤
      ∫ ω, (‖θ (latestRefresh q b) - θ_tilde (latestRefresh q b) ω‖ + c) ∂μ :=
    integral_mono hint_t (hint_r.add (integrable_const c))
      fun ω ↦ norm_sub_trackedEst_le q θ (fun t ↦ θ_tilde t ω) b
  rwa [integral_add hint_r (integrable_const c), integral_const, probReal_univ, one_smul] at hle

/-- Measure-theoretic / Bochner-integral formulation of Theorem 3 on a probability space
$(\Omega, \mu)$. -/
theorem integral_pilot_tracking_and_mismatch_bound {Ω R E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype R] [Fintype E]
    {B n q : ℕ} (hB : 0 < B) (hq : 0 < q)
    (θ : ℕ → Θ) (θ_tilde : ℕ → Ω → Θ) {a ε_m L_post : ℝ} (hL : 0 ≤ L_post)
    {P p : Θ → R → E → ℝ} (hsens : IsPosteriorSensitive a n P p L_post)
    (hint_track : ∀ b < B,
      Integrable (fun ω ↦ ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖) μ)
    (hint_refresh : ∀ t ∈ refreshBlockFinset B q,
      Integrable (fun ω ↦ ‖θ t - θ_tilde t ω‖) μ)
    (hint_delta : ∀ b < B, Integrable (fun ω ↦
      expectedBlockPosLogMismatch a P p (θ b) (trackedEst q (fun t ↦ θ_tilde t ω) b)) μ)
    (hest : ∀ t ∈ refreshBlockFinset B q, (∫ ω, ‖θ t - θ_tilde t ω‖ ∂μ) ≤ ε_m) :
    (∑ b ∈ Finset.range B,
        ∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ) / (B : ℝ) ≤
        ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ) ∧
      avgExpectedPosLogMismatch B n
        (fun b ↦ ∫ ω,
          expectedBlockPosLogMismatch a P p (θ b) (trackedEst q (fun t ↦ θ_tilde t ω) b) ∂μ) ≤
        L_post * (ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ)) := by
  have hsens_int : ∀ b < B,
      (∫ ω, expectedBlockPosLogMismatch a P p
        (θ b) (trackedEst q (fun t ↦ θ_tilde t ω) b) ∂μ) / (n : ℝ) ≤
        L_post * ∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ := fun b hb ↦ by
    have hle := integral_mono ((hint_delta b hb).div_const (n : ℝ))
      ((hint_track b hb).const_mul L_post)
      fun ω ↦ hsens (θ b) (trackedEst q (fun t ↦ θ_tilde t ω) b)
    rwa [integral_div, integral_const_mul] at hle
  exact pilot_tracking_and_mismatch_bound hB hq θ hL
    (fun b hb ↦ integral_track_le_refresh μ q b θ θ_tilde (hint_track b hb)
      (hint_refresh _ (mem_refreshBlockFinset_latestRefresh hb))) hest hsens_int

/-- **Theorem 3** via
conditional-on-parameter-path independence (`ProbabilityTheory.IndepFun`) and Fubini
integration over an arbitrary measurable observation space `D_obs`. -/
theorem pilot_tracking_and_mismatch_bound_of_indepFun
    {Ω D_obs : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace D_obs] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {B n q : ℕ} (hB : 0 < B) (hq : 0 < q) (Θ₀ : Set Θ)
    (θ : ℕ → Θ) (θ_tilde : ℕ → Ω → Θ) (D : ℕ → Ω → D_obs) (delta : ℕ → Θ → D_obs → ℝ)
    {ε_m L_post : ℝ} (hL : 0 ≤ L_post)
    (hθ_meas : ∀ t ∈ refreshBlockFinset B q, Measurable (θ_tilde t))
    (hΘ₀ : ∀ t ∈ refreshBlockFinset B q, ∀ ω, θ_tilde t ω ∈ Θ₀)
    (hD_meas : ∀ b < B, Measurable (D b))
    (hdelta_meas : ∀ b < B, Measurable (Function.uncurry (delta b)))
    (h_indep : ∀ b < B, ProbabilityTheory.IndepFun (θ_tilde (latestRefresh q b)) (D b) μ)
    (hint_refresh : ∀ t ∈ refreshBlockFinset B q, Integrable (fun ω ↦ ‖θ t - θ_tilde t ω‖) μ)
    (hint_delta : ∀ b < B,
      Integrable (fun ω ↦ delta b (θ_tilde (latestRefresh q b) ω) (D b ω)) μ)
    (hsens : ∀ b < B, ∀ θ' ∈ Θ₀,
      (∫ ω, delta b θ' (D b ω) ∂μ) / (n : ℝ) ≤ L_post * ‖θ b - θ'‖)
    (hest : ∀ t ∈ refreshBlockFinset B q, (∫ ω, ‖θ t - θ_tilde t ω‖ ∂μ) ≤ ε_m) :
    (∑ b ∈ Finset.range B,
        ∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ) / (B : ℝ) ≤
        ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ) ∧
      avgExpectedPosLogMismatch B n
        (fun b ↦ ∫ ω,
          delta b (trackedEst q (fun t ↦ θ_tilde t ω) b) (D b ω) ∂μ) ≤
        L_post * (ε_m + (q : ℝ) * totalParamVariation B θ / (B : ℝ)) := by
  have hint_track : ∀ b < B,
      Integrable (fun ω ↦ ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖) μ := fun b hb ↦ by
    have hb_ref := mem_refreshBlockFinset_latestRefresh (q := q) hb
    let c : ℝ := ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖
    have hmeas : Measurable (fun ω ↦ ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖) :=
      ((continuous_const.sub continuous_id).norm.measurable).comp (hθ_meas _ hb_ref)
    exact Integrable.mono' ((hint_refresh _ hb_ref).add (integrable_const c))
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_trackedEst_le q θ (fun t ↦ θ_tilde t ω) b)
  have htrack : ∀ b < B, (∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ) ≤
      (∫ ω, ‖θ (latestRefresh q b) - θ_tilde (latestRefresh q b) ω‖ ∂μ) +
        ∑ j ∈ Finset.Ico (latestRefresh q b) b, ‖θ (j + 1) - θ j‖ := fun b hb ↦
    integral_track_le_refresh μ q b θ θ_tilde (hint_track b hb)
      (hint_refresh _ (mem_refreshBlockFinset_latestRefresh hb))
  have hsens_int : ∀ b < B,
      (∫ ω, delta b (trackedEst q (fun t ↦ θ_tilde t ω) b) (D b ω) ∂μ) / (n : ℝ) ≤
        L_post * ∫ ω, ‖θ b - trackedEst q (fun t ↦ θ_tilde t ω) b‖ ∂μ := fun b hb ↦ by
    have hb_ref := mem_refreshBlockFinset_latestRefresh (q := q) hb
    let X := θ_tilde (latestRefresh q b); let Y := D b; let g := Function.uncurry (delta b)
    have hX : Measurable X := hθ_meas _ hb_ref; have hY : Measurable Y := hD_meas b hb
    have hg : Measurable g := hdelta_meas b hb
    have hZ : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
    have hprod_eq := (h_indep b hb).map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    have hint_prod : Integrable g ((μ.map X).prod (μ.map Y)) := hprod_eq ▸
      (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable hZ.aemeasurable).mpr
        (hint_delta b hb)
    have h_inner_eq : ∀ θ', ∫ d, g (θ', d) ∂(μ.map Y) = ∫ ω', delta b θ' (Y ω') ∂μ := fun θ' ↦
      integral_map hY.aemeasurable
        (hg.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
    have hint_left' := hint_prod.integral_prod_left.congr (Filter.Eventually.of_forall h_inner_eq)
    have hint_inner :=
      (integrable_map_measure hint_left'.aestronglyMeasurable hX.aemeasurable).mp hint_left'
    have h_fubini :
        ∫ ω, delta b (X ω) (Y ω) ∂μ = ∫ ω, (∫ ω', delta b (X ω) (Y ω') ∂μ) ∂μ := calc
      ∫ ω, delta b (X ω) (Y ω) ∂μ = ∫ z, g z ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map hZ.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable).symm
      _ = ∫ θ', (∫ d, g (θ', d) ∂(μ.map Y)) ∂(μ.map X) := by
        rw [hprod_eq, integral_prod g hint_prod]
      _ = ∫ θ', (∫ ω', delta b θ' (Y ω') ∂μ) ∂(μ.map X) :=
        integral_congr_ae (Filter.Eventually.of_forall h_inner_eq)
      _ = ∫ ω, (∫ ω', delta b (X ω) (Y ω') ∂μ) ∂μ :=
        integral_map hX.aemeasurable hint_left'.aestronglyMeasurable
    have hle := integral_mono (hint_inner.div_const (n : ℝ)) ((hint_track b hb).const_mul L_post)
      fun ω ↦ hsens b hb (X ω) (hΘ₀ _ hb_ref ω)
    dsimp only [Function.comp_def] at hle
    rw [integral_div, integral_const_mul, ← h_fubini] at hle; exact hle
  exact pilot_tracking_and_mismatch_bound hB hq θ hL htrack hest hsens_int

end PilotTrackingTheorem

/-! ### 4. Corollary 2: Refresh Optimization -/

section RefreshPeriodOptimization

/-- Continuous relaxation upper-bound proxy $f(q) = C_{\mathrm{est}} /
\sqrt{\phi n q} + q v$. -/
def trackingBoundProxy (C_est φ n v q : ℝ) : ℝ := C_est / Real.sqrt (φ * n * q) + q * v
lemma trackingBoundProxy_def (C_est φ n v q : ℝ) :
    trackingBoundProxy C_est φ n v q = C_est / Real.sqrt (φ * n * q) + q * v := by rfl

theorem tracking_rhs_le_trackingBoundProxy {ε_m C_est m φ n V_B B v q : ℝ}
    (hφ : 0 < φ) (hn : 0 < n) (hq : 0 < q) (hm : m = φ * n * q) (hv : v = V_B / B)
    (hε : ε_m ≤ C_est * m ^ (-(1 : ℝ) / 2)) :
    ε_m + q * V_B / B ≤ trackingBoundProxy C_est φ n v q := by
  have hm_pos : 0 < m := by rw [hm]; positivity
  have hrpow : m ^ (-(1 : ℝ) / 2) = (Real.sqrt m)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow]
  rw [trackingBoundProxy_def, ← hm, hv, mul_div_assoc]; rw [hrpow, ← div_eq_mul_inv] at hε; linarith

/-- Unique continuous minimizer $q^\star = (C_{\mathrm{est}} / (2 v \sqrt{\phi n}))^{2/3}$. -/
def optimalRefreshPeriod (C_est φ n v : ℝ) : ℝ :=
  (C_est / (2 * v * Real.sqrt (φ * n))) ^ ((2 : ℝ) / 3)
lemma optimalRefreshPeriod_def (C_est φ n v : ℝ) :
    optimalRefreshPeriod C_est φ n v =
      (C_est / (2 * v * Real.sqrt (φ * n))) ^ ((2 : ℝ) / 3) := by rfl

/-- Closed-form minimum value $f(q^\star) = 3 C_{\mathrm{est}}^{2/3} v^{1/3} /
(2^{2/3} (\phi n)^{1/3})$. -/
def optimalTrackingBoundValue (C_est φ n v : ℝ) : ℝ :=
  3 * C_est ^ ((2 : ℝ) / 3) * v ^ ((1 : ℝ) / 3) /
    ((2 : ℝ) ^ ((2 : ℝ) / 3) * (φ * n) ^ ((1 : ℝ) / 3))
lemma optimalTrackingBoundValue_def (C_est φ n v : ℝ) :
    optimalTrackingBoundValue C_est φ n v =
      3 * C_est ^ ((2 : ℝ) / 3) * v ^ ((1 : ℝ) / 3) /
        ((2 : ℝ) ^ ((2 : ℝ) / 3) * (φ * n) ^ ((1 : ℝ) / 3)) := by rfl

theorem optimalRefreshPeriod_pos {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    0 < optimalRefreshPeriod C_est φ n v := by
  exact Real.rpow_pos_of_pos (by positivity) _

private def optimalHalfPower (C_est φ n v : ℝ) : ℝ :=
  (C_est / (2 * v * Real.sqrt (φ * n))) ^ ((1 : ℝ) / 3)
private lemma optimalHalfPower_pos {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    0 < optimalHalfPower C_est φ n v := by exact Real.rpow_pos_of_pos (by positivity) _
private lemma optimalHalfPower_sq {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    optimalHalfPower C_est φ n v ^ 2 = optimalRefreshPeriod C_est φ n v := by
  have hu : 0 < C_est / (2 * v * Real.sqrt (φ * n)) := by positivity
  rw [optimalHalfPower, optimalRefreshPeriod_def, sq, ← Real.rpow_add hu]; norm_num
private lemma sqrt_optimalRefreshPeriod {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    Real.sqrt (optimalRefreshPeriod C_est φ n v) = optimalHalfPower C_est φ n v := by
  rw [← optimalHalfPower_sq hC hφ hn hv, Real.sqrt_sq (optimalHalfPower_pos hC hφ hn hv).le]
private lemma optimalHalfPower_cube {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    optimalHalfPower C_est φ n v ^ 3 = C_est / (2 * v * Real.sqrt (φ * n)) := by
  have hu : 0 < C_est / (2 * v * Real.sqrt (φ * n)) := by positivity
  rw [show optimalHalfPower C_est φ n v ^ 3 = optimalHalfPower C_est φ n v ^ 2 *
      optimalHalfPower C_est φ n v by ring, optimalHalfPower_sq hC hφ hn hv,
    optimalRefreshPeriod_def, optimalHalfPower, ← Real.rpow_add hu]; norm_num
private lemma coeff_eq_two_mul_optimalHalfPower_cube {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    C_est / Real.sqrt (φ * n) = 2 * v * optimalHalfPower C_est φ n v ^ 3 := by
  have hsqrt := Real.sqrt_pos.mpr (mul_pos hφ hn)
  rw [optimalHalfPower_cube hC hφ hn hv]
  field_simp
private lemma trackingBoundProxy_eq_in_sqrt {C_est φ n v q : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) (hq : 0 < q) :
    trackingBoundProxy C_est φ n v q =
      2 * v * optimalHalfPower C_est φ n v ^ 3 / Real.sqrt q + Real.sqrt q ^ 2 * v := by
  rw [trackingBoundProxy_def, Real.sqrt_mul (mul_pos hφ hn).le, ← div_div,
    coeff_eq_two_mul_optimalHalfPower_cube hC hφ hn hv, Real.sq_sqrt hq.le]

theorem trackingBoundProxy_optimalRefreshPeriod_eq_three_mul {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    trackingBoundProxy C_est φ n v (optimalRefreshPeriod C_est φ n v) =
      3 * v * optimalRefreshPeriod C_est φ n v := by
  have hqstar := optimalRefreshPeriod_pos hC hφ hn hv
  have hxstar := optimalHalfPower_pos hC hφ hn hv
  rw [trackingBoundProxy_eq_in_sqrt hC hφ hn hv hqstar,
    sqrt_optimalRefreshPeriod hC hφ hn hv, ← optimalHalfPower_sq hC hφ hn hv]; field_simp; ring

/-- **Closed-form minimum value $f(q^\star)$**: for `0 < C_est`, `0 < φ`,
`0 < n`, and `0 < v`, $f(q^\star) = 3 C_{\mathrm{est}}^{2/3} v^{1/3} / (2^{2/3} (\phi n)^{1/3})$. -/
theorem trackingBoundProxy_optimalRefreshPeriod {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) :
    trackingBoundProxy C_est φ n v (optimalRefreshPeriod C_est φ n v) =
      optimalTrackingBoundValue C_est φ n v := by
  rw [trackingBoundProxy_optimalRefreshPeriod_eq_three_mul hC hφ hn hv, optimalTrackingBoundValue]
  have hφn : 0 < φ * n := mul_pos hφ hn; have h2v : 0 < 2 * v := by positivity
  have hsqrt_rpow : Real.sqrt (φ * n) ^ ((2 : ℝ) / 3) = (φ * n) ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hφn.le]; norm_num
  have hv_split : v = v ^ ((1 : ℝ) / 3) * v ^ ((2 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one v,
      show (1 : ℝ) = (1 : ℝ) / 3 + (2 : ℝ) / 3 by norm_num, Real.rpow_add hv]
  have hv23_pos : 0 < v ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hv _
  rw [show optimalRefreshPeriod C_est φ n v = C_est ^ ((2 : ℝ) / 3) /
      ((2 : ℝ) ^ ((2 : ℝ) / 3) * v ^ ((2 : ℝ) / 3) * (φ * n) ^ ((1 : ℝ) / 3)) by
    rw [optimalRefreshPeriod_def, Real.div_rpow hC.le (by positivity),
      Real.mul_rpow h2v.le (Real.sqrt_nonneg _), Real.mul_rpow (by positivity) hv.le, hsqrt_rpow]]
  conv_lhs => enter [1, 2]; rw [hv_split]
  field_simp

private lemma trackingBoundProxy_sub_optimal_eq {C_est φ n v q : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) (hq : 0 < q) :
    trackingBoundProxy C_est φ n v q -
        trackingBoundProxy C_est φ n v (optimalRefreshPeriod C_est φ n v) =
      v * (Real.sqrt q - optimalHalfPower C_est φ n v) ^ 2 *
        (Real.sqrt q + 2 * optimalHalfPower C_est φ n v) / Real.sqrt q := by
  have hsqrt_q : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  rw [trackingBoundProxy_eq_in_sqrt hC hφ hn hv hq,
    trackingBoundProxy_optimalRefreshPeriod_eq_three_mul hC hφ hn hv,
    ← optimalHalfPower_sq hC hφ hn hv]; field_simp; ring

/-- **Global optimality of $q^\star$**:
$f(q^\star) \le f(q)$ for all $q > 0$. -/
theorem optimalRefreshPeriod_le_trackingBoundProxy {C_est φ n v q : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) (hq : 0 < q) :
    trackingBoundProxy C_est φ n v (optimalRefreshPeriod C_est φ n v) ≤
      trackingBoundProxy C_est φ n v q := by
  rw [← sub_nonneg, trackingBoundProxy_sub_optimal_eq hC hφ hn hv hq]
  have := optimalHalfPower_pos hC hφ hn hv; have := Real.sqrt_pos.mpr hq; positivity

/-- **Uniqueness of the continuous minimizer $q^\star$**: $f(q) = f(q^\star) \iff q = q^\star$
for $q > 0$. -/
theorem trackingBoundProxy_eq_optimal_iff {C_est φ n v q : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) (hq : 0 < q) :
    trackingBoundProxy C_est φ n v q =
        trackingBoundProxy C_est φ n v (optimalRefreshPeriod C_est φ n v) ↔
      q = optimalRefreshPeriod C_est φ n v := by
  refine ⟨fun heq ↦ ?_, fun hqeq ↦ by rw [hqeq]⟩
  have hsub := sub_eq_zero.mpr heq; rw [trackingBoundProxy_sub_optimal_eq hC hφ hn hv hq] at hsub
  have hxstar := optimalHalfPower_pos hC hφ hn hv; have hsqrt_q := Real.sqrt_pos.mpr hq
  have hpos_sum : 0 < Real.sqrt q + 2 * optimalHalfPower C_est φ n v := by positivity
  have hsq_zero : (Real.sqrt q - optimalHalfPower C_est φ n v) ^ 2 = 0 := by
    rcases mul_eq_zero.mp (div_eq_zero_iff.mp hsub |>.resolve_right hsqrt_q.ne') with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hv.ne'
    · exact False.elim (hpos_sum.ne' h2)
  rw [← Real.sq_sqrt hq.le, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero),
    optimalHalfPower_sq hC hφ hn hv]

theorem optimalRefreshPeriod_lt_trackingBoundProxy_of_ne {C_est φ n v q : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) (hq : 0 < q)
    (hne : q ≠ optimalRefreshPeriod C_est φ n v) :
    trackingBoundProxy C_est φ n v (optimalRefreshPeriod C_est φ n v) <
      trackingBoundProxy C_est φ n v q :=
  lt_of_le_of_ne (optimalRefreshPeriod_le_trackingBoundProxy hC hφ hn hv hq) fun heq ↦
    hne ((trackingBoundProxy_eq_optimal_iff hC hφ hn hv hq).mp heq.symm)

private lemma trackingBoundProxy_sub_trackingBoundProxy_eq {C_est φ n v q₁ q₂ : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    trackingBoundProxy C_est φ n v q₂ - trackingBoundProxy C_est φ n v q₁ =
      v * (Real.sqrt q₂ - Real.sqrt q₁) *
        (Real.sqrt q₁ * Real.sqrt q₂ * (Real.sqrt q₁ + Real.sqrt q₂) -
          2 * optimalHalfPower C_est φ n v ^ 3) / (Real.sqrt q₁ * Real.sqrt q₂) := by
  have hx₁ := Real.sqrt_pos.mpr hq₁; have hx₂ := Real.sqrt_pos.mpr hq₂
  rw [trackingBoundProxy_eq_in_sqrt hC hφ hn hv hq₂, trackingBoundProxy_eq_in_sqrt hC hφ hn hv hq₁]
  field_simp; ring

/-- **Strict decrease of $f(q)$ on $(0, q^\star]$**. -/
theorem trackingBoundProxy_strictAntiOn {C_est φ n v q₁ q₂ : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v)
    (hq₁ : 0 < q₁) (h12 : q₁ < q₂) (hq₂ : q₂ ≤ optimalRefreshPeriod C_est φ n v) :
    trackingBoundProxy C_est φ n v q₂ < trackingBoundProxy C_est φ n v q₁ := by
  have hq₂_pos := hq₁.trans h12
  have hx₁ := Real.sqrt_pos.mpr hq₁; have hx₂ := Real.sqrt_pos.mpr hq₂_pos
  have hx12 := Real.sqrt_lt_sqrt hq₁.le h12
  have hx₂_le : Real.sqrt q₂ ≤ optimalHalfPower C_est φ n v := by
    rw [← sqrt_optimalRefreshPeriod hC hφ hn hv]; exact Real.sqrt_le_sqrt hq₂
  have hmul1 : Real.sqrt q₁ * Real.sqrt q₂ < optimalHalfPower C_est φ n v ^ 2 := by nlinarith
  have hprod_lt : Real.sqrt q₁ * Real.sqrt q₂ * (Real.sqrt q₁ + Real.sqrt q₂) <
      2 * optimalHalfPower C_est φ n v ^ 3 := by nlinarith
  rw [← sub_lt_zero, trackingBoundProxy_sub_trackingBoundProxy_eq hC hφ hn hv hq₁ hq₂_pos]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hv (sub_pos.mpr hx12)) (sub_neg.mpr hprod_lt))
    (mul_pos hx₁ hx₂)

/-- **Strict increase of $f(q)$ on $[q^\star, \infty)$**. -/
theorem trackingBoundProxy_strictMonoOn {C_est φ n v q₁ q₂ : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v)
    (hq₁ : optimalRefreshPeriod C_est φ n v ≤ q₁) (h12 : q₁ < q₂) :
    trackingBoundProxy C_est φ n v q₁ < trackingBoundProxy C_est φ n v q₂ := by
  have hq₁_pos := (optimalRefreshPeriod_pos hC hφ hn hv).trans_le hq₁
  have hq₂_pos := hq₁_pos.trans h12
  have hx₁ := Real.sqrt_pos.mpr hq₁_pos; have hx₂ := Real.sqrt_pos.mpr hq₂_pos
  have hxstar := optimalHalfPower_pos hC hφ hn hv; have hx12 := Real.sqrt_lt_sqrt hq₁_pos.le h12
  have hx₁_ge : optimalHalfPower C_est φ n v ≤ Real.sqrt q₁ := by
    rw [← sqrt_optimalRefreshPeriod hC hφ hn hv]; exact Real.sqrt_le_sqrt hq₁
  have hmul1 : optimalHalfPower C_est φ n v ^ 2 < Real.sqrt q₁ * Real.sqrt q₂ := by nlinarith
  have hprod_gt : 2 * optimalHalfPower C_est φ n v ^ 3 <
      Real.sqrt q₁ * Real.sqrt q₂ * (Real.sqrt q₁ + Real.sqrt q₂) := by nlinarith
  rw [← sub_pos, trackingBoundProxy_sub_trackingBoundProxy_eq hC hφ hn hv hq₁_pos hq₂_pos]
  exact div_pos (mul_pos (mul_pos hv (sub_pos.mpr hx12)) (sub_pos.mpr hprod_gt)) (mul_pos hx₁ hx₂)

/-- **Integer-constrained / admissible-set nearest-neighbor comparison**. -/
theorem min_trackingBoundProxy_nearest_le {C_est φ n v q_L q_R q : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 < v)
    (hq : 0 < q) (hqL : q_L ≤ optimalRefreshPeriod C_est φ n v)
    (hqR : optimalRefreshPeriod C_est φ n v ≤ q_R)
    (hleft : q ≤ optimalRefreshPeriod C_est φ n v → q ≤ q_L)
    (hright : optimalRefreshPeriod C_est φ n v ≤ q → q_R ≤ q) :
    min (trackingBoundProxy C_est φ n v q_L) (trackingBoundProxy C_est φ n v q_R) ≤
      trackingBoundProxy C_est φ n v q := by
  rcases le_total q (optimalRefreshPeriod C_est φ n v) with hle | hge
  · refine (min_le_left _ _).trans ?_
    rcases eq_or_lt_of_le (hleft hle) with rfl | hlt
    · exact le_rfl
    · exact (trackingBoundProxy_strictAntiOn hC hφ hn hv hq hlt hqL).le
  · refine (min_le_right _ _).trans ?_
    rcases eq_or_lt_of_le (hright hge) with rfl | hlt
    · exact le_rfl
    · exact (trackingBoundProxy_strictMonoOn hC hφ hn hv hqR hlt).le

/-- **Zero-drift monotonicity**: when $v = 0$, $f(q)$ strictly decreases. -/
theorem trackingBoundProxy_zero_drift_strictAnti {C_est φ n q₁ q₂ : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hq₁ : 0 < q₁) (h12 : q₁ < q₂) :
    trackingBoundProxy C_est φ n 0 q₂ < trackingBoundProxy C_est φ n 0 q₁ := by
  simp only [trackingBoundProxy_def, mul_zero, add_zero]; have hφn : 0 < φ * n := mul_pos hφ hn
  exact div_lt_div_of_pos_left hC (Real.sqrt_pos.mpr (mul_pos hφn hq₁))
    (Real.sqrt_lt_sqrt (mul_pos hφn hq₁).le (mul_lt_mul_of_pos_left h12 hφn))

/-- **Complete finite admissible-set minimization**:
for any nonempty `Q_adm : Finset ℝ` of positive periods:
- if `0 < v`, either the largest element `≤ q⋆` or the smallest element `≥ q⋆` in `Q_adm`
  minimizes `trackingBoundProxy C_est φ n v` over `Q_adm`;
- if `v = 0`, `Q_adm.max' hQ` uniquely minimizes `trackingBoundProxy C_est φ n 0` over `Q_adm`. -/
theorem min_trackingBoundProxy_finset_nearest {C_est φ n : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n)
    {Q_adm : Finset ℝ} (hQ : Q_adm.Nonempty) (hQpos : ∀ q ∈ Q_adm, 0 < q) :
    (∀ v : ℝ, 0 < v →
      ∃ q ∈ Q_adm,
        (IsGreatest {r : ℝ | r ∈ Q_adm ∧ r ≤ optimalRefreshPeriod C_est φ n v} q ∨
          IsLeast {r : ℝ | r ∈ Q_adm ∧ optimalRefreshPeriod C_est φ n v ≤ r} q) ∧
        ∀ r ∈ Q_adm, trackingBoundProxy C_est φ n v q ≤ trackingBoundProxy C_est φ n v r) ∧
    (∀ r ∈ Q_adm,
      trackingBoundProxy C_est φ n 0 (Q_adm.max' hQ) ≤ trackingBoundProxy C_est φ n 0 r) ∧
    (∀ q ∈ Q_adm,
      (∀ r ∈ Q_adm, trackingBoundProxy C_est φ n 0 q ≤ trackingBoundProxy C_est φ n 0 r) ↔
        q = Q_adm.max' hQ) := by
  classical
  have hv0 : ∀ r ∈ Q_adm,
      trackingBoundProxy C_est φ n 0 (Q_adm.max' hQ) ≤ trackingBoundProxy C_est φ n 0 r := by
    intro r hr; rcases eq_or_lt_of_le (Finset.le_max' Q_adm r hr) with heq | hlt
    · rw [heq]
    · exact (trackingBoundProxy_zero_drift_strictAnti hC hφ hn (hQpos r hr) hlt).le
  refine ⟨fun v hv ↦ ?_, hv0, fun q hq_mem ↦ ⟨fun hmin ↦ ?_, fun hq_eq r hr ↦ hq_eq ▸ hv0 r hr⟩⟩
  · set qstar := optimalRefreshPeriod C_est φ n v
    let Q_L := Q_adm.filter (· ≤ qstar); let Q_R := Q_adm.filter (qstar ≤ ·)
    by_cases hL : Q_L.Nonempty <;> by_cases hR : Q_R.Nonempty
    · obtain ⟨hqL_mem, hqL_le⟩ := Finset.mem_filter.mp (Finset.max'_mem Q_L hL)
      obtain ⟨hqR_mem, hqR_ge⟩ := Finset.mem_filter.mp (Finset.min'_mem Q_R hR)
      have hGL : IsGreatest {r : ℝ | r ∈ Q_adm ∧ r ≤ qstar} (Q_L.max' hL) :=
        ⟨⟨hqL_mem, hqL_le⟩, fun r hr ↦ Finset.le_max' Q_L r (Finset.mem_filter.mpr hr)⟩
      have hLR : IsLeast {r : ℝ | r ∈ Q_adm ∧ qstar ≤ r} (Q_R.min' hR) :=
        ⟨⟨hqR_mem, hqR_ge⟩, fun r hr ↦ Finset.min'_le Q_R r (Finset.mem_filter.mpr hr)⟩
      have hnear : ∀ r ∈ Q_adm, min (trackingBoundProxy C_est φ n v (Q_L.max' hL))
          (trackingBoundProxy C_est φ n v (Q_R.min' hR)) ≤ trackingBoundProxy C_est φ n v r :=
        fun r hr ↦ min_trackingBoundProxy_nearest_le hC hφ hn hv (hQpos r hr) hqL_le hqR_ge
          (fun h ↦ Finset.le_max' Q_L r (Finset.mem_filter.mpr ⟨hr, h⟩))
          (fun h ↦ Finset.min'_le Q_R r (Finset.mem_filter.mpr ⟨hr, h⟩))
      rcases le_total (trackingBoundProxy C_est φ n v (Q_L.max' hL))
          (trackingBoundProxy C_est φ n v (Q_R.min' hR)) with hle | hge
      · exact ⟨_, hqL_mem, Or.inl hGL, fun r hr ↦ (min_eq_left hle) ▸ hnear r hr⟩
      · exact ⟨_, hqR_mem, Or.inr hLR, fun r hr ↦ (min_eq_right hge) ▸ hnear r hr⟩
    · obtain ⟨hqL_mem, hqL_le⟩ := Finset.mem_filter.mp (Finset.max'_mem Q_L hL)
      refine ⟨_, hqL_mem, Or.inl ⟨⟨hqL_mem, hqL_le⟩, fun r hr ↦
          Finset.le_max' Q_L r (Finset.mem_filter.mpr hr)⟩, fun r hr ↦ ?_⟩
      have hr_le : r ≤ qstar := by_contra fun h ↦ hR ⟨r, Finset.mem_filter.mpr ⟨hr, le_of_not_ge h⟩⟩
      rcases eq_or_lt_of_le (Finset.le_max' Q_L r (Finset.mem_filter.mpr ⟨hr, hr_le⟩)) with
          heq | hlt
      · rw [heq]
      · exact (trackingBoundProxy_strictAntiOn hC hφ hn hv (hQpos r hr) hlt hqL_le).le
    · obtain ⟨hqR_mem, hqR_ge⟩ := Finset.mem_filter.mp (Finset.min'_mem Q_R hR)
      refine ⟨_, hqR_mem, Or.inr ⟨⟨hqR_mem, hqR_ge⟩, fun r hr ↦
          Finset.min'_le Q_R r (Finset.mem_filter.mpr hr)⟩, fun r hr ↦ ?_⟩
      have hle_r : qstar ≤ r := by_contra fun h ↦ hL ⟨r, Finset.mem_filter.mpr ⟨hr, le_of_not_ge h⟩⟩
      rcases eq_or_lt_of_le (Finset.min'_le Q_R r (Finset.mem_filter.mpr ⟨hr, hle_r⟩)) with
          heq | hlt
      · rw [heq]
      · exact (trackingBoundProxy_strictMonoOn hC hφ hn hv hqR_ge hlt).le
    · exfalso; rcases hQ with ⟨r₀, hr₀⟩
      rcases le_total r₀ qstar with hle | hge
      · exact hL ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hle⟩⟩
      · exact hR ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hge⟩⟩
  · rcases eq_or_lt_of_le (Finset.le_max' Q_adm q hq_mem) with heq | hlt
    · exact heq
    · exact False.elim (not_le_of_gt (trackingBoundProxy_zero_drift_strictAnti hC hφ hn
        (hQpos q hq_mem) hlt) (hmin (Q_adm.max' hQ) (Finset.max'_mem Q_adm hQ)))

/-- Existence of a minimizer of `trackingBoundProxy` over any nonempty finite set of positive
periods for all drift variations `0 ≤ v`. -/
theorem exists_min_trackingBoundProxy_finset {C_est φ n v : ℝ}
    (hC : 0 < C_est) (hφ : 0 < φ) (hn : 0 < n) (hv : 0 ≤ v)
    {Q_adm : Finset ℝ} (hQ : Q_adm.Nonempty) (hQpos : ∀ q ∈ Q_adm, 0 < q) :
    ∃ q ∈ Q_adm, ∀ r ∈ Q_adm,
      trackingBoundProxy C_est φ n v q ≤ trackingBoundProxy C_est φ n v r := by
  have h := min_trackingBoundProxy_finset_nearest hC hφ hn hQ hQpos
  rcases hv.lt_or_eq with hv_pos | rfl
  · obtain ⟨q, hq_mem, _, hmin⟩ := h.1 v hv_pos; exact ⟨q, hq_mem, hmin⟩
  · exact ⟨Q_adm.max' hQ, Finset.max'_mem Q_adm hQ, h.2.1⟩

/-- Fraction of pilot symbols among total pilot ($m$) and data ($n q$) channel uses over a complete
$q$-block refresh interval. -/
def pilotSymbolFraction (m n q : ℝ) : ℝ := m / (m + n * q)
lemma pilotSymbolFraction_def (m n q : ℝ) :
    pilotSymbolFraction m n q = m / (m + n * q) := by rfl

/-- **Pilot symbol fraction identity**: when $m = \phi n q$ with
$n, q > 0$, the fraction of pilot symbols over a complete $q$-block refresh interval is
$\phi / (1 + \phi)$. -/
theorem pilotSymbolFraction_eq (φ : ℝ) {n q : ℝ} (hn : 0 < n) (hq : 0 < q) :
    pilotSymbolFraction (φ * n * q) n q = φ / (1 + φ) := by
  rw [pilotSymbolFraction_def]
  have hnq : n * q ≠ 0 := (mul_pos hn hq).ne'
  rw [show φ * n * q + n * q = (1 + φ) * (n * q) by ring,
    show φ * n * q = φ * (n * q) by ring, mul_div_mul_right φ (1 + φ) hnq]

end RefreshPeriodOptimization

/-! ### 5. Unconditional non-vacuity witness -/

section NonvacuityWitness

/-- Unconditional non-vacuity witness inhabiting Theorem 3
(`pilot_tracking_and_mismatch_bound_of_indepFun`) and Corollary 2 (`optimalRefreshPeriod`,
`trackingBoundProxy_optimalRefreshPeriod`, `optimalRefreshPeriod_le_trackingBoundProxy`) on a
concrete drifting path `θ b = (b : ℝ) / 2` (`V_B = 3 / 2 > 0`) and uniform probability space
`Bool × Bool`. -/
theorem pilotTracking_nonvacuity_witness :
    let θ : ℕ → ℝ := fun b ↦ (b : ℝ) / 2
    let p : PMF (Bool × Bool) :=
      PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ENNReal)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul]
        norm_num [ENNReal.mul_inv_cancel])
    let μ : Measure (Bool × Bool) := p.toMeasure
    let Θ₀ : Set ℝ := Set.Icc (-1 : ℝ) 3
    let θ_tilde : ℕ → Bool × Bool → ℝ :=
      fun t ω ↦ θ t + if ω.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let D : ℕ → Bool × Bool → Bool := fun _ ω ↦ ω.2
    let delta : ℕ → ℝ → Bool → ℝ :=
      fun b θ' d ↦ |θ b - θ'| * if d then (2 : ℝ) else 0
    totalParamVariation 4 θ = 3 / 2 ∧ IsProbabilityMeasure μ ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd μ ∧
      (∀ b < 4, ProbabilityTheory.IndepFun (θ_tilde (latestRefresh 2 b)) (D b) μ) ∧
      (∀ t ∈ refreshBlockFinset 4 2, ∀ ω, θ_tilde t ω ∈ Θ₀) ∧
      (∀ b < 4, ∀ θ' ∈ Θ₀, (∫ ω, delta b θ' (D b ω) ∂μ) / (1 : ℝ) ≤ 1 * ‖θ b - θ'‖) ∧
      (∀ t ∈ refreshBlockFinset 4 2, (∫ ω, ‖θ t - θ_tilde t ω‖ ∂μ) ≤ 1 / 2) ∧
      (∑ b ∈ Finset.range 4, ∫ ω, ‖θ b - trackedEst 2 (fun t ↦ θ_tilde t ω) b‖ ∂μ) / (4 : ℝ) ≤
        (1 / 2 : ℝ) + (2 : ℝ) * totalParamVariation 4 θ / (4 : ℝ) ∧
      avgExpectedPosLogMismatch 4 1
        (fun b ↦ ∫ ω, delta b (trackedEst 2 (fun t ↦ θ_tilde t ω) b) (D b ω) ∂μ) ≤
        1 * ((1 / 2 : ℝ) + (2 : ℝ) * totalParamVariation 4 θ / (4 : ℝ)) ∧
      trackingBoundProxy 1 (1 / 2) 1 (3 / 8) (optimalRefreshPeriod 1 (1 / 2) 1 (3 / 8)) =
        optimalTrackingBoundValue 1 (1 / 2) 1 (3 / 8) ∧
      trackingBoundProxy 1 (1 / 2) 1 (3 / 8) (optimalRefreshPeriod 1 (1 / 2) 1 (3 / 8)) ≤
        trackingBoundProxy 1 (1 / 2) 1 (3 / 8) 2 := by
  intro θ p μ Θ₀ θ_tilde D delta; classical
  have hVB : totalParamVariation 4 θ = 3 / 2 := by
    rw [totalParamVariation_def]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, θ, Real.norm_eq_abs]; norm_num
  have hprob : IsProbabilityMeasure μ := inferInstance
  have h4 : (4 : ENNReal) = 2 * 2 := by norm_num
  have h24 : (2 : ENNReal) * (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  have h4_eq : (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ := by
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hindep_fst_snd : ProbabilityTheory.IndepFun Prod.fst Prod.snd μ := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
    rw [PMF.toMeasure_ofFintype_apply _ _ ((hs.preimage measurable_fst).inter
        (ht.preimage measurable_snd)), PMF.toMeasure_ofFintype_apply _ _ (hs.preimage
        measurable_fst), PMF.toMeasure_ofFintype_apply _ _ (ht.preimage measurable_snd)]
    simp only [tsum_fintype, Fintype.sum_prod_type]
    have h_inter : (∑ a : Bool, ∑ b : Bool, (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t).indicator
          (fun _ : Bool × Bool ↦ (4 : ENNReal)⁻¹) (a, b)) = ∑ a : Bool, ∑ b : Bool,
          (if a ∈ s then (2 : ENNReal)⁻¹ else 0) * (if b ∈ t then (2 : ENNReal)⁻¹ else 0) :=
      Fintype.sum_congr _ _ fun a ↦ Fintype.sum_congr _ _ fun b ↦ by
        by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb, h4_eq]
    have h_fst : (∑ a : Bool, ∑ b : Bool, (Prod.fst ⁻¹' s).indicator
          (fun _ : Bool × Bool ↦ (4 : ENNReal)⁻¹) (a, b)) =
        ∑ a : Bool, if a ∈ s then (2 : ENNReal)⁻¹ else 0 :=
      Fintype.sum_congr _ _ fun a ↦ by by_cases ha : a ∈ s <;> simp [ha, ← two_mul, h24]
    have h_snd : (∑ a : Bool, ∑ b : Bool, (Prod.snd ⁻¹' t).indicator
          (fun _ : Bool × Bool ↦ (4 : ENNReal)⁻¹) (a, b)) =
        ∑ b : Bool, if b ∈ t then (2 : ENNReal)⁻¹ else 0 := by
      rw [Finset.sum_comm]
      exact Fintype.sum_congr _ _ fun b ↦ by by_cases hb : b ∈ t <;> simp [hb, ← two_mul, h24]
    rw [h_inter, h_fst, h_snd, ← Finset.sum_mul_sum]
  have hθ_b : ∀ t, Measurable fun a : Bool ↦ θ t + if a then (1 / 2 : ℝ) else -(1 / 2 : ℝ) :=
    fun _ ↦ measurable_from_top
  have hindep_all : ∀ b < 4, ProbabilityTheory.IndepFun (θ_tilde (latestRefresh 2 b)) (D b) μ :=
    fun b _ ↦ hindep_fst_snd.comp (hθ_b _) measurable_id
  have hΘ₀ : ∀ t ∈ refreshBlockFinset 4 2, ∀ ω, θ_tilde t ω ∈ Θ₀ := by
    intro t ht ω; rw [mem_refreshBlockFinset, isRefreshBlock_def] at ht
    rcases (by omega : t = 0 ∨ t = 2) with rfl | rfl <;> by_cases h1 : ω.1 <;>
      simp [θ_tilde, θ, Θ₀, h1] <;> norm_num
  have hp_toReal : ∀ ω : Bool × Bool, (p ω).toReal = (4 : ℝ)⁻¹ :=
    fun _ ↦ by simp [p, ENNReal.toReal_inv]
  have hsens : ∀ b < 4, ∀ θ' ∈ Θ₀, (∫ ω, delta b θ' (D b ω) ∂μ) / (1 : ℝ) ≤ 1 * ‖θ b - θ'‖ := by
    intro b _ θ' _; change (∫ ω, delta b θ' (D b ω) ∂p.toMeasure) / 1 ≤ _
    rw [PMF.integral_eq_sum]; simp only [hp_toReal, smul_eq_mul, Fintype.sum_prod_type,
      Fintype.sum_bool, D, delta, Real.norm_eq_abs]; norm_num; ring_nf; exact le_rfl
  have hest : ∀ t ∈ refreshBlockFinset 4 2, (∫ ω, ‖θ t - θ_tilde t ω‖ ∂μ) ≤ 1 / 2 := by
    intro t _; change ∫ ω, ‖θ t - θ_tilde t ω‖ ∂p.toMeasure ≤ _; rw [PMF.integral_eq_sum]
    simp only [hp_toReal, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool, θ_tilde,
      Real.norm_eq_abs]; norm_num
  have hdelta_meas : ∀ b < 4, Measurable (Function.uncurry (delta b)) := fun b _ ↦
    (continuous_const.sub continuous_fst).abs.measurable.mul
      ((measurable_from_top : Measurable fun d : Bool ↦ if d then (2 : ℝ) else 0).comp
        measurable_snd)
  have hthm3 := pilot_tracking_and_mismatch_bound_of_indepFun (n := 1) μ (by decide : 0 < 4)
    (by decide : 0 < 2) Θ₀ θ θ_tilde D delta (by norm_num : (0 : ℝ) ≤ 1)
    (fun t _ ↦ (hθ_b t).comp measurable_fst) hΘ₀ (fun _ _ ↦ measurable_snd)
    hdelta_meas hindep_all (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (by simpa using hsens) hest
  exact ⟨hVB, hprob, hindep_fst_snd, hindep_all, hΘ₀, hsens, hest, hthm3.1, hthm3.2,
    trackingBoundProxy_optimalRefreshPeriod (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    optimalRefreshPeriod_le_trackingBoundProxy (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end NonvacuityWitness

end Papers.arxiv_2608_22685

end
