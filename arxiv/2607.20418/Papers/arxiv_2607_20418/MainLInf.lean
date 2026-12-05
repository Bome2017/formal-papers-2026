module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Pure-DP Statistical Query
   Release at the Conjectured Square-Root Rate", arXiv:2607.20418,
   https://arxiv.org/abs/2607.20418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Papers.arxiv_2607_20418.PMWTranscript
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_20418.AnalyticTools
import Papers.arxiv_2607_20418.Envelope
import Papers.arxiv_2607_20418.MaureyBall

/-!
# Parameter regimes and main worst-coordinate rate theorem for `arXiv:2607.20418`

This module formalizes Section 8 (`sec:parameters`) and Theorem 1.1 (`thm:main`) of Jack
Fitzsimons, *Pure-DP Statistical Query Release at the Conjectured Square-Root Rate*
(`arXiv:2607.20418`):

* Explicit parameter selection `linfRounds`, `linfEta`, `linfGamma` (equations (8.1)–(8.7)) and
  verification of the base-error and envelope-growth conditions.
* Theorem 1.1 (`thm:main`): `pureDP_statistical_query_release_linf`, establishing a finite-support
  pure `ε`-differentially private mechanism achieving expected worst-coordinate error at most
  `129 e min {1, √(log(2T) log(2k) / (ε n))}` uniformly over all finite parameters.
* `pureDP_statistical_query_release_linf_nonvacuous`: a concrete non-degenerate intended-domain
  witness verifying joint satisfiability of the hypotheses of Theorem 1.1.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2607_20418

section ParameterRegimes

/-- Explicit PMW round count `J = ⌈98 log(2 T) / α²⌉` (equation (8.3)). -/
noncomputable def linfRounds (T : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil (98 * Real.log (2 * T) / α ^ 2)

/-- Explicit PMW selection parameter `η = 57 log(2 k) / α` (equation (8.3)). -/
noncomputable def linfEta (k : ℕ) (α : ℝ) : ℝ :=
  57 * Real.log (2 * k) / α

/-- Explicit PMW update parameter `γ = α / 7` (equation (8.3)). -/
noncomputable def linfGamma (α : ℝ) : ℝ :=
  α / 7

/-- Positive shifted-logarithm lower bound: `1 / 2 < log (2 m)` for `1 ≤ m`. -/
theorem half_lt_log_two_mul {m : ℕ} (hm : 1 ≤ m) : (1 / 2 : ℝ) < Real.log (2 * m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 := Real.log_two_gt_d9
  have hmono : Real.log 2 ≤ Real.log (2 * m) := Real.log_le_log two_pos (by linarith)
  linarith

/-- Shifted-logarithm comparison `log (m² + 1) ≤ 2 log (2 m)` for `1 ≤ m`. -/
theorem log_sq_add_one_le_two_mul_log_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m : ℝ) ^ 2 + 1) ≤ 2 * Real.log (2 * m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (m : ℝ) ^ 2 + 1 ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
  calc Real.log ((m : ℝ) ^ 2 + 1)
      ≤ Real.log ((2 * (m : ℝ)) ^ 2) := Real.log_le_log (by positivity) hsq
    _ = 2 * Real.log (2 * m) := by rw [Real.log_pow]; norm_num

/-- Shifted-logarithm comparison `log (4 k) ≤ 2 log (2 k)` for `1 ≤ k`. -/
theorem log_four_mul_le_two_mul_log_two_mul {k : ℕ} (hk : 1 ≤ k) :
    Real.log (4 * k) ≤ 2 * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : 4 * (k : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith
  calc Real.log (4 * k)
      ≤ Real.log ((2 * (k : ℝ)) ^ 2) := Real.log_le_log (by positivity) hsq
    _ = 2 * Real.log (2 * k) := by rw [Real.log_pow]; norm_num

/-- Round bounds `98 L_D / α² ≤ J ≤ 100 L_D / α²` and `1 ≤ J` (equation (8.4)). -/
theorem linfRounds_bounds {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ linfRounds T α ∧
      98 * Real.log (2 * T) / α ^ 2 ≤ (linfRounds T α : ℝ) ∧
      (linfRounds T α : ℝ) ≤ 100 * Real.log (2 * T) / α ^ 2 := by
  have hLD : (1 / 2 : ℝ) < Real.log (2 * T) := half_lt_log_two_mul hT
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hα2_le : α ^ 2 ≤ 1 := by nlinarith
  have hge : 98 * Real.log (2 * T) / α ^ 2 ≤ (linfRounds T α : ℝ) := Nat.le_ceil _
  have hpos_val : 1 < 98 * Real.log (2 * T) / α ^ 2 := by
    rw [one_lt_div hα2_pos]
    linarith
  have hJ1 : 1 ≤ linfRounds T α := by
    have : (1 : ℝ) < (linfRounds T α : ℝ) := lt_of_lt_of_le hpos_val hge
    exact_mod_cast this.le
  have hlt : (linfRounds T α : ℝ) < 98 * Real.log (2 * T) / α ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hone_lt : 1 < 2 * Real.log (2 * T) / α ^ 2 := by
    rw [one_lt_div hα2_pos]
    linarith
  have hle : (linfRounds T α : ℝ) ≤ 100 * Real.log (2 * T) / α ^ 2 := by
    have hsplit : 100 * Real.log (2 * T) / α ^ 2 =
        98 * Real.log (2 * T) / α ^ 2 + 2 * Real.log (2 * T) / α ^ 2 := by ring
    linarith
  exact ⟨hJ1, hge, hle⟩

/-- Base PMW error bound `α_0 ≤ (113 / 399) α` under the explicit parameters (equation (8.6)). -/
theorem linf_alpha0_le {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    pmwAlpha0 T k (linfRounds T α) (linfGamma α) (linfEta k α) ≤ 113 / 399 * α := by
  have hLD : (1 / 2 : ℝ) < Real.log (2 * T) := half_lt_log_two_mul hT
  have hLQ : (1 / 2 : ℝ) < Real.log (2 * k) := half_lt_log_two_mul hk
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨_, hJ_ge, _⟩ := linfRounds_bounds hT hα0 hα1
  have hlogT_le : Real.log T ≤ Real.log (2 * T) :=
    Real.log_le_log hT_pos (by linarith)
  have hterm1 : Real.log T / (linfGamma α * (linfRounds T α : ℝ)) ≤ α / 14 := by
    have hden : 14 * Real.log (2 * T) / α ≤ linfGamma α * (linfRounds T α : ℝ) := by
      rw [linfGamma]
      calc 14 * Real.log (2 * T) / α
          = (α / 7) * (98 * Real.log (2 * T) / α ^ 2) := by field_simp; ring
        _ ≤ (α / 7) * (linfRounds T α : ℝ) :=
            mul_le_mul_of_nonneg_left hJ_ge (by positivity)
    calc Real.log T / (linfGamma α * (linfRounds T α : ℝ))
        ≤ Real.log (2 * T) / (14 * Real.log (2 * T) / α) := by
          refine div_le_div₀ (by positivity) hlogT_le (by positivity) hden
      _ = α / 14 := by field_simp
  have hterm2 : linfGamma α / 2 = α / 14 := by
    rw [linfGamma]
    ring
  have hterm3 : 4 * Real.log (4 * k) / linfEta k α ≤ 8 / 57 * α := by
    have hlog4 := log_four_mul_le_two_mul_log_two_mul hk
    rw [linfEta]
    calc 4 * Real.log (4 * k) / (57 * Real.log (2 * k) / α)
        ≤ 4 * (2 * Real.log (2 * k)) / (57 * Real.log (2 * k) / α) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 8 / 57 * α := by field_simp; ring
  have hsum_le := pmwAlpha0_le_of_terms hterm1 hterm2.le hterm3
  linarith

/-- Envelope-growth check `κ ≤ ε² / (900 log(T² + 1))` under `34200 L_D L_Q ≤ ε n α²`
(equation (8.5)). -/
theorem linf_composition_check {T k n : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsample : 34200 * Real.log (2 * T) * Real.log (2 * k) ≤ ε * (n : ℝ) * α ^ 2) :
    pmwKappa (linfRounds T α) (linfEta k α) n ≤ ε ^ 2 / (900 * Real.log ((T : ℝ) ^ 2 + 1)) := by
  have hLD : (1 / 2 : ℝ) < Real.log (2 * T) := half_lt_log_two_mul hT
  have hLQ : (1 / 2 : ℝ) < Real.log (2 * k) := half_lt_log_two_mul hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL_pos : 0 < Real.log ((T : ℝ) ^ 2 + 1) := by
    refine Real.log_pos ?_
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hL_le : Real.log ((T : ℝ) ^ 2 + 1) ≤ 2 * Real.log (2 * T) :=
    log_sq_add_one_le_two_mul_log_two_mul hT
  obtain ⟨_, _, hJ_le⟩ := linfRounds_bounds hT hα0 hα1
  have hκ_le : pmwKappa (linfRounds T α) (linfEta k α) n ≤
      649800 * Real.log (2 * T) * Real.log (2 * k) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4) := by
    calc pmwKappa (linfRounds T α) (linfEta k α) n
        ≤ 2 * (100 * Real.log (2 * T) / α ^ 2) * (linfEta k α) ^ 2 / (n : ℝ) ^ 2 :=
          pmwKappa_le_of_rounds_le hJ_le
      _ = 649800 * Real.log (2 * T) * Real.log (2 * k) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4) := by
          rw [linfEta]
          field_simp
          ring
  rw [le_div_iff₀ (by positivity)]
  have hsq_sample : (34200 * Real.log (2 * T) * Real.log (2 * k)) ^ 2 ≤
      (ε * (n : ℝ) * α ^ 2) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hsample 2
  calc pmwKappa (linfRounds T α) (linfEta k α) n * (900 * Real.log ((T : ℝ) ^ 2 + 1))
      ≤ (649800 * Real.log (2 * T) * Real.log (2 * k) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4)) *
          (900 * (2 * Real.log (2 * T))) := by
        refine mul_le_mul hκ_le (by linarith) (by positivity) (by positivity)
    _ = (34200 * Real.log (2 * T) * Real.log (2 * k)) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4) := by
        field_simp
        ring
    _ ≤ (ε * (n : ℝ) * α ^ 2) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4) :=
        div_le_div_of_nonneg_right hsq_sample (by positivity)
    _ = ε ^ 2 := by
        field_simp

/-- Nontrivial-regime decoded PMW envelope mechanism (Sections 4 and 8). -/
noncomputable def pmwEnvelopeMechanism {D Q : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype Q] [Nonempty Q] {n : ℕ} (q : Q → D → ℝ) (ε α : ℝ) :
    (Fin n → D) → PMF (Q → ℝ) :=
  envelopeMechanism
    (fun y ↦ pmwTranscriptMass q (linfGamma α) (linfEta (Fintype.card Q) α) (datasetTarget q y)
      (J := linfRounds (Fintype.card D) α))
    (fun _ _ ↦ (pmwTranscriptMass_pos _ _ _ _ _).le)
    (fun _ ↦ sum_pmwTranscriptMass_eq_one _ _ _ _ _)
    ε
    (pmwAnswer q (linfGamma α))

/-- Explicit accuracy guarantee in the nontrivial regime `34200 L_D L_Q ≤ ε n α²`
(equation (8.7)). -/
theorem linf_nontrivial_utility_le {D Q : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype Q] [Nonempty Q] {n : ℕ} (hn : 1 ≤ n)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsample : 34200 * Real.log (2 * Fintype.card D) * Real.log (2 * Fintype.card Q) ≤
      ε * (n : ℝ) * α ^ 2)
    (x : Fin n → D) :
    (∑' y, (pmwEnvelopeMechanism q ε α x y).toReal * ‖y - queryAnswers q x‖) ≤
      (1 + 2 * Real.exp 1) * (113 / 399 * α) + 144 * Real.exp 1 / (ε * n) := by
  have hT : 1 ≤ Fintype.card D := Fintype.card_pos
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos
  obtain ⟨hJ1, _, _⟩ := linfRounds_bounds hT hα0 hα1
  have hγ_pos : 0 < linfGamma α := by rw [linfGamma]; positivity
  have hη_pos : 0 < linfEta (Fintype.card Q) α := by
    have hLQ := half_lt_log_two_mul hk
    rw [linfEta]
    positivity
  have hL_pos : 0 < Real.log ((Fintype.card D : ℝ) ^ 2 + 1) := by
    refine Real.log_pos ?_
    have hT1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hT
    nlinarith
  have hcond := linf_composition_check hT hk hn hε hα0 hα1 hsample
  have hα0_le := linf_alpha0_le hT hk hα0 hα1
  have hα0_nn := pmwAlpha0_nonneg (J := linfRounds (Fintype.card D) α) hT hk hγ_pos hη_pos
  have hbase : ∑ ω, pmwTranscriptMass q (linfGamma α) (linfEta (Fintype.card Q) α)
      (datasetTarget q x) (J := linfRounds (Fintype.card D) α) ω * pmwError q (linfGamma α) x ω ≤
      pmwAlpha0 (Fintype.card D) (Fintype.card Q) (linfRounds (Fintype.card D) α)
        (linfGamma α) (linfEta (Fintype.card Q) α) := by
    have h := pmw_surrogate_expect_le hn hJ1 hq hγ_pos hη_pos x
      (isAdmissibleTarget_datasetTarget q x)
    rw [finiteExpect_pmwTranscriptPMF, targetDist_self, mul_zero, zero_div, add_zero] at h
    exact h
  have hpush : (∑' y, (pmwEnvelopeMechanism q ε α x y).toReal * ‖y - queryAnswers q x‖) =
      finiteExpect
        (envelopePMF
          (fun y ↦ pmwTranscriptMass q (linfGamma α) (linfEta (Fintype.card Q) α)
            (datasetTarget q y) (J := linfRounds (Fintype.card D) α))
          (fun _ _ ↦ (pmwTranscriptMass_pos _ _ _ _ _).le)
          (fun _ ↦ sum_pmwTranscriptMass_eq_one _ _ _ _ _) ε x)
        (pmwError q (linfGamma α) x) := by
    rw [pmwEnvelopeMechanism, tsum_toReal_envelopeMechanism_mul]
    rfl
  rw [hpush]
  have hmain := envelopePMF_expect_le_of_ball_bound hn
    (baseMass := fun y ↦ pmwTranscriptMass q (linfGamma α) (linfEta (Fintype.card Q) α)
      (datasetTarget q y) (J := linfRounds (Fintype.card D) α))
    (fun _ _ ↦ (pmwTranscriptMass_pos _ _ _ _ _).le)
    (fun _ ↦ sum_pmwTranscriptMass_eq_one _ _ _ _ _)
    hε hL_pos hα0_nn (by norm_num : (0 : ℝ) ≤ 4) hcond x (pmwError_nonneg q (linfGamma α) x)
    hbase
    (fun R hR ↦ pmw_ball_loss_le hn hJ1 hR hq hγ_pos hη_pos x)
  have h144 : (36 * (4 : ℝ)) * Real.exp 1 / (ε * n) = 144 * Real.exp 1 / (ε * n) := by ring
  rw [h144] at hmain
  have h1e : 0 < 1 + 2 * Real.exp 1 := by positivity
  nlinarith

/-- **Theorem 1.1 (`thm:main`, all-regimes worst-coordinate rate)**: for every finite nonempty
universe `D`, finite nonempty query family `Q` with `q : Q → D → [-1, 1]`, database size `n ≥ 1`,
and privacy parameter `ε > 0`, there exists a finite-support pure `ε`-differentially private
mechanism `M : (Fin n → D) → PMF (Q → ℝ)` achieving expected `ℓ_∞` error at most
`129 e min {1, √(log(2 |D|) log(2 |Q|) / (ε n))}` on every database `x : Fin n → D`. -/
theorem pureDP_statistical_query_release_linf
    (D Q : Type*) [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]
    {n : ℕ} (hn : 1 ≤ n)
    (q : Q → D → ℝ) (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : (Fin n → D) → PMF (Q → ℝ),
      Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M ε 0 ∧
      (∀ x, (M x).support.Finite) ∧
      ∀ x : Fin n → D,
        (∑' y, (M x y).toReal * ‖y - queryAnswers q x‖) ≤
          129 * Real.exp 1 *
            min 1 (Real.sqrt (Real.log (2 * Fintype.card D) *
              Real.log (2 * Fintype.card Q) / (ε * n))) := by
  classical
  have hT : 1 ≤ Fintype.card D := Fintype.card_pos
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hLD : (1 / 2 : ℝ) < Real.log (2 * Fintype.card D) := half_lt_log_two_mul hT
  have hLQ : (1 / 2 : ℝ) < Real.log (2 * Fintype.card Q) := half_lt_log_two_mul hk
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  set τ : ℝ := Real.sqrt (Real.log (2 * Fintype.card D) *
    Real.log (2 * Fintype.card Q) / (ε * n))
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  by_cases hregime : 185 * τ ≤ 1
  · -- Nontrivial regime: run the decoded PMW envelope with α = 185 τ
    set α : ℝ := 185 * τ
    have hα0 : 0 < α := by positivity
    have hτ2 : τ ^ 2 = Real.log (2 * Fintype.card D) *
        Real.log (2 * Fintype.card Q) / (ε * n) := Real.sq_sqrt (by positivity)
    have hsample : 34200 * Real.log (2 * Fintype.card D) * Real.log (2 * Fintype.card Q) ≤
        ε * (n : ℝ) * α ^ 2 := by
      have hα2 : ε * (n : ℝ) * α ^ 2 =
          34225 * Real.log (2 * Fintype.card D) * Real.log (2 * Fintype.card Q) := by
        dsimp only [α]
        rw [mul_pow, hτ2]
        field_simp
        ring
      nlinarith
    refine ⟨pmwEnvelopeMechanism q ε α,
      envelopeMechanism_differentiallyPrivate _ _ _ hε.le _,
      fun x ↦ envelopeMechanism_finite_support _ _ _ _ _ x,
      fun x ↦ ?_⟩
    have hmin_eq : min 1 τ = τ := min_eq_right (by linarith)
    rw [hmin_eq]
    have hutil := linf_nontrivial_utility_le hn hq hε hα0 hregime hsample x
    have hlin : 1 / (ε * n) ≤ 4 / 185 * τ := by
      have hprod : (1 / 4 : ℝ) < Real.log (2 * Fintype.card D) *
          Real.log (2 * Fintype.card Q) := by nlinarith
      have h1 : 1 / (ε * n) = τ ^ 2 / (Real.log (2 * Fintype.card D) *
          Real.log (2 * Fintype.card Q)) := by
        rw [hτ2]
        field_simp
      rw [h1]
      have h2 : τ ^ 2 / (Real.log (2 * Fintype.card D) * Real.log (2 * Fintype.card Q)) ≤
          τ ^ 2 / (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg τ) (by norm_num) hprod.le
      nlinarith
    have hlin_scaled : 144 * Real.exp 1 / (ε * n) ≤ 576 / 185 * Real.exp 1 * τ := by
      have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 144 * Real.exp 1 by positivity)
      calc 144 * Real.exp 1 / (ε * n) = 144 * Real.exp 1 * (1 / (ε * n)) := by ring
        _ ≤ 144 * Real.exp 1 * (4 / 185 * τ) := hmul
        _ = 576 / 185 * Real.exp 1 * τ := by ring
    have hconst : (1 + 2 * Real.exp 1) * (113 / 399 * (185 * τ)) +
        576 / 185 * Real.exp 1 * τ ≤ 129 * Real.exp 1 * τ := by
      nlinarith
    linarith
  · -- Degenerate regime: 185 τ > 1, deterministic zero-output mechanism
    have hτ_gt : 1 < 185 * τ := lt_of_not_ge hregime
    refine ⟨fun _ ↦ PMF.pure (0 : Q → ℝ), ?_, ?_, fun x ↦ ?_⟩
    · refine Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun _ _ _ r ↦ ?_
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))
    · intro _
      rw [PMF.support_pure]
      exact Set.finite_singleton _
    · have hexp_zero : (∑' y : Q → ℝ, ((PMF.pure (0 : Q → ℝ)) y).toReal *
          ‖y - queryAnswers q x‖) = ‖queryAnswers q x‖ := by
        rw [tsum_eq_single (0 : Q → ℝ)]
        · simp
        · intro y hy
          simp [PMF.pure_apply, hy]
      rw [hexp_zero]
      have hnorm_le1 : ‖queryAnswers q x‖ ≤ 1 := by
        rw [pi_norm_eq_sup'_abs]
        exact Finset.sup'_le _ _ fun i _ ↦ abs_queryAnswers_le_one hn hq x i
      have hone_le : 1 ≤ 129 * Real.exp 1 * min 1 τ := by
        by_cases h1 : 1 ≤ τ
        · rw [min_eq_left h1, mul_one]
          nlinarith
        · rw [min_eq_right (le_of_not_ge h1)]
          nlinarith
      linarith

/-- Corollary of Theorem 1.1 stated explicitly with the supremum over `x ∈ D^n`
(equation (1.3)). -/
theorem pureDP_statistical_query_release_linf_sup
    (D Q : Type*) [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]
    {n : ℕ} (hn : 1 ≤ n)
    (q : Q → D → ℝ) (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : (Fin n → D) → PMF (Q → ℝ),
      Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M ε 0 ∧
      (∀ x, (M x).support.Finite) ∧
      (Finset.univ.sup' Finset.univ_nonempty
          fun x : Fin n → D ↦ ∑' y, (M x y).toReal * ‖y - queryAnswers q x‖) ≤
        129 * Real.exp 1 *
          min 1 (Real.sqrt (Real.log (2 * Fintype.card D) *
            Real.log (2 * Fintype.card Q) / (ε * n))) := by
  obtain ⟨M, hdp, hfin, hutil⟩ := pureDP_statistical_query_release_linf D Q hn q hq hε
  exact ⟨M, hdp, hfin, Finset.sup'_le _ _ fun x _ ↦ hutil x⟩

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability of the
hypotheses of Theorem 1.1 on a 2-element universe, 2 distinct nonconstant queries, `n = 2`,
and `ε = 1`. -/
theorem pureDP_statistical_query_release_linf_nonvacuous :
    ∃ M : (Fin 2 → Fin 2) → PMF (Fin 2 → ℝ),
      Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M 1 0 ∧
      (∀ x, (M x).support.Finite) ∧
      ∀ x : Fin 2 → Fin 2,
        (∑' y, (M x y).toReal *
          ‖y - queryAnswers (fun i d : Fin 2 ↦ if i = 0 then (if d = 0 then 1 else -1)
            else (if d = 0 then 1 / 2 else -1 / 2)) x‖) ≤
          129 * Real.exp 1 *
            min 1 (Real.sqrt (Real.log (2 * Fintype.card (Fin 2)) *
              Real.log (2 * Fintype.card (Fin 2)) / (1 * (2 : ℕ)))) := by
  refine pureDP_statistical_query_release_linf (Fin 2) (Fin 2) (n := 2) (by norm_num)
    (fun i d ↦ if i = 0 then (if d = 0 then 1 else -1)
      else (if d = 0 then 1 / 2 else -1 / 2)) ?_ zero_lt_one
  intro i d
  fin_cases i <;> fin_cases d <;> norm_num

end ParameterRegimes

end Papers.arxiv_2607_20418

end
