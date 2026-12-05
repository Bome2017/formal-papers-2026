module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2604_13588.ConverseStep
public import Papers.arxiv_2604_13588.Scaling

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Information-Theoretic Converse for Tandem Binary Erasure Channels

This module formalizes the asymptotic information-theoretic converse for communicating over a
heterogeneous tandem of independent binary erasure channels with global state information (GSI).
Building on the one-hop one-time-step mutual-information recurrence in `ConverseStep`, we establish
the recursive upper bound $g(i, n)$ on relay mutual information, its representation as the
cumulative distribution function of a sum of independent geometric random variables, its asymptotic
vanishing for rates exceeding $1 / \zeta$, the Fano binary-entropy lower bound and error-probability
convergence $P_e \to 1 / 2$, and the full chain of converse inequalities across local and GSI
policies and across constant, polynomial, and linear message-length scaling regimes.

## Main declarations

- `Papers.«arxiv-2604.13588».converseUpperBound`, `Papers.«arxiv-2604.13588».geomProductMeasure`,
  `Papers.«arxiv-2604.13588».mutualInfoBits_gsiObsPrefix_le_converseUpperBound`,
  `Papers.«arxiv-2604.13588».mutualInfoBits_rxPrefix_stateSucc_le_converseUpperBound`,
  `Papers.«arxiv-2604.13588».converseUpperBound_eq_geomSum_lt`,
  `Papers.«arxiv-2604.13588».tendsto_converseUpperBound_natCeil_zero`,
  `Papers.«arxiv-2604.13588».tendsto_converseUpperBound_intCeil_zero`,
  `Papers.«arxiv-2604.13588».exists_converseUpperBound`: recursive upper bound $g(i, n)$, its
  geometric-sum cumulative distribution identity, and asymptotic vanishing via Chebyshev's
  inequality under standard Lean axioms.
- `Papers.«arxiv-2604.13588».one_sub_converseUpperBound_le_binEntropyBits_gsiErrorProb`,
  `Papers.«arxiv-2604.13588».tendsto_binEntropyBits_gsiErrorProb_one`,
  `Papers.«arxiv-2604.13588».tendsto_gsiErrorProb_half`: Fano lower bound and asymptotic
  convergence of block error probability to $1 / 2$ for rates exceeding $1 / \zeta$.
- `Papers.«arxiv-2604.13588».infoVelocity_gsi_one_le_inv_zeta`,
  `Papers.«arxiv-2604.13588».infoVelocity_converse_hetero_gsi`: main converse upper bounds on
  information velocity across regimes with and without GSI.

## Source correspondence

Corresponds to `arXiv_v1/sec_converse.tex`
(`\label{lem: conv_convergence}`, `\label{eq: MI_bnd_by_g}`, `\label{eq: g_asymp}`,
`\label{eq: g_to_geosum}`, Fano asymptotic argument) and
`arXiv_v1/sec_results.tex` (`\label{thm: conv_hetero_fb}`) in
`arXiv:2604.13588v1`.
-/

public section

namespace Papers.arxiv_2604_13588

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Recursive Mutual-Information Upper Bound `g(i, n)` -/

/-- Recursive upper bound `g(i, n)` on the mutual information `I_2(M; Y_{i-1}[0..i+n-2], S^{i+n})`:
`g(i, 0) = 0`, `g(0, n + 1) = 1`, and
`g(i + 1, n + 1) = (1 - ε i) * g(i, n + 1) + ε i * g(i + 1, n)`. -/
def converseUpperBound (ε : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | i + 1, n + 1 =>
      (1 - ε i) * converseUpperBound ε i (n + 1) + ε i * converseUpperBound ε (i + 1) n

@[simp]
theorem converseUpperBound_zero_right (ε : ℕ → ℝ) (i : ℕ) :
    converseUpperBound ε i 0 = 0 := by
  cases i <;> rw [converseUpperBound]

@[simp]
theorem converseUpperBound_zero_left (ε : ℕ → ℝ) (n : ℕ) :
    converseUpperBound ε 0 (n + 1) = 1 := by
  rw [converseUpperBound]

@[simp]
theorem converseUpperBound_succ_succ (ε : ℕ → ℝ) (i n : ℕ) :
    converseUpperBound ε (i + 1) (n + 1) =
      (1 - ε i) * converseUpperBound ε i (n + 1) + ε i * converseUpperBound ε (i + 1) n := by
  rw [converseUpperBound]

/-- Unfolding equation for `converseUpperBound`. -/
theorem converseUpperBound_def (ε : ℕ → ℝ) (i n : ℕ) :
    converseUpperBound ε i n =
      match i, n with
      | _, 0 => 0
      | 0, _ + 1 => 1
      | i + 1, n + 1 =>
          (1 - ε i) * converseUpperBound ε i (n + 1) +
            ε i * converseUpperBound ε (i + 1) n := by
  cases i <;> cases n <;> simp

/-- Nonnegativity `0 ≤ converseUpperBound ε i n` when `0 ≤ ε ℓ ≤ 1` for `ℓ < i`. -/
theorem converseUpperBound_nonneg {ε : ℕ → ℝ} {i : ℕ}
    (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) (n : ℕ) :
    0 ≤ converseUpperBound ε i n := by
  induction i generalizing n with
  | zero => cases n <;> simp
  | succ i ih =>
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [converseUpperBound_succ_succ]
          have hi := hε i (Nat.lt_succ_self i)
          have h1 := ih (fun ℓ hℓ ↦ hε ℓ (Nat.lt_succ_of_lt hℓ)) (n + 1)
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi.2) h1) (mul_nonneg hi.1 ihn)

/-- Upper bound `converseUpperBound ε i n ≤ 1` when `0 ≤ ε ℓ ≤ 1` for `ℓ < i`. -/
theorem converseUpperBound_le_one {ε : ℕ → ℝ} {i : ℕ}
    (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) (n : ℕ) :
    converseUpperBound ε i n ≤ 1 := by
  induction i generalizing n with
  | zero => cases n <;> simp
  | succ i ih =>
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [converseUpperBound_succ_succ]
          have hi := hε i (Nat.lt_succ_self i)
          have h1 := ih (fun ℓ hℓ ↦ hε ℓ (Nat.lt_succ_of_lt hℓ)) (n + 1)
          nlinarith

/-- Monotonicity of `converseUpperBound ε i` in its second argument when `0 ≤ ε ℓ ≤ 1` for
`ℓ < i`. -/
theorem converseUpperBound_mono_right {ε : ℕ → ℝ} {i : ℕ}
    (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    converseUpperBound ε i n₁ ≤ converseUpperBound ε i n₂ := by
  induction i generalizing n₁ n₂ with
  | zero =>
      cases n₁ with
      | zero => cases n₂ <;> simp
      | succ n₁ =>
          cases n₂ with
          | zero => omega
          | succ n₂ => simp
  | succ i ih =>
      have hε' : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1 := fun ℓ hℓ ↦ hε ℓ (Nat.lt_succ_of_lt hℓ)
      have hi := hε i (Nat.lt_succ_self i)
      have hstep : ∀ m : ℕ, converseUpperBound ε (i + 1) m ≤
          converseUpperBound ε (i + 1) (m + 1) := by
        intro m
        induction m with
        | zero =>
            simp only [converseUpperBound_zero_right]
            exact converseUpperBound_nonneg hε 1
        | succ m _ =>
            rw [converseUpperBound_succ_succ, converseUpperBound_succ_succ]
            have hprev := ih hε' (Nat.le_succ (m + 1))
            nlinarith
      exact monotone_nat_of_le_succ hstep hn

private theorem gsiTx_indep_msg_of_lt {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (msg₁ msg₂ : Fin (2 ^ m)) (s : Fin k × Fin t → Bool) (i : Fin k) (n : Fin t)
    (hni : n.1 < i.1) :
    gsiTx pol (msg₁, s) i n = gsiTx pol (msg₂, s) i n := by
  obtain ⟨iVal, hi⟩ := i
  induction iVal generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero n.1 hni)
  | succ iVal ih =>
      have prevHi : iVal < k := Nat.lt_of_succ_lt hi
      rw [gsiTx_succ, gsiTx_succ]
      congr 1; ext r
      have hr : r.1 < iVal := Nat.lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp hni)
      rw [gsiRx_def, gsiRx_def]; dsimp only
      rw [ih ⟨r.1, Nat.lt_trans r.2 n.2⟩ prevHi hr]

private theorem mutualInfoBits_eq_zero_of_le_hop {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ε : ℕ → ℝ) (i : Fin k) (n mSt : ℕ) (hn : n ≤ t) (hmSt : mSt ≤ t) (hni : n ≤ i.1) :
    mutualInfoBits (tandemMsg m k t)
      (fun ω ↦ (gsiRxPrefix pol i n hn ω, linkStatePrefix mSt hmSt ω))
      (tandemMeasure m k t ε) = 0 := by
  let msg₀ : Fin (2 ^ m) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  let φ : (Fin k × Fin t → Bool) → (Fin n → BECOutput) × (Fin k × Fin mSt → Bool) :=
    fun s ↦ (gsiRxPrefix pol i n hn (msg₀, s), linkStatePrefix mSt hmSt (msg₀, s))
  have hcomp : (fun ω : TandemSampleSpace m k t ↦
      (gsiRxPrefix pol i n hn ω, linkStatePrefix mSt hmSt ω)) = φ ∘ Prod.snd := by
    funext ω
    refine Prod.ext (funext fun r ↦ ?_) (funext fun p ↦ ?_)
    · dsimp [φ]
      rw [gsiRxPrefix_apply, gsiRxPrefix_apply, gsiRx_def, gsiRx_def]; dsimp only
      have hlt : r.1 < i.1 := Nat.lt_of_lt_of_le r.2 hni
      rw [gsiTx_indep_msg_of_lt pol ω.1 msg₀ ω.2 i ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩ hlt]
    · dsimp [φ]; rw [linkStatePrefix_apply, linkStatePrefix_apply]
  have hmi_prod : InformationTheory.mutualInfoRV
      (Prod.fst : TandemSampleSpace m k t → Fin (2 ^ m))
      (Prod.snd : TandemSampleSpace m k t → (Fin k × Fin t → Bool))
      (tandemMeasure m k t ε) = 0 := by
    rw [InformationTheory.mutualInfoRV_def,
      show (fun ω : TandemSampleSpace m k t ↦ (ω.1, ω.2)) = id from rfl,
      Measure.map_id, tandemMeasure_eq_prod, InformationTheory.mutualInfo_prod]
  have hmsg_eq : tandemMsg m k t = id ∘ Prod.fst := by funext ω; simp
  have hle : InformationTheory.mutualInfoRV (tandemMsg m k t)
      (fun ω ↦ (gsiRxPrefix pol i n hn ω, linkStatePrefix mSt hmSt ω))
      (tandemMeasure m k t ε) ≤ 0 := by
    rw [hmsg_eq, hcomp, ← hmi_prod]
    exact InformationTheory.mutualInfoRV_comp_le (f := id) (g := φ)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      measurable_id Measurable.of_discrete
  have heq0 : InformationTheory.mutualInfoRV (tandemMsg m k t)
      (fun ω ↦ (gsiRxPrefix pol i n hn ω, linkStatePrefix mSt hmSt ω))
      (tandemMeasure m k t ε) = 0 := nonpos_iff_eq_zero.mp hle
  rw [mutualInfoBits_def, heq0]; simp

private theorem mutualInfoBits_gsiObsPrefix_eq_zero_of_le_hop {m k t : ℕ}
    (pol : GSIRelayPolicy m k t) (ε : ℕ → ℝ) (i : Fin k) (n : ℕ) (hn : n ≤ t)
    (hni : n ≤ i.1) :
    mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol i n hn) (tandemMeasure m k t ε) = 0 := by
  rw [show gsiObsPrefix pol i n hn =
    fun ω ↦ (gsiRxPrefix pol i n hn ω, linkStatePrefix n hn ω) from
    funext (gsiObsPrefix_def pol i n hn)]
  exact mutualInfoBits_eq_zero_of_le_hop pol ε i n n hn hn hni

private theorem mutualInfoBits_gsiObsPrefix_congr {m k t : ℕ}
    (pol : GSIRelayPolicy m k t) (ε : ℕ → ℝ) (i₁ i₂ : Fin k) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≤ t) (hn₂ : n₂ ≤ t) (hi : i₁.1 = i₂.1) (hn : n₁ = n₂) :
    mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol i₁ n₁ hn₁) (tandemMeasure m k t ε) =
      mutualInfoBits (tandemMsg m k t) (gsiObsPrefix pol i₂ n₂ hn₂) (tandemMeasure m k t ε) := by
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi' hn; rfl

private theorem mutualInfoBits_rxPrefix_state_congr {m k t : ℕ}
    (pol : GSIRelayPolicy m k t) (ε : ℕ → ℝ) {i₁ i₂ : Fin k} {n₁ n₂ m₁ m₂ : ℕ}
    (hn₁ : n₁ ≤ t) (hn₂ : n₂ ≤ t) (hm₁ : m₁ ≤ t) (hm₂ : m₂ ≤ t)
    (hi : i₁.1 = i₂.1) (hn : n₁ = n₂) (hm : m₁ = m₂) :
    mutualInfoBits (tandemMsg m k t)
        (fun ω ↦ (gsiRxPrefix pol i₁ n₁ hn₁ ω, linkStatePrefix m₁ hm₁ ω))
        (tandemMeasure m k t ε) =
      mutualInfoBits (tandemMsg m k t)
        (fun ω ↦ (gsiRxPrefix pol i₂ n₂ hn₂ ω, linkStatePrefix m₂ hm₂ ω))
        (tandemMeasure m k t ε) := by
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi' hn hm; rfl

private theorem mutualInfoBits_gsiObsPrefix_le_aux {k t : ℕ}
    (pol : GSIRelayPolicy 1 k t) (ε : ℕ → ℝ) (j : ℕ) (hj : j < k) (n : ℕ)
    (hn : j + n ≤ t) (hε : ∀ ℓ < j + 1, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) :
    mutualInfoBits (tandemMsg 1 k t) (gsiObsPrefix pol ⟨j, hj⟩ (j + n) hn)
      (tandemMeasure 1 k t ε) ≤ converseUpperBound ε (j + 1) n := by
  induction j generalizing n with
  | zero =>
      induction n with
      | zero =>
          rw [converseUpperBound_zero_right]
          exact (mutualInfoBits_gsiObsPrefix_eq_zero_of_le_hop pol ε ⟨0, hj⟩ 0 hn le_rfl).le
      | succ n ihn =>
          have hn1 : n + 1 ≤ t := by omega
          have hn0 : 0 + n ≤ t := by omega
          have hε0 := hε 0 Nat.zero_lt_one
          have hstep := mutualInfoBits_hop_zero_step_le hj pol ε n hn1 hε0
          have hprev := ihn hn0
          have hc1 := mutualInfoBits_gsiObsPrefix_congr pol ε ⟨0, hj⟩ ⟨0, hj⟩ hn hn1 rfl
            (Nat.zero_add (n + 1))
          have hc0 := mutualInfoBits_gsiObsPrefix_congr pol ε ⟨0, hj⟩ ⟨0, hj⟩
            (Nat.le_of_succ_le hn1) hn0 rfl (Nat.zero_add n).symm
          rw [hc1, converseUpperBound_succ_succ, converseUpperBound_zero_left]
          rw [hc0] at hstep
          nlinarith [hε0.1]
  | succ j ihj =>
      have hj_prev : j < k := Nat.lt_of_succ_lt hj
      have hε_prev : ∀ ℓ < j + 1, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1 :=
        fun ℓ hℓ ↦ hε ℓ (Nat.lt_succ_of_lt hℓ)
      induction n with
      | zero =>
          rw [converseUpperBound_zero_right]
          exact (mutualInfoBits_gsiObsPrefix_eq_zero_of_le_hop pol ε ⟨j + 1, hj⟩ (j + 1 + 0) hn
            (by simp)).le
      | succ n ihn =>
          let N := j + 1 + n
          have hN1 : N + 1 ≤ t := by dsimp [N]; omega
          have hN0 : N ≤ t := Nat.le_of_succ_le hN1
          have hεj := hε (j + 1) (Nat.lt_succ_self (j + 1))
          have hstep := mutualInfoBits_hop_succ_step_le pol ε j hj N hN1 hεj
          have hprev_hop : mutualInfoBits (tandemMsg 1 k t)
              (gsiObsPrefix pol ⟨j, hj_prev⟩ N hN0) (tandemMeasure 1 k t ε) ≤
              converseUpperBound ε (j + 1) (n + 1) := by
            have hn_prev : j + (n + 1) ≤ t := by dsimp [N] at hN0; omega
            rw [mutualInfoBits_gsiObsPrefix_congr pol ε ⟨j, hj_prev⟩ ⟨j, hj_prev⟩ hN0 hn_prev
              rfl (by dsimp [N]; omega)]
            exact ihj hj_prev (n + 1) hn_prev hε_prev
          have hprev_time : mutualInfoBits (tandemMsg 1 k t)
              (gsiObsPrefix pol ⟨j + 1, hj⟩ N hN0) (tandemMeasure 1 k t ε) ≤
              converseUpperBound ε (j + 2) n :=
            ihn hN0
          have hcurr := mutualInfoBits_gsiObsPrefix_congr pol ε ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ hn hN1
            rfl (by dsimp [N]; omega)
          rw [hcurr, converseUpperBound_succ_succ]
          nlinarith [hεj.1, hεj.2]

/-- Mutual-information upper bound `I_2(M; Y_{i-1}[0..i+n-2], S^{i+n-1}) ≤ g(i, n)` for a `1`-bit
message and every `1 ≤ i ≤ k` with `i + n - 1 ≤ t`. -/
theorem mutualInfoBits_gsiObsPrefix_le_converseUpperBound {k t : ℕ}
    (pol : GSIRelayPolicy 1 k t) (ε : ℕ → ℝ) {i n : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hn : i + n - 1 ≤ t) (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) :
    mutualInfoBits (tandemMsg 1 k t)
      (gsiObsPrefix pol ⟨i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hi1 Nat.zero_lt_one) hik⟩
        (i + n - 1) hn)
      (tandemMeasure 1 k t ε) ≤ converseUpperBound ε i n := by
  have hj_lt : i - 1 < k := Nat.lt_of_lt_of_le (Nat.sub_lt hi1 Nat.zero_lt_one) hik
  have hjn : (i - 1) + n ≤ t := by omega
  have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi1
  have hε' : ∀ ℓ < (i - 1) + 1, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1 := by rwa [hi_eq]
  rw [mutualInfoBits_gsiObsPrefix_congr pol ε ⟨i - 1, hj_lt⟩ ⟨i - 1, hj_lt⟩ hn hjn rfl
    (by omega)]
  exact (mutualInfoBits_gsiObsPrefix_le_aux pol ε (i - 1) hj_lt n hjn hε').trans_eq
    (by rw [hi_eq])

/-- Mutual-information upper bound `I_2(M; Y_{i-1}[0..i+n-2], S^{i+n}) ≤ g(i, n)` with network
state prefix `S^{i+n}` when `i + n ≤ t`. -/
theorem mutualInfoBits_rxPrefix_stateSucc_le_converseUpperBound {k t : ℕ}
    (pol : GSIRelayPolicy 1 k t) (ε : ℕ → ℝ) {i n : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hn1 : i + n ≤ t) (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) :
    mutualInfoBits (tandemMsg 1 k t)
      (fun ω ↦
        (gsiRxPrefix pol ⟨i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hi1 Nat.zero_lt_one) hik⟩
          (i + n - 1) (Nat.le_trans (Nat.sub_le (i + n) 1) hn1) ω,
         linkStatePrefix (i + n) hn1 ω))
      (tandemMeasure 1 k t ε) ≤ converseUpperBound ε i n := by
  let hop : Fin k := ⟨i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hi1 Nat.zero_lt_one) hik⟩
  let N := i + n - 1
  have hN1 : N + 1 ≤ t := by dsimp [N]; omega
  rw [mutualInfoBits_rxPrefix_state_congr pol ε
      (Nat.le_trans (Nat.sub_le (i + n) 1) hn1) (Nat.le_of_succ_le hN1) hn1 hN1
      rfl rfl (by dsimp [N]; omega),
    mutualInfoBits_rxPrefix_stateSucc_eq pol ε hop N hN1]
  exact mutualInfoBits_gsiObsPrefix_le_converseUpperBound pol ε hi1 hik (Nat.le_of_succ_le hN1) hε

/-- Destination observation mutual-information bound for any `0 < k` and any block length `t`:
`I_2(M; Y_{k-1}[0..t-1], S^t) ≤ g(k, t + 1 - k)`. -/
theorem mutualInfoBits_destObs_le_converseUpperBound {k t : ℕ} (hk : 0 < k)
    (pol : GSIRelayPolicy 1 k t) (ε : ℕ → ℝ) (hε : ∀ ℓ < k, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) :
    mutualInfoBits (tandemMsg 1 k t)
      (gsiObsPrefix pol ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ t le_rfl)
      (tandemMeasure 1 k t ε) ≤ converseUpperBound ε k (t + 1 - k) := by
  by_cases htk : t < k
  · have h0 : t + 1 - k = 0 := by omega
    rw [h0, converseUpperBound_zero_right]
    exact (mutualInfoBits_gsiObsPrefix_eq_zero_of_le_hop pol ε
      ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ t le_rfl (Nat.le_sub_one_of_lt htk)).le
  · push Not at htk
    have hn : k + (t + 1 - k) - 1 ≤ t := by omega
    let lastHop : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    rw [mutualInfoBits_gsiObsPrefix_congr pol ε lastHop lastHop le_rfl hn rfl (by omega)]
    exact mutualInfoBits_gsiObsPrefix_le_converseUpperBound pol ε hk le_rfl hn hε

/-! ### Geometric-Sum Representation and Chebyshev Asymptotic Vanishing -/

/-- Product measure of independent `0`-indexed geometric random variables with parameters
`1 - ε ℓ` for `ℓ ∈ Fin i`. -/
noncomputable def geomProductMeasure (ε : ℕ → ℝ) (i : ℕ) : Measure (Fin i → ℕ) :=
  Measure.pi fun ℓ : Fin i ↦
    ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε ℓ.1))

/-- Unfolding equation for `geomProductMeasure`. -/
theorem geomProductMeasure_def (ε : ℕ → ℝ) (i : ℕ) :
    geomProductMeasure ε i =
      Measure.pi fun ℓ : Fin i ↦
        ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε ℓ.1)) := by
  rfl

/-- `geomProductMeasure ε i` is a probability measure. -/
instance isProbabilityMeasure_geomProductMeasure (ε : ℕ → ℝ) (i : ℕ) :
    IsProbabilityMeasure (geomProductMeasure ε i) := by
  rw [geomProductMeasure_def]
  infer_instance

private theorem ennreal_tsum_eq_zero_add (g : ℕ → ℝ≥0∞) :
    (∑' x : ℕ, g x) = g 0 + ∑' x : ℕ, g (x + 1) := by
  rw [tsum_eq_add_tsum_ite (f := g) 0]
  congr 1
  have hsupp : Function.support (fun x : ℕ ↦ if x = 0 then (0 : ℝ≥0∞) else g x) ⊆
      Set.range Nat.succ := by
    intro x hx
    cases x with
    | zero => exact False.elim (hx rfl)
    | succ x => exact ⟨x, rfl⟩
  trans (∑' x : ℕ, if x = 0 then (0 : ℝ≥0∞) else g x)
  · exact tsum_congr fun x ↦ by split_ifs <;> rfl
  · exact (Nat.succ_injective.tsum_eq hsupp).symm.trans (tsum_congr fun x ↦ by simp)

/-- Cumulative distribution identity `g(i, n) = P(∑_{ℓ=0}^{i-1} ω_ℓ < n)` in terms of `0`-indexed
geometric failure counts for `(i, n) ≠ (0, 0)` and `0 ≤ ε ℓ < 1`. -/
theorem converseUpperBound_eq_geomFailures_lt {ε : ℕ → ℝ} {i n : ℕ}
    (hne : (i, n) ≠ (0, 0)) (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ < 1) :
    converseUpperBound ε i n =
      (geomProductMeasure ε i).real {ω : Fin i → ℕ | (∑ ℓ : Fin i, ω ℓ) < n} := by
  induction i generalizing n with
  | zero =>
      cases n with
      | zero => exact False.elim (hne rfl)
      | succ n =>
          have huniv : {ω : Fin 0 → ℕ | (∑ ℓ : Fin 0, ω ℓ) < n + 1} = Set.univ := by ext ω; simp
          rw [converseUpperBound_zero_left, huniv, measureReal_def, measure_univ,
            ENNReal.toReal_one]
  | succ i ih =>
      induction n with
      | zero => simp
      | succ n ihn =>
          have hε' : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ < 1 := fun ℓ hℓ ↦ hε ℓ (Nat.lt_succ_of_lt hℓ)
          have hi := hε i (Nat.lt_succ_self i)
          let p : unitInterval := clampUnitProb (1 - ε i)
          have hp_coe : (p : ℝ) = 1 - ε i :=
            clampUnitProb_coe_of_mem_Icc ⟨by linarith [hi.2], by linarith [hi.1]⟩
          have hp_ne : p ≠ 0 := by
            intro hp0
            have h0 : (p : ℝ) = 0 := congrArg Subtype.val hp0
            linarith [hp_coe, hi.2]
          let ν : Fin (i + 1) → Measure ℕ := fun ℓ ↦
            ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε ℓ.1))
          have hmp := measurePreserving_piFinSuccAbove ν (Fin.last i)
          have hsub_meas :
              (Measure.pi fun j : Fin i ↦ ν ((Fin.last i).succAbove j)) =
                geomProductMeasure ε i := by
            rw [geomProductMeasure_def]
            congr 1; ext j; simp [ν, Fin.succAbove_last]
          have hprod_eq : ∀ m : ℕ,
              geomProductMeasure ε (i + 1) {ω : Fin (i + 1) → ℕ | (∑ ℓ, ω ℓ) < m} =
                ((ProbabilityTheory.geometricMeasure p).prod (geomProductMeasure ε i))
                  {q : ℕ × (Fin i → ℕ) | q.1 + (∑ j : Fin i, q.2 j) < m} := by
            intro m
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ ℕ) (Fin.last i)
            have hpre : {ω : Fin (i + 1) → ℕ | (∑ ℓ, ω ℓ) < m} =
                e ⁻¹' {q : ℕ × (Fin i → ℕ) | q.1 + (∑ j : Fin i, q.2 j) < m} := by
              ext ω
              have he1 : (e ω).1 = ω (Fin.last i) := rfl
              have he2 : ∀ j : Fin i, (e ω).2 j = ω j.castSucc := fun j ↦ by
                change ω ((Fin.last i).succAbove j) = ω j.castSucc
                rw [Fin.succAbove_last]
              simp only [Set.mem_ofPred_eq, Set.mem_preimage, he1, he2]
              rw [Fin.sum_univ_castSucc, add_comm]
            rw [geomProductMeasure_def, hpre,
              hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, hsub_meas]
            rfl
          let f : ℕ → ℕ → ℝ≥0∞ := fun m x ↦
            geomProductMeasure ε i {w : Fin i → ℕ | x + (∑ j : Fin i, w j) < m}
          have hprod_tsum : ∀ m : ℕ,
              ((ProbabilityTheory.geometricMeasure p).prod (geomProductMeasure ε i))
                  {q : ℕ × (Fin i → ℕ) | q.1 + (∑ j : Fin i, q.2 j) < m} =
                ∑' x : ℕ, ProbabilityTheory.geometricMeasure p {x} * f m x := by
            intro m
            rw [Measure.prod_apply MeasurableSet.of_discrete]
            have hl := lintegral_countable' (μ := ProbabilityTheory.geometricMeasure p) (f m)
            simpa [f, mul_comm] using hl
          have hrec_enn :
              geomProductMeasure ε (i + 1) {ω : Fin (i + 1) → ℕ | (∑ ℓ, ω ℓ) < n + 1} =
                ENNReal.ofReal (1 - ε i) *
                    geomProductMeasure ε i {w : Fin i → ℕ | (∑ j, w j) < n + 1} +
                  ENNReal.ofReal (ε i) *
                    geomProductMeasure ε (i + 1) {ω : Fin (i + 1) → ℕ | (∑ ℓ, ω ℓ) < n} := by
            rw [hprod_eq (n + 1), hprod_tsum (n + 1), hprod_eq n, hprod_tsum n,
              ennreal_tsum_eq_zero_add]
            congr 1
            · rw [ProbabilityTheory.geometricMeasure_singleton hp_ne 0, pow_zero, one_mul, hp_coe]
              simp [f]
            · rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun x ↦ ?_
              have hf_eq : f (n + 1) (x + 1) = f n x := by
                dsimp [f]; congr 1; ext w; simp only [Set.mem_ofPred_eq]; omega
              rw [ProbabilityTheory.geometricMeasure_singleton hp_ne (x + 1),
                ProbabilityTheory.geometricMeasure_singleton hp_ne x,
                hp_coe, show 1 - (1 - ε i) = ε i by ring, pow_succ',
                mul_assoc (ε i) (ε i ^ x) (1 - ε i), ENNReal.ofReal_mul hi.1, mul_assoc, hf_eq]
          rw [converseUpperBound_succ_succ, ih (by simp) hε', ihn (by simp)]
          simp only [measureReal_def]
          rw [hrec_enn,
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by linarith [hi.2]), ENNReal.toReal_ofReal hi.1]

/-- Cumulative distribution representation `g(i, n) = P(∑_{ℓ=0}^{i-1} (ω_ℓ + 1) < i + n)` in terms
of `1`-indexed geometric random variables `G_ℓ = ω_ℓ + 1 ~ Geom(1 - ε_ℓ)` for `(i, n) ≠ (0, 0)`. -/
theorem converseUpperBound_eq_geomSum_lt {ε : ℕ → ℝ} {i n : ℕ}
    (hne : (i, n) ≠ (0, 0)) (hε : ∀ ℓ < i, 0 ≤ ε ℓ ∧ ε ℓ < 1) :
    converseUpperBound ε i n =
      (geomProductMeasure ε i).real
        {ω : Fin i → ℕ | (∑ ℓ : Fin i, (ω ℓ + 1)) < i + n} := by
  rw [converseUpperBound_eq_geomFailures_lt hne hε]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private theorem memLp_two_cast_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    MemLp (Nat.cast : ℕ → ℝ) 2 (ProbabilityTheory.geometricMeasure p) := by
  have hmap : MemLp id (2 : ℝ≥0)
      ((ProbabilityTheory.geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp]
    exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp hmap

private theorem integral_cast_geometricMeasure (p : unitInterval) :
    ∫ x : ℕ, (x : ℝ) ∂(ProbabilityTheory.geometricMeasure p) =
      (1 - (p : ℝ)) / (p : ℝ) := by
  have hmap := integral_map (μ := ProbabilityTheory.geometricMeasure p)
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    (aestronglyMeasurable_id (α := ℝ))
  exact hmap.symm.trans TauCeti.Probability.integral_id_map_cast_geometricMeasure

private theorem variance_cast_geometricMeasure (p : unitInterval) :
    variance (Nat.cast : ℕ → ℝ) (ProbabilityTheory.geometricMeasure p) =
      (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have h := TauCeti.Probability.variance_id_map_cast_geometricMeasure (p := p)
  rwa [variance_map aemeasurable_id
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable] at h

private theorem memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {g : ι → Ω → ℝ} (hg : ∀ j ∈ s, MemLp (g j) 2 μ) :
    MemLp (∑ j ∈ s, g j) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {μ : Measure Ω} {g : ι → Ω → ℝ} (hg : ∀ j ∈ s, Integrable (g j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ s, g j ω) μ ∧
      (∫ ω, (∑ j ∈ s, g j ω) ∂μ) = ∑ j ∈ s, ∫ ω, g j ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      obtain ⟨hint, heq⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
      have ha_int := hg a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, heq]⟩

private theorem intCeil_eq_natCeil {x : ℝ} (hx : 0 ≤ x) :
    Int.ceil x = (Nat.ceil x : ℤ) := by
  refine le_antisymm (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil x)) ?_
  have hnn : 0 ≤ Int.ceil x := Int.ceil_nonneg hx
  rw [← Int.toNat_of_nonneg hnn]
  exact Int.ofNat_le.mpr (Nat.ceil_le.mpr (by
    have hle : x ≤ (Int.ceil x : ℝ) := Int.le_ceil x
    rwa [← Int.toNat_of_nonneg hnn, Int.cast_natCast] at hle))

/-- Asymptotic vanishing `g(i, ⌈((1 - α) / α) i⌉₊ + 1) → 0` as `i → ∞` for `1 / ζ < α ≤ 1`. -/
theorem tendsto_converseUpperBound_natCeil_zero {ε : ℕ → ℝ} {ζ α : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hα_lo : 1 / ζ < α) (hα_hi : α ≤ 1) :
    Tendsto (fun i : ℕ ↦ converseUpperBound ε i (Nat.ceil (((1 - α) / α) * (i : ℝ)) + 1))
      atTop (𝓝 0) := by
  have hζ_pos : 0 < ζ := hε.pos
  have hα_pos : 0 < α := lt_trans (one_div_pos.mpr hζ_pos) hα_lo
  have hinv_lt : 1 / α < ζ := (one_div_lt hζ_pos hα_pos).mp hα_lo
  let δ : ℝ := (ζ - 1 / α) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨b, hb_lt, hb_le⟩ := hε.exists_bound
  have hb_pos : 0 < 1 - b := sub_pos.mpr hb_lt
  have hcesaro : ∀ᶠ i : ℕ in atTop,
      1 / α + (3 / 2) * δ < (1 / (i : ℝ)) * ∑ ℓ ∈ Finset.range i, 1 / (1 - ε ℓ) := by
    have hlt : 1 / α + (3 / 2) * δ < ζ := by dsimp [δ]; linarith
    exact hε.tendsto_cesaro.eventually (lt_mem_nhds hlt)
  have hi_large : ∀ᶠ i : ℕ in atTop, ⌈4 / δ⌉₊ + 1 ≤ i :=
    eventually_ge_atTop (⌈4 / δ⌉₊ + 1)
  let C : ℝ := 1 / ((1 - b) ^ 2 * δ ^ 2)
  have hC_tend : Tendsto (fun i : ℕ ↦ C * (1 / (i : ℝ))) atTop (𝓝 0) := by
    have hm := tendsto_const_nhds (x := C).mul tendsto_one_div_atTop_nhds_zero_nat
    rwa [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hC_tend ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun i _ ↦ ?_
    exact converseUpperBound_nonneg
      (fun ℓ _ ↦ ⟨(hε.pos_and_lt_one ℓ).1.le, (hε.pos_and_lt_one ℓ).2.le⟩) _
  · refine (hcesaro.and hi_large).mono fun i ⟨hces, hi_ge⟩ ↦ ?_
    have hi_pos_nat : 0 < i := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi_pos_nat
    let n_i : ℕ := Nat.ceil (((1 - α) / α) * (i : ℝ)) + 1
    rw [converseUpperBound_eq_geomFailures_lt (by simp)
      (fun ℓ _ ↦ ⟨(hε.pos_and_lt_one ℓ).1.le, (hε.pos_and_lt_one ℓ).2⟩)]
    let μ := geomProductMeasure ε i
    let X : Fin i → ℕ → ℝ := fun _ x ↦ (x : ℝ)
    let S : (Fin i → ℕ) → ℝ := ∑ ℓ : Fin i, fun ω : Fin i → ℕ ↦ (ω ℓ : ℝ)
    have hp_coe : ∀ ℓ : Fin i, (clampUnitProb (1 - ε ℓ.1) : ℝ) = 1 - ε ℓ.1 := by
      intro ℓ
      obtain ⟨h0, h1⟩ := hε.pos_and_lt_one ℓ.1
      exact clampUnitProb_coe_of_mem_Icc ⟨by linarith, by linarith⟩
    have hp_ne : ∀ ℓ : Fin i, clampUnitProb (1 - ε ℓ.1) ≠ 0 := by
      intro ℓ h0
      obtain ⟨_, h1⟩ := hε.pos_and_lt_one ℓ.1
      have hval : (clampUnitProb (1 - ε ℓ.1) : ℝ) = 0 := congrArg Subtype.val h0
      linarith [hp_coe ℓ]
    have hmemLp_coord : ∀ ℓ : Fin i,
        MemLp (X ℓ) 2 (ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε ℓ.1))) :=
      fun ℓ ↦ memLp_two_cast_geometricMeasure (hp_ne ℓ)
    have hmemLp_sum : MemLp S 2 μ := by
      dsimp [μ]; rw [geomProductMeasure_def]
      exact memLp_finset_sum_fun Finset.univ fun ℓ _ ↦
        (hmemLp_coord ℓ).comp_measurePreserving (measurePreserving_eval _ ℓ)
    have hmean : μ[S] = (∑ ℓ ∈ Finset.range i, 1 / (1 - ε ℓ)) - (i : ℝ) := by
      have hint_sum : μ[S] = ∑ ℓ : Fin i, ∫ ω : Fin i → ℕ, (ω ℓ : ℝ) ∂μ := by
        dsimp [S, μ]; rw [geomProductMeasure_def, Finset.sum_fn]
        exact (integrable_and_integral_finset_sum Finset.univ fun ℓ _ ↦
          ((hmemLp_coord ℓ).comp_measurePreserving (measurePreserving_eval _ ℓ)).integrable
            one_le_two).2
      rw [hint_sum]
      have hcoord_int : ∀ ℓ : Fin i,
          (∫ ω : Fin i → ℕ, (ω ℓ : ℝ) ∂μ) = 1 / (1 - ε ℓ.1) - 1 := by
        intro ℓ
        have hmp := measurePreserving_eval
          (fun j : Fin i ↦ ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε j.1))) ℓ
        have hmap_int := integral_map
          (μ := Measure.pi fun j : Fin i ↦
            ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε j.1)))
          (measurable_pi_apply ℓ).aemeasurable
          (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
        dsimp [μ]
        rw [geomProductMeasure_def, ← hmap_int, hmp.map_eq, integral_cast_geometricMeasure,
          hp_coe ℓ]
        obtain ⟨_, h1⟩ := hε.pos_and_lt_one ℓ.1
        have hne1 : 1 - ε ℓ.1 ≠ 0 := sub_ne_zero.mpr h1.ne'
        field_simp [hne1]
      simp_rw [hcoord_int]
      rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun m ↦ 1 / (1 - ε m)) i]
      simp
    have hvar_le : variance S μ ≤ (i : ℝ) / (1 - b) ^ 2 := by
      have hvar_eq : variance S μ = ∑ ℓ : Fin i,
          variance (X ℓ) (ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε ℓ.1))) := by
        dsimp [S, μ]
        rw [geomProductMeasure_def]
        exact variance_sum_pi hmemLp_coord
      rw [hvar_eq]
      calc (∑ ℓ : Fin i,
            variance (X ℓ) (ProbabilityTheory.geometricMeasure (clampUnitProb (1 - ε ℓ.1))))
          ≤ ∑ _ℓ : Fin i, 1 / (1 - b) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            rw [variance_cast_geometricMeasure, hp_coe ℓ]
            obtain ⟨h0, h1⟩ := hε.pos_and_lt_one ℓ.1
            have hnum : 1 - (1 - ε ℓ.1) ≤ 1 := by linarith
            have hden_le : (1 - b) ^ 2 ≤ (1 - ε ℓ.1) ^ 2 :=
              pow_le_pow_left₀ hb_pos.le (by linarith [hb_le ℓ.1]) 2
            calc (1 - (1 - ε ℓ.1)) / (1 - ε ℓ.1) ^ 2
                ≤ 1 / (1 - ε ℓ.1) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
              _ ≤ 1 / (1 - b) ^ 2 :=
                  div_le_div_of_nonneg_left zero_le_one (pow_pos hb_pos 2) hden_le
        _ = (i : ℝ) / (1 - b) ^ 2 := by
            simp [div_eq_mul_inv]
    have hnonneg_arg : 0 ≤ ((1 - α) / α) * (i : ℝ) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hα_hi) hα_pos.le) hi_pos.le
    have hn_le : (n_i : ℝ) ≤ (i : ℝ) / α - (i : ℝ) + 2 := by
      dsimp [n_i]
      push_cast
      have hceil := (Nat.ceil_lt_add_one hnonneg_arg).le
      have halg : ((1 - α) / α) * (i : ℝ) = (i : ℝ) / α - (i : ℝ) := by
        field_simp [hα_pos.ne']
      linarith
    have hsum_gt : (i : ℝ) / α + (3 / 2) * (δ * (i : ℝ)) <
        ∑ ℓ ∈ Finset.range i, 1 / (1 - ε ℓ) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hi_pos] at hces
      have hexp : (1 / α + (3 / 2) * δ) * (i : ℝ) =
          (i : ℝ) / α + (3 / 2) * (δ * (i : ℝ)) := by ring
      linarith
    have h4_le : 4 / δ ≤ (i : ℝ) := by
      calc 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (i : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hi_ge)
    have hδi_ge : 2 ≤ (1 / 2) * (δ * (i : ℝ)) := by
      rw [div_le_iff₀ hδ_pos] at h4_le
      linarith
    have hgap : δ * (i : ℝ) ≤ μ[S] - (n_i : ℝ) := by
      rw [hmean]
      linarith
    have hsub_ev : {ω : Fin i → ℕ | (∑ ℓ : Fin i, ω ℓ) < n_i} ⊆
        {ω : Fin i → ℕ | δ * (i : ℝ) ≤ |S ω - μ[S]|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hSω : S ω < (n_i : ℝ) := by
        dsimp [S]
        rw [Finset.sum_apply]
        exact_mod_cast hω
      have hdiff : δ * (i : ℝ) ≤ μ[S] - S ω := by linarith
      exact hdiff.trans (le_abs_self (μ[S] - S ω) |>.trans_eq (abs_sub_comm _ _))
    have hcheb_enn := meas_ge_le_variance_div_sq hmemLp_sum (mul_pos hδ_pos hi_pos)
    have hcheb : μ.real {ω | δ * (i : ℝ) ≤ |S ω - μ[S]|} ≤
        variance S μ / (δ * (i : ℝ)) ^ 2 := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans ?_
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S μ) (sq_nonneg _))]
    calc μ.real {ω : Fin i → ℕ | (∑ ℓ : Fin i, ω ℓ) < n_i}
        ≤ μ.real {ω | δ * (i : ℝ) ≤ |S ω - μ[S]|} := measureReal_mono hsub_ev
      _ ≤ variance S μ / (δ * (i : ℝ)) ^ 2 := hcheb
      _ ≤ ((i : ℝ) / (1 - b) ^ 2) / (δ * (i : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
      _ = C * (1 / (i : ℝ)) := by
          dsimp [C]
          field_simp [hb_pos.ne', hδ_pos.ne', hi_pos.ne']

/-- Asymptotic vanishing `g(i, (⌈((1 - α) / α) i⌉ + 1).toNat) → 0` as `i → ∞` for every
`α > 1 / ζ`. -/
theorem tendsto_converseUpperBound_intCeil_zero {ε : ℕ → ℝ} {ζ α : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hα : 1 / ζ < α) :
    Tendsto (fun i : ℕ ↦
        converseUpperBound ε i (Int.ceil (((1 - α) / α) * (i : ℝ)) + 1).toNat)
      atTop (𝓝 0) := by
  by_cases hα1 : α ≤ 1
  · have hα_pos : 0 < α := lt_trans (one_div_pos.mpr hε.pos) hα
    refine (tendsto_converseUpperBound_natCeil_zero hε hα hα1).congr fun i ↦ ?_
    have hnn : 0 ≤ ((1 - α) / α) * (i : ℝ) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hα1) hα_pos.le) (Nat.cast_nonneg i)
    rw [intCeil_eq_natCeil hnn]; norm_cast
  · push Not at hα1
    have hα_pos : 0 < α := by linarith
    have hdiff_pos : 0 < α - 1 := sub_pos.mpr hα1
    refine tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop (⌈α / (α - 1)⌉₊ + 1)).mono fun i hi ↦ ?_
    have hi_gt : α / (α - 1) < (i : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hi)
    have hlt_neg : ((1 - α) / α) * (i : ℝ) ≤ -1 := by
      rw [div_lt_iff₀ hdiff_pos] at hi_gt
      rw [div_mul_eq_mul_div, div_le_iff₀ hα_pos]; linarith
    have hceil_le : Int.ceil (((1 - α) / α) * (i : ℝ)) + 1 ≤ 0 := by
      have hc : Int.ceil (((1 - α) / α) * (i : ℝ)) ≤ -1 :=
        Int.ceil_le.mpr (by simpa using hlt_neg)
      omega
    dsimp only
    rw [Int.toNat_of_nonpos hceil_le, converseUpperBound_zero_right]

/-- Packaged existential form of the relay mutual-information upper bound and its asymptotic
vanishing above `1 / ζ`. -/
theorem exists_converseUpperBound {ε : ℕ → ℝ} {ζ : ℝ} (hε : AssumptionErasureProb ε ζ) :
    ∃ g : ℕ → ℕ → ℝ,
      (∀ (k t i n : ℕ) (pol : GSIRelayPolicy 1 k t) (hi1 : 1 ≤ i) (hik : i ≤ k)
        (hn1 : i + n ≤ t),
        mutualInfoBits (tandemMsg 1 k t)
          (fun ω ↦
            (gsiRxPrefix pol
              ⟨i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hi1 Nat.zero_lt_one) hik⟩
              (i + n - 1) (Nat.le_trans (Nat.sub_le (i + n) 1) hn1) ω,
             linkStatePrefix (i + n) hn1 ω))
          (tandemMeasure 1 k t ε) ≤ g i n) ∧
      (∀ α > 1 / ζ,
        Tendsto (fun i : ℕ ↦ g i (Int.ceil (((1 - α) / α) * (i : ℝ)) + 1).toNat)
          atTop (𝓝 0)) := by
  refine ⟨converseUpperBound ε, ?_, fun α hα ↦ tendsto_converseUpperBound_intCeil_zero hε hα⟩
  intro k t i n pol hi1 hik hn1
  exact mutualInfoBits_rxPrefix_stateSucc_le_converseUpperBound pol ε hi1 hik hn1
    (fun ℓ _ ↦ ⟨(hε.pos_and_lt_one ℓ).1.le, (hε.pos_and_lt_one ℓ).2.le⟩)

/-! ### Fano Error-Probability Asymptotics (`Pe → 1 / 2`) and Main Converse -/

/-- Pointwise Fano lower bound at the destination:
`1 - g(k, t + 1 - k) ≤ h_2(gsiErrorProb 1 k t hk ε pol)`. -/
theorem one_sub_converseUpperBound_le_binEntropyBits_gsiErrorProb {k t : ℕ} (hk : 0 < k)
    (ε : ℕ → ℝ) (hε : ∀ ℓ < k, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) (pol : GSIRelayPolicy 1 k t) :
    1 - converseUpperBound ε k (t + 1 - k) ≤
      binEntropyBits (gsiErrorProb 1 k t hk ε pol) := by
  let P := tandemMeasure 1 k t ε
  let hop : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let V := gsiObsPrefix pol hop t le_rfl
  let gHat : ((Fin t → BECOutput) × (Fin k × Fin t → Bool)) → Fin (2 ^ 1) :=
    fun obs ↦ pol.decode obs.1 obs.2
  have hdec : ∀ ω : TandemSampleSpace 1 k t, gHat (V ω) = gsiDecode pol hk ω := by
    intro ω; dsimp [V, gHat]; rw [gsiObsPrefix_def, gsiDecode_def]
    congr 1
    · funext n; exact gsiRxPrefix_apply pol hop t le_rfl ω n
    · funext p; exact linkStatePrefix_apply t le_rfl ω p
  have hcard : Fintype.card (Fin (2 ^ 1)) = 2 := by simp
  have hM : AEMeasurable (tandemMsg 1 k t) P := Measurable.of_discrete.aemeasurable
  have hV : AEMeasurable V P := Measurable.of_discrete.aemeasurable
  have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_of_card_two hcard
    hM hV (gHat := gHat) Measurable.of_discrete
  have herr_eq : P.real {ω | gHat (V ω) ≠ tandemMsg 1 k t ω} = gsiErrorProb 1 k t hk ε pol := by
    rw [gsiErrorProb_def]; congr 1; ext ω; simp [hdec ω]
  rw [herr_eq] at hfano
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfano_bits : condEntropyBits (tandemMsg 1 k t) V P ≤
      binEntropyBits (gsiErrorProb 1 k t hk ε pol) := by
    rw [condEntropyBits_def, binEntropyBits_def]
    exact div_le_div_of_nonneg_right hfano hlog2.le
  have hmi := mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hM hV
  rw [shannonEntropyBits_tandemMsg_one k t ε] at hmi
  have hub := mutualInfoBits_destObs_le_converseUpperBound hk pol ε hε
  linarith

private theorem natCeil_div_add_one_sub_eq_intCeil_toNat {α : ℝ} (hα : 0 < α) (i : ℕ) :
    Nat.ceil ((i : ℝ) / α) + 1 - i =
      (Int.ceil (((1 - α) / α) * (i : ℝ)) + 1).toNat := by
  have hdiv_nn : 0 ≤ (i : ℝ) / α := div_nonneg (Nat.cast_nonneg i) hα.le
  have hrewrite : ((1 - α) / α) * (i : ℝ) = (i : ℝ) / α - (i : ℝ) := by field_simp [hα.ne']
  have hiceil : Int.ceil ((i : ℝ) / α) = (Nat.ceil ((i : ℝ) / α) : ℤ) :=
    intCeil_eq_natCeil hdiv_nn
  rw [hrewrite, show (i : ℝ) / α - (i : ℝ) = (i : ℝ) / α - ((i : ℤ) : ℝ) by simp,
    Int.ceil_sub_intCast, hiceil]
  omega

private theorem exists_binEntropyBits_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ η < 1, ∀ p : ℝ, η < binEntropyBits p → |p - 1 / 2| < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (Metric.ball (1 / 2 : ℝ) δ)ᶜ
  have hK_comp : IsCompact K := isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl
  have hcont : Continuous binEntropyBits := continuous_binEntropyBits
  by_cases hK : K.Nonempty
  · obtain ⟨x₀, hx₀K, hmax⟩ := hK_comp.exists_isMaxOn hK hcont.continuousOn
    have hx₀_ne : x₀ ≠ 2⁻¹ := fun heq ↦ hx₀K.2 (by rw [heq, one_div]; exact Metric.mem_ball_self hδ)
    have hlt_one : binEntropyBits x₀ < 1 := by
      rw [binEntropyBits_def, div_lt_one hlog2, Real.binEntropy_lt_log_two]; exact hx₀_ne
    refine ⟨max 0 (binEntropyBits x₀), max_lt zero_lt_one hlt_one, fun p hp ↦ ?_⟩
    have hb : 0 < Real.binEntropy p := by
      have hbp : 0 < binEntropyBits p := lt_of_le_of_lt (le_max_left _ _) hp
      rwa [binEntropyBits_def, div_pos_iff_of_pos_right hlog2] at hbp
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by by_contra hp0; push Not at hp0; linarith [Real.binEntropy_neg_of_neg hp0],
       by by_contra hp1; push Not at hp1; linarith [Real.binEntropy_neg_of_one_lt hp1]⟩
    by_contra hball
    have hpK : p ∈ K := ⟨hp_Icc, fun hm ↦ hball (by simpa [Real.dist_eq] using hm)⟩
    have hle : binEntropyBits p ≤ binEntropyBits x₀ := hmax hpK
    linarith [lt_of_le_of_lt (le_max_right _ _) hp]
  · refine ⟨0, zero_lt_one, fun p hp ↦ ?_⟩
    rw [binEntropyBits_def, div_pos_iff_of_pos_right hlog2] at hp
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by by_contra hp0; push Not at hp0; linarith [Real.binEntropy_neg_of_neg hp0],
       by by_contra hp1; push Not at hp1; linarith [Real.binEntropy_neg_of_one_lt hp1]⟩
    by_contra hball
    exact hK ⟨p, hp_Icc, fun hm ↦ hball (by simpa [Real.dist_eq] using hm)⟩

private theorem tendsto_half_of_tendsto_binEntropyBits_one {p : ℕ → ℝ}
    (hbin : Tendsto (fun n ↦ binEntropyBits (p n)) atTop (𝓝 1)) :
    Tendsto p atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη1, hgap⟩ := exists_binEntropyBits_gap hδ
  refine (hbin.eventually (lt_mem_nhds hη1)).mono fun n hn ↦ ?_
  simpa [Real.dist_eq] using hgap (p n) hn

/-- Asymptotic convergence `h_2(gsiErrorProb) → 1` for any sequence of `1`-bit GSI policies at
block length `⌈(k + 1) / α⌉₊` with `α > 1 / ζ`. -/
theorem tendsto_binEntropyBits_gsiErrorProb_one {ε : ℕ → ℝ} {ζ α : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hα : 1 / ζ < α)
    (pol : (k : ℕ) → GSIRelayPolicy 1 (k + 1) (Nat.ceil (((k + 1 : ℕ) : ℝ) / α))) :
    Tendsto (fun k : ℕ ↦
        binEntropyBits
          (gsiErrorProb 1 (k + 1) (Nat.ceil (((k + 1 : ℕ) : ℝ) / α))
            (Nat.succ_pos k) ε (pol k)))
      atTop (𝓝 1) := by
  have hα_pos : 0 < α := lt_trans (one_div_pos.mpr hε.pos) hα
  have hg : Tendsto (fun k : ℕ ↦
      1 - converseUpperBound ε (k + 1)
        (Nat.ceil (((k + 1 : ℕ) : ℝ) / α) + 1 - (k + 1))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun k : ℕ ↦
        converseUpperBound ε (k + 1)
          (Int.ceil (((1 - α) / α) * ((k + 1 : ℕ) : ℝ)) + 1).toNat) atTop (𝓝 0) :=
      (tendsto_converseUpperBound_intCeil_zero hε hα).comp (tendsto_add_atTop_nat 1)
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hsub
    rw [sub_zero] at h1
    refine h1.congr fun k ↦ ?_
    rw [natCeil_div_add_one_sub_eq_intCeil_toNat hα_pos (k + 1)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds (fun k ↦ ?_)
    (fun k ↦ binEntropyBits_le_one _)
  exact one_sub_converseUpperBound_le_binEntropyBits_gsiErrorProb (Nat.succ_pos k) ε
    (fun ℓ _ ↦ ⟨(hε.pos_and_lt_one ℓ).1.le, (hε.pos_and_lt_one ℓ).2.le⟩) (pol k)

/-- Asymptotic convergence `gsiErrorProb → 1 / 2` for any sequence of `1`-bit GSI policies at
block length `⌈(k + 1) / α⌉₊` with `α > 1 / ζ`. -/
theorem tendsto_gsiErrorProb_half {ε : ℕ → ℝ} {ζ α : ℝ}
    (hε : AssumptionErasureProb ε ζ) (hα : 1 / ζ < α)
    (pol : (k : ℕ) → GSIRelayPolicy 1 (k + 1) (Nat.ceil (((k + 1 : ℕ) : ℝ) / α))) :
    Tendsto (fun k : ℕ ↦
        gsiErrorProb 1 (k + 1) (Nat.ceil (((k + 1 : ℕ) : ℝ) / α))
          (Nat.succ_pos k) ε (pol k))
      atTop (𝓝 (1 / 2)) :=
  tendsto_half_of_tendsto_binEntropyBits_one
    (tendsto_binEntropyBits_gsiErrorProb_one hε hα pol)

/-- Sharp `1`-bit GSI information-velocity converse bound `v^{\mathrm{gsi}}_1 ≤ 1 / ζ`. -/
theorem infoVelocity_gsi_one_le_inv_zeta {ε ξ : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ)
    (hξ_pos : ∀ᶠ (k : ℕ) in Filter.atTop, 0 < ξ k)
    (hξ_lim : Filter.Tendsto ξ Filter.atTop (𝓝 0)) :
    infoVelocity true (fun _ ↦ 1) ε ξ ≤ 1 / ζ := by
  refine infoVelocity_le_of_eventually_le true (fun _ ↦ 1) ε ξ fun w hw ↦ ?_
  have hw_pos : 0 < w := lt_trans (one_div_pos.mpr hε.pos) hw
  obtain ⟨η, hη1, hgap⟩ := exists_binEntropyBits_gap (by norm_num : (0 : ℝ) < 1 / 4)
  have hg_zero := tendsto_converseUpperBound_intCeil_zero hε hw
  have hg_small : ∀ᶠ k : ℕ in atTop,
      converseUpperBound ε k (Nat.ceil ((k : ℝ) / w) + 1 - k) < 1 - η := by
    refine (hg_zero.eventually (gt_mem_nhds (sub_pos.mpr hη1))).mono fun k hk ↦ ?_
    rwa [natCeil_div_add_one_sub_eq_intCeil_toNat hw_pos k]
  have hξ_qtr : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 4 :=
    (hξ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ hk ↦ hk.le
  refine (((hξ_pos.and hξ_qtr).and hg_small).and (eventually_ge_atTop 1)).mono
    fun k ⟨⟨⟨hk_pos, hk_qtr⟩, hk_g⟩, _⟩ hk ↦ ?_
  let t_k : ℕ := Nat.ceil ((k : ℝ) / w)
  have hne :
      {t : ℕ | ∃ pol : GSIRelayPolicy 1 k t, gsiErrorProb 1 k t hk ε pol < ξ k}.Nonempty := by
    obtain ⟨t, lpol, hp⟩ := localMinDelay_nonempty le_rfl hk
      (fun i _ ↦ (hε.pos_and_lt_one i).2) hk_pos
    rw [localErrorProb_def] at hp
    exact ⟨t, lpol.toGSIRelayPolicy, hp⟩
  have htk_le : t_k ≤ minDelay true 1 k hk ε (ξ k) := by
    rw [minDelay_true_eq]
    refine le_csInf hne fun t ⟨pol, hpol⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    have hsub_le : t + 1 - k ≤ t_k + 1 - k := by omega
    have hε_Icc : ∀ ℓ < k, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1 :=
      fun ℓ _ ↦ ⟨(hε.pos_and_lt_one ℓ).1.le, (hε.pos_and_lt_one ℓ).2.le⟩
    have hg_mono := converseUpperBound_mono_right hε_Icc hsub_le
    have hfano := one_sub_converseUpperBound_le_binEntropyBits_gsiErrorProb hk ε hε_Icc pol
    have herr_close := hgap _ (by linarith)
    rw [abs_lt] at herr_close
    linarith
  have hkw_pos : 0 < (k : ℝ) / w := div_pos (by exact_mod_cast hk) hw_pos
  have htk_real : (k : ℝ) / w ≤ (minDelay true 1 k hk ε (ξ k) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast htk_le)
  have hd_pos : 0 < (minDelay true 1 k hk ε (ξ k) : ℝ) := lt_of_lt_of_le hkw_pos htk_real
  rw [div_le_iff₀ hd_pos]
  rw [div_le_iff₀ hw_pos] at htk_real
  linarith

/-- Information-theoretic converse across local and GSI policies and across constant (`1`, `m`),
polynomial (`ρ ∈ (0, 1)`), and linear (`α > 0`) message-length scaling regimes. -/
theorem infoVelocity_converse_hetero_gsi {ε ξ : ℕ → ℝ} {ζ α ρ : ℝ} {m : ℕ}
    {m_poly m_lin : ℕ → ℕ}
    (hε : AssumptionErasureProb ε ζ)
    (hα : 0 < α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hm : 1 ≤ m)
    (hm_poly : IsPolyMsgScaling m_poly ρ)
    (hm_lin : IsLinearMsgScaling m_lin α)
    (hξ_pos : ∀ᶠ (k : ℕ) in Filter.atTop, 0 < ξ k)
    (hξ_lim : Filter.Tendsto ξ Filter.atTop (𝓝 0)) :
    (infoVelocity false (fun _ ↦ 1) ε ξ ≤ infoVelocity true (fun _ ↦ 1) ε ξ ∧
      infoVelocity false (fun _ ↦ m) ε ξ ≤ infoVelocity true (fun _ ↦ m) ε ξ ∧
      infoVelocity false m_poly ε ξ ≤ infoVelocity true m_poly ε ξ ∧
      infoVelocity false m_lin ε ξ ≤ infoVelocity true m_lin ε ξ) ∧
    (infoVelocity true m_lin ε ξ ≤ infoVelocity true m_poly ε ξ ∧
      infoVelocity true m_poly ε ξ ≤ infoVelocity true (fun _ ↦ m) ε ξ ∧
      infoVelocity true (fun _ ↦ m) ε ξ ≤ infoVelocity true (fun _ ↦ 1) ε ξ ∧
      infoVelocity true (fun _ ↦ 1) ε ξ ≤ 1 / ζ) := by
  have hε_lt : ∀ i, ε i < 1 := fun i ↦ (hε.pos_and_lt_one i).2
  have hξ_half : ∀ᶠ (k : ℕ) in Filter.atTop, ξ k ≤ 1 / 2 :=
    (hξ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  refine ⟨⟨infoVelocity_local_le_gsi hε_lt hξ_pos,
      infoVelocity_local_le_gsi hε_lt hξ_pos,
      infoVelocity_local_le_gsi hε_lt hξ_pos,
      infoVelocity_local_le_gsi hε_lt hξ_pos⟩,
    ⟨?_, ?_, ?_, infoVelocity_gsi_one_le_inv_zeta hε hξ_pos hξ_lim⟩⟩
  · exact infoVelocity_mono_msg_eventually true
      (Filter.Eventually.of_forall hm_poly.one_le)
      (hm_lin.eventually_ge_poly hm_poly hρ1 hα)
      hε_lt hξ_pos hξ_half
  · exact infoVelocity_mono_msg_eventually true
      (Filter.Eventually.of_forall fun _ ↦ hm)
      (hm_poly.eventually_ge_const hρ0 m)
      hε_lt hξ_pos hξ_half
  · exact infoVelocity_mono_msg_eventually true
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (Filter.Eventually.of_forall fun _ ↦ hm)
      hε_lt hξ_pos hξ_half

end Papers.arxiv_2604_13588
