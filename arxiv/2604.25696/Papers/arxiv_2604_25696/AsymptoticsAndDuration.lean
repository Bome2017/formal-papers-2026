module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Sofronov, Joanna Rymaszewska,
   Krzysztof J. Szajowski, "Holistic Decision-Making in Stopping Problems: Emphasizing
   Psychological Aspects", arXiv:2604.25696, https://arxiv.org/abs/2604.25696v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25696.SecretaryPenalty
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic Thresholds, Decision-Maker Profiles, and Expected Process Duration

Formalizes Sections 2.2.1–2.2.3 of Georgy Sofronov, Joanna Rymaszewska, and Krzysztof J. Szajowski,
*Holistic Decision-Making in Stopping Problems: Emphasizing Psychological Aspects*
(`arXiv:2604.25696v1`).

## Main declarations

- `Papers.arxiv_2604_25696.log_div_le_tailHarmonic`,
  `Papers.arxiv_2604_25696.tailHarmonic_le_log_div`: sharp logarithmic integral bounds
  $\ln(N/k) \le H_{k, N} \le \ln((N - 1)/(k - 1))$.
- `Papers.arxiv_2604_25696.tendsto_optimalThreshold_div`,
  `Papers.arxiv_2604_25696.tendsto_penaltyBellmanValue_one`,
  `Papers.arxiv_2604_25696.winProbability`,
  `Papers.arxiv_2604_25696.tendsto_winProbability`: Corollary `MEKSzOSCorr` giving the
  asymptotic threshold ratio $t^\star = \exp(-(\alpha + \gamma)/(\alpha + \beta))$, asymptotic
  expected payoff $(\alpha + \beta) t^\star - \beta$, and asymptotic probability of selecting the
  global maximum $\frac{\alpha + \gamma}{\alpha + \beta}\exp(-(\alpha + \gamma)/(\alpha + \beta))$.
- `Papers.arxiv_2604_25696.classicalSecretary_threshold_iff`,
  `Papers.arxiv_2604_25696.tendsto_classicalSecretary_threshold_div`,
  `Papers.arxiv_2604_25696.noSelectionPenaltyFree_stopping_iff`: decision-maker profile
  specializations ($\beta = \gamma = 0$ and $\gamma = 0$) from Section 2.2.2.
- `Papers.arxiv_2604_25696.condDurationSum`, `Papers.arxiv_2604_25696.condDuration`,
  `Papers.arxiv_2604_25696.initialDuration`, `Papers.arxiv_2604_25696.asymptoticDuration`,
  `Papers.arxiv_2604_25696.tendsto_condDuration_div`,
  `Papers.arxiv_2604_25696.tendsto_asymptoticDuration_nhdsGT_zero`,
  `Papers.arxiv_2604_25696.yeo1997_asymptotic_duration`: finite-$N$ conditional expected duration
  $m(k) = k H_{k, N} + k$, Corollary `MEKSzOptThers` for the normalized limit $\hat{m}(t)$ and
  initial duration $\hat{m}(0^+) = \big[1 + \frac{\alpha + \gamma}{\alpha + \beta}\big]
  \exp(-(\alpha + \gamma)/(\alpha + \beta))$, and Yeo's (1997) specialization $\alpha = 1,
  \beta = \gamma$.

## Source correspondence

- Corollary `MEKSzOSCorr` / `\eqref{KSzPwin}` (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 288–296):
  `tendsto_optimalThreshold_div`, `tendsto_penaltyBellmanValue_one`, `winProbability`,
  `tendsto_winProbability`.
- Section 2.2.2 (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 297–306):
  `classicalSecretary_threshold_iff`, `tendsto_classicalSecretary_threshold_div`,
  `noSelectionPenaltyFree_stopping_iff`.
- `\eqref{KSzDurMk}`, Corollary `MEKSzOptThers`, `\eqref{KSzAsDur}`
  (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 307–335):
  `condDurationSum`, `condDurationSum_eq`, `condDuration`, `initialDuration`,
  `asymptoticDuration`, `tendsto_condDuration_div`, `tendsto_asymptoticDuration_nhdsGT_zero`,
  `yeo1997_asymptotic_duration`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators

namespace Papers.arxiv_2604_25696

section HarmonicBounds

private lemma sum_Ico_sub_self (f : ℕ → ℝ) :
    ∀ {a b : ℕ}, a ≤ b → ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a
  | a, b, hab => by
    induction hab with
    | refl => simp
    | step h ih =>
      rename_i m
      rw [Finset.sum_Ico_succ_top h, ih]
      ring

/-- Lower logarithmic bound $\ln(N / k) \le H_{k, N}$ for $1 \le k \le N$. -/
lemma log_div_le_tailHarmonic {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    Real.log ((N : ℝ) / (k : ℝ)) ≤ tailHarmonic k N := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.log_div hN0.ne' hk0.ne']
  have hstep : ∀ j ∈ Finset.Ico k N,
      Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hk (Finset.mem_Ico.mp hj).1
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) * (1 + 1 / (j : ℝ)) := by
      push_cast
      field_simp [hj0.ne']
    rw [h1, Real.log_mul hj0.ne' (by positivity), add_sub_cancel_left]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (j : ℝ))]
  have htele : ∑ j ∈ Finset.Ico k N, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
      Real.log (N : ℝ) - Real.log (k : ℝ) :=
    sum_Ico_sub_self (fun j : ℕ => Real.log (j : ℝ)) hkN
  rw [← htele]
  exact Finset.sum_le_sum hstep

/-- Upper logarithmic bound $H_{k, N} \le \ln((N - 1)/(k - 1))$ for $2 \le k \le N$. -/
lemma tailHarmonic_le_log_div {k N : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    tailHarmonic k N ≤ Real.log (((N - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.log_div hNm1_pos.ne' hkm1_pos.ne']
  have hstep : ∀ j ∈ Finset.Ico k N,
      (1 : ℝ) / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans hk (Finset.mem_Ico.mp hj).1
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) * (1 + (-(1 : ℝ) / (j : ℝ))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      field_simp [hj0.ne']
      ring
    have hpos_arg : 0 < 1 + (-(1 : ℝ) / (j : ℝ)) := by
      have : (1 : ℝ) / (j : ℝ) < 1 := (div_lt_one hj0).mpr (by exact_mod_cast (by omega : 1 < j))
      rw [neg_div]
      linarith
    have hlog := Real.log_le_sub_one_of_pos hpos_arg
    rw [hcast, Real.log_mul hj0.ne' hpos_arg.ne']
    rw [neg_div] at hlog ⊢
    linarith
  have htele : ∑ j ∈ Finset.Ico k N, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
      Real.log ((N - 1 : ℕ) : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    have heq : ∑ j ∈ Finset.Ico k N, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.Ico (k - 1) (N - 1),
          (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
      refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_Ico.mp hj₁).1
        have h2 := (Finset.mem_Ico.mp hj₂).1
        dsimp only at heq
        omega
      · intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
        refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro j hj
        have h1 := (Finset.mem_Ico.mp hj).1
        have hj1 : j - 1 + 1 = j := by omega
        simp [hj1]
    rw [heq]
    exact sum_Ico_sub_self (fun i : ℕ => Real.log (i : ℝ)) (by omega : k - 1 ≤ N - 1)
  rw [← htele]
  exact Finset.sum_le_sum hstep

end HarmonicBounds

section Asymptotics

/-- **Corollary `MEKSzOSCorr`, Part 1** (`KSzGSJR_Matrix28iv2026arxiv.tex`, line 291):
When $\alpha + \beta > 0$ and $\alpha + \gamma > 0$, the optimal stopping threshold ratio converges
to $t^\star = \lim_{N \to \infty} \frac{k^\star(N)}{N} =
\exp\left(-\frac{\alpha + \gamma}{\alpha + \beta}\right)$. -/
theorem tendsto_optimalThreshold_div {α β γ : ℝ} (hαβ : 0 < α + β) (hαγ : 0 < α + γ) :
    Tendsto (fun N => (optimalThreshold α β γ N : ℝ) / (N : ℝ)) atTop
      (𝓝 (Real.exp (-((α + γ) / (α + β))))) := by
  set ρ : ℝ := (α + γ) / (α + β)
  set tStar : ℝ := Real.exp (-ρ)
  have hρ_pos : 0 < ρ := div_pos hαγ hαβ
  have ht_pos : 0 < tStar := Real.exp_pos _
  set N₀ : ℕ := max (Nat.ceil (Real.exp ρ) + 2) (Nat.ceil (3 / tStar) + 3)
  have hevent : ∀ᶠ N in atTop,
      tStar ≤ (optimalThreshold α β γ N : ℝ) / (N : ℝ) ∧
      (optimalThreshold α β γ N : ℝ) / (N : ℝ) ≤ tStar + 2 / (N : ℝ) := by
    rw [eventually_atTop]
    refine ⟨N₀, fun N hN => ?_⟩
    have hN_ge1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_le : Real.exp ρ ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (Real.exp ρ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp ρ) ≤ N)
      exact (Nat.le_ceil _).trans h1
    have hρ_le_log : ρ ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ρ]
      exact Real.log_le_log (Real.exp_pos ρ) hexp_le
    have hle1 : ρ ≤ tailHarmonic 1 N := by
      have h1 := log_div_le_tailHarmonic le_rfl hN_ge1
      simp only [Nat.cast_one, div_one] at h1
      exact hρ_le_log.trans h1
    have hopt := optimalThreshold_isOptimalThreshold hN_ge1 hρ_pos hle1
    set kStar : ℕ := optimalThreshold α β γ N
    have hk_ge2 : 2 ≤ kStar := hopt.1
    have hk_leN : kStar ≤ N := hopt.2.1
    have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_lt : Real.log ((N : ℝ) / (kStar : ℝ)) < ρ :=
      lt_of_le_of_lt (log_div_le_tailHarmonic (by omega) hk_leN) hopt.2.2.1
    have hdiv_lt : (N : ℝ) / (kStar : ℝ) < Real.exp ρ := by
      rw [← Real.log_exp ρ] at hlog_lt
      exact (Real.log_lt_log_iff (by positivity) (Real.exp_pos ρ)).mp hlog_lt
    have hlower : tStar ≤ (kStar : ℝ) / (N : ℝ) := by
      have hmul : (N : ℝ) < Real.exp ρ * (kStar : ℝ) := (div_lt_iff₀ hk_pos).mp hdiv_lt
      have hexp_mul : tStar * Real.exp ρ = 1 := by
        simp [tStar, ← Real.exp_add]
      rw [le_div_iff₀ hN_pos]
      nlinarith [Real.exp_pos ρ]
    have hk_ge3 : 3 ≤ kStar := by
      have hN_big : 3 / tStar ≤ (N : ℝ) := by
        have h1 : (Nat.ceil (3 / tStar) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (3 / tStar) ≤ N)
        exact (Nat.le_ceil _).trans h1
      have h3_le : (3 : ℝ) ≤ (kStar : ℝ) := by
        have h1 : (3 : ℝ) ≤ tStar * (N : ℝ) := by
          have := (div_le_iff₀ ht_pos).mp hN_big
          linarith [mul_comm (N : ℝ) tStar]
        have h2 : tStar * (N : ℝ) ≤ (kStar : ℝ) := (le_div_iff₀ hN_pos).mp hlower
        linarith
      exact_mod_cast h3_le
    have hρ_le_log2 : ρ ≤ Real.log (((N - 1 : ℕ) : ℝ) / ((kStar - 2 : ℕ) : ℝ)) := by
      have hsub2 : kStar - 1 - 1 = kStar - 2 := by omega
      have h2 : tailHarmonic (kStar - 1) N ≤
          Real.log (((N - 1 : ℕ) : ℝ) / ((kStar - 2 : ℕ) : ℝ)) := by
        rw [← hsub2]
        exact tailHarmonic_le_log_div (by omega : 2 ≤ kStar - 1) (by omega)
      exact hopt.2.2.2.trans h2
    have hkm2_pos : (0 : ℝ) < ((kStar - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_le2 : Real.exp ρ ≤ ((N - 1 : ℕ) : ℝ) / ((kStar - 2 : ℕ) : ℝ) := by
      rw [← Real.log_exp ρ] at hρ_le_log2
      exact (Real.log_le_log_iff (Real.exp_pos ρ) (by positivity)).mp hρ_le_log2
    have hupper : (kStar : ℝ) / (N : ℝ) ≤ tStar + 2 / (N : ℝ) := by
      have hmul : Real.exp ρ * ((kStar - 2 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) :=
        (le_div_iff₀ hkm2_pos).mp hexp_le2
      have hexp_mul : tStar * Real.exp ρ = 1 := by
        simp [tStar, ← Real.exp_add]
      have hkm2_le : ((kStar - 2 : ℕ) : ℝ) ≤ tStar * ((N - 1 : ℕ) : ℝ) := by
        nlinarith [Real.exp_pos ρ]
      have hcast_k : ((kStar - 2 : ℕ) : ℝ) = (kStar : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ kStar)]
        norm_num
      have hcast_N : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_ge1, Nat.cast_one]
      rw [hcast_k, hcast_N] at hkm2_le
      rw [div_le_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']
      nlinarith
    exact ⟨hlower, hupper⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (hevent.mono fun _ h => h.1) (hevent.mono fun _ h => h.2)
  have hlim_up : Tendsto (fun N : ℕ => tStar + (2 : ℝ) / (N : ℝ)) atTop (𝓝 (tStar + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa using hlim_up

private lemma eventually_isOptimalThreshold {α β γ : ℝ} (hαβ : 0 < α + β) (hαγ : 0 < α + γ) :
    ∀ᶠ N in atTop, IsOptimalThreshold α β γ N (optimalThreshold α β γ N) := by
  set ρ : ℝ := (α + γ) / (α + β)
  have hρ_pos : 0 < ρ := div_pos hαγ hαβ
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp ρ) + 2)] with N hN
  have hN_ge1 : 1 ≤ N := by omega
  have hexp_le : Real.exp ρ ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp ρ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp ρ) ≤ N)
    exact (Nat.le_ceil _).trans h1
  have hle1 : ρ ≤ tailHarmonic 1 N := by
    have hlog : ρ ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ρ]
      exact Real.log_le_log (Real.exp_pos ρ) hexp_le
    have hlog1 : Real.log ((N : ℝ) / ((1 : ℕ) : ℝ)) ≤ tailHarmonic 1 N :=
      log_div_le_tailHarmonic le_rfl hN_ge1
    simp only [Nat.cast_one, div_one] at hlog1
    exact hlog.trans hlog1
  exact optimalThreshold_isOptimalThreshold hN_ge1 hρ_pos hle1

/-- Convergence of the threshold tail harmonic sum
$H_{k^\star(N) - 1, N} \to \frac{\alpha + \gamma}{\alpha + \beta}$ as $N \to \infty$. -/
lemma tendsto_tailHarmonic_optimalThreshold_pred {α β γ : ℝ} (hαβ : 0 < α + β) (hαγ : 0 < α + γ) :
    Tendsto (fun N => tailHarmonic (optimalThreshold α β γ N - 1) N) atTop
      (𝓝 ((α + γ) / (α + β))) := by
  set ρ : ℝ := (α + γ) / (α + β)
  set tStar : ℝ := Real.exp (-ρ)
  have ht_pos : 0 < tStar := Real.exp_pos _
  have hlim_div := tendsto_optimalThreshold_div hαβ hαγ
  have hevent : ∀ᶠ N in atTop,
      ρ ≤ tailHarmonic (optimalThreshold α β γ N - 1) N ∧
      tailHarmonic (optimalThreshold α β γ N - 1) N ≤
        ρ + 1 / ((optimalThreshold α β γ N - 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_isOptimalThreshold hαβ hαγ] with N hopt
    refine ⟨hopt.2.2.2, ?_⟩
    rw [tailHarmonic_pred hopt.1 hopt.2.1]
    linarith [hopt.2.2.1]
  have htend_inv :
      Tendsto (fun N => 1 / ((optimalThreshold α β γ N - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hbig : ∀ᶠ N in atTop, tStar / 2 < (optimalThreshold α β γ N : ℝ) / (N : ℝ) :=
      hlim_div.eventually (lt_mem_nhds (by linarith))
    have h_atTop : Tendsto (fun N => ((optimalThreshold α β γ N - 1 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      rw [eventually_atTop]
      obtain ⟨M, hM⟩ := eventually_atTop.mp hbig
      refine ⟨max M (Nat.ceil ((max b 0 + 1) * 2 / tStar) + 2), fun N hN => ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_gt : (tStar / 2) * (N : ℝ) < (optimalThreshold α β γ N : ℝ) :=
        (lt_div_iff₀ hN_pos).mp (hM N (by omega))
      have hk_ge1 : 1 ≤ optimalThreshold α β γ N := by
        by_contra h0
        have : (optimalThreshold α β γ N : ℝ) = 0 := by
          exact_mod_cast (by omega : optimalThreshold α β γ N = 0)
        nlinarith
      rw [Nat.cast_sub hk_ge1, Nat.cast_one]
      have hN_big : (max b 0 + 1) * 2 / tStar ≤ (N : ℝ) := by
        have h1 : (Nat.ceil ((max b 0 + 1) * 2 / tStar) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((max b 0 + 1) * 2 / tStar) ≤ N)
        exact (Nat.le_ceil _).trans h1
      have hmul : max b 0 + 1 ≤ (tStar / 2) * (N : ℝ) := by
        have := (div_le_iff₀ ht_pos).mp hN_big
        linarith
      linarith [le_max_left b 0]
    exact tendsto_const_nhds.div_atTop h_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (hevent.mono fun _ h => h.1) (hevent.mono fun _ h => h.2)
  simpa using tendsto_const_nhds.add htend_inv

/-- **Corollary `MEKSzOSCorr`, Part 2** (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 292–293):
As $N \to \infty$, the initial optimal expected payoff converges to
$V(0^+) = (\alpha + \beta)\exp\left(-\frac{\alpha + \gamma}{\alpha + \beta}\right) - \beta$. -/
theorem tendsto_penaltyBellmanValue_one {α β γ : ℝ} (hαβ : 0 < α + β) (hαγ : 0 < α + γ) :
    Tendsto (fun N => penaltyBellmanValue α β γ N 1) atTop
      (𝓝 ((α + β) * Real.exp (-((α + γ) / (α + β))) - β)) := by
  set ρ : ℝ := (α + γ) / (α + β)
  set tStar : ℝ := Real.exp (-ρ)
  have hlim_div := tendsto_optimalThreshold_div hαβ hαγ
  have hlim_har := tendsto_tailHarmonic_optimalThreshold_pred hαβ hαγ
  have hopt_ev := eventually_isOptimalThreshold hαβ hαγ
  have hlim_pred_div :
      Tendsto (fun N : ℕ => ((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 tStar) := by
    have hevent : ∀ᶠ N : ℕ in atTop,
        ((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ) =
          (optimalThreshold α β γ N : ℝ) / (N : ℝ) - 1 / (N : ℝ) := by
      filter_upwards [hopt_ev] with N hopt
      have hk1 := hopt.1
      rw [Nat.cast_sub (by omega : 1 ≤ optimalThreshold α β γ N), Nat.cast_one, sub_div]
    rw [tendsto_congr' hevent]
    have hsub :
        Tendsto (fun N : ℕ => (optimalThreshold α β γ N : ℝ) / (N : ℝ) - (1 : ℝ) / (N : ℝ))
          atTop (𝓝 (tStar - 0)) :=
      hlim_div.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using hsub
  have hevent_val : ∀ᶠ N : ℕ in atTop,
      penaltyBellmanValue α β γ N 1 =
        (((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ)) *
          ((α + β) * tailHarmonic (optimalThreshold α β γ N - 1) N + β - γ) - β := by
    filter_upwards [hopt_ev] with N hopt
    have hk1 := hopt.1
    have hkN := hopt.2.1
    have hsol := (oneDMNIBCP_solution (α := α) (β := β) (γ := γ) hαβ (by omega : 1 ≤ N)).2
    exact (hsol hkN 1 le_rfl (by omega : 1 < optimalThreshold α β γ N)).1
  rw [tendsto_congr' hevent_val]
  have hsimp : tStar * ((α + β) * ρ + β - γ) - β = (α + β) * tStar - β := by
    have h1 : (α + β) * ρ = α + γ := mul_div_cancel₀ _ hαβ.ne'
    rw [h1]
    ring
  have hinner :
      Tendsto (fun N : ℕ =>
          (α + β) * tailHarmonic (optimalThreshold α β γ N - 1) N + β - γ)
        atTop (𝓝 ((α + β) * ρ + β - γ)) := by
    have hmul :
        Tendsto (fun N : ℕ => (α + β) * tailHarmonic (optimalThreshold α β γ N - 1) N)
          atTop (𝓝 ((α + β) * ρ)) :=
      tendsto_const_nhds.mul hlim_har
    have hadd :
        Tendsto (fun N : ℕ =>
            (α + β) * tailHarmonic (optimalThreshold α β γ N - 1) N + β)
          atTop (𝓝 ((α + β) * ρ + β)) :=
      hmul.add tendsto_const_nhds
    exact hadd.sub tendsto_const_nhds
  have hprod :
      Tendsto (fun N : ℕ =>
          (((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ)) *
            ((α + β) * tailHarmonic (optimalThreshold α β γ N - 1) N + β - γ) - β)
        atTop (𝓝 (tStar * ((α + β) * ρ + β - γ) - β)) :=
    (hlim_pred_div.mul hinner).sub tendsto_const_nhds
  rwa [hsimp] at hprod

/-- Probability $\mathbb{P}_N(\mathrm{DM\ win})$ of selecting the global maximum under the
threshold policy $k^\star = \mathrm{optimalThreshold}\ \alpha\ \beta\ \gamma\ N$:
for $k^\star \ge 2$, $\sum_{j=k^\star}^N \frac{k^\star - 1}{j(j-1)}\frac{j}{N} =
\frac{k^\star - 1}{N} H_{k^\star - 1, N}$, and for $k^\star = 1$, $\frac{1}{N}$. -/
def winProbability (α β γ : ℝ) (N : ℕ) : ℝ :=
  let kStar := optimalThreshold α β γ N
  if kStar ≤ 1 then 1 / (N : ℝ)
  else (((kStar - 1 : ℕ) : ℝ) / (N : ℝ)) * tailHarmonic (kStar - 1) N

/-- Exact finite-$N$ sum identity $\sum_{j=k^\star}^N \frac{k^\star - 1}{j(j-1)}\frac{j}{N} =
\frac{k^\star - 1}{N} H_{k^\star - 1, N}$ for $k^\star \ge 2$. -/
lemma winProbability_eq_sum {α β γ : ℝ} {N : ℕ}
    (hk2 : 2 ≤ optimalThreshold α β γ N) :
    winProbability α β γ N =
      ∑ j ∈ Finset.Icc (optimalThreshold α β γ N) N,
        candTransProb (optimalThreshold α β γ N - 1) j * ((j : ℝ) / (N : ℝ)) := by
  set kStar := optimalThreshold α β γ N
  have hnot : ¬ (kStar ≤ 1) := by omega
  dsimp only [winProbability]
  rw [ite_eq_right hnot]
  have hpred : kStar - 1 + 1 = kStar := by omega
  have hIcc : Finset.Icc kStar N = Finset.Icc (kStar - 1 + 1) N := by rw [hpred]
  have hsum : ∑ j ∈ Finset.Icc (kStar - 1 + 1) N,
      candTransProb (kStar - 1) j * ((j : ℝ) / (N : ℝ)) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc (kStar - 1 + 1) N,
        candTransProb (kStar - 1) j * (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hIcc, hsum, sum_candTransProb_mul_self (kStar - 1) N]
  ring

/-- **Corollary `MEKSzOSCorr`, Part 3 / Eq. (8)** (`\eqref{KSzPwin}`,
`KSzGSJR_Matrix28iv2026arxiv.tex`, line 294):
As $N \to \infty$, the probability of selecting the global best option converges to
$\lim_{N \to \infty} \mathbb{P}_N(\mathrm{DM\ win}) =
\frac{\alpha + \gamma}{\alpha + \beta}\exp\left(-\frac{\alpha + \gamma}{\alpha + \beta}\right)$. -/
theorem tendsto_winProbability {α β γ : ℝ} (hαβ : 0 < α + β) (hαγ : 0 < α + γ) :
    Tendsto (winProbability α β γ) atTop
      (𝓝 (((α + γ) / (α + β)) * Real.exp (-((α + γ) / (α + β))))) := by
  set ρ : ℝ := (α + γ) / (α + β)
  set tStar : ℝ := Real.exp (-ρ)
  have hlim_div := tendsto_optimalThreshold_div hαβ hαγ
  have hlim_har := tendsto_tailHarmonic_optimalThreshold_pred hαβ hαγ
  have hopt_ev := eventually_isOptimalThreshold hαβ hαγ
  have hlim_pred_div :
      Tendsto (fun N : ℕ => ((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 tStar) := by
    have hevent : ∀ᶠ N : ℕ in atTop,
        ((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ) =
          (optimalThreshold α β γ N : ℝ) / (N : ℝ) - 1 / (N : ℝ) := by
      filter_upwards [hopt_ev] with N hopt
      have hk1 := hopt.1
      rw [Nat.cast_sub (by omega : 1 ≤ optimalThreshold α β γ N), Nat.cast_one, sub_div]
    rw [tendsto_congr' hevent]
    have hsub :
        Tendsto (fun N : ℕ => (optimalThreshold α β γ N : ℝ) / (N : ℝ) - (1 : ℝ) / (N : ℝ))
          atTop (𝓝 (tStar - 0)) :=
      hlim_div.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using hsub
  have hevent_win : ∀ᶠ N : ℕ in atTop,
      winProbability α β γ N =
        (((optimalThreshold α β γ N - 1 : ℕ) : ℝ) / (N : ℝ)) *
          tailHarmonic (optimalThreshold α β γ N - 1) N := by
    filter_upwards [hopt_ev] with N hopt
    have hk1 := hopt.1
    have hnot : ¬ (optimalThreshold α β γ N ≤ 1) := by omega
    dsimp only [winProbability]
    rw [ite_eq_right hnot]
  rw [tendsto_congr' hevent_win, mul_comm ρ tStar]
  exact hlim_pred_div.mul hlim_har

end Asymptotics

section DecisionMakerProfiles

/-- **Classical Secretary Profile** ($\beta = \gamma = 0$, $\alpha > 0$, Section 2.2.2,
`KSzGSJR_Matrix28iv2026arxiv.tex`, line 303):
The threshold condition simplifies to $H_{k^\star - 1, N} \ge 1 > H_{k^\star, N}$. -/
lemma classicalSecretary_threshold_iff {α : ℝ} (hα : 0 < α) (N kStar : ℕ) :
    IsOptimalThreshold α 0 0 N kStar ↔
      2 ≤ kStar ∧ kStar ≤ N ∧ tailHarmonic kStar N < 1 ∧ 1 ≤ tailHarmonic (kStar - 1) N := by
  rw [isOptimalThreshold_iff, add_zero, div_self hα.ne']

/-- Asymptotic threshold ratio $t^\star = e^{-1}$ for the classical secretary profile
($\beta = \gamma = 0$, $\alpha > 0$). -/
theorem tendsto_classicalSecretary_threshold_div {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N => (optimalThreshold α 0 0 N : ℝ) / (N : ℝ)) atTop (𝓝 (Real.exp (-1))) := by
  have hlim := tendsto_optimalThreshold_div (α := α) (β := 0) (γ := 0)
    (by linarith) (by linarith)
  simpa [div_self hα.ne'] using hlim

/-- **No-Selection-Penalty-Free Profile** ($\gamma = 0$, Section 2.2.2,
`KSzGSJR_Matrix28iv2026arxiv.tex`, line 304):
For $k \in \{1, \ldots, N\}$, candidate state $k$ lies in the stopping region
$k \ge k^\star(\alpha, \beta, 0, N)$ iff $H_{k, N} < \frac{\alpha}{\alpha + \beta}$. -/
lemma noSelectionPenaltyFree_stopping_iff (α β : ℝ)
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    optimalThreshold α β 0 N ≤ k ↔ tailHarmonic k N < α / (α + β) := by
  simpa using optimalThreshold_le_iff (α := α) (β := β) (γ := 0) hk hkN

end DecisionMakerProfiles

section DurationOfProcess

/-- Raw conditional expected duration sum from Eq. (10) (`\eqref{KSzDurMk}`, line 311):
$\sum_{j=k+1}^N \frac{k}{j(j-1)} j + N\left(1 - \sum_{j=k+1}^N \frac{k}{j(j-1)}\right)$. -/
def condDurationSum (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j * (j : ℝ) +
    (N : ℝ) * (1 - ∑ j ∈ Finset.Icc (k + 1) N, candTransProb k j)

/-- Exact closed-form algebraic simplification of `condDurationSum` (`\eqref{KSzDurMk}`,
line 317): for $1 \le k \le N$, `condDurationSum N k = k * H_{k, N} + k`. -/
lemma condDurationSum_eq {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    condDurationSum N k = (k : ℝ) * tailHarmonic k N + (k : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold condDurationSum
  rw [sum_candTransProb_mul_self k N, sum_candTransProb hk hkN]
  field_simp [hN0]
  ring

/-- Conditional expected duration $m(k)$ of the truncated optimal stopping process
$\tilde{\tau}^\star = \tau^\star \wedge N$ (`\eqref{KSzDurMk}`, lines 316–320):
$m(k) = k H_{k, N} + k$ for $k > k^\star$, and $m(k) = k^\star H_{k^\star, N} + k^\star$ for
$k \le k^\star$. -/
def condDuration (α β γ : ℝ) (N k : ℕ) : ℝ :=
  let kStar := optimalThreshold α β γ N
  if kStar < k then (k : ℝ) * tailHarmonic k N + (k : ℝ)
  else (kStar : ℝ) * tailHarmonic kStar N + (kStar : ℝ)

/-- Total expected duration from the start of the process when rejecting the first
$k^\star - 1$ candidates: $(k^\star - 1) H_{k^\star - 1, N} + (k^\star - 1)$. -/
def initialDuration (α β γ : ℝ) (N : ℕ) : ℝ :=
  let kStar := optimalThreshold α β γ N
  if kStar ≤ 1 then 1
  else ((kStar - 1 : ℕ) : ℝ) * tailHarmonic (kStar - 1) N + ((kStar - 1 : ℕ) : ℝ)

/-- Asymptotic normalized duration function $\hat{m}(t)$ from Corollary `MEKSzOptThers`
(lines 325–330). -/
def asymptoticDuration (α β γ t : ℝ) : ℝ :=
  let tStar := Real.exp (-((α + γ) / (α + β)))
  if tStar < t then -t * Real.log t + t
  else -tStar * Real.log tStar + tStar

/-- Convergence of $\frac{k(N) H_{k(N), N} + k(N)}{N} \to -t \ln t + t$ whenever
$k(N) / N \to t \in (0, 1]$. -/
lemma tendsto_harmonic_duration_div {k : ℕ → ℕ} {t : ℝ} (ht0 : 0 < t)
    (hk1 : ∀ᶠ N in atTop, 1 ≤ k N) (hkN : ∀ᶠ N in atTop, k N ≤ N)
    (hlim : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun N : ℕ => ((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ)) atTop
      (𝓝 (-t * Real.log t + t)) := by
  have hlog_div :
      Tendsto (fun N : ℕ => Real.log ((N : ℝ) / (k N : ℝ))) atTop (𝓝 (-Real.log t)) := by
    have hinv : Tendsto (fun N : ℕ => ((k N : ℝ) / (N : ℝ))⁻¹) atTop (𝓝 t⁻¹) :=
      hlim.inv₀ ht0.ne'
    have heq : ∀ᶠ N : ℕ in atTop, (N : ℝ) / (k N : ℝ) = ((k N : ℝ) / (N : ℝ))⁻¹ :=
      Filter.Eventually.of_forall fun N : ℕ => (inv_div (k N : ℝ) (N : ℝ)).symm
    have hlim' : Tendsto (fun N : ℕ => (N : ℝ) / (k N : ℝ)) atTop (𝓝 t⁻¹) :=
      (tendsto_congr' heq).mpr hinv
    have hcont : ContinuousAt Real.log t⁻¹ := Real.continuousAt_log (inv_ne_zero ht0.ne')
    have hcomp :
        Tendsto (fun N : ℕ => Real.log ((N : ℝ) / (k N : ℝ))) atTop (𝓝 (Real.log t⁻¹)) :=
      hcont.tendsto.comp hlim'
    simpa [Real.log_inv] using hcomp
  have hhar_lim : Tendsto (fun N : ℕ => tailHarmonic (k N) N) atTop (𝓝 (-Real.log t)) := by
    have hk_atTop : Tendsto (fun N : ℕ => (k N : ℝ)) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      rw [eventually_atTop]
      obtain ⟨M, hM⟩ :=
        eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith : t / 2 < t)))
      refine ⟨max M (Nat.ceil ((max b 0 + 1) * 2 / t) + 1), fun N hN => ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (t / 2) * (N : ℝ) < (k N : ℝ) := (lt_div_iff₀ hN_pos).mp (hM N (by omega))
      have hN_big : (max b 0 + 1) * 2 / t ≤ (N : ℝ) := by
        have hceil : (Nat.ceil ((max b 0 + 1) * 2 / t) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((max b 0 + 1) * 2 / t) ≤ N)
        exact (Nat.le_ceil _).trans hceil
      have hmul : max b 0 + 1 ≤ (t / 2) * (N : ℝ) := by
        have := (div_le_iff₀ ht0).mp hN_big
        linarith
      linarith [le_max_left b 0]
    have hupper_lim :
        Tendsto (fun N : ℕ => Real.log (((N - 1 : ℕ) : ℝ) / ((k N - 1 : ℕ) : ℝ))) atTop
          (𝓝 (-Real.log t)) := by
      have hratio :
          Tendsto (fun N : ℕ => ((k N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
        have heq : ∀ᶠ N : ℕ in atTop,
            ((k N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) =
              ((k N : ℝ) / (N : ℝ) - 1 / (N : ℝ)) / (1 - 1 / (N : ℝ)) := by
          filter_upwards [hk1, eventually_ge_atTop 2] with N hk_ge1 hN2
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Nat.cast_sub hk_ge1, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          field_simp [hN_pos.ne']
        rw [tendsto_congr' heq]
        have hnum : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (t - 0)) :=
          hlim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have hden : Tendsto (fun N : ℕ => (1 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have hdiv :
            Tendsto (fun N : ℕ => ((k N : ℝ) / (N : ℝ) - 1 / (N : ℝ)) / (1 - 1 / (N : ℝ)))
              atTop (𝓝 ((t - 0) / (1 - 0))) :=
          hnum.div hden (by norm_num)
        simpa using hdiv
      have hinv :
          Tendsto (fun N : ℕ => (((k N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 t⁻¹) :=
        hratio.inv₀ ht0.ne'
      have heq2 : ∀ᶠ N : ℕ in atTop,
          ((N - 1 : ℕ) : ℝ) / ((k N - 1 : ℕ) : ℝ) =
            (((k N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))⁻¹ :=
        Filter.Eventually.of_forall fun N : ℕ => (inv_div _ _).symm
      have hcont : ContinuousAt Real.log t⁻¹ := Real.continuousAt_log (inv_ne_zero ht0.ne')
      have hcomp : Tendsto (fun N : ℕ => Real.log (((N - 1 : ℕ) : ℝ) / ((k N - 1 : ℕ) : ℝ)))
          atTop (𝓝 (Real.log t⁻¹)) :=
        hcont.tendsto.comp ((tendsto_congr' heq2).mpr hinv)
      simpa [Real.log_inv] using hcomp
    have hbounds : ∀ᶠ N : ℕ in atTop,
        Real.log ((N : ℝ) / (k N : ℝ)) ≤ tailHarmonic (k N) N ∧
        tailHarmonic (k N) N ≤ Real.log (((N - 1 : ℕ) : ℝ) / ((k N - 1 : ℕ) : ℝ)) := by
      filter_upwards [hk1, hkN, hk_atTop.eventually_ge_atTop (2 : ℝ)] with N h1 h2 hk2
      have hk2' : 2 ≤ k N := by exact_mod_cast hk2
      exact ⟨log_div_le_tailHarmonic h1 h2, tailHarmonic_le_log_div hk2' h2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_div hupper_lim
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have heq_div : ∀ N : ℕ,
      ((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ) =
        ((k N : ℝ) / (N : ℝ)) * tailHarmonic (k N) N + (k N : ℝ) / (N : ℝ) := by
    intro N
    ring
  simp_rw [heq_div]
  simpa [neg_mul] using (hlim.mul hhar_lim).add hlim

/-- **Corollary `MEKSzOptThers`, Part 1** (`KSzGSJR_Matrix28iv2026arxiv.tex`, lines 323–330):
For any sequence $k(N) \in \{1, \ldots, N\}$ with $k(N)/N \to t > 0$, the normalized conditional
expected duration $\frac{m_N(k(N))}{N}$ converges to $\hat{m}(t)$. -/
theorem tendsto_condDuration_div {α β γ : ℝ} (hαβ : 0 < α + β) (hαγ : 0 < α + γ)
    {k : ℕ → ℕ} {t : ℝ} (ht0 : 0 < t)
    (hk1 : ∀ᶠ N in atTop, 1 ≤ k N) (hkN : ∀ᶠ N in atTop, k N ≤ N)
    (hlim : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun N : ℕ => condDuration α β γ N (k N) / (N : ℝ)) atTop
      (𝓝 (asymptoticDuration α β γ t)) := by
  set tStar : ℝ := Real.exp (-((α + γ) / (α + β)))
  have htStar_pos : 0 < tStar := Real.exp_pos _
  have hlim_kStar := tendsto_optimalThreshold_div hαβ hαγ
  have hopt_ev := eventually_isOptimalThreshold hαβ hαγ
  have hkStar_lim :
      Tendsto (fun N : ℕ =>
          ((optimalThreshold α β γ N : ℝ) * tailHarmonic (optimalThreshold α β γ N) N +
            (optimalThreshold α β γ N : ℝ)) / (N : ℝ))
        atTop (𝓝 (-tStar * Real.log tStar + tStar)) := by
    refine tendsto_harmonic_duration_div htStar_pos ?_ ?_ hlim_kStar
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      exact optimalThreshold_ge_one α β γ hN1
    · filter_upwards [hopt_ev] with N hopt
      exact hopt.2.1
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · have hevent : ∀ᶠ N : ℕ in atTop,
        condDuration α β γ N (k N) / (N : ℝ) =
          ((optimalThreshold α β γ N : ℝ) * tailHarmonic (optimalThreshold α β γ N) N +
            (optimalThreshold α β γ N : ℝ)) / (N : ℝ) := by
      have hdiff := (hlim_kStar.sub hlim).eventually (lt_mem_nhds (by linarith : 0 < tStar - t))
      filter_upwards [hdiff, eventually_ge_atTop 1] with N hd hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_lt : (k N : ℝ) < (optimalThreshold α β γ N : ℝ) := by
        have : (k N : ℝ) / (N : ℝ) < (optimalThreshold α β γ N : ℝ) / (N : ℝ) := by linarith
        exact (div_lt_div_iff_of_pos_right hN_pos).mp this
      have hnot : ¬ (optimalThreshold α β γ N < k N) := by
        have : k N < optimalThreshold α β γ N := by exact_mod_cast hk_lt
        omega
      dsimp only [condDuration]
      rw [ite_eq_right hnot]
    have hnot_t : ¬ (tStar < t) := not_lt_of_ge hlt.le
    dsimp only [asymptoticDuration]
    rw [ite_eq_right hnot_t, tendsto_congr' hevent]
    exact hkStar_lim
  · have hk_lim := tendsto_harmonic_duration_div ht0 hk1 hkN hlim
    dsimp only [asymptoticDuration]
    rw [ite_eq_right (lt_irrefl tStar)]
    have hlower :
        ∀ N : ℕ,
          min (((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ))
              (((optimalThreshold α β γ N : ℝ) * tailHarmonic (optimalThreshold α β γ N) N +
                (optimalThreshold α β γ N : ℝ)) / (N : ℝ)) ≤
            condDuration α β γ N (k N) / (N : ℝ) := by
      intro N
      dsimp only [condDuration]
      split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hupper :
        ∀ N : ℕ,
          condDuration α β γ N (k N) / (N : ℝ) ≤
            max (((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ))
                (((optimalThreshold α β γ N : ℝ) * tailHarmonic (optimalThreshold α β γ N) N +
                  (optimalThreshold α β γ N : ℝ)) / (N : ℝ)) := by
      intro N
      dsimp only [condDuration]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hmin_lim :
        Tendsto
          (fun N : ℕ =>
            min (((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ))
                (((optimalThreshold α β γ N : ℝ) * tailHarmonic (optimalThreshold α β γ N) N +
                  (optimalThreshold α β γ N : ℝ)) / (N : ℝ)))
          atTop (𝓝 (-tStar * Real.log tStar + tStar)) := by
      simpa [tStar] using hk_lim.min hkStar_lim
    have hmax_lim :
        Tendsto
          (fun N : ℕ =>
            max (((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ))
                (((optimalThreshold α β γ N : ℝ) * tailHarmonic (optimalThreshold α β γ N) N +
                  (optimalThreshold α β γ N : ℝ)) / (N : ℝ)))
          atTop (𝓝 (-tStar * Real.log tStar + tStar)) := by
      simpa [tStar] using hk_lim.max hkStar_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin_lim hmax_lim hlower hupper
  · have hevent : ∀ᶠ N : ℕ in atTop,
        condDuration α β γ N (k N) / (N : ℝ) =
          ((k N : ℝ) * tailHarmonic (k N) N + (k N : ℝ)) / (N : ℝ) := by
      have hdiff := (hlim.sub hlim_kStar).eventually (lt_mem_nhds (by linarith : 0 < t - tStar))
      filter_upwards [hdiff, eventually_ge_atTop 1] with N hd hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_gt : (optimalThreshold α β γ N : ℝ) < (k N : ℝ) := by
        have : (optimalThreshold α β γ N : ℝ) / (N : ℝ) < (k N : ℝ) / (N : ℝ) := by linarith
        exact (div_lt_div_iff_of_pos_right hN_pos).mp this
      have hlt_nat : optimalThreshold α β γ N < k N := by exact_mod_cast hk_gt
      dsimp only [condDuration]
      rw [ite_eq_left hlt_nat]
    dsimp only [asymptoticDuration]
    rw [ite_eq_left hgt, tendsto_congr' hevent]
    exact tendsto_harmonic_duration_div ht0 hk1 hkN hlim

/-- **Corollary `MEKSzOptThers`, Part 2 / Eq. (11)** (`\eqref{KSzAsDur}`,
`KSzGSJR_Matrix28iv2026arxiv.tex`, line 331):
As $t \downarrow 0$, the asymptotic normalized duration approaches
$\hat{m}(0^+) = \left[1 + \frac{\alpha + \gamma}{\alpha + \beta}\right]
\exp\left(-\frac{\alpha + \gamma}{\alpha + \beta}\right)$. -/
theorem tendsto_asymptoticDuration_nhdsGT_zero (α β γ : ℝ) :
    Tendsto (asymptoticDuration α β γ) (𝓝[>] 0)
      (𝓝 ((1 + (α + γ) / (α + β)) * Real.exp (-((α + γ) / (α + β))))) := by
  set ρ : ℝ := (α + γ) / (α + β)
  set tStar : ℝ := Real.exp (-ρ)
  have ht_pos : 0 < tStar := Real.exp_pos _
  have hevent : ∀ᶠ t in 𝓝[>] 0,
      asymptoticDuration α β γ t = (1 + ρ) * tStar := by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with t ht
    have hnot : ¬ (tStar < t) := not_lt_of_ge ht.2.le
    dsimp only [asymptoticDuration]
    rw [ite_eq_right hnot]
    change -tStar * Real.log tStar + tStar = (1 + ρ) * tStar
    simp only [tStar, Real.log_exp]
    ring
  rw [tendsto_congr' hevent]
  exact tendsto_const_nhds

/-- **Yeo (1997) Duration Specialization** (`KSzGSJR_Matrix28iv2026arxiv.tex`, line 334):
When $\alpha = 1$ and $\beta = \gamma$ (with $-1 < \gamma$), the asymptotic threshold is
$t^\star = e^{-1}$ and the initial normalized expected duration is $\hat{m}(0^+) = 2 e^{-1}$. -/
theorem yeo1997_asymptotic_duration {γ : ℝ} (hγ : -1 < γ) :
    Real.exp (-((1 + γ) / (1 + γ))) = Real.exp (-1) ∧
    (1 + (1 + γ) / (1 + γ)) * Real.exp (-((1 + γ) / (1 + γ))) = 2 * Real.exp (-1) := by
  have h1 : (1 : ℝ) + γ ≠ 0 := by linarith
  have hdiv : (1 + γ) / (1 + γ) = (1 : ℝ) := div_self h1
  rw [hdiv]
  norm_num

end DurationOfProcess

end Papers.arxiv_2604_25696
