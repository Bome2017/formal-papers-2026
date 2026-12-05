module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.CoherentRecords
public import Papers.arxiv_2609_37375.ConvergenceExponent
public import Papers.arxiv_2609_37375.Ultrametric

/-!
# Classical Separation Profiles and the Lyapunov Dictionary

This module formalizes Section 7 (`\label{sec:lyapunov}`, Propositions 7.1 and 7.2) of Andrew
Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of Hilbert
spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `spinCoherent_separation_dictionary`, `spinCoherent_dictionary_merger`,
  `spinCoherent_dictionary_marginal`, `spinCoherent_dictionary_intermediate`: complete
  classical separation-to-rate dictionary for spin-$S$ coherent records with
  $d(\Omega_m, \Theta_m)^2 \asymp (m + 1)^{-s}$ across $s > 1$, $s = 1$, and $0 \le s < 1$.
* `RecordFamily.consistencyRate_eq_one_of_eventually_le_mean_defect`,
  `RecordFamily.consistencyRate_eq_one_of_pos_liminf_mean_defect`: mean defect criterion showing
  that $\liminf_{N \to \infty} \Sigma_N / N > 0$ implies maximal consistency rate $\delta = 1$.
* `spinNorthPoleHistory`, `spinPowerLawHistory`, `sphereGeodesicDist_spinPowerLawHistory`,
  `spinPowerLawHistory_stepFidelity_ge`, `spinPowerLawHistory_separation_dictionary`,
  `spinPowerLawHistory_zero_pos_liminf_mean_defect`: concrete spin-$S$ coherent history witnesses
  realizing every rate stratum and positive asymptotic mean defect.

## Source correspondence

* Section 7: Proposition 7.1 (`\label{prop:dictionary}`, Equations
  `\eqref{eq:dictionary}`--`\eqref{eq:dictionary-exponent}`) and Proposition 7.2
  (`\label{prop:mean}`, Equation `\eqref{eq:mean}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

/-! ### 1. Classical Separation Profiles and the Lyapunov Dictionary -/

private lemma spinCoherent_stepDefect_rpow_bounds {twoS : ℕ} (hS : 1 ≤ twoS)
    {Ω Θ : History SphereLabel} {s : ℝ} (hs : 0 ≤ s)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hdist : ∀ᶠ m : ℕ in atTop,
      c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ∧
        (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ᶠ m : ℕ in atTop,
        C₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (spinCoherentFamily twoS).stepDefect Ω Θ m ∧
          (spinCoherentFamily twoS).stepDefect Ω Θ m ≤ C₂ * ((m + 1 : ℕ) : ℝ) ^ (-s) := by
  let S : ℝ := (twoS : ℝ) / 2
  have hS_pos : 0 < S := by
    dsimp [S]
    have : (1 : ℝ) ≤ (twoS : ℝ) := by exact_mod_cast hS
    linarith
  let cstar : ℝ := 1 - Real.exp (-1 / 4)
  have hcstar_pos : 0 < cstar := by
    dsimp [cstar]
    have : Real.exp (-1 / 4) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at this
    linarith
  have hcstar_le_one : cstar ≤ 1 := by
    dsimp [cstar]
    linarith [Real.exp_pos (-1 / 4)]
  let C₁ : ℝ := cstar * min 1 (S * c₁)
  let C₂ : ℝ := S * c₂
  have hC₁_pos : 0 < C₁ :=
    mul_pos hcstar_pos (lt_min zero_lt_one (mul_pos hS_pos hc₁))
  have hC₁₂ : C₁ ≤ C₂ := by
    calc
      C₁ ≤ 1 * (S * c₁) :=
        mul_le_mul hcstar_le_one (min_le_right 1 (S * c₁))
          (le_min zero_le_one (mul_pos hS_pos hc₁).le) zero_le_one
      _ = S * c₁ := one_mul _
      _ ≤ S * c₂ := mul_le_mul_of_nonneg_left hc₁₂ hS_pos.le
  refine ⟨C₁, C₂, hC₁_pos, hC₁₂, ?_⟩
  filter_upwards [hdist] with m ⟨hd_low, hd_high⟩
  obtain ⟨hb_low, hb_high⟩ := spinCoherent_defect_sharp_bounds hS (Ω m) (Θ m)
  rw [← (spinCoherentFamily twoS).stepFidelity_def Ω Θ m,
    ← (spinCoherentFamily twoS).stepDefect_def Ω Θ m] at hb_low hb_high
  have hm_ge_one : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hrpow_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (by linarith) _
  have hrpow_le_one : ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm_ge_one (neg_nonpos.mpr hs)
  have hmin_low : min 1 (S * c₁) * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤
      min 1 (S * sphereGeodesicDist (Ω m) (Θ m) ^ 2) := by
    refine le_min ?_ ?_
    · calc
        min 1 (S * c₁) * ((m + 1 : ℕ) : ℝ) ^ (-s)
          ≤ 1 * 1 := mul_le_mul (min_le_left 1 (S * c₁)) hrpow_le_one hrpow_nn zero_le_one
        _ = 1 := mul_one 1
    · calc
        min 1 (S * c₁) * ((m + 1 : ℕ) : ℝ) ^ (-s)
          ≤ (S * c₁) * ((m + 1 : ℕ) : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right (min_le_right 1 (S * c₁)) hrpow_nn
        _ = S * (c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s)) := by ring
        _ ≤ S * sphereGeodesicDist (Ω m) (Θ m) ^ 2 :=
            mul_le_mul_of_nonneg_left hd_low hS_pos.le
  constructor
  · calc
      C₁ * ((m + 1 : ℕ) : ℝ) ^ (-s)
        = cstar * (min 1 (S * c₁) * ((m + 1 : ℕ) : ℝ) ^ (-s)) := by dsimp [C₁]; ring
      _ ≤ cstar * min 1 (S * sphereGeodesicDist (Ω m) (Θ m) ^ 2) :=
          mul_le_mul_of_nonneg_left hmin_low hcstar_pos.le
      _ ≤ (spinCoherentFamily twoS).stepDefect Ω Θ m := hb_low
  · calc
      (spinCoherentFamily twoS).stepDefect Ω Θ m
        ≤ min 1 (S * sphereGeodesicDist (Ω m) (Θ m) ^ 2) := hb_high
      _ ≤ S * sphereGeodesicDist (Ω m) (Θ m) ^ 2 := min_le_right 1 _
      _ ≤ S * (c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left hd_high hS_pos.le
      _ = C₂ * ((m + 1 : ℕ) : ℝ) ^ (-s) := by dsimp [C₂]; ring

/-- Complete classical separation-to-rate dictionary for spin-$S$ coherent records when
$d(\Omega_m, \Theta_m)^2 \asymp (m + 1)^{-s}$ ($s \ge 0$). -/
theorem spinCoherent_separation_dictionary {twoS : ℕ} (hS : 1 ≤ twoS)
    {Ω Θ : History SphereLabel} {s : ℝ} (hs : 0 ≤ s)
    (hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ∧
          (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :
    (1 < s → (spinCoherentFamily twoS).MergerEquiv Ω Θ ∧
        (spinCoherentFamily twoS).consistencyRate Ω Θ = 0) ∧
      (s = 1 → ¬ (spinCoherentFamily twoS).MergerEquiv Ω Θ ∧
        (spinCoherentFamily twoS).consistencyRate Ω Θ = 0) ∧
      (0 ≤ s ∧ s < 1 → ¬ (spinCoherentFamily twoS).MergerEquiv Ω Θ ∧
        (spinCoherentFamily twoS).consistencyRate Ω Θ = 1 - s) := by
  rcases hasymp with ⟨c₁, c₂, hc₁, hc₁₂, hdist⟩
  have hbounds := spinCoherent_stepDefect_rpow_bounds hS hs hc₁ hc₁₂ hdist
  rw [(spinCoherentFamily twoS).mergerEquiv_iff, (spinCoherentFamily twoS).consistencyRate_def]
  exact convergenceExponent_rpow_neg
    ((spinCoherentFamily twoS).stepDefect_nonneg Ω Θ)
    ⟨1, (spinCoherentFamily twoS).stepDefect_le_one Ω Θ⟩ hbounds

/-- Merger branch of the classical separation-to-rate dictionary for spin-$S$ coherent records:
if $d(\Omega_m, \Theta_m)^2 \asymp (m + 1)^{-s}$ with $s > 1$, then the histories merge
($\boldsymbol{\Omega} \sim \boldsymbol{\Theta}$) and have zero consistency rate. -/
theorem spinCoherent_dictionary_merger {twoS : ℕ} (hS : 1 ≤ twoS)
    {Ω Θ : History SphereLabel} {s : ℝ} (hs : 1 < s)
    (hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ∧
          (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :
    (spinCoherentFamily twoS).MergerEquiv Ω Θ ∧
      (spinCoherentFamily twoS).consistencyRate Ω Θ = 0 :=
  (spinCoherent_separation_dictionary hS (by linarith) hasymp).1 hs

/-- Marginal-stratum branch of the classical separation-to-rate dictionary for spin-$S$ coherent
records: if $d(\Omega_m, \Theta_m)^2 \asymp (m + 1)^{-1}$ ($s = 1$), then the histories do not
merge ($\boldsymbol{\Omega} \not\sim \boldsymbol{\Theta}$) while their consistency rate vanishes
($\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$). -/
theorem spinCoherent_dictionary_marginal {twoS : ℕ} (hS : 1 ≤ twoS)
    {Ω Θ : History SphereLabel} {s : ℝ} (hs : s = 1)
    (hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ∧
          (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :
    ¬ (spinCoherentFamily twoS).MergerEquiv Ω Θ ∧
      (spinCoherentFamily twoS).consistencyRate Ω Θ = 0 :=
  (spinCoherent_separation_dictionary hS (by linarith) hasymp).2.1 hs

/-- Intermediate and maximal-stratum branch of the classical separation-to-rate dictionary for
spin-$S$ coherent records: if $d(\Omega_m, \Theta_m)^2 \asymp (m + 1)^{-s}$ with $0 \le s < 1$,
then the histories do not merge ($\boldsymbol{\Omega} \not\sim \boldsymbol{\Theta}$) and
$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 1 - s$. -/
theorem spinCoherent_dictionary_intermediate {twoS : ℕ} (hS : 1 ≤ twoS)
    {Ω Θ : History SphereLabel} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ∧
          (sphereGeodesicDist (Ω m) (Θ m)) ^ 2 ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :
    ¬ (spinCoherentFamily twoS).MergerEquiv Ω Θ ∧
      (spinCoherentFamily twoS).consistencyRate Ω Θ = 1 - s :=
  (spinCoherent_separation_dictionary hS hs0 hasymp).2.2 ⟨hs0, hs1⟩

/-! ### 2. Mean Defect Criterion for Maximal Consistency Rate -/

namespace RecordFamily

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : RecordFamily X H)

private lemma tendsto_const_div_log_nat (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / Real.log (N : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma posLog_accumulatedDefect_div_log_bdd (Ω Θ : History X) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ ↦ posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ)) := by
  refine ⟨1, ?_⟩
  rw [eventually_map, eventually_atTop]
  refine ⟨2, fun N hN ↦ ?_⟩
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hsum_le : r.accumulatedDefect Ω Θ N ≤ (N : ℝ) := by
    rw [r.accumulatedDefect_def]
    exact le_trans (Finset.sum_le_sum fun m _ ↦ r.stepDefect_le_one Ω Θ m) (by simp)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN
  have hposLog : posLog (r.accumulatedDefect Ω Θ N) ≤ Real.log (N : ℝ) :=
    posLog_le_log_of_le (r.accumulatedDefect_nonneg Ω Θ N) hsum_le hN1
  exact (div_le_one hlog_pos).mpr hposLog

/-- Eventual lower bound version of the mean defect criterion: if $\Sigma_N / N \ge c > 0$ for all
sufficiently large $N$, then $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 1$. -/
theorem consistencyRate_eq_one_of_eventually_le_mean_defect {Ω Θ : History X} {c : ℝ}
    (hc : 0 < c)
    (hmean : ∀ᶠ N : ℕ in atTop, c ≤ r.accumulatedDefect Ω Θ N / (N : ℝ)) :
    r.consistencyRate Ω Θ = 1 := by
  refine le_antisymm (r.consistencyRate_le_one Ω Θ) ?_
  set u : ℕ → ℝ := fun N ↦ posLog (r.accumulatedDefect Ω Θ N) / Real.log (N : ℝ)
  have hrate : r.consistencyRate Ω Θ = limsup u atTop := by
    rw [r.consistencyRate_def,
      convergenceExponent_eq_limsup_posLog_partialSum
        (r.stepDefect_nonneg Ω Θ) ⟨1, r.stepDefect_le_one Ω Θ⟩]
    rfl
  rw [hrate]
  have hu_bdd : atTop.IsBoundedUnder (· ≤ ·) u :=
    r.posLog_accumulatedDefect_div_log_bdd Ω Θ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlogc : Tendsto (fun N : ℕ ↦ Real.log c / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_log_nat (Real.log c)
  have hev_logc : ∀ᶠ N : ℕ in atTop, -ε < Real.log c / Real.log (N : ℝ) :=
    hlogc.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))
  have hev_cN : ∀ᶠ N : ℕ in atTop, 1 ≤ c * (N : ℝ) := by
    have htop : Tendsto (fun N : ℕ ↦ c * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    exact htop.eventually_ge_atTop 1
  have hu_ge : ∀ᶠ N : ℕ in atTop, 1 - ε ≤ u N := by
    filter_upwards [hmean, hev_logc, hev_cN, eventually_ge_atTop 2] with N hm hlc hcN hN2
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
    have hcN_le : c * (N : ℝ) ≤ r.accumulatedDefect Ω Θ N :=
      (le_div_iff₀ hN_pos).mp hm
    have hlog_le : Real.log c + Real.log (N : ℝ) ≤ posLog (r.accumulatedDefect Ω Θ N) := by
      rw [← Real.log_mul hc.ne' hN_pos.ne', posLog_def]
      exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one hcN) hcN_le).trans (le_max_right 0 _)
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    rw [add_div, div_self hlog_pos.ne'] at hdiv
    dsimp [u]
    linarith
  have hle : 1 - ε ≤ limsup u atTop := by
    by_contra hlt
    push Not at hlt
    have hev_lt : ∀ᶠ N : ℕ in atTop, u N < 1 - ε :=
      eventually_lt_of_limsup_lt hlt hu_bdd
    rcases eventually_atTop.mp (hu_ge.and hev_lt) with ⟨N, hN⟩
    have := hN N le_rfl
    linarith [this.1, this.2]
  linarith

/-- Mean defect criterion: if a pair of histories has positive asymptotic mean defect
$\liminf_{N \to \infty} \Sigma_N / N > 0$, then
$\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 1$. -/
theorem consistencyRate_eq_one_of_pos_liminf_mean_defect {Ω Θ : History X}
    (hliminf : 0 < liminf (fun N : ℕ ↦ r.accumulatedDefect Ω Θ N / (N : ℝ)) atTop) :
    r.consistencyRate Ω Θ = 1 := by
  set v : ℕ → ℝ := fun N ↦ r.accumulatedDefect Ω Θ N / (N : ℝ)
  have hv_bdd : atTop.IsBoundedUnder (· ≥ ·) v :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦
      div_nonneg (r.accumulatedDefect_nonneg Ω Θ N) (Nat.cast_nonneg N))⟩
  have hc_pos : 0 < liminf v atTop / 2 := half_pos hliminf
  have hev_gt : ∀ᶠ N : ℕ in atTop, liminf v atTop / 2 < v N :=
    eventually_lt_of_lt_liminf (half_lt_self hliminf) hv_bdd
  exact r.consistencyRate_eq_one_of_eventually_le_mean_defect hc_pos
    (hev_gt.mono fun _ h ↦ h.le)

end RecordFamily

/-! ### 3. Concrete Spin-Coherent History Witnesses Across All Rate Strata -/

/-- Stationary north-pole history $\Omega_m = (0, 0)$ on $\mathbb{S}^2$. -/
def spinNorthPoleHistory : History SphereLabel :=
  fun _ ↦ ⟨0, 0⟩

@[simp]
theorem spinNorthPoleHistory_apply (m : ℕ) :
    spinNorthPoleHistory m = ⟨0, 0⟩ := by
  rfl

/-- Power-law separated history $\Theta_m = ((m + 1)^{-s / 2}, 0)$ on $\mathbb{S}^2$ realizing
squared geodesic separation $d(\Omega_m, \Theta_m)^2 = (m + 1)^{-s}$ for $s \ge 0$. -/
noncomputable def spinPowerLawHistory (s : ℝ) : History SphereLabel :=
  fun m ↦ ⟨((m + 1 : ℕ) : ℝ) ^ (-s / 2), 0⟩

@[simp]
theorem spinPowerLawHistory_apply (s : ℝ) (m : ℕ) :
    spinPowerLawHistory s m = ⟨((m + 1 : ℕ) : ℝ) ^ (-s / 2), 0⟩ := by
  rfl

/-- Exact geodesic distance and squared geodesic distance for `(spinNorthPoleHistory,
spinPowerLawHistory s)` when $s \ge 0$. -/
theorem sphereGeodesicDist_spinPowerLawHistory {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m) =
        ((m + 1 : ℕ) : ℝ) ^ (-s / 2) ∧
      (sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m)) ^ 2 =
        ((m + 1 : ℕ) : ℝ) ^ (-s) := by
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  set θ := ((m + 1 : ℕ) : ℝ) ^ (-s / 2)
  have hθ_nn : 0 ≤ θ := Real.rpow_nonneg hm_pos.le _
  have hθ_le_one : θ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have hθ_le_pi : θ ≤ Real.pi := by linarith [Real.two_le_pi]
  have hd : sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m) = θ := by
    rw [sphereGeodesicDist_eq_arccos]
    simp only [spinNorthPoleHistory_apply, spinPowerLawHistory_apply, Real.cos_zero,
      Real.sin_zero, one_mul, zero_mul, add_zero]
    exact Real.arccos_cos hθ_nn hθ_le_pi
  refine ⟨hd, ?_⟩
  rw [hd]
  dsimp [θ]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
  congr 1
  push_cast
  ring

/-- Uniform per-step fidelity lower bound $\cos^{2S}(1/2) > 0$ along
`(spinNorthPoleHistory, spinPowerLawHistory s)` for every $s \ge 0$. -/
theorem spinPowerLawHistory_stepFidelity_ge (twoS : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 < (Real.cos (1 / 2)) ^ twoS ∧
      ∀ m : ℕ, (Real.cos (1 / 2)) ^ twoS ≤
        (spinCoherentFamily twoS).stepFidelity
          spinNorthPoleHistory (spinPowerLawHistory s) m := by
  have hcos_half_pos : 0 < Real.cos (1 / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.two_le_pi]
  refine ⟨pow_pos hcos_half_pos twoS, fun m ↦ ?_⟩
  rw [(spinCoherentFamily twoS).stepFidelity_def, spinCoherentFamily_twoPointFidelity]
  have hd := (sphereGeodesicDist_spinPowerLawHistory hs m).1
  rw [hd]
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hθ_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-s / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hθ_le : ((m + 1 : ℕ) : ℝ) ^ (-s / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have hcos_le : Real.cos (1 / 2) ≤ Real.cos (((m + 1 : ℕ) : ℝ) ^ (-s / 2) / 2) := by
    exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.two_le_pi]⟩
      ⟨by linarith, by linarith [Real.two_le_pi]⟩ (by linarith)
  exact pow_le_pow_left₀ hcos_half_pos.le hcos_le twoS

/-- Concrete witness for `spinCoherent_separation_dictionary`: for every spin $2S \ge 1$ and every
$s \ge 0$, `(spinNorthPoleHistory, spinPowerLawHistory s)` satisfies the power-law geodesic
separation hypothesis with $c_1 = c_2 = 1$ and realizes the merger ($s > 1$), marginal ($s = 1$),
and intermediate/maximal ($0 \le s < 1$, $\delta = 1 - s$) strata. -/
theorem spinPowerLawHistory_separation_dictionary {twoS : ℕ} (hS : 1 ≤ twoS)
    {s : ℝ} (hs : 0 ≤ s) :
    (∀ m : ℕ,
        (sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m)) ^ 2 =
          ((m + 1 : ℕ) : ℝ) ^ (-s)) ∧
      (1 < s → (spinCoherentFamily twoS).MergerEquiv spinNorthPoleHistory
          (spinPowerLawHistory s) ∧
        (spinCoherentFamily twoS).consistencyRate spinNorthPoleHistory
          (spinPowerLawHistory s) = 0) ∧
      (s = 1 → ¬ (spinCoherentFamily twoS).MergerEquiv spinNorthPoleHistory
          (spinPowerLawHistory s) ∧
        (spinCoherentFamily twoS).consistencyRate spinNorthPoleHistory
          (spinPowerLawHistory s) = 0) ∧
      (0 ≤ s ∧ s < 1 → ¬ (spinCoherentFamily twoS).MergerEquiv spinNorthPoleHistory
          (spinPowerLawHistory s) ∧
        (spinCoherentFamily twoS).consistencyRate spinNorthPoleHistory
          (spinPowerLawHistory s) = 1 - s) := by
  have hsq : ∀ m : ℕ,
      (sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m)) ^ 2 =
        ((m + 1 : ℕ) : ℝ) ^ (-s) :=
    fun m ↦ (sphereGeodesicDist_spinPowerLawHistory hs m).2
  have hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤
            (sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m)) ^ 2 ∧
          (sphereGeodesicDist (spinNorthPoleHistory m) (spinPowerLawHistory s m)) ^ 2 ≤
            c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s) :=
    ⟨1, 1, zero_lt_one, le_rfl, Eventually.of_forall fun m ↦
      ⟨by rw [hsq m, one_mul], by rw [hsq m, one_mul]⟩⟩
  exact ⟨hsq, spinCoherent_separation_dictionary hS hs hasymp⟩

/-- Concrete witness for the positive asymptotic mean defect criterion on `spinCoherentFamily twoS`
($2S \ge 1$): at $s = 0$, `(spinNorthPoleHistory, spinPowerLawHistory 0)` has strictly positive
asymptotic mean defect $\liminf_{N \to \infty} \Sigma_N / N = 1 - \cos^{2S}(1 / 2) > 0$ and
maximal consistency rate $\delta = 1$. -/
theorem spinPowerLawHistory_zero_pos_liminf_mean_defect {twoS : ℕ} (hS : 1 ≤ twoS) :
    0 < liminf (fun N : ℕ ↦
        (spinCoherentFamily twoS).accumulatedDefect spinNorthPoleHistory
          (spinPowerLawHistory 0) N / (N : ℝ)) atTop ∧
      (spinCoherentFamily twoS).consistencyRate spinNorthPoleHistory
        (spinPowerLawHistory 0) = 1 := by
  set b₀ : ℝ := 1 - (spinCoherentFamily twoS).twoPointFidelity ⟨0, 0⟩ ⟨1, 0⟩
  have hd_one : sphereGeodesicDist ⟨0, 0⟩ ⟨1, 0⟩ = 1 := by
    have h := (sphereGeodesicDist_spinPowerLawHistory (le_rfl : (0 : ℝ) ≤ 0) 0).1
    simpa using h
  have hb₀_pos : 0 < b₀ := by
    dsimp [b₀]
    have hlt := spinCoherentFamily_twoPointFidelity_lt_one hS
      (by rw [hd_one]; exact one_ne_zero : sphereGeodesicDist ⟨0, 0⟩ ⟨1, 0⟩ ≠ 0)
    linarith
  have hstep : ∀ m : ℕ,
      (spinCoherentFamily twoS).stepDefect spinNorthPoleHistory
        (spinPowerLawHistory 0) m = b₀ := by
    intro m
    rw [(spinCoherentFamily twoS).stepDefect_def, (spinCoherentFamily twoS).stepFidelity_def]
    simp [b₀]
  have htend : Tendsto (fun N : ℕ ↦
      (spinCoherentFamily twoS).accumulatedDefect spinNorthPoleHistory
        (spinPowerLawHistory 0) N / (N : ℝ)) atTop (𝓝 b₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
    rw [(spinCoherentFamily twoS).accumulatedDefect_def]
    simp [hstep, mul_div_cancel_left₀ b₀ hN_ne]
  have hliminf_pos : 0 < liminf (fun N : ℕ ↦
      (spinCoherentFamily twoS).accumulatedDefect spinNorthPoleHistory
        (spinPowerLawHistory 0) N / (N : ℝ)) atTop := by
    rw [htend.liminf_eq]
    exact hb₀_pos
  exact ⟨hliminf_pos,
    (spinCoherentFamily twoS).consistencyRate_eq_one_of_pos_liminf_mean_defect hliminf_pos⟩

end Papers.arxiv_2609_37375
