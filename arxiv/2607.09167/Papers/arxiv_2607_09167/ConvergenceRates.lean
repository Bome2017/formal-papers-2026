module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_09167.Defs
public import Papers.arxiv_2607_09167.ScheduleAndLyapunov
public import Papers.arxiv_2607_09167.StochasticLyapunov

import PaperLib.Probability.StochasticApproximation.RandomizedStopping
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp

/-!
# Convergence Rates and One-Time Perturbation Analysis of Schedule-Free Methods

Formalization of the master convergence theorem (`thm:master-convergence-thm`), the optimal
$O(1/T)$ and $O(1/\sqrt{T})$ convergence rates for `SF-GD` (`cor:sfgd-rate`) and `SF-SGD`
(`cor:sfsgd-rate`), convergence-rate preservation under a one-time perturbation
(`thm:kick-rate-preserved`, Appendix G.3), and an unconditional non-degenerate joint-hypothesis
witness (`sfsgd_stochastic_joint_nonvacuity`, `sfsgd_stochastic_rates_witness`) from Chae and Kim
(`arXiv:2607.09167v1`), building on `Papers.arxiv_2607_09167.StochasticLyapunov`, proved in Lean
under standard Lean axioms.

## Main declarations

* Master convergence theorem and optimal rates: `sfsgd_master_convergence`, `sfgd_convergence_rate`,
  `sfsgd_convergence_rate`, `sfsgd_convergence_rate_large_T`.
* One-time perturbed `SF-SGD` convergence rate preservation: `perturbed_sfsgd_convergence_rate`,
  `perturbed_sfsgd_convergence_rate_of_second_moment_le_lr`.
* Unconditional non-degenerate stochastic joint-hypothesis witness:
  `sfsgd_stochastic_joint_nonvacuity`, `sfsgd_stochastic_rates_witness`.

## Source correspondence

From `main.tex` and `appx.tex`:
* `\Cref{thm:master-convergence-thm}` (`\eqref{eqn:master-bound}`, `main.tex` Section 4 and
  `appx.tex` Appendix F): `sfsgd_master_convergence`.
* `\Cref{cor:sfgd-rate}` (`\eqref{eqn:sfgd-1t}`, `main.tex` Section 4): `sfgd_convergence_rate`.
* `\Cref{cor:sfsgd-rate}` (`\eqref{eqn:sfsgd-rate}`, `main.tex` Section 4 and `appx.tex`
  Appendix F): `sfsgd_convergence_rate`, `sfsgd_convergence_rate_large_T`.
* `\Cref{thm:kick-rate-preserved}` (`\eqref{eqn:perturbed-rate}`, `appx.tex` Appendix G.3):
  `perturbed_sfsgd_convergence_rate`, `perturbed_sfsgd_convergence_rate_of_second_moment_le_lr`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_09167

open Filter Finset MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

private lemma lyapCoeff_warmup_nonneg {L γ β C : ℝ} {Tw : ℕ}
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / L)
    (hTw : 1 ≤ Tw) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C) (k : ℕ) :
    0 ≤ lyapCoeff L β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C)
      (inactivePhaseEnd β C Tw) k :=
  lyapCoeff_nonneg hL hβ₀ hβ₁ (warmupLr_pos hγ_pos hTw)
    (fun j ↦ (warmupLr_le hγ_pos.le Tw j).trans hγ_le)
    (fun j hj ↦ ⟨avgRate_nonneg _ hβ₁ hC j,
      avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le hγ_pos hTw hβ₁ hC hj⟩) k

section StochasticRates

variable {Ω Ξ E : Type*} [mΩ : MeasurableSpace Ω]
  [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [mE : MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-! ### 4. Master Convergence Theorem and Rate-Optimal Guarantees -/

private lemma sum_lyap_noise_bound {L γ β C σ : ℝ} {Tw T : ℕ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C) :
    let γs := warmupLr γ Tw
    let cs := avgRate γs β C
    let m₀ := inactivePhaseEnd β C Tw
    let b := fun k : ℕ ↦ if k < m₀ then (γs k) ^ 2 * L * σ ^ 2 / 2
      else (γs k * σ ^ 2 / 2) * (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2)
    ∑ k ∈ Finset.range T, b k ≤
      3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
        γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2 := by
  dsimp only
  set γs := warmupLr γ Tw
  set cs := avgRate γs β C
  set m₀ := inactivePhaseEnd β C Tw
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have h2β_nn : 0 ≤ 2 - β := by linarith
  have hterm : ∀ k : ℕ,
      (if k < m₀ then (γs k) ^ 2 * L * σ ^ 2 / 2
        else (γs k * σ ^ 2 / 2) *
          (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2)) ≤
      (β * (2 - β) * σ ^ 2 / 2) *
          (γ * (1 - β) * C * (3 * (1 / ((k : ℝ) + 1)))) +
        (L * (1 - β) ^ 2 * σ ^ 2 / 2) * γ ^ 2 := by
    intro k
    have hγk_nn : 0 ≤ γs k := warmupLr_nonneg hγ_pos.le Tw k
    have hγk_le_γ : γs k ≤ γ := warmupLr_le hγ_pos.le Tw k
    have hγk_le_L : γs k ≤ 1 / L := hγk_le_γ.trans hγ_le
    have hγkL : γs k * L ≤ 1 := (le_div_iff₀ hL).1 hγk_le_L
    have hγk2_le : (γs k) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hγk_nn hγk_le_γ 2
    have hfrac_le : 6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) ≤
        3 * (1 / ((k : ℝ) + 1)) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by positivity
      have heq : 3 * (1 / ((k : ℝ) + 1)) = 3 / ((k : ℝ) + 1) := by ring
      rw [heq, div_le_div_iff₀ hk2 hk1]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    split_ifs with hk
    · have hk_le : (k : ℤ) ≤ inactiveThreshold β C Tw :=
        (lt_inactivePhaseEnd_iff hβ₁ hTw k).1 hk
      have hone_le : 1 ≤ avgRateTilde γs k * ((1 - β) * C) :=
        one_le_avgRateTilde_mul_of_le_inactiveThreshold hγ_pos hTw hβ₁ hC hk_le
      have htilde_le := avgRateTilde_warmupLr_le hγ_pos hTw k
      have hprod_le :
          (γs k) ^ 2 * L ≤ γ * (1 - β) * C * (3 * (1 / ((k : ℝ) + 1))) := by
        have h1 : (γs k) ^ 2 * L ≤ γs k := by
          calc
            (γs k) ^ 2 * L = γs k * (γs k * L) := by ring
            _ ≤ γs k * 1 := mul_le_mul_of_nonneg_left hγkL hγk_nn
            _ = γs k := mul_one _
        have h2 : γs k ≤ γs k * (avgRateTilde γs k * ((1 - β) * C)) := by
          calc
            γs k = γs k * 1 := (mul_one _).symm
            _ ≤ γs k * (avgRateTilde γs k * ((1 - β) * C)) :=
                mul_le_mul_of_nonneg_left hone_le hγk_nn
        have h3 : γs k * (avgRateTilde γs k * ((1 - β) * C)) ≤
            γ * ((6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) * ((1 - β) * C)) :=
          mul_le_mul hγk_le_γ
            (mul_le_mul_of_nonneg_right htilde_le (mul_nonneg h1β_pos.le hC.le))
            (mul_nonneg (avgRateTilde_nonneg γs k) (mul_nonneg h1β_pos.le hC.le))
            hγ_pos.le
        have h4 :
            γ * ((6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) * ((1 - β) * C)) ≤
              γ * (1 - β) * C * (3 * (1 / ((k : ℝ) + 1))) := by
          have hmul := mul_le_mul_of_nonneg_left hfrac_le
            (by positivity : 0 ≤ γ * (1 - β) * C)
          linarith [show γ * ((6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) *
            ((1 - β) * C)) = γ * (1 - β) * C *
            (6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) by ring]
        linarith
      have hdecomp :
          (γs k) ^ 2 * L * σ ^ 2 / 2 =
            (β * (2 - β) * σ ^ 2 / 2) * ((γs k) ^ 2 * L) +
              (L * (1 - β) ^ 2 * σ ^ 2 / 2) * (γs k) ^ 2 := by ring
      rw [hdecomp]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        (mul_le_mul_of_nonneg_left hγk2_le (by positivity))
    · have hcs_nn : 0 ≤ cs k := avgRate_nonneg γs hβ₁ hC k
      have hcs_le := avgRate_warmupLr_le hγ_pos hTw hβ₁ hC k
      have h1_le : 1 + γs k * L * (1 - β) ≤ 2 - β := by
        have : γs k * L * (1 - β) ≤ 1 * (1 - β) :=
          mul_le_mul_of_nonneg_right hγkL h1β_pos.le
        linarith
      have hstep1 :
          (γs k * σ ^ 2 / 2) *
              (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2) ≤
            (β * (2 - β) * σ ^ 2 / 2) * (γs k * cs k) +
              (L * (1 - β) ^ 2 * σ ^ 2 / 2) * (γs k) ^ 2 := by
        have hinner :
            β * (1 + γs k * L * (1 - β)) * cs k ≤ β * (2 - β) * cs k := by
          have := mul_le_mul_of_nonneg_left h1_le hβ₀
          exact mul_le_mul_of_nonneg_right this hcs_nn
        have hmul := mul_le_mul_of_nonneg_left
          (add_le_add_right hinner (γs k * L * (1 - β) ^ 2))
          (by positivity : 0 ≤ γs k * σ ^ 2 / 2)
        linarith [show (γs k * σ ^ 2 / 2) * (β * (2 - β) * cs k + γs k * L * (1 - β) ^ 2) =
          (β * (2 - β) * σ ^ 2 / 2) * (γs k * cs k) +
            (L * (1 - β) ^ 2 * σ ^ 2 / 2) * (γs k) ^ 2 by ring]
      have hγc_le : γs k * cs k ≤ γ * (1 - β) * C * (3 * (1 / ((k : ℝ) + 1))) := by
        calc
          γs k * cs k
              ≤ γ * (6 * (1 - β) * C * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) :=
                mul_le_mul hγk_le_γ hcs_le hcs_nn hγ_pos.le
          _ = γ * (1 - β) * C * (6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by
                ring
          _ ≤ γ * (1 - β) * C * (3 * (1 / ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      calc
        (γs k * σ ^ 2 / 2) * (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2)
            ≤ (β * (2 - β) * σ ^ 2 / 2) * (γs k * cs k) +
                (L * (1 - β) ^ 2 * σ ^ 2 / 2) * (γs k) ^ 2 := hstep1
        _ ≤ (β * (2 - β) * σ ^ 2 / 2) * (γ * (1 - β) * C * (3 * (1 / ((k : ℝ) + 1)))) +
              (L * (1 - β) ^ 2 * σ ^ 2 / 2) * γ ^ 2 :=
            add_le_add
              (mul_le_mul_of_nonneg_left hγc_le (by positivity))
              (mul_le_mul_of_nonneg_left hγk2_le (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun k _ ↦ hterm k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hharm := harmonic_sum_range_le_one_add_log hT
  have hmul_harm := mul_le_mul_of_nonneg_left hharm
    (by positivity : 0 ≤ (β * (2 - β) * σ ^ 2 / 2) * (γ * (1 - β) * C * 3))
  linarith [show (β * (2 - β) * σ ^ 2 / 2) * (γ * (1 - β) * C * 3 * (1 + Real.log (T : ℝ))) +
    (L * (1 - β) ^ 2 * σ ^ 2 / 2) * ((T : ℝ) * γ ^ 2) =
    3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
      γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2 by ring]

private lemma min_grad_sq_le_of_weighted_sum_bound {g : ℕ → ℝ} {γ β L C σ f_init extra : ℝ}
    {Tw T m₀ : ℕ} (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hγ_pos : 0 < γ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hg_nn : ∀ k : ℕ, 0 ≤ g k)
    (hsum :
      ∑ k ∈ Finset.range T,
        (if k < m₀ then warmupLr γ Tw k / 2 else warmupLr γ Tw k * (1 - β) / 2) * g k ≤
      f_init + extra +
        3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
        γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2) :
    let pw := warmupRatio Tw T
    let bound := (2 * f_init + 2 * extra) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
      γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
      3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))
    sInf (g '' Set.Iio T) ≤ bound ∧ ∃ k < T, g k ≤ bound := by
  dsimp only
  set pw := warmupRatio Tw T
  set a : ℕ → ℝ := fun k ↦
    if k < m₀ then warmupLr γ Tw k / 2 else warmupLr γ Tw k * (1 - β) / 2
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have ha_ge : ∀ k : ℕ, warmupLr γ Tw k * (1 - β) / 2 ≤ a k := by
    intro k
    dsimp only [a]
    split_ifs
    · have hγk : 0 < warmupLr γ Tw k := warmupLr_pos hγ_pos hTw k
      nlinarith
    · exact le_rfl
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    have hγk : 0 < warmupLr γ Tw k := warmupLr_pos hγ_pos hTw k
    exact le_trans (by positivity) (ha_ge k)
  let S_post : Finset ℕ := Finset.Ico (Tw - 1) T
  have hS_ne : S_post.Nonempty := ⟨Tw - 1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  have hS_sub : S_post ⊆ Finset.range T := by
    intro k hk
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image S_post g hS_ne
  have hk₀_lt : k₀ < T := (Finset.mem_Ico.1 hk₀_mem).2
  have hpost_le : ∑ k ∈ S_post, (γ * (1 - β) / 2) * g k₀ ≤ ∑ k ∈ Finset.range T, a k * g k := by
    calc
      ∑ k ∈ S_post, (γ * (1 - β) / 2) * g k₀
          ≤ ∑ k ∈ S_post, (γ * (1 - β) / 2) * g k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact mul_le_mul_of_nonneg_left (hk₀_min k hk) (by positivity)
      _ ≤ ∑ k ∈ S_post, a k * g k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hge : Tw - 1 ≤ k := (Finset.mem_Ico.1 hk).1
            have hγ_eq : warmupLr γ Tw k = γ := warmupLr_eq_of_ge hTw hge
            exact mul_le_mul_of_nonneg_right (hγ_eq ▸ ha_ge k) (hg_nn k)
      _ ≤ ∑ k ∈ Finset.range T, a k * g k :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦
              mul_nonneg (ha_nn k) (hg_nn k)
  have hcard : (S_post.card : ℝ) = (1 - pw) * (T : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (by omega : Tw - 1 ≤ T), Nat.cast_sub hTw, Nat.cast_one,
      one_sub_warmupRatio_mul hT]
    ring
  have h1pwT_pos : 0 < (1 - pw) * (T : ℝ) := one_sub_warmupRatio_mul_pos hT hTwT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have h1pw_pos : 0 < 1 - pw := pos_of_mul_pos_left h1pwT_pos hT_pos.le
  have hD_pos : 0 < γ * (1 - β) * (1 - pw) * (T : ℝ) := by
    have : γ * (1 - β) * (1 - pw) * (T : ℝ) = (γ * (1 - β)) * ((1 - pw) * (T : ℝ)) := by ring
    rw [this]
    exact mul_pos (mul_pos hγ_pos h1β_pos) h1pwT_pos
  have hsum_post : ∑ k ∈ S_post, (γ * (1 - β) / 2) * g k₀ =
      (γ * (1 - β) * (1 - pw) * (T : ℝ) / 2) * g k₀ := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hmul_le :
      g k₀ * (γ * (1 - β) * (1 - pw) * (T : ℝ) / 2) ≤
        f_init + extra +
          3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
          γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2 := by
    linarith [hpost_le, hsum_post, hsum]
  have hk₀_le : g k₀ ≤
      (2 * f_init + 2 * extra) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
        γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) := by
    rw [← le_div_iff₀ (half_pos hD_pos)] at hmul_le
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    have h1β_ne : 1 - β ≠ 0 := h1β_pos.ne'
    have h1pw_ne : 1 - pw ≠ 0 := h1pw_pos.ne'
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hrhs_eq :
        (f_init + extra +
            3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
            γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2) /
          (γ * (1 - β) * (1 - pw) * (T : ℝ) / 2) =
        (2 * f_init + 2 * extra) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
          γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
          3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) := by
      field_simp [hγ_ne, h1β_ne, h1pw_ne, hT_ne]
      ring
    rwa [hrhs_eq] at hmul_le
  have hbdd : BddBelow (g '' Set.Iio T) := ⟨0, by rintro _ ⟨k, _, rfl⟩; exact hg_nn k⟩
  exact ⟨(csInf_le hbdd ⟨k₀, hk₀_lt, rfl⟩).trans hk₀_le, ⟨k₀, hk₀_lt, hk₀_le⟩⟩

/-- Master nonconvex convergence rate theorem for `SF-SGD` under warmup learning rates and
decoupled averaging rates. -/
theorem sfsgd_master_convergence {L γ β C σ f_star : ℝ} {Tw T : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / L)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hf_star : ∀ w : E, f_star ≤ f w)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    let Y := fun k ω ↦
      sfsgdY gradOracle x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) ζ ω k
    let pw := warmupRatio Tw T
    let bound := 2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
      γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
      3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))
    sInf ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) ≤ bound ∧
      ∃ k < T, ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ ≤ bound := by
  dsimp only
  set γs := warmupLr γ Tw
  set cs := avgRate γs β C
  set m₀ := inactivePhaseEnd β C Tw
  set X : ℕ → Ω → E := fun k ω ↦ sfsgdX gradOracle x₀ β γs cs ζ ω k
  set Y : ℕ → Ω → E := fun k ω ↦ sfsgdY gradOracle x₀ β γs cs ζ ω k
  set Z : ℕ → Ω → E := fun k ω ↦ sfsgdZ gradOracle x₀ β γs cs ζ ω k
  set V : ℕ → Ω → ℝ := fun k ω ↦
    lyapPotential f f_star (lyapCoeff L β γs cs m₀ k) (X k ω) (Y k ω) (Z k ω)
  set g : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ
  set a : ℕ → ℝ := fun k ↦ if k < m₀ then γs k / 2 else γs k * (1 - β) / 2
  set b : ℕ → ℝ := fun k ↦ if k < m₀ then (γs k) ^ 2 * L * σ ^ 2 / 2
    else (γs k * σ ^ 2 / 2) * (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2)
  have hstep : ∀ k : ℕ, a k * g k ≤ (∫ ω, V k ω ∂ℙ - ∫ ω, V (k + 1) ω ∂ℙ) + b k := by
    intro k
    have hdesc := sfsgd_lyapunov_descent hf hL hγ_pos hγ_le hTw hβ₀ hβ₁ hC f_star hseq x₀ k
    simp only [sfsgdLyapPotential_apply] at hdesc
    dsimp only [a, b, g]
    split_ifs with hk
    · linarith [hdesc.2 hk]
    · linarith [hdesc.1 (not_lt.1 hk)]
  have hsum_step : ∑ k ∈ Finset.range T, a k * g k ≤
      (∫ ω, V 0 ω ∂ℙ - ∫ ω, V T ω ∂ℙ) + ∑ k ∈ Finset.range T, b k := by
    calc
      ∑ k ∈ Finset.range T, a k * g k
          ≤ ∑ k ∈ Finset.range T, ((∫ ω, V k ω ∂ℙ - ∫ ω, V (k + 1) ω ∂ℙ) + b k) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (∑ k ∈ Finset.range T, (∫ ω, V k ω ∂ℙ - ∫ ω, V (k + 1) ω ∂ℙ)) +
            ∑ k ∈ Finset.range T, b k := Finset.sum_add_distrib
      _ = (∫ ω, V 0 ω ∂ℙ - ∫ ω, V T ω ∂ℙ) + ∑ k ∈ Finset.range T, b k := by
            rw [Finset.sum_range_sub' (fun k ↦ ∫ ω, V k ω ∂ℙ) T]
  have hV0 : ∫ ω, V 0 ω ∂ℙ = f x₀ - f_star := by
    have hV0_eq : (fun ω ↦ V 0 ω) = fun _ : Ω ↦ f x₀ - f_star := by
      ext ω
      dsimp only [V, X, Y, Z]
      rw [lyapPotential_apply, sfsgdX_zero, sfsgdZ_zero, sfsgdY_zero, sub_self, norm_zero]
      ring
    rw [hV0_eq, integral_const, probReal_univ, one_smul]
  have hVT : 0 ≤ ∫ ω, V T ω ∂ℙ := by
    refine integral_nonneg (μ := ℙ) fun ω ↦ ?_
    change 0 ≤ V T ω
    dsimp only [V]
    rw [lyapPotential_apply]
    have h1 : 0 ≤ f (Y T ω) - f_star := sub_nonneg.2 (hf_star (Y T ω))
    have hα : 0 ≤ lyapCoeff L β γs cs m₀ T :=
      lyapCoeff_warmup_nonneg hL hγ_pos hγ_le hTw hβ₀ hβ₁ hC T
    have h2 : 0 ≤ lyapCoeff L β γs cs m₀ T * ‖Z T ω - X T ω‖ ^ 2 :=
      mul_nonneg hα (sq_nonneg _)
    linarith
  have hb_sum := sum_lyap_noise_bound (γ := γ) (β := β) (C := C) (σ := σ) (Tw := Tw)
    hT hTw hL hγ_pos hγ_le hβ₀ hβ₁ hC
  dsimp only at hb_sum
  have hsum_weighted : ∑ k ∈ Finset.range T, a k * g k ≤
      (f x₀ - f_star) + 0 +
        3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
        γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2 := by
    linarith [hsum_step, hV0, hVT, hb_sum]
  have hres := min_grad_sq_le_of_weighted_sum_bound (g := g) (extra := 0) hT hTw hTwT hγ_pos hβ₀
    hβ₁ (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_weighted
  simpa only [mul_zero, add_zero] using hres

/-- Optimal $O(1/\sqrt{T})$ nonconvex convergence rate for `SF-SGD` with
`γ = min (1 / L) (1 / ((1 - β) * Real.sqrt T))` and `A = max 1 (L / (1 - β))`. -/
theorem sfsgd_convergence_rate {L β C σ f_star : ℝ} {Tw T : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hf_star : ∀ w : E, f_star ≤ f w)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    let γ := min (1 / L) (1 / ((1 - β) * Real.sqrt (T : ℝ)))
    let Y := fun k ω ↦
      sfsgdY gradOracle x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) ζ ω k
    let pw := warmupRatio Tw T
    let A := max 1 (L / (1 - β))
    let bound := (2 * A * (f x₀ - f_star) + L * σ ^ 2) / ((1 - pw) * Real.sqrt (T : ℝ)) +
      3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))
    sInf ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) ≤ bound ∧
      ∃ k < T, ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ ≤ bound := by
  dsimp only
  set γ := min (1 / L) (1 / ((1 - β) * Real.sqrt (T : ℝ)))
  set pw := warmupRatio Tw T
  set A := max 1 (L / (1 - β))
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hγ_pos : 0 < γ := lt_min (one_div_pos.2 hL) (one_div_pos.2 (mul_pos h1β_pos hsqrt_pos))
  have hγ_le_L : γ ≤ 1 / L := min_le_left _ _
  have hγ_le_T : γ ≤ 1 / ((1 - β) * Real.sqrt (T : ℝ)) := min_le_right _ _
  have hm := sfsgd_master_convergence hT hTw hTwT hf hL hγ_pos hγ_le_L hβ₀ hβ₁ hC hf_star hseq x₀
  dsimp only at hm
  have h1pwT_pos : 0 < (1 - pw) * (T : ℝ) := one_sub_warmupRatio_mul_pos hT hTwT
  have h1pw_pos : 0 < 1 - pw := pos_of_mul_pos_left h1pwT_pos hT_pos.le
  have h1β_ne : 1 - β ≠ 0 := h1β_pos.ne'
  have h1pw_ne : 1 - pw ≠ 0 := h1pw_pos.ne'
  have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hterm2 :
      γ * L * (1 - β) * σ ^ 2 / (1 - pw) ≤ L * σ ^ 2 / ((1 - pw) * Real.sqrt (T : ℝ)) := by
    have hnum : γ * L * (1 - β) * σ ^ 2 ≤ L * σ ^ 2 / Real.sqrt (T : ℝ) := by
      calc
        γ * L * (1 - β) * σ ^ 2
            ≤ (1 / ((1 - β) * Real.sqrt (T : ℝ))) * L * (1 - β) * σ ^ 2 := by
              gcongr
        _ = L * σ ^ 2 / Real.sqrt (T : ℝ) := by
              field_simp [h1β_ne, hsqrt_ne]
    calc
      γ * L * (1 - β) * σ ^ 2 / (1 - pw)
          ≤ (L * σ ^ 2 / Real.sqrt (T : ℝ)) / (1 - pw) :=
            div_le_div_of_nonneg_right hnum h1pw_pos.le
      _ = L * σ ^ 2 / ((1 - pw) * Real.sqrt (T : ℝ)) := by
            field_simp [h1pw_ne, hsqrt_ne]
  have hf_diff : 0 ≤ f x₀ - f_star := sub_nonneg.2 (hf_star x₀)
  have hterm1 :
      2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) ≤
        2 * A * (f x₀ - f_star) / ((1 - pw) * Real.sqrt (T : ℝ)) := by
    rcases le_total (1 / ((1 - β) * Real.sqrt (T : ℝ))) (1 / L) with hcase | hcase
    · have hγ_eq : γ = 1 / ((1 - β) * Real.sqrt (T : ℝ)) := min_eq_right hcase
      have hden_eq : γ * (1 - β) * (1 - pw) * (T : ℝ) = (1 - pw) * Real.sqrt (T : ℝ) := by
        rw [hγ_eq]
        have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
        calc
          1 / ((1 - β) * Real.sqrt (T : ℝ)) * (1 - β) * (1 - pw) * (T : ℝ)
              = 1 / ((1 - β) * Real.sqrt (T : ℝ)) * (1 - β) * (1 - pw) *
                  (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by rw [hsq]
          _ = (1 - pw) * Real.sqrt (T : ℝ) := by field_simp [h1β_ne, hsqrt_ne]
      rw [hden_eq]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg h1pw_pos.le hsqrt_pos.le)
      have h1_le_A : 1 ≤ A := le_max_left 1 _
      nlinarith
    · have hγ_eq : γ = 1 / L := min_eq_left hcase
      have hsqrt_le_T : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
        have hsq_le : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        calc
          Real.sqrt (T : ℝ) ≤ Real.sqrt ((T : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = (T : ℝ) := Real.sqrt_sq hT_pos.le
      have hLβ_le_A : L / (1 - β) ≤ A := le_max_right 1 _
      have hrew :
          2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) =
            2 * (L / (1 - β)) * (f x₀ - f_star) / ((1 - pw) * (T : ℝ)) := by
        rw [hγ_eq]
        field_simp [hL_ne, h1β_ne, h1pw_ne, hT_ne]
      rw [hrew]
      calc
        2 * (L / (1 - β)) * (f x₀ - f_star) / ((1 - pw) * (T : ℝ))
            ≤ 2 * A * (f x₀ - f_star) / ((1 - pw) * (T : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ h1pwT_pos.le
              have : 0 ≤ 2 * (f x₀ - f_star) := by linarith
              nlinarith
        _ ≤ 2 * A * (f x₀ - f_star) / ((1 - pw) * Real.sqrt (T : ℝ)) := by
              refine div_le_div_of_nonneg_left (by positivity)
                (mul_pos h1pw_pos hsqrt_pos) (mul_le_mul_of_nonneg_left hsqrt_le_T h1pw_pos.le)
  have hcombine :
      2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
          γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
          3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) ≤
        (2 * A * (f x₀ - f_star) + L * σ ^ 2) / ((1 - pw) * Real.sqrt (T : ℝ)) +
          3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) := by
    have hadd := add_le_add hterm1 hterm2
    rw [← add_div] at hadd
    linarith
  exact ⟨hm.1.trans hcombine, let ⟨k, hk, hgk⟩ := hm.2; ⟨k, hk, hgk.trans hcombine⟩⟩

/-- Large-horizon refinement of `sfsgd_convergence_rate`: when `L ^ 2 / (1 - β) ^ 2 ≤ T`, the
`O(1 / √T)` convergence bound holds with `1` in place of `A = max 1 (L / (1 - β))`. -/
theorem sfsgd_convergence_rate_large_T {L β C σ f_star : ℝ} {Tw T : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hT_large : L ^ 2 / (1 - β) ^ 2 ≤ (T : ℝ))
    (hf_star : ∀ w : E, f_star ≤ f w)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ) (x₀ : E) :
    let γ := min (1 / L) (1 / ((1 - β) * Real.sqrt (T : ℝ)))
    let Y := fun k ω ↦
      sfsgdY gradOracle x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) ζ ω k
    let pw := warmupRatio Tw T
    let bound := (2 * (f x₀ - f_star) + L * σ ^ 2) / ((1 - pw) * Real.sqrt (T : ℝ)) +
      3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))
    sInf ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) ≤ bound ∧
      ∃ k < T, ∫ ω, ‖gradient f (Y k ω)‖ ^ 2 ∂ℙ ≤ bound := by
  dsimp only
  set γ := min (1 / L) (1 / ((1 - β) * Real.sqrt (T : ℝ)))
  set pw := warmupRatio Tw T
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have h1β_ne : 1 - β ≠ 0 := h1β_pos.ne'
  have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hL_div_le : L / (1 - β) ≤ Real.sqrt (T : ℝ) := by
    have hsq_le : (L / (1 - β)) ^ 2 ≤ (Real.sqrt (T : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hT_pos.le]
      exact hT_large
    exact le_of_sq_le_sq hsq_le hsqrt_pos.le
  have hγ_case : 1 / ((1 - β) * Real.sqrt (T : ℝ)) ≤ 1 / L := by
    rw [div_le_div_iff₀ (mul_pos h1β_pos hsqrt_pos) hL, one_mul, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hL_div_le h1β_pos.le
    rwa [mul_div_cancel₀ _ h1β_ne] at hmul
  have hγ_eq : γ = 1 / ((1 - β) * Real.sqrt (T : ℝ)) := min_eq_right hγ_case
  have hγ_pos : 0 < γ := hγ_eq ▸ one_div_pos.2 (mul_pos h1β_pos hsqrt_pos)
  have hγ_le_L : γ ≤ 1 / L := min_le_left _ _
  have hm := sfsgd_master_convergence hT hTw hTwT hf hL hγ_pos hγ_le_L hβ₀ hβ₁ hC hf_star hseq x₀
  dsimp only at hm
  have h1pwT_pos : 0 < (1 - pw) * (T : ℝ) := one_sub_warmupRatio_mul_pos hT hTwT
  have h1pw_pos : 0 < 1 - pw := pos_of_mul_pos_left h1pwT_pos hT_pos.le
  have h1pw_ne : 1 - pw ≠ 0 := h1pw_pos.ne'
  have hden_eq : γ * (1 - β) * (1 - pw) * (T : ℝ) = (1 - pw) * Real.sqrt (T : ℝ) := by
    rw [hγ_eq]
    have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    calc
      1 / ((1 - β) * Real.sqrt (T : ℝ)) * (1 - β) * (1 - pw) * (T : ℝ)
          = 1 / ((1 - β) * Real.sqrt (T : ℝ)) * (1 - β) * (1 - pw) *
              (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by rw [hsq]
      _ = (1 - pw) * Real.sqrt (T : ℝ) := by field_simp [h1β_ne, hsqrt_ne]
  have hterm2_eq :
      γ * L * (1 - β) * σ ^ 2 / (1 - pw) = L * σ ^ 2 / ((1 - pw) * Real.sqrt (T : ℝ)) := by
    rw [hγ_eq]
    field_simp [h1β_ne, h1pw_ne, hsqrt_ne]
  have hcombine :
      2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
          γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
          3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) =
        (2 * (f x₀ - f_star) + L * σ ^ 2) / ((1 - pw) * Real.sqrt (T : ℝ)) +
          3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) := by
    rw [hden_eq, hterm2_eq, ← add_div]
  rwa [hcombine] at hm

/-! ### 5. Convergence Rate Preservation Under One-Time Perturbation -/

/-- Preservation of the master nonconvex convergence rate for `SF-SGD` under a zero-mean,
finite-second-moment one-time perturbation `ξ_rv` applied at `z_{m₀}`
(`m₀ = inactivePhaseEnd β C Tw`), valid for every horizon `T ≥ 1`. -/
theorem perturbed_sfsgd_convergence_rate {L γ β C σ ρ f_star : ℝ} {Tw T : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / L)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hf_star : ∀ w : E, f_star ≤ f w)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (ξ_rv : Ω → E)
    (hξ_meas : Measurable ξ_rv) (hξ_L2 : MemLp ξ_rv 2 ℙ)
    (hξ_mean : ∫ ω, ξ_rv ω ∂ℙ = 0)
    (hξ_var : ∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ ≤ ρ ^ 2)
    (hξ_indep : ProbabilityTheory.Indep (mE.comap ξ_rv)
      (⨆ i : ℕ, mΞ.comap (ζ i)) ℙ)
    (x₀ : E) :
    let m₀ := inactivePhaseEnd β C Tw
    let Y_pert := fun k ω ↦ perturbedSfsgdY gradOracle x₀ β (warmupLr γ Tw)
      (avgRate (warmupLr γ Tw) β C) ζ ω m₀ (ξ_rv ω) k
    let pw := warmupRatio Tw T
    let bound := (2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 +
        β * ρ ^ 2 / warmupLr γ Tw m₀) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
      γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
      3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))
    sInf ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) ≤ bound ∧
      ∃ k < T, ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ ≤ bound := by
  dsimp only
  set γs := warmupLr γ Tw
  set cs := avgRate γs β C
  set m₀ := inactivePhaseEnd β C Tw
  set pw := warmupRatio Tw T
  set Y_unpert : ℕ → Ω → E := fun k ω ↦ sfsgdY gradOracle x₀ β γs cs ζ ω k
  set Y_pert : ℕ → Ω → E := fun k ω ↦ perturbedSfsgdY gradOracle x₀ β γs cs ζ ω m₀ (ξ_rv ω) k
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have h1pwT_pos : 0 < (1 - pw) * (T : ℝ) := one_sub_warmupRatio_mul_pos hT hTwT
  have hD_pos : 0 < γ * (1 - β) * (1 - pw) * (T : ℝ) := by
    have : γ * (1 - β) * (1 - pw) * (T : ℝ) = (γ * (1 - β)) * ((1 - pw) * (T : ℝ)) := by ring
    rw [this]
    exact mul_pos (mul_pos hγ_pos h1β_pos) h1pwT_pos
  have hγm₀_pos : 0 < γs m₀ := warmupLr_pos hγ_pos hTw m₀
  rcases le_or_gt T m₀ with hTm₀ | hm₀T
  · have hm := sfsgd_master_convergence hT hTw hTwT hf hL hγ_pos hγ_le hβ₀ hβ₁ hC hf_star hseq x₀
    dsimp only at hm
    have hY_agree : ∀ k < T, ∀ ω : Ω, Y_pert k ω = Y_unpert k ω := by
      intro k hk ω
      exact perturbedSfsgdY_eq_sfsgdY_of_lt (lt_of_lt_of_le hk hTm₀) gradOracle x₀ β γs cs ζ ω
        (ξ_rv ω)
    have himg_eq :
        ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) =
          ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio]
      constructor <;> rintro ⟨k, hk, rfl⟩
      · exact ⟨k, hk, by simp_rw [hY_agree k hk]⟩
      · exact ⟨k, hk, by simp_rw [hY_agree k hk]⟩
    have hextra_nn :
        0 ≤ ((1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀) /
          (γ * (1 - β) * (1 - pw) * (T : ℝ)) := by
      have hnum : 0 ≤ (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀ := by positivity
      exact div_nonneg hnum hD_pos.le
    have hbound_le :
        2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
            γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
            3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) ≤
          (2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀) /
              (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
            γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
            3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ)) := by
      have hdiv :
          (2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀) /
              (γ * (1 - β) * (1 - pw) * (T : ℝ)) =
            2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
              ((1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀) /
                (γ * (1 - β) * (1 - pw) * (T : ℝ)) := by
        rw [add_assoc, add_div]
      linarith
    rw [himg_eq]
    refine ⟨hm.1.trans hbound_le, ?_⟩
    obtain ⟨k, hk, hgk⟩ := hm.2
    have hgk' : ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ ≤ _ := hgk
    refine ⟨k, hk, ?_⟩
    change ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ ≤ _
    simp_rw [hY_agree k hk]
    exact hgk'.trans hbound_le
  · let ℱ_kick : Filtration ℕ mΩ :=
      { seq := fun k ↦ sfNoiseFiltration ζ hseq.measurable_rv k ⊔ mE.comap ξ_rv
        mono' := fun _ _ hk ↦ sup_le_sup_right (sfNoiseFiltration_mono ζ hseq.measurable_rv hk) _
        le' := fun k ↦ sup_le (sfNoiseFiltration_le ζ hseq.measurable_rv k) hξ_meas.comap_le }
    have hindep_kick : ∀ k : ℕ,
        ProbabilityTheory.Indep (mΞ.comap (ζ k)) (ℱ_kick k) ℙ := by
      intro k
      have hm₁ : sfNoiseFiltration ζ hseq.measurable_rv k ≤
          ⨆ i : ℕ, mΞ.comap (ζ i) := by
        rw [sfNoiseFiltration_apply]
        exact iSup₂_le fun i _ ↦ le_iSup (fun j ↦ mΞ.comap (ζ j)) i
      have hm₂ : mΞ.comap (ζ k) ≤ ⨆ i : ℕ, mΞ.comap (ζ i) :=
        le_iSup (fun j ↦ mΞ.comap (ζ j)) k
      have h₃ : ProbabilityTheory.Indep (mE.comap ξ_rv)
          (sfNoiseFiltration ζ hseq.measurable_rv k ⊔ mΞ.comap (ζ k)) ℙ :=
        ProbabilityTheory.indep_of_indep_of_le_right hξ_indep (sup_le hm₁ hm₂)
      exact indep_sup_right_of_indep_of_indep_sup
        (sfNoiseFiltration_le ζ hseq.measurable_rv k) (hseq.measurable_rv k).comap_le
        hξ_meas.comap_le (indep_rv_sfNoiseFiltration hseq.iIndepFun hseq.measurable_rv k) h₃
    have hζ_kick : ∀ k : ℕ, Measurable[ℱ_kick (k + 1)] (ζ k) := by
      intro k
      have hle : mΞ.comap (ζ k) ≤ ℱ_kick (k + 1) := by
        have h1 : mΞ.comap (ζ k) ≤
            sfNoiseFiltration ζ hseq.measurable_rv (k + 1) := by
          rw [sfNoiseFiltration_apply]
          exact le_iSup_of_le k (le_iSup (fun _ ↦ mΞ.comap (ζ k))
            (Finset.mem_range.2 (Nat.lt_succ_self k)))
        exact h1.trans le_sup_left
      exact (comap_measurable (ζ k)).mono hle le_rfl
    set X_pert : ℕ → Ω → E := fun k ω ↦
      perturbedSfsgdX gradOracle x₀ β γs cs ζ ω m₀ (ξ_rv ω) k
    set Z_pert : ℕ → Ω → E := fun k ω ↦
      perturbedSfsgdZ gradOracle x₀ β γs cs ζ ω m₀ (ξ_rv ω) k
    set Z_eff : ℕ → Ω → E := fun k ω ↦ if k = m₀ then Z_pert k ω + ξ_rv ω else Z_pert k ω
    have hY_eff : ∀ (k : ℕ) (ω : Ω), Y_pert k ω = (1 - β) • Z_eff k ω + β • X_pert k ω := by
      intro k ω
      dsimp only [Y_pert, Z_eff, Z_pert, X_pert]
      by_cases hk : k = m₀
      · subst hk; simp [perturbedSfsgdY_at_kick]
      · simp [perturbedSfsgdY_of_ne hk, hk]
    have hstep_eff : ∀ k : ℕ, m₀ ≤ k → ∀ ω : Ω,
        (X_pert (k + 1) ω, Z_eff (k + 1) ω) =
          sfStep (γs k) (cs k) (gradOracle ((1 - β) • Z_eff k ω + β • X_pert k ω) (ζ k ω))
            (X_pert k ω, Z_eff k ω) := by
      intro k hk ω
      rw [← hY_eff k ω]
      have hsucc_ne : k + 1 ≠ m₀ := by omega
      dsimp only [X_pert, Z_eff, Z_pert]
      simp only [hsucc_ne, ↓reduceIte]
      ext
      · simp only [sfStep_apply, perturbedSfsgdX_succ]
        by_cases hkm : k = m₀
        · subst hkm; simp [Y_pert, perturbedSfsgdZ_succ_at_kick]
        · simp [Y_pert, hkm, perturbedSfsgdZ_succ_of_ne hkm]
      · simp only [sfStep_apply]
        by_cases hkm : k = m₀
        · subst hkm; simp [Y_pert, perturbedSfsgdZ_succ_at_kick]
        · simp [Y_pert, hkm, perturbedSfsgdZ_succ_of_ne hkm]
    have hξ_m : StronglyMeasurable[ℱ_kick m₀] ξ_rv := by
      have hm_comap : StronglyMeasurable[mE.comap ξ_rv] ξ_rv :=
        (comap_measurable ξ_rv).stronglyMeasurable
      exact hm_comap.mono le_sup_right
    have hXm₀_eq : X_pert m₀ = fun ω ↦ sfsgdX gradOracle x₀ β γs cs ζ ω m₀ := by
      ext ω; exact perturbedSfsgdX_eq_sfsgdX_of_le le_rfl gradOracle x₀ β γs cs ζ ω (ξ_rv ω)
    have hZm₀_eq : Z_eff m₀ = (fun ω ↦ sfsgdZ gradOracle x₀ β γs cs ζ ω m₀) + ξ_rv := by
      ext ω; dsimp only [Z_eff, Z_pert, Pi.add_apply]; simp [perturbedSfsgdZ_eq_sfsgdZ_of_le le_rfl]
    have h_meas_L2_ge : ∀ {k : ℕ}, m₀ ≤ k →
        StronglyMeasurable[ℱ_kick k] (X_pert k) ∧ StronglyMeasurable[ℱ_kick k] (Z_eff k) ∧
          MemLp (X_pert k) 2 ℙ ∧ MemLp (Z_eff k) 2 ℙ :=
      fun hk ↦ stronglyMeasurable_and_memLp_of_step hf hseq hindep_kick hζ_kick β γs cs m₀
        X_pert Z_eff
        (hXm₀_eq ▸ (stronglyMeasurable_sfsgdX hf hseq x₀ β γs cs m₀).mono le_sup_left)
        (hZm₀_eq ▸ ((stronglyMeasurable_sfsgdZ hf hseq x₀ β γs cs m₀).mono
          (le_sup_left : sfNoiseFiltration ζ hseq.measurable_rv m₀ ≤ ℱ_kick m₀)).add hξ_m)
        (hXm₀_eq ▸ memLp_sfsgdX hf hseq x₀ β γs cs m₀)
        (hZm₀_eq ▸ (memLp_sfsgdZ hf hseq x₀ β γs cs m₀).add hξ_L2)
        hstep_eff hk
    set V_unpert : ℕ → Ω → ℝ := fun k ω ↦ lyapPotential f f_star (lyapCoeff L β γs cs m₀ k)
      (sfsgdX gradOracle x₀ β γs cs ζ ω k) (sfsgdY gradOracle x₀ β γs cs ζ ω k)
      (sfsgdZ gradOracle x₀ β γs cs ζ ω k)
    set V_kick : ℕ → Ω → ℝ := fun k ω ↦ lyapPotential f f_star (lyapCoeff L β γs cs m₀ k)
      (X_pert k ω) (Y_pert k ω) (Z_eff k ω)
    have hkick_jump :
        ∫ ω, V_kick m₀ ω ∂ℙ - ∫ ω, V_unpert m₀ ω ∂ℙ ≤
          ((1 - β) ^ 2 * L / 2 + β / (2 * γs m₀)) * ρ ^ 2 := by
      have hm₀_le : (m₀ : ℤ) ≤ inactiveThreshold β C Tw + 1 := by
        rw [natCast_inactivePhaseEnd hβ₁ hTw]
      have hXZ_eq : ∀ ω : Ω,
          sfsgdX gradOracle x₀ β γs cs ζ ω m₀ = sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ := by
        intro ω; rw [sfsgdX_eq_sfX, sfsgdZ_eq_sfZ]
        exact (inactive_phase_iterates_eq hγ_pos hTw hβ₁ hC hm₀_le x₀ _).1
      have hYZ_eq : ∀ ω : Ω,
          sfsgdY gradOracle x₀ β γs cs ζ ω m₀ = sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ := by
        intro ω; rw [sfsgdY_eq_sfY, sfsgdZ_eq_sfZ]
        exact (inactive_phase_iterates_eq hγ_pos hTw hβ₁ hC hm₀_le x₀ _).2
      have hV_minus_eq : ∀ ω : Ω,
          V_unpert m₀ ω = f (sfsgdZ gradOracle x₀ β γs cs ζ ω m₀) - f_star := by
        intro ω; dsimp only [V_unpert]
        rw [lyapPotential_apply, hXZ_eq ω, hYZ_eq ω, sub_self, norm_zero]; ring
      have hV_plus_eq : ∀ ω : Ω,
          V_kick m₀ ω =
            f (sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ + (1 - β) • ξ_rv ω) - f_star +
              lyapCoeff L β γs cs m₀ m₀ * ‖ξ_rv ω‖ ^ 2 := by
        intro ω
        have hX_eq : X_pert m₀ ω = sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ :=
          (perturbedSfsgdX_eq_sfsgdX_of_le le_rfl gradOracle x₀ β γs cs ζ ω (ξ_rv ω)).trans
            (hXZ_eq ω)
        have hZ_eq : Z_eff m₀ ω = sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ + ξ_rv ω := by
          dsimp only [Z_eff, Z_pert]; simp [perturbedSfsgdZ_eq_sfsgdZ_of_le le_rfl]
        have hY_eq : Y_pert m₀ ω = sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ + (1 - β) • ξ_rv ω := by
          rw [hY_eff m₀ ω, hX_eq, hZ_eq]; module
        dsimp only [V_kick]
        rw [lyapPotential_apply, hX_eq, hZ_eq, hY_eq, add_sub_cancel_left]
      set U_grad : Ω → E := fun ω ↦ gradient f (sfsgdZ gradOracle x₀ β γs cs ζ ω m₀)
      have hU_m : StronglyMeasurable[sfNoiseFiltration ζ hseq.measurable_rv m₀] U_grad :=
        hf.continuous_grad.comp_stronglyMeasurable (stronglyMeasurable_sfsgdZ hf hseq x₀ β γs cs m₀)
      have hU_L2 : MemLp U_grad 2 ℙ :=
        memLp_grad_of_hasLipschitzGrad hf (memLp_sfsgdZ hf hseq x₀ β γs cs m₀)
      have hξ_indep_m₀ : ProbabilityTheory.Indep (mE.comap ξ_rv)
          (sfNoiseFiltration ζ hseq.measurable_rv m₀) ℙ := by
        have hm₁ : sfNoiseFiltration ζ hseq.measurable_rv m₀ ≤
            ⨆ i : ℕ, mΞ.comap (ζ i) := by
          rw [sfNoiseFiltration_apply]
          exact iSup₂_le fun i _ ↦ le_iSup (fun j ↦ mΞ.comap (ζ j)) i
        exact ProbabilityTheory.indep_of_indep_of_le_right hξ_indep hm₁
      have hξ_cond_zero : ℙ[ξ_rv | sfNoiseFiltration ζ hseq.measurable_rv m₀] =ᵐ[ℙ] 0 := by
        have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
          (X := fun _ : Ω ↦ ()) (Y := ξ_rv) (f := fun p : Unit × E ↦ p.2)
          (sfNoiseFiltration_le ζ hseq.measurable_rv m₀) measurable_const hξ_meas hξ_indep_m₀
          continuous_snd.stronglyMeasurable (hξ_L2.integrable one_le_two)
        filter_upwards [hcond] with ω hω
        rw [hω]
        change (∫ y : E, id y ∂Measure.map ξ_rv ℙ) = 0
        rw [integral_map hξ_meas.aemeasurable aestronglyMeasurable_id]
        exact hξ_mean
      have hinner_int : Integrable (fun ω ↦ ⟪U_grad ω, ξ_rv ω⟫) ℙ :=
        memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2 hξ_L2)
      have hinner_zero : ∫ ω, ⟪U_grad ω, ξ_rv ω⟫ ∂ℙ = 0 :=
        integral_inner_eq_zero_of_condExp_zero (sfNoiseFiltration_le ζ hseq.measurable_rv m₀)
          hU_m hU_L2 hξ_L2 hξ_cond_zero
      have hα_nn : 0 ≤ lyapCoeff L β γs cs m₀ m₀ :=
        lyapCoeff_warmup_nonneg hL hγ_pos hγ_le hTw hβ₀ hβ₁ hC m₀
      have hα_le : lyapCoeff L β γs cs m₀ m₀ ≤ β / (2 * γs m₀) :=
        lyapCoeff_le_of_eq hL.le hβ₀ hβ₁ hγm₀_pos (avgRate_nonneg _ hβ₁ hC m₀)
          (avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le hγ_pos hTw hβ₁ hC le_rfl)
      have hpath : ∀ ω : Ω,
          V_kick m₀ ω - V_unpert m₀ ω ≤
            (1 - β) * ⟪U_grad ω, ξ_rv ω⟫ +
              ((1 - β) ^ 2 * L / 2 + lyapCoeff L β γs cs m₀ m₀) * ‖ξ_rv ω‖ ^ 2 := by
        intro ω
        rw [hV_plus_eq ω, hV_minus_eq ω]
        have hs := hf.apply_le_add_inner_add_div_norm_sq (sfsgdZ gradOracle x₀ β γs cs ζ ω m₀)
          (sfsgdZ gradOracle x₀ β γs cs ζ ω m₀ + (1 - β) • ξ_rv ω)
        rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs] at hs
        dsimp only [U_grad]; linarith
      rcases h_meas_L2_ge le_rfl with ⟨_, _, hXm₀_L2, hZm₀_L2⟩
      have hYm₀_L2 : MemLp (Y_pert m₀) 2 ℙ := by
        have heq : Y_pert m₀ = (1 - β) • Z_eff m₀ + β • X_pert m₀ := by ext ω; exact hY_eff m₀ ω
        rw [heq]; exact (hZm₀_L2.const_smul (1 - β)).add (hXm₀_L2.const_smul β)
      have hVk_int : Integrable (V_kick m₀) ℙ :=
        integrable_lyapPotential hf f_star _ hXm₀_L2 hYm₀_L2 hZm₀_L2
      have hVu_int : Integrable (V_unpert m₀) ℙ :=
        integrable_lyapPotential hf f_star _ (memLp_sfsgdX hf hseq x₀ β γs cs m₀)
          (memLp_sfsgdY hf hseq x₀ β γs cs m₀) (memLp_sfsgdZ hf hseq x₀ β γs cs m₀)
      have hξ2_int : Integrable (fun ω ↦ ‖ξ_rv ω‖ ^ 2) ℙ := hξ_L2.integrable_norm_pow (by norm_num)
      have hrhs_int : Integrable
          (fun ω ↦ (1 - β) * ⟪U_grad ω, ξ_rv ω⟫ +
            ((1 - β) ^ 2 * L / 2 + lyapCoeff L β γs cs m₀ m₀) * ‖ξ_rv ω‖ ^ 2) ℙ :=
        (hinner_int.const_mul _).add (hξ2_int.const_mul _)
      have hint_le := integral_mono (hVk_int.sub hVu_int) hrhs_int hpath
      dsimp only [Pi.sub_apply] at hint_le
      rw [integral_sub hVk_int hVu_int, integral_add (hinner_int.const_mul _)
        (hξ2_int.const_mul _), integral_const_mul, integral_const_mul, hinner_zero, mul_zero,
        zero_add] at hint_le
      have hcoeff_nn : 0 ≤ (1 - β) ^ 2 * L / 2 + lyapCoeff L β γs cs m₀ m₀ := by positivity
      calc
        ∫ ω, V_kick m₀ ω ∂ℙ - ∫ ω, V_unpert m₀ ω ∂ℙ
            ≤ ((1 - β) ^ 2 * L / 2 + lyapCoeff L β γs cs m₀ m₀) * ∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ := hint_le
        _ ≤ ((1 - β) ^ 2 * L / 2 + lyapCoeff L β γs cs m₀ m₀) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_left hξ_var hcoeff_nn
        _ ≤ ((1 - β) ^ 2 * L / 2 + β / (2 * γs m₀)) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
    set U : ℕ → Ω → ℝ := fun k ω ↦ if k < m₀ then V_unpert k ω else V_kick k ω
    set g : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ
    set a : ℕ → ℝ := fun k ↦ if k < m₀ then γs k / 2 else γs k * (1 - β) / 2
    set b : ℕ → ℝ := fun k ↦ if k < m₀ then (γs k) ^ 2 * L * σ ^ 2 / 2
      else (γs k * σ ^ 2 / 2) * (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2)
    set kick_err : ℝ := ((1 - β) ^ 2 * L / 2 + β / (2 * γs m₀)) * ρ ^ 2
    have hstep_ge : ∀ k : ℕ, m₀ ≤ k →
        ∫ ω, V_kick (k + 1) ω ∂ℙ - ∫ ω, V_kick k ω ∂ℙ ≤ -a k * g k + b k := by
      intro k hk
      rcases h_meas_L2_ge hk with ⟨hXk_m, hZk_m, hXk_L2, hZk_L2⟩
      have hdesc := sfStep_expected_lyap_descent_of_ge hf hL hβ₀ hβ₁
        (fun j _ ↦ warmupLr_pos hγ_pos hTw j)
        (fun j _ ↦ (warmupLr_le hγ_pos.le Tw j).trans hγ_le)
        ((warmupLr_monotone hγ_pos.le Tw).monotoneOn _)
        (fun j hj ↦ ⟨avgRate_nonneg _ hβ₁ hC j,
          avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le hγ_pos hTw hβ₁ hC hj⟩)
        ((antitone_avgRate_warmupLr hγ_pos hTw hβ₁ hC).antitoneOn _) hk f_star hseq
        (hindep_kick k) hXk_m hZk_m hXk_L2 hZk_L2 (hstep_eff k hk)
      dsimp only at hdesc
      simp_rw [← hY_eff] at hdesc
      have hnot : ¬ (k < m₀) := not_lt.2 hk
      dsimp only [a, b, g, V_kick]
      rw [ite_eq_right hnot, ite_eq_right hnot]
      linarith
    have hUT : 0 ≤ ∫ ω, U T ω ∂ℙ := by
      refine integral_nonneg (μ := ℙ) fun ω ↦ ?_
      change 0 ≤ U T ω
      dsimp only [U]
      rw [ite_eq_right (not_lt.2 hm₀T.le)]
      dsimp only [V_kick]
      rw [lyapPotential_apply]
      have h1 : 0 ≤ f (Y_pert T ω) - f_star := sub_nonneg.2 (hf_star (Y_pert T ω))
      have hα : 0 ≤ lyapCoeff L β γs cs m₀ T :=
        lyapCoeff_warmup_nonneg hL hγ_pos hγ_le hTw hβ₀ hβ₁ hC T
      have h2 : 0 ≤ lyapCoeff L β γs cs m₀ T * ‖Z_eff T ω - X_pert T ω‖ ^ 2 :=
        mul_nonneg hα (sq_nonneg _)
      linarith
    have hV_unpert0 : ∫ ω, V_unpert 0 ω ∂ℙ = f x₀ - f_star := by
      have heq : V_unpert 0 = fun _ : Ω ↦ f x₀ - f_star := by
        ext ω; dsimp only [V_unpert]
        rw [lyapPotential_apply, sfsgdX_zero, sfsgdZ_zero, sfsgdY_zero, sub_self, norm_zero]; ring
      rw [heq, integral_const, probReal_univ, one_smul]
    have hsum_weighted : ∑ k ∈ Finset.range T, a k * g k ≤
        (f x₀ - f_star) + kick_err + ∑ k ∈ Finset.range T, b k := by
      rcases Nat.eq_zero_or_pos m₀ with hm₀_zero | hm₀_pos
      · have hU0 : ∫ ω, U 0 ω ∂ℙ ≤ (f x₀ - f_star) + kick_err := by
          have heq : U 0 = V_kick 0 := by ext ω; dsimp only [U]; rw [ite_eq_right (by omega)]
          rw [heq]
          have hkj := hkick_jump
          rw [hm₀_zero, hV_unpert0] at hkj
          linarith
        have hstep_all : ∀ k ∈ Finset.range T,
            a k * g k ≤ (∫ ω, U k ω ∂ℙ - ∫ ω, U (k + 1) ω ∂ℙ) + b k := by
          intro k _
          have heq1 : U k = V_kick k := by ext ω; dsimp only [U]; rw [ite_eq_right (by omega)]
          have heq2 : U (k + 1) = V_kick (k + 1) := by
            ext ω; dsimp only [U]; rw [ite_eq_right (by omega)]
          rw [heq1, heq2]; linarith [hstep_ge k (by omega)]
        have hsum := Finset.sum_le_sum hstep_all
        rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ ∫ ω, U k ω ∂ℙ) T] at hsum
        linarith
      · have hU0 : ∫ ω, U 0 ω ∂ℙ = f x₀ - f_star := by
          have heq : U 0 = V_unpert 0 := by ext ω; dsimp only [U]; rw [ite_eq_left hm₀_pos]
          rw [heq, hV_unpert0]
        have hstep_all : ∀ k ∈ Finset.range T,
            a k * g k ≤ (if k = m₀ - 1 then kick_err else 0) +
              (∫ ω, U k ω ∂ℙ - ∫ ω, U (k + 1) ω ∂ℙ) + b k := by
          intro k _
          by_cases hk_eq : k = m₀ - 1
          · have hk_lt : k < m₀ := by omega
            have hk1_eq : k + 1 = m₀ := by omega
            have heq1 : U k = V_unpert k := by ext ω; dsimp only [U]; rw [ite_eq_left hk_lt]
            have heq2 : U (k + 1) = V_kick m₀ := by
              ext ω; dsimp only [U]; rw [ite_eq_right (by omega), hk1_eq]
            rw [ite_eq_left hk_eq, heq1, heq2]
            have hdesc := sfsgd_lyapunov_descent_of_lt hf hL hγ_pos hγ_le hTw hβ₁ hC hk_lt
              f_star hseq x₀
            simp only [sfsgdLyapPotential_apply] at hdesc
            have hg_eq : g k = ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γs cs ζ ω k)‖ ^ 2 ∂ℙ := by
              dsimp only [g, Y_pert]
              refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
              dsimp only
              rw [perturbedSfsgdY_eq_sfsgdY_of_lt hk_lt gradOracle x₀ β γs cs ζ ω (ξ_rv ω)]
            dsimp only [a, b]; rw [ite_eq_left hk_lt, ite_eq_left hk_lt, hg_eq]
            have hdesc' : ∫ ω, V_unpert (k + 1) ω ∂ℙ - ∫ ω, V_unpert k ω ∂ℙ ≤
                -(γs k / 2) * ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γs cs ζ ω k)‖ ^ 2 ∂ℙ +
                  ((γs k) ^ 2 * L * σ ^ 2 / 2) := hdesc
            rw [hk1_eq] at hdesc'; linarith [hkick_jump, hdesc']
          · rw [ite_eq_right hk_eq, zero_add]
            rcases lt_or_ge k m₀ with hk_lt | hk_ge
            · have hk1_lt : k + 1 < m₀ := by omega
              have heq1 : U k = V_unpert k := by ext ω; dsimp only [U]; rw [ite_eq_left hk_lt]
              have heq2 : U (k + 1) = V_unpert (k + 1) := by
                ext ω; dsimp only [U]; rw [ite_eq_left hk1_lt]
              rw [heq1, heq2]
              have hdesc := sfsgd_lyapunov_descent_of_lt hf hL hγ_pos hγ_le hTw hβ₁ hC hk_lt
                f_star hseq x₀
              simp only [sfsgdLyapPotential_apply] at hdesc
              have hg_eq : g k = ∫ ω, ‖gradient f (sfsgdY gradOracle x₀ β γs cs ζ ω k)‖ ^ 2 ∂ℙ := by
                dsimp only [g, Y_pert]
                refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
                dsimp only
                rw [perturbedSfsgdY_eq_sfsgdY_of_lt hk_lt gradOracle x₀ β γs cs ζ ω (ξ_rv ω)]
              dsimp only [a, b]; rw [ite_eq_left hk_lt, ite_eq_left hk_lt, hg_eq]; linarith
            · have heq1 : U k = V_kick k := by ext ω; dsimp only [U]; rw [ite_eq_right (by omega)]
              have heq2 : U (k + 1) = V_kick (k + 1) := by
                ext ω; dsimp only [U]; rw [ite_eq_right (by omega)]
              rw [heq1, heq2]; linarith [hstep_ge k hk_ge]
        have hsum := Finset.sum_le_sum hstep_all
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range T)
          (m₀ - 1) (fun _ ↦ kick_err), ite_eq_left (Finset.mem_range.2 (by omega)),
          Finset.sum_range_sub' (fun k ↦ ∫ ω, U k ω ∂ℙ) T] at hsum
        linarith
    have hb_sum := sum_lyap_noise_bound (γ := γ) (β := β) (C := C) (σ := σ) (Tw := Tw)
      hT hTw hL hγ_pos hγ_le hβ₀ hβ₁ hC
    dsimp only at hb_sum
    have hsum_final : ∑ k ∈ Finset.range T, a k * g k ≤
        (f x₀ - f_star) + kick_err +
          3 * γ * β * (1 - β) * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
          γ ^ 2 * L * (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) / 2 := by
      linarith
    have hres := min_grad_sq_le_of_weighted_sum_bound (g := g) (extra := kick_err) hT hTw hTwT
      hγ_pos hβ₀ hβ₁ (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_final
    have h2extra : 2 * (f x₀ - f_star) + 2 * kick_err =
        2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀ := by
      dsimp only [kick_err]
      have hγ_ne : γs m₀ ≠ 0 := hγm₀_pos.ne'
      field_simp [hγ_ne]
      ring
    simpa only [h2extra] using hres

/-- Corollary of `perturbed_sfsgd_convergence_rate` when the perturbation second moment satisfies
`∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ ≤ warmupLr γ Tw (inactivePhaseEnd β C Tw)`: the perturbation overhead in the
numerator is at most `(1 - β) ^ 2 + β`. -/
theorem perturbed_sfsgd_convergence_rate_of_second_moment_le_lr
    {L γ β C σ f_star : ℝ} {Tw T : ℕ} {f : E → ℝ}
    {gradOracle : E → Ξ → E} {ζ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / L)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hf_star : ∀ w : E, f_star ≤ f w)
    (hseq : IsStochasticGradSeq ℙ f gradOracle σ ζ)
    (ξ_rv : Ω → E)
    (hξ_meas : Measurable ξ_rv) (hξ_L2 : MemLp ξ_rv 2 ℙ)
    (hξ_mean : ∫ ω, ξ_rv ω ∂ℙ = 0)
    (hξ_var : ∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ ≤ warmupLr γ Tw (inactivePhaseEnd β C Tw))
    (hξ_indep : ProbabilityTheory.Indep (mE.comap ξ_rv)
      (⨆ i : ℕ, mΞ.comap (ζ i)) ℙ)
    (x₀ : E) :
    let m₀ := inactivePhaseEnd β C Tw
    let Y_pert := fun k ω ↦ perturbedSfsgdY gradOracle x₀ β (warmupLr γ Tw)
      (avgRate (warmupLr γ Tw) β C) ζ ω m₀ (ξ_rv ω) k
    let pw := warmupRatio Tw T
    let bound := (2 * (f x₀ - f_star) + (1 - β) ^ 2 + β) /
        (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
      γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
      3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))
    sInf ((fun k : ℕ ↦ ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ) '' Set.Iio T) ≤ bound ∧
      ∃ k < T, ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ ≤ bound := by
  dsimp only
  set m₀ := inactivePhaseEnd β C Tw
  set ρ := Real.sqrt (warmupLr γ Tw m₀)
  have hγm₀_pos : 0 < warmupLr γ Tw m₀ := warmupLr_pos hγ_pos hTw m₀
  have hρ2 : ρ ^ 2 = warmupLr γ Tw m₀ := Real.sq_sqrt hγm₀_pos.le
  have hbase := perturbed_sfsgd_convergence_rate hT hTw hTwT hf hL hγ_pos hγ_le hβ₀ hβ₁ hC
    hf_star hseq ξ_rv hξ_meas hξ_L2 hξ_mean (hρ2.symm ▸ hξ_var) hξ_indep x₀
  dsimp only at hbase
  have hγm₀_le_L : warmupLr γ Tw m₀ ≤ 1 / L := (warmupLr_le hγ_pos.le Tw m₀).trans hγ_le
  have hγm₀L : warmupLr γ Tw m₀ * L ≤ 1 := (le_div_iff₀ hL).1 hγm₀_le_L
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have h1pwT_pos : 0 < (1 - warmupRatio Tw T) * (T : ℝ) := one_sub_warmupRatio_mul_pos hT hTwT
  have hD_pos : 0 < γ * (1 - β) * (1 - warmupRatio Tw T) * (T : ℝ) := by
    have : γ * (1 - β) * (1 - warmupRatio Tw T) * (T : ℝ) =
        (γ * (1 - β)) * ((1 - warmupRatio Tw T) * (T : ℝ)) := by ring
    rw [this]
    exact mul_pos (mul_pos hγ_pos h1β_pos) h1pwT_pos
  have hnum_le :
      2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / warmupLr γ Tw m₀ ≤
        2 * (f x₀ - f_star) + (1 - β) ^ 2 + β := by
    rw [hρ2, mul_div_cancel_right₀ β hγm₀_pos.ne']
    have hmul : (1 - β) ^ 2 * (warmupLr γ Tw m₀ * L) ≤ (1 - β) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hγm₀L (sq_nonneg _)
    linarith [show (1 - β) ^ 2 * L * warmupLr γ Tw m₀ =
      (1 - β) ^ 2 * (warmupLr γ Tw m₀ * L) by ring]
  have hbound_le :
      (2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / warmupLr γ Tw m₀) /
          (γ * (1 - β) * (1 - warmupRatio Tw T) * (T : ℝ)) +
        γ * L * (1 - β) * σ ^ 2 / (1 - warmupRatio Tw T) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) /
          ((1 - warmupRatio Tw T) * (T : ℝ)) ≤
      (2 * (f x₀ - f_star) + (1 - β) ^ 2 + β) /
          (γ * (1 - β) * (1 - warmupRatio Tw T) * (T : ℝ)) +
        γ * L * (1 - β) * σ ^ 2 / (1 - warmupRatio Tw T) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) /
          ((1 - warmupRatio Tw T) * (T : ℝ)) := by
    gcongr
  exact ⟨hbase.1.trans hbound_le, let ⟨k, hk, hgk⟩ := hbase.2; ⟨k, hk, hgk.trans hbound_le⟩⟩

end StochasticRates

section DeterministicRate

/-- Optimal $O(1/T)$ nonconvex convergence rate for deterministic `SF-GD`. -/
theorem sfgd_convergence_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {L γ β C f_star : ℝ} {Tw T : ℕ} {f : E → ℝ}
    (hT : 1 ≤ T) (hTw : 1 ≤ Tw) (hTwT : Tw ≤ T)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / L)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C)
    (hf_star : ∀ w : E, f_star ≤ f w) (x₀ : E) :
    let Y := fun k ↦ sfgdY f x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) k
    let pw := warmupRatio Tw T
    let bound := 2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ))
    sInf ((fun k : ℕ ↦ ‖gradient f (Y k)‖ ^ 2) '' Set.Iio T) ≤ bound ∧
      ∃ k < T, ‖gradient f (Y k)‖ ^ 2 ≤ bound := by
  dsimp only
  set γs := warmupLr γ Tw
  set cs := avgRate γs β C
  set m₀ := inactivePhaseEnd β C Tw
  set X : ℕ → E := sfgdX f x₀ β γs cs
  set Y : ℕ → E := sfgdY f x₀ β γs cs
  set Z : ℕ → E := sfgdZ f x₀ β γs cs
  set V : ℕ → ℝ := fun k ↦ lyapPotential f f_star (lyapCoeff L β γs cs m₀ k) (X k) (Y k) (Z k)
  set g : ℕ → ℝ := fun k ↦ ‖gradient f (Y k)‖ ^ 2
  set a : ℕ → ℝ := fun k ↦ if k < m₀ then γs k / 2 else γs k * (1 - β) / 2
  have hstep : ∀ k : ℕ, a k * g k ≤ V k - V (k + 1) := by
    intro k
    dsimp only [a, g, V, X, Y, Z]
    split_ifs with hk
    · have hdesc := sfgd_lyapPotential_succ_sub_le_of_lt (β := β) hf hL (warmupLr_pos hγ_pos hTw k)
        ((warmupLr_le hγ_pos.le Tw k).trans hγ_le) hk
        (fun j hj ↦ avgRate_warmupLr_eq_one_of_lt_inactivePhaseEnd hγ_pos hTw hβ₁ hC
          (lt_of_le_of_lt hj hk)) f_star x₀
      linarith
    · have hdesc := sfgd_lyapPotential_succ_sub_le_of_ge hf hL hβ₀ hβ₁
        (fun j _ ↦ warmupLr_pos hγ_pos hTw j)
        (fun j _ ↦ (warmupLr_le hγ_pos.le Tw j).trans hγ_le)
        ((warmupLr_monotone hγ_pos.le Tw).monotoneOn _)
        (fun j hj ↦ ⟨avgRate_nonneg _ hβ₁ hC j,
          avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le hγ_pos hTw hβ₁ hC hj⟩)
        ((antitone_avgRate_warmupLr hγ_pos hTw hβ₁ hC).antitoneOn _) (not_lt.1 hk) f_star x₀
      linarith
  have hsum_step : ∑ k ∈ Finset.range T, a k * g k ≤ V 0 - V T := by
    calc
      ∑ k ∈ Finset.range T, a k * g k
          ≤ ∑ k ∈ Finset.range T, (V k - V (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = V 0 - V T := Finset.sum_range_sub' V T
  have hV0 : V 0 = f x₀ - f_star := by
    dsimp only [V, X, Y, Z]
    rw [lyapPotential_apply, sfgdX_zero, sfgdZ_zero, sfgdY_zero, sub_self, norm_zero]
    ring
  have hVT : 0 ≤ V T := by
    dsimp only [V]
    rw [lyapPotential_apply]
    have h1 : 0 ≤ f (Y T) - f_star := sub_nonneg.2 (hf_star (Y T))
    have hα : 0 ≤ lyapCoeff L β γs cs m₀ T :=
      lyapCoeff_warmup_nonneg hL hγ_pos hγ_le hTw hβ₀ hβ₁ hC T
    have h2 : 0 ≤ lyapCoeff L β γs cs m₀ T * ‖Z T - X T‖ ^ 2 := mul_nonneg hα (sq_nonneg _)
    linarith
  have hsum_weighted : ∑ k ∈ Finset.range T, a k * g k ≤
      (f x₀ - f_star) + 0 +
        3 * γ * β * (1 - β) * (2 - β) * C * (0 : ℝ) ^ 2 * (1 + Real.log (T : ℝ)) / 2 +
        γ ^ 2 * L * (1 - β) ^ 2 * (0 : ℝ) ^ 2 * (T : ℝ) / 2 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero]
    linarith [hsum_step, hV0, hVT]
  have hres := min_grad_sq_le_of_weighted_sum_bound (g := g) (σ := 0) (extra := 0)
    hT hTw hTwT hγ_pos hβ₀ hβ₁ (fun _ ↦ sq_nonneg _) hsum_weighted
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    zero_div, add_zero] using hres

end DeterministicRate

/-! ### 6. Stochastic Joint-Hypothesis Witness -/

section StochasticWitness

/-- Unconditional, standard-Lean-axioms-only non-degenerate joint-hypothesis witness for
`IsUnbiasedBoundedVarOracle`, `IsStochasticGradSeq`, and all stochastic and perturbed `SF-SGD`
convergence theorems (`sfsgd_lyapunov_descent`, `sfsgd_master_convergence`,
`sfsgd_convergence_rate`, `sfsgd_convergence_rate_large_T`, `perturbed_sfsgd_convergence_rate`,
and `perturbed_sfsgd_convergence_rate_of_second_moment_le_lr`). -/
theorem sfsgd_stochastic_joint_nonvacuity :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let L : ℝ := 1
    let f_star : ℝ := 0
    let γ : ℝ := 1
    let β : ℝ := 1 / 2
    let C : ℝ := 1
    let σ : ℝ := 1
    let ρ : ℝ := 1 / 2
    let Tw : ℕ := 2
    let T : ℕ := 4
    let coin : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let Ω := Option ℕ → Bool
    let ℙ : Measure Ω := Measure.infinitePi (fun _ : Option ℕ ↦ coin)
    let ζ : ℕ → Ω → Bool := fun k ω ↦ ω (some k)
    let gradOracle : E → Bool → E := fun x z ↦ gradient f x + if z then e₀ else -e₀
    let ξ_rv : Ω → E := fun ω ↦ (if ω none then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀
    let x₀ : E := e₀
    Nontrivial E ∧
      IsProbabilityMeasure ℙ ∧
      (1 ≤ T ∧ 1 ≤ Tw ∧ Tw ≤ T) ∧
      (0 < L ∧ 0 < γ ∧ γ ≤ 1 / L ∧ 0 ≤ β ∧ β < 1 ∧ 0 < C) ∧
      (γ = min (1 / L) (1 / ((1 - β) * Real.sqrt (T : ℝ)))) ∧
      (L ^ 2 / (1 - β) ^ 2 ≤ (T : ℝ)) ∧
      (inactivePhaseEnd β C Tw < T) ∧
      TauCeti.HasLipschitzGrad L f (gradient f) ∧
      (∀ w : E, f_star ≤ f w) ∧
      (0 < f x₀ - f_star ∧ gradient f x₀ ≠ 0) ∧
      (0 < σ ∧ IsUnbiasedBoundedVarOracle ℙ f gradOracle σ (ζ 0)) ∧
      IsStochasticGradSeq ℙ f gradOracle σ ζ ∧
      (∀ k : ℕ, ∃ ω₁ ω₂ : Ω, ζ k ω₁ ≠ ζ k ω₂) ∧
      Measurable ξ_rv ∧
      MemLp ξ_rv 2 ℙ ∧
      (∫ ω, ξ_rv ω ∂ℙ = 0) ∧
      (0 < ∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ) ∧
      (∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ ≤ ρ ^ 2) ∧
      (∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ ≤ warmupLr γ Tw (inactivePhaseEnd β C Tw)) ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap ξ_rv inferInstance)
        (⨆ i : ℕ, MeasurableSpace.comap (ζ i) inferInstance) ℙ := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set e₀ : E := EuclideanSpace.single 0 1
  set f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  set p_coin : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  set coin : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p_coin
  set Ω := Option ℕ → Bool
  set ℙ : Measure Ω := Measure.infinitePi (fun _ : Option ℕ ↦ coin)
  set ζ : ℕ → Ω → Bool := fun k ω ↦ ω (some k)
  set gradOracle : E → Bool → E := fun x z ↦ gradient f x + if z then e₀ else -e₀
  set ξ_rv : Ω → E := fun ω ↦ (if ω none then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hdir_norm : ∀ b : Bool, ‖if b then e₀ else -e₀‖ = 1 := by
    intro b; cases b <;> simp [he₀_norm]
  have hgrad_eq : gradient f = id := by
    ext x
    have hfun : f = fun y : E ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y
      dsimp only [f]
      ring
    rw [hfun, TauCeti.gradient_mul_norm_sq_add, one_smul]
    rfl
  have hf_lip : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    rw [hgrad_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_lb : ∀ w : E, (0 : ℝ) ≤ f w := fun w ↦ by dsimp only [f]; positivity
  have hx₀_nonstat : 0 < f e₀ - 0 ∧ gradient f e₀ ≠ 0 := by
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      rw [he₀_norm]
      norm_num
    · rw [hgrad_eq]
      intro h0
      have hn := congrArg norm h0
      dsimp only [id] at hn
      rw [he₀_norm, norm_zero] at hn
      norm_num at hn
  have hm₀ : inactivePhaseEnd (1 / 2) 1 2 = 0 := by
    rw [inactivePhaseEnd_def, inactiveThreshold_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 : ℝ) < 1 / (1 - 1 / 2)) h]
    decide
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmeas_oracle : Measurable (Function.uncurry gradOracle) := by
    have hun : Function.uncurry gradOracle =
        fun p : E × Bool ↦ p.1 + if p.2 then e₀ else -e₀ := by
      ext ⟨x, b⟩
      simp [gradOracle, hgrad_eq]
    rw [hun]
    exact measurable_fst.add
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then e₀ else -e₀)).comp measurable_snd)
  have hmeas_ζ : ∀ k : ℕ, Measurable (ζ k) := fun k ↦ measurable_pi_apply (some k)
  have hind_all : ProbabilityTheory.iIndepFun (fun (i : Option ℕ) (ω : Ω) ↦ ω i) ℙ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hind_ζ : ProbabilityTheory.iIndepFun ζ ℙ :=
    hind_all.precomp (Option.some_injective ℕ)
  have horacle : ∀ k : ℕ, IsUnbiasedBoundedVarOracle ℙ f gradOracle 1 (ζ k) := by
    intro k
    refine ⟨zero_le_one, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · refine MemLp.of_bound
        ((Measurable.of_discrete (f := fun b : Bool ↦ gradOracle x b)).comp
          (hmeas_ζ k)).aestronglyMeasurable
        (‖gradient f x‖ + 1) (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [gradOracle]
      exact (norm_add_le _ _).trans (by rw [hdir_norm (ζ k ω)])
    · let φ : Bool → E := fun b ↦ gradOracle x b
      have hmap : ℙ.map (ζ k) = coin :=
        Measure.infinitePi_map_eval (fun _ : Option ℕ ↦ coin) (some k)
      calc
        ∫ ω, gradOracle x (ζ k ω) ∂ℙ
            = ∫ b, φ b ∂(ℙ.map (ζ k)) :=
              (integral_map_of_stronglyMeasurable (hmeas_ζ k)
                (Measurable.of_discrete (f := φ)).stronglyMeasurable).symm
        _ = ∫ b, φ b ∂coin := by rw [hmap]
        _ = ((p_coin : ℝ) • φ true + (1 - (p_coin : ℝ)) • φ false) :=
              ProbabilityTheory.integral_bernoulliMeasure true false p_coin φ
        _ = gradient f x := by
              dsimp only [φ, gradOracle, p_coin]
              simp only [↓reduceIte, Bool.false_eq_true]
              module
    · have hnorm_one : (fun ω ↦ ‖gradOracle x (ζ k ω) - gradient f x‖ ^ 2) =
          fun _ : Ω ↦ (1 : ℝ) := by
        ext ω
        dsimp only [gradOracle]
        rw [add_sub_cancel_left, hdir_norm (ζ k ω), one_pow]
      rw [hnorm_one, integral_const, probReal_univ, one_smul, one_pow]
  have hseq : IsStochasticGradSeq ℙ f gradOracle 1 ζ :=
    ⟨hmeas_oracle, hmeas_ζ, hind_ζ, horacle⟩
  have hζ_nonconst : ∀ k : ℕ, ∃ ω₁ ω₂ : Ω, ζ k ω₁ ≠ ζ k ω₂ := by
    intro k
    exact ⟨fun _ ↦ true, fun _ ↦ false, by simp [ζ]⟩
  let ψ : Bool → E := fun b ↦ (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀
  have hξ_eq_comp : ξ_rv = ψ ∘ (fun ω : Ω ↦ ω none) := rfl
  have hξ_meas : Measurable ξ_rv :=
    (Measurable.of_discrete (f := ψ)).comp (measurable_pi_apply none)
  have hξ_norm : ∀ ω : Ω, ‖ξ_rv ω‖ = 1 / 2 := by
    intro ω
    dsimp only [ξ_rv]
    cases ω none <;> norm_num [norm_smul, he₀_norm]
  have hξ_L2 : MemLp ξ_rv 2 ℙ :=
    MemLp.of_bound hξ_meas.aestronglyMeasurable (1 / 2)
      (Filter.Eventually.of_forall fun ω ↦ (hξ_norm ω).le)
  have hξ_mean : ∫ ω, ξ_rv ω ∂ℙ = 0 := by
    have hmap : ℙ.map (fun ω : Ω ↦ ω none) = coin :=
      Measure.infinitePi_map_eval (fun _ : Option ℕ ↦ coin) none
    calc
      ∫ ω, ξ_rv ω ∂ℙ
          = ∫ b, ψ b ∂(ℙ.map (fun ω : Ω ↦ ω none)) := by
            rw [hξ_eq_comp]
            exact (integral_map_of_stronglyMeasurable (measurable_pi_apply none)
              (Measurable.of_discrete (f := ψ)).stronglyMeasurable).symm
      _ = ∫ b, ψ b ∂coin := by rw [hmap]
      _ = ((p_coin : ℝ) • ψ true + (1 - (p_coin : ℝ)) • ψ false) :=
            ProbabilityTheory.integral_bernoulliMeasure true false p_coin ψ
      _ = 0 := by
            dsimp only [ψ, p_coin]
            simp only [↓reduceIte, Bool.false_eq_true]
            module
  have hξ_var : ∫ ω, ‖ξ_rv ω‖ ^ 2 ∂ℙ = 1 / 4 := by
    have hconst : (fun ω ↦ ‖ξ_rv ω‖ ^ 2) = fun _ : Ω ↦ (1 / 4 : ℝ) := by
      ext ω
      rw [hξ_norm ω]
      norm_num
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hξ_indep : ProbabilityTheory.Indep (MeasurableSpace.comap ξ_rv inferInstance)
      (⨆ i : ℕ, MeasurableSpace.comap (ζ i) inferInstance) ℙ := by
    let X : Option ℕ → Ω → Bool := fun i ω ↦ ω i
    have hdisj : Disjoint ({none} : Set (Option ℕ)) (Set.range Option.some) := by
      rw [Set.disjoint_left]
      rintro x hx ⟨k, rfl⟩
      simp at hx
    have hind_sup := ProbabilityTheory.indep_iSup_of_disjoint
      (fun i ↦ (measurable_pi_apply i).comap_le) hind_all.iIndep hdisj
    have hleft_le : MeasurableSpace.comap ξ_rv inferInstance ≤
        ⨆ i ∈ ({none} : Set (Option ℕ)), MeasurableSpace.comap (X i) inferInstance := by
      simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
      rw [hξ_eq_comp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top
    have hright_eq :
        (⨆ i ∈ Set.range Option.some, MeasurableSpace.comap (X i) inferInstance) =
          ⨆ k : ℕ, MeasurableSpace.comap (ζ k) inferInstance := by
      simp only [iSup_range]
      rfl
    rw [← hright_eq]
    exact ProbabilityTheory.indep_of_indep_of_le_left hind_sup hleft_le
  refine ⟨inferInstance, inferInstance, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, by norm_num, ?_, hf_lip, hf_lb, hx₀_nonstat, ⟨by norm_num, horacle 0⟩, hseq, hζ_nonconst,
    hξ_meas, hξ_L2, hξ_mean, ?_, ?_, ?_, hξ_indep⟩
  · rw [hsqrt4]
    norm_num
  · rw [hm₀]
    norm_num
  · rw [hξ_var]
    norm_num
  · rw [hξ_var]
    norm_num
  · rw [hξ_var, hm₀, warmupLr_apply]
    norm_num

/-- Concrete instantiation of `sfsgd_lyapunov_descent`, `sfsgd_master_convergence`,
`sfsgd_convergence_rate`, `sfsgd_convergence_rate_large_T`, `perturbed_sfsgd_convergence_rate`,
and `perturbed_sfsgd_convergence_rate_of_second_moment_le_lr` on the non-degenerate stochastic
witness from `sfsgd_stochastic_joint_nonvacuity`. -/
theorem sfsgd_stochastic_rates_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let L : ℝ := 1
    let f_star : ℝ := 0
    let γ : ℝ := 1
    let β : ℝ := 1 / 2
    let C : ℝ := 1
    let σ : ℝ := 1
    let ρ : ℝ := 1 / 2
    let Tw : ℕ := 2
    let T : ℕ := 4
    let coin : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let Ω := Option ℕ → Bool
    let ℙ : Measure Ω := Measure.infinitePi (fun _ : Option ℕ ↦ coin)
    let ζ : ℕ → Ω → Bool := fun k ω ↦ ω (some k)
    let gradOracle : E → Bool → E := fun x z ↦ gradient f x + if z then e₀ else -e₀
    let ξ_rv : Ω → E := fun ω ↦ (if ω none then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e₀
    let x₀ : E := e₀
    let γs := warmupLr γ Tw
    let cs := avgRate γs β C
    let m₀ := inactivePhaseEnd β C Tw
    let pw := warmupRatio Tw T
    let Y_unpert := fun k ω ↦ sfsgdY gradOracle x₀ β γs cs ζ ω k
    let Y_pert := fun k ω ↦ perturbedSfsgdY gradOracle x₀ β γs cs ζ ω m₀ (ξ_rv ω) k
    (∀ k : ℕ,
      (m₀ ≤ k →
        ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γs cs ζ m₀ (k + 1) ω ∂ℙ -
          ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γs cs ζ m₀ k ω ∂ℙ ≤
          -(γs k * (1 - β) / 2) * ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ +
            (γs k * σ ^ 2 / 2) *
              (β * (1 + γs k * L * (1 - β)) * cs k + γs k * L * (1 - β) ^ 2)) ∧
      (k < m₀ →
        ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γs cs ζ m₀ (k + 1) ω ∂ℙ -
          ∫ ω, sfsgdLyapPotential L β f_star f gradOracle x₀ γs cs ζ m₀ k ω ∂ℙ ≤
          -(γs k / 2) * ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ +
            ((γs k) ^ 2 * L * σ ^ 2 / 2))) ∧
    (∃ k < T, ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ ≤
      2 * (f x₀ - f_star) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
        γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))) ∧
    (∃ k < T, ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ ≤
      (2 * max 1 (L / (1 - β)) * (f x₀ - f_star) + L * σ ^ 2) / ((1 - pw) * Real.sqrt (T : ℝ)) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))) ∧
    (∃ k < T, ∫ ω, ‖gradient f (Y_unpert k ω)‖ ^ 2 ∂ℙ ≤
      (2 * (f x₀ - f_star) + L * σ ^ 2) / ((1 - pw) * Real.sqrt (T : ℝ)) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))) ∧
    (∃ k < T, ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ ≤
      (2 * (f x₀ - f_star) + (1 - β) ^ 2 * L * ρ ^ 2 + β * ρ ^ 2 / γs m₀) /
          (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
        γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))) ∧
    (∃ k < T, ∫ ω, ‖gradient f (Y_pert k ω)‖ ^ 2 ∂ℙ ≤
      (2 * (f x₀ - f_star) + (1 - β) ^ 2 + β) / (γ * (1 - β) * (1 - pw) * (T : ℝ)) +
        γ * L * (1 - β) * σ ^ 2 / (1 - pw) +
        3 * β * (2 - β) * C * σ ^ 2 * (1 + Real.log (T : ℝ)) / ((1 - pw) * (T : ℝ))) := by
  rcases sfsgd_stochastic_joint_nonvacuity with
    ⟨_, _, ⟨hT, hTw, hTwT⟩, ⟨hL, hγ_pos, hγ_le, hβ₀, hβ₁, hC⟩, hγ_min, hT_large, _,
      hf_lip, hf_lb, _, _, hseq, _, hξ_meas, hξ_L2, hξ_mean, _, hξ_var_ρ, hξ_var_lr, hξ_indep⟩
  refine ⟨fun k ↦ sfsgd_lyapunov_descent hf_lip hL hγ_pos hγ_le hTw hβ₀ hβ₁ hC 0 hseq _ k,
    (sfsgd_master_convergence hT hTw hTwT hf_lip hL hγ_pos hγ_le hβ₀ hβ₁ hC hf_lb hseq _).2,
    ?_, ?_,
    (perturbed_sfsgd_convergence_rate hT hTw hTwT hf_lip hL hγ_pos hγ_le hβ₀ hβ₁ hC hf_lb
      hseq _ hξ_meas hξ_L2 hξ_mean hξ_var_ρ hξ_indep _).2,
    (perturbed_sfsgd_convergence_rate_of_second_moment_le_lr hT hTw hTwT hf_lip hL hγ_pos hγ_le
      hβ₀ hβ₁ hC hf_lb hseq _ hξ_meas hξ_L2 hξ_mean hξ_var_lr hξ_indep _).2⟩
  · have hrate :=
      (sfsgd_convergence_rate hT hTw hTwT hf_lip hL hβ₀ hβ₁ hC hf_lb hseq
        (EuclideanSpace.single 0 (1 : ℝ))).2
    dsimp only at hrate ⊢
    rwa [← hγ_min] at hrate
  · have hrate :=
      (sfsgd_convergence_rate_large_T hT hTw hTwT hf_lip hL hβ₀ hβ₁ hC hT_large hf_lb hseq
        (EuclideanSpace.single 0 (1 : ℝ))).2
    dsimp only at hrate ⊢
    rwa [← hγ_min] at hrate

end StochasticWitness

end Papers.arxiv_2607_09167
