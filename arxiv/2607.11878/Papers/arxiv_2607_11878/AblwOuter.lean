module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Jiang, Ke Tang, Zhe Zhang, "Optimal
   Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and
   Smoothness", arXiv:2607.11878, https://arxiv.org/abs/2607.11878. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11878.AcceleratedBLW

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Accelerated Bundle-Level W-Certificate Method (`A-BLW`) and Complexity

This module formalizes the outer accelerated bundle-level W-certificate (`A-BLW`) algorithm and its
uniformly optimal oracle complexity across Hölder-smooth convex optimization with quadratic growth
(Section 4.1.1 of `arXiv:2607.11878`), under standard Lean axioms.

## Main declarations

- **Outer `A-BLW` algorithm and embedded search**:
  - `Papers.«arxiv-2607.11878».AblwState`, `Papers.«arxiv-2607.11878».ablwEmbeddedRun`,
    `Papers.«arxiv-2607.11878».ablwEmbeddedRun_minorant`, `Papers.«arxiv-2607.11878».ablwStep`,
    `Papers.«arxiv-2607.11878».ablw`
- **Growth-free outer invariants and step dichotomy**:
  - `Papers.«arxiv-2607.11878».ablw_xbar_mem`, `Papers.«arxiv-2607.11878».ablw_mu_pos`,
    `Papers.«arxiv-2607.11878».ablw_delta_nonneg`,
    `Papers.«arxiv-2607.11878».ablw_xbar_mem_initSublevelSet`,
    `Papers.«arxiv-2607.11878».ablw_f_antitone`, `Papers.«arxiv-2607.11878».ablw_fejer_monotone`,
    `Papers.«arxiv-2607.11878».ablw_mu_antitone`,
    `Papers.«arxiv-2607.11878».ablw_cumOracleCalls_mono`,
    `Papers.«arxiv-2607.11878».ablw_product_eq`,
    `Papers.«arxiv-2607.11878».ablw_step_oracleCalls_le`,
    `Papers.«arxiv-2607.11878».ablw_step_dichotomy`
- **Proposition 4.4 (one outer `A-BLW` iteration) and Theorem 4.5 (anytime complexity)**:
  - `Papers.«arxiv-2607.11878».ablw_certified_and_mu_ge_quarter_of_pointwiseQG`,
    `Papers.«arxiv-2607.11878».ablw_outer_step`
  - `Papers.«arxiv-2607.11878».ablwUniversalConst`,
    `Papers.«arxiv-2607.11878».ablw_complexity_of_pointwiseQG`,
    `Papers.«arxiv-2607.11878».ablw_anytime_complexity_explicit`,
    `Papers.«arxiv-2607.11878».ablw_anytime_complexity`

## Source correspondence

- Section 4.1.1 (`prop:outer-ablw`, lines 1106–1182): `AblwState`, `ablwEmbeddedRun`,
  `ablwStep`, `ablw`, `ablw_step_oracleCalls_le`, `ablw_step_dichotomy`, and `ablw_outer_step`.
- Section 4.1.1 (`thm:ablw-complexity`, lines 1184–1244): `ablwUniversalConst`,
  `ablw_complexity_of_pointwiseQG`, `ablw_anytime_complexity_explicit`, and
  `ablw_anytime_complexity`.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_11878

/-! ### Section 1 — Outer `A-BLW` State, Embedded Halving Search, and Growth-Free Invariants -/

/-- Outer iterate state `(xbar_k, μ_k, Δ_k, a^{[k]}, N_k)` maintained by `A-BLW`. -/
structure AblwState (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Current certified evaluation center `xbar_k`. -/
  xbar : E
  /-- Current quadratic-growth modulus estimate `μ_k`. -/
  mu : ℝ
  /-- Current certified optimality-gap estimate `Δ_k`. -/
  delta : ℝ
  /-- Current affine minorant `a^{[k]}` produced by the certifying `A-BLCI` call. -/
  minorant : E →ᴬ[ℝ] ℝ
  /-- Cumulative first-order oracle evaluations used up to and including outer iteration `k`. -/
  cumOracleCalls : ℕ

section OuterAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Embedded halving-modulus warm-start sequence `(a_j^{[k]}, call_j)` for `j ≥ 0` in `A-BLW`,
testing `(μ̂_k / 2 ^ j, 2 ^ j * Δ̂_k)` at fixed center `z`. -/
def ablwEmbeddedRun (X : Set E) (f : E → ℝ) (f' : E → E) (z : E) (muHat deltaHat : ℝ) (m : ℕ) :
    ℕ → (E →ᴬ[ℝ] ℝ) × AblciOutput E
  | 0 => (linearModel f f' z, ablci X f f' z muHat deltaHat m (linearModel f f' z))
  | j + 1 =>
    let aNext := (ablwEmbeddedRun X f f' z muHat deltaHat m j).2.aPlus
    (aNext, ablci X f f' z (muHat / (2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1) * deltaHat) m aNext)

/-- Recurrence identity for the second component of `ablwEmbeddedRun`. -/
theorem ablwEmbeddedRun_snd (X : Set E) (f : E → ℝ) (f' : E → E) (z : E)
    (muHat deltaHat : ℝ) (m j : ℕ) :
    (ablwEmbeddedRun X f f' z muHat deltaHat m j).2 =
      ablci X f f' z (muHat / (2 : ℝ) ^ j) ((2 : ℝ) ^ j * deltaHat) m
        (ablwEmbeddedRun X f f' z muHat deltaHat m j).1 := by
  cases j with
  | zero => simp [ablwEmbeddedRun]
  | succ _ => rfl

/-- Single outer iteration of `A-BLW`: replaces `blci` with `ablci` in the two-pass safety check
and embedded halving-modulus warm-start search. -/
def ablwStep (X : Set E) (f : E → ℝ) (f' : E → E) (m : ℕ) (prev : AblwState E) : AblwState E :=
  let muHat := prev.mu
  let deltaHat := 3 * prev.delta / 4
  let res₁ := ablci X f f' prev.xbar muHat deltaHat m (linearModel f f' prev.xbar)
  if res₁.isCert = true then
    ⟨prev.xbar, muHat, deltaHat, res₁.aPlus, prev.cumOracleCalls + res₁.oracleCalls⟩
  else
    let res₂ := ablci X f f' prev.xbar muHat (4 * deltaHat / 5) m res₁.aPlus
    if res₂.isCert = true then
      ⟨prev.xbar, muHat, deltaHat, res₂.aPlus,
        prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls⟩
    else
      let z := res₂.xPlus
      let emb := fun j ↦ (ablwEmbeddedRun X f f' z muHat deltaHat m j).2
      @dite (AblwState E) (∃ j, (emb j).isCert = true) (Classical.propDecidable _)
        (fun hex ↦
          let jBar := @Nat.find (fun j ↦ (emb j).isCert = true) (Classical.decPred _) hex
          ⟨z, muHat / (2 : ℝ) ^ jBar, (2 : ℝ) ^ jBar * deltaHat, (emb jBar).aPlus,
            prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls +
              ∑ j ∈ Finset.range (jBar + 1), (emb j).oracleCalls⟩)
        (fun _ ↦ ⟨z, muHat, deltaHat, res₂.aPlus,
          prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls⟩)

/-- Definitional unfolding of `ablwStep`. -/
theorem ablwStep_def (X : Set E) (f : E → ℝ) (f' : E → E) (m : ℕ) (prev : AblwState E) :
    ablwStep X f f' m prev =
      let muHat := prev.mu
      let deltaHat := 3 * prev.delta / 4
      let res₁ := ablci X f f' prev.xbar muHat deltaHat m (linearModel f f' prev.xbar)
      if res₁.isCert = true then
        ⟨prev.xbar, muHat, deltaHat, res₁.aPlus, prev.cumOracleCalls + res₁.oracleCalls⟩
      else
        let res₂ := ablci X f f' prev.xbar muHat (4 * deltaHat / 5) m res₁.aPlus
        if res₂.isCert = true then
          ⟨prev.xbar, muHat, deltaHat, res₂.aPlus,
            prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls⟩
        else
          let z := res₂.xPlus
          let emb := fun j ↦ (ablwEmbeddedRun X f f' z muHat deltaHat m j).2
          @dite (AblwState E) (∃ j, (emb j).isCert = true) (Classical.propDecidable _)
            (fun hex ↦
              let jBar := @Nat.find (fun j ↦ (emb j).isCert = true) (Classical.decPred _) hex
              ⟨z, muHat / (2 : ℝ) ^ jBar, (2 : ℝ) ^ jBar * deltaHat, (emb jBar).aPlus,
                prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls +
                  ∑ j ∈ Finset.range (jBar + 1), (emb j).oracleCalls⟩)
            (fun _ ↦ ⟨z, muHat, deltaHat, res₂.aPlus,
              prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls⟩) := by rfl

/-- **Accelerated Bundle-Level W-Certificate (`A-BLW`)** outer sequence taking only the
algorithmic inputs `(X, f, f', xbar₀, μ₀, m)`. -/
def ablw (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m : ℕ) : ℕ → AblwState E
  | 0 => ⟨xbar₀, μ₀, 2 * ‖f' xbar₀‖ ^ 2 / μ₀, linearModel f f' xbar₀, 1⟩
  | k + 1 => ablwStep X f f' m (ablw X f f' xbar₀ μ₀ m k)

/-- Definitional unfolding of `ablw` at `k = 0`. -/
@[simp, grind =]
theorem ablw_zero (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m : ℕ) :
    ablw X f f' xbar₀ μ₀ m 0 =
      ⟨xbar₀, μ₀, 2 * ‖f' xbar₀‖ ^ 2 / μ₀, linearModel f f' xbar₀, 1⟩ := by rfl

/-- Recurrence equation for `ablw` at `k + 1`. -/
@[simp, grind =]
theorem ablw_succ (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m k : ℕ) :
    ablw X f f' xbar₀ μ₀ m (k + 1) = ablwStep X f f' m (ablw X f f' xbar₀ μ₀ m k) := by rfl

private lemma nat_lt_two_pow : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := nat_lt_two_pow n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

/-- Every affine map `(ablwEmbeddedRun ... j).1` maintained during the embedded halving search
is an affine minorant of `f` on `X`. -/
theorem ablwEmbeddedRun_minorant {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {z : E} (hz : z ∈ X)
    {muHat deltaHat : ℝ} (hμ : 0 < muHat) (hΔ : 0 < deltaHat) {m : ℕ} (hm : 1 ≤ m) :
    ∀ j : ℕ, IsAffineMinorantOn X f (ablwEmbeddedRun X f f' z muHat deltaHat m j).1
  | 0 => isAffineMinorantOn_linearModel (isHolderSmoothOracleOn_iff.mp hSmooth).2.2.2.1 hz
  | j + 1 => by
    have ih := ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hz hμ hΔ hm j
    change IsAffineMinorantOn X f (ablwEmbeddedRun X f f' z muHat deltaHat m j).2.aPlus
    rw [ablwEmbeddedRun_snd]
    exact (ablci_output_minorant_and_mem hX_closed hX_conv hSmooth hz
      (by positivity) (by positivity) hm ih).1

private lemma ablwEmbeddedRun_slowness_prefix {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {z : E} (hz : z ∈ X)
    {muHat deltaHat : ℝ} (hμ : 0 < muHat) (hΔ : 0 < deltaHat) {m : ℕ} (hm : 1 ≤ m) :
    ∀ {j : ℕ},
      (∀ i < j, (ablwEmbeddedRun X f f' z muHat deltaHat m i).2.isCert = false) →
      let n := fun i ↦ (ablwEmbeddedRun X f f' z muHat deltaHat m i).2.termIter - 1
      ENNReal.ofReal (∑ i ∈ Finset.range j, (1 / 100 : ℝ) *
          ((n i : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * ((2 : ℝ) ^ i * deltaHat) ^ (2 * ρ))) ^
            (1 / (1 + ρ))) ≤
        descentSlowness X f (ablwEmbeddedRun X f f' z muHat deltaHat m j).1 z
          ((2 : ℝ) ^ j * deltaHat) ^ 2
  | 0, _ => by intro n; simp
  | s + 1, hfalse => by
    intro n
    have ih := ablwEmbeddedRun_slowness_prefix hX_closed hX_conv hSmooth hz hμ hΔ hm
      (j := s) (fun i hi ↦ hfalse i (by omega))
    dsimp only at ih
    have has := ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hz hμ hΔ hm s
    have has1 := ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hz hμ hΔ hm (s + 1)
    have hfs := hfalse s (by omega); rw [ablwEmbeddedRun_snd] at hfs
    have hprog := (ablci_false_exit_progress hX_closed hX_conv hSmooth hz
      (by positivity) (by positivity) hm has hfs).2.2.2.2.2.1
    have hstep : ENNReal.ofReal (∑ i ∈ Finset.range (s + 1), (1 / 100 : ℝ) *
          ((n i : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * ((2 : ℝ) ^ i * deltaHat) ^ (2 * ρ))) ^
            (1 / (1 + ρ))) ≤
        descentSlowness X f (ablwEmbeddedRun X f f' z muHat deltaHat m (s + 1)).1 z
          ((2 : ℝ) ^ s * deltaHat) ^ 2 := by
      rw [Finset.sum_range_succ, ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
      change _ + ENNReal.ofReal ((1 / 100 : ℝ) *
          ((((ablwEmbeddedRun X f f' z muHat deltaHat m s).2.termIter - 1 : ℕ) : ℝ) ^
              (1 + 3 * ρ) /
            (Mρ ^ 2 * ((2 : ℝ) ^ s * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ))) ≤
        descentSlowness X f (ablwEmbeddedRun X f f' z muHat deltaHat m s).2.aPlus z
          ((2 : ℝ) ^ s * deltaHat) ^ 2
      rw [ablwEmbeddedRun_snd]
      exact (add_le_add_left ih _).trans hprog
    have hmono := descentSlowness_mono hX_conv has1 hz
      (Δ₁ := (2 : ℝ) ^ s * deltaHat) (Δ₂ := (2 : ℝ) ^ (s + 1) * deltaHat)
      (by positivity) (by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) s])
    exact hstep.trans (pow_le_pow_left₀ zero_le hmono 2)

private lemma ablwStep_growth_free_core {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {m : ℕ} (hm : 1 ≤ m)
    {prev : AblwState E} (hprev_X : prev.xbar ∈ X)
    (hprev_mu : 0 < prev.mu) (hprev_delta : 0 < prev.delta) :
    let next := ablwStep X f f' m prev
    next.mu * next.delta = (3 / 4 : ℝ) * (prev.mu * prev.delta) ∧
      next.xbar ∈ X ∧
      f next.xbar ≤ f prev.xbar ∧
      Metric.infDist next.xbar (optSet X f) ≤ Metric.infDist prev.xbar (optSet X f) ∧
      0 < next.mu ∧ 0 < next.delta ∧ next.mu ≤ prev.mu ∧
      ((next.xbar = prev.xbar ∧ next.mu = prev.mu ∧ next.delta = 3 * prev.delta / 4) ∨
        (f next.xbar < f prev.xbar - 3 * (3 * prev.delta / 4) / 5 ∧
          (∃ jBar : ℕ,
            (ablwEmbeddedRun X f f' next.xbar prev.mu (3 * prev.delta / 4) m jBar).2.isCert =
              true ∧
            (∀ j < jBar,
              (ablwEmbeddedRun X f f' next.xbar prev.mu (3 * prev.delta / 4) m j).2.isCert =
                false) ∧
            next.mu = prev.mu / (2 : ℝ) ^ jBar ∧
            next.delta = (2 : ℝ) ^ jBar * (3 * prev.delta / 4) ∧
            (next.cumOracleCalls : ℝ) - (prev.cumOracleCalls : ℝ) ≤
              2900 * holderComplexityScale ρ Mρ next.mu next.delta + 10 +
                2 * Real.logb 2 (prev.mu / next.mu)))) ∧
      ((next.cumOracleCalls : ℝ) - (prev.cumOracleCalls : ℝ)) ≤
        2900 * holderComplexityScale ρ Mρ next.mu next.delta + 10 +
          2 * Real.logb 2 (prev.mu / next.mu) := by
  classical
  intro next
  obtain ⟨hρ0, hρ1, hMρ, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  set muHat := prev.mu
  set deltaHat := 3 * prev.delta / 4
  have hdeltaHat_pos : 0 < deltaHat := by dsimp [deltaHat]; positivity
  have ha₀_prev : IsAffineMinorantOn X f (linearModel f f' prev.xbar) :=
    isAffineMinorantOn_linearModel hf' hprev_X
  set res₁ := ablci X f f' prev.xbar muHat deltaHat m (linearModel f f' prev.xbar)
  set res₂ := ablci X f f' prev.xbar muHat (4 * deltaHat / 5) m res₁.aPlus
  have hsafety := ablci_safe_two_pass hX_closed hX_conv hXstar hSmooth hprev_X hprev_mu
    hdeltaHat_pos hm ha₀_prev
  have hcost₁ := ablci_oracleCalls_le hX_closed hX_conv hSmooth hprev_X hprev_mu
    hdeltaHat_pos hm ha₀_prev
  have hQ_hat_pos : 0 ≤ holderComplexityScale ρ Mρ muHat deltaHat :=
    holderComplexityScale_nonneg hprev_mu.le hdeltaHat_pos.le
  by_cases hc₁ : res₁.isCert = true
  · have hnext : next = ⟨prev.xbar, muHat, deltaHat, res₁.aPlus,
        prev.cumOracleCalls + res₁.oracleCalls⟩ := by
      dsimp [next, ablwStep]; rw [ite_eq_left hc₁]
    rw [hnext]
    have hcost_bound : ((prev.cumOracleCalls + res₁.oracleCalls : ℕ) : ℝ) -
        (prev.cumOracleCalls : ℝ) ≤
        2900 * holderComplexityScale ρ Mρ muHat deltaHat + 10 +
          2 * Real.logb 2 (prev.mu / muHat) := by
      have hdiv : prev.mu / muHat = 1 := div_self hprev_mu.ne'
      rw [hdiv, Real.logb_one]
      push_cast; linarith
    exact ⟨by dsimp [muHat, deltaHat]; ring, hprev_X, le_rfl, le_rfl, hprev_mu, hdeltaHat_pos,
      le_rfl, .inl ⟨rfl, rfl, rfl⟩, hcost_bound⟩
  · have hf₁ : res₁.isCert = false := Bool.eq_false_iff.mpr hc₁
    have ha₁ := (ablci_output_minorant_and_mem hX_closed hX_conv hSmooth hprev_X hprev_mu
      hdeltaHat_pos hm ha₀_prev).1
    have hcost₂ := ablci_oracleCalls_le hX_closed hX_conv hSmooth hprev_X hprev_mu
      (by positivity : 0 < 4 * deltaHat / 5) hm ha₁
    have h45 : holderComplexityScale ρ Mρ muHat (4 * deltaHat / 5) ≤
        (5 / 4 : ℝ) * holderComplexityScale ρ Mρ muHat deltaHat :=
      holderComplexityScale_four_fifths_le hρ0 hprev_mu hdeltaHat_pos
    by_cases hc₂ : res₂.isCert = true
    · have hnext : next = ⟨prev.xbar, muHat, deltaHat, res₂.aPlus,
          prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls⟩ := by
        dsimp [next, ablwStep]; rw [ite_eq_right hc₁, ite_eq_left hc₂]
      rw [hnext]
      have hcost_bound : ((prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls : ℕ) : ℝ) -
          (prev.cumOracleCalls : ℝ) ≤
          2900 * holderComplexityScale ρ Mρ muHat deltaHat + 10 +
            2 * Real.logb 2 (prev.mu / muHat) := by
        have hdiv : prev.mu / muHat = 1 := div_self hprev_mu.ne'
        rw [hdiv, Real.logb_one]
        push_cast; linarith
      exact ⟨by dsimp [muHat, deltaHat]; ring, hprev_X, le_rfl, le_rfl, hprev_mu, hdeltaHat_pos,
        le_rfl, .inl ⟨rfl, rfl, rfl⟩, hcost_bound⟩
    · have hf₂ : res₂.isCert = false := Bool.eq_false_iff.mpr hc₂
      obtain ⟨hz_X, hfz_lt, hfejer⟩ := hsafety.1 hf₁ hf₂
      set z := res₂.xPlus
      let emb := fun j ↦ (ablwEmbeddedRun X f f' z muHat deltaHat m j).2
      have hemb_cert_of_gap : ∀ j : ℕ, f z - optVal X f ≤ 4 * ((2 : ℝ) ^ j * deltaHat) / 5 →
          (emb j).isCert = true := fun j hgap_j ↦ by
        dsimp [emb]; rw [ablwEmbeddedRun_snd]
        exact ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth hz_X
          (by positivity) (by positivity) hm
          (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hz_X hprev_mu hdeltaHat_pos hm j)
          hgap_j
      have hex : ∃ j, (emb j).isCert = true := by
        set gapZ := f z - optVal X f
        let j₀ : ℕ := ⌊5 * gapZ / (4 * deltaHat)⌋₊ + 1
        have h1 : 5 * gapZ / (4 * deltaHat) < (j₀ : ℝ) := by
          dsimp [j₀]; push_cast; exact Nat.lt_floor_add_one _
        have h3 := h1.trans (nat_lt_two_pow j₀)
        rw [div_lt_iff₀ (by positivity)] at h3
        exact ⟨j₀, hemb_cert_of_gap j₀ (by dsimp [gapZ] at h3; linarith)⟩
      set jBar := @Nat.find (fun j ↦ (emb j).isCert = true) (Classical.decPred _) hex
      have hnext : next = ⟨z, muHat / (2 : ℝ) ^ jBar, (2 : ℝ) ^ jBar * deltaHat,
          (emb jBar).aPlus, prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls +
            ∑ j ∈ Finset.range (jBar + 1), (emb j).oracleCalls⟩ := by
        dsimp [next, ablwStep]; rw [ite_eq_right hc₁, ite_eq_right hc₂, dite_eq_left hex]
      have hjBar_cert : (emb jBar).isCert = true :=
        @Nat.find_spec _ (Classical.decPred _) hex
      have hjBar_min_false : ∀ j < jBar, (emb j).isCert = false := fun j hj ↦
        Bool.eq_false_iff.mpr (@Nat.find_min _ (Classical.decPred _) hex j hj)
      have hp_jBar : (2 : ℝ) ^ jBar ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) jBar).ne'
      have hprod_eq : (muHat / (2 : ℝ) ^ jBar) * ((2 : ℝ) ^ jBar * deltaHat) =
          (3 / 4 : ℝ) * (prev.mu * prev.delta) := by
        dsimp [muHat, deltaHat]; field_simp [hp_jBar]
      have hprod_j : ∀ j : ℕ, (muHat / (2 : ℝ) ^ j) * ((2 : ℝ) ^ j * deltaHat) =
          muHat * deltaHat := fun j ↦ by
        have hp : (2 : ℝ) ^ j ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) j).ne'
        field_simp [hp]
      let n := fun j ↦ (emb j).termIter - 1
      have hmoment_lt : ∑ j ∈ Finset.range (jBar + 1),
          ((n j : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * ((2 : ℝ) ^ j * deltaHat) ^ (2 * ρ))) ^
            (1 / (1 + ρ)) < 200 / (muHat * deltaHat) := by
        have hpref := ablwEmbeddedRun_slowness_prefix hX_closed hX_conv hSmooth hz_X
          hprev_mu hdeltaHat_pos hm (j := jBar) hjBar_min_false
        dsimp only at hpref
        have h100 : ENNReal.ofReal (∑ j ∈ Finset.range (jBar + 1), (1 / 100 : ℝ) *
            ((n j : ℝ) ^ (1 + 3 * ρ) / (Mρ ^ 2 * ((2 : ℝ) ^ j * deltaHat) ^ (2 * ρ))) ^
              (1 / (1 + ρ))) < ENNReal.ofReal (2 / (muHat * deltaHat)) := by
          rcases lt_or_ge (emb jBar).termIter 2 with hterm_small | hterm_ge2
          · have hnjBar : n jBar = 0 := by dsimp [n]; omega
            rw [Finset.sum_range_succ, hnjBar, Nat.cast_zero,
              Real.zero_rpow (by linarith : 1 + 3 * ρ ≠ 0), zero_div,
              Real.zero_rpow (by positivity : 1 / (1 + ρ) ≠ 0), mul_zero, add_zero]
            cases hjB : jBar with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, ENNReal.ofReal_zero]
              exact ENNReal.ofReal_pos.mpr (by positivity)
            | succ m' =>
              have hpref_m' := ablwEmbeddedRun_slowness_prefix hX_closed hX_conv hSmooth hz_X
                hprev_mu hdeltaHat_pos hm (j := m') (fun i hi ↦ hjBar_min_false i (by omega))
              dsimp only at hpref_m'
              have hfm' : (emb m').isCert = false := hjBar_min_false m' (by omega)
              dsimp [emb] at hfm'; rw [ablwEmbeddedRun_snd] at hfm'
              have ham' := ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hz_X
                hprev_mu hdeltaHat_pos hm m'
              have hf_exit := ablci_false_exit_progress hX_closed hX_conv hSmooth hz_X
                (by positivity) (by positivity) hm ham' hfm'
              have hprog_m' := hf_exit.2.2.2.2.2.1
              have hslt_m' := hf_exit.2.2.2.2.1
              rw [hprod_j m'] at hslt_m'
              rw [Finset.sum_range_succ, ENNReal.ofReal_add
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
              change _ + ENNReal.ofReal ((1 / 100 : ℝ) *
                  ((((ablwEmbeddedRun X f f' z muHat deltaHat m m').2.termIter - 1 : ℕ) : ℝ) ^
                      (1 + 3 * ρ) /
                    (Mρ ^ 2 * ((2 : ℝ) ^ m' * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ))) < _
              rw [ablwEmbeddedRun_snd]
              exact lt_of_le_of_lt ((add_le_add_left hpref_m' _).trans hprog_m') hslt_m'
          · dsimp [emb] at hterm_ge2; rw [ablwEmbeddedRun_snd] at hterm_ge2
            obtain ⟨_, _, hds_lt, hprog⟩ := ablci_pre_exit_progress hX_closed hX_conv hSmooth hz_X
              (by positivity) (by positivity) hm
              (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hz_X hprev_mu hdeltaHat_pos hm
                jBar)
              hterm_ge2
            rw [hprod_j jBar] at hds_lt
            rw [Finset.sum_range_succ, ENNReal.ofReal_add
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
            dsimp [n, emb]; rw [ablwEmbeddedRun_snd]
            exact lt_of_le_of_lt ((add_le_add hpref le_rfl).trans hprog) hds_lt
        have hreal := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h100
        rw [← Finset.mul_sum] at hreal
        have : 200 / (muHat * deltaHat) = 100 * (2 / (muHat * deltaHat)) := by ring
        linarith
      set muNext := muHat / (2 : ℝ) ^ jBar
      set deltaNext := (2 : ℝ) ^ jBar * deltaHat
      have hmuNext_pos : 0 < muNext := by positivity
      have hdeltaNext_pos : 0 < deltaNext := by positivity
      have hprod_next : muNext * deltaNext = muHat * deltaHat := hprod_j jBar
      have h1ρ : 0 < 1 + ρ := by linarith
      have h13ρ : 0 < 1 + 3 * ρ := by linarith
      set B : ℝ := 200 * Mρ ^ (2 / (1 + ρ)) * deltaNext ^ (2 * ρ / (1 + ρ)) / (muNext * deltaNext)
      have hB_pos : 0 < B := by positivity
      let a : ℕ → ℝ := fun i ↦ (n (jBar - i) : ℝ)
      have ha_nn : ∀ i ≤ jBar, 0 ≤ a i := fun _ _ ↦ Nat.cast_nonneg _
      have ha_rew : ∀ i ≤ jBar,
          (2 : ℝ) ^ ((i : ℝ) * (2 * ρ / (1 + ρ))) * a i ^ ((1 + 3 * ρ) / (1 + ρ)) =
            ((n (jBar - i) : ℝ) ^ (1 + 3 * ρ) /
              (Mρ ^ 2 * ((2 : ℝ) ^ (jBar - i) * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ)) *
              (Mρ ^ (2 / (1 + ρ)) * deltaNext ^ (2 * ρ / (1 + ρ))) := fun i hi ↦ by
        have hdel : (2 : ℝ) ^ (jBar - i) * deltaHat = (2 : ℝ) ^ (-(i : ℝ)) * deltaNext := by
          dsimp [deltaNext]
          rw [← Real.rpow_natCast (2 : ℝ) (jBar - i), ← Real.rpow_natCast (2 : ℝ) jBar,
            ← mul_assoc, ← Real.rpow_add (by norm_num), Nat.cast_sub hi]
          congr 2; ring
        have hpos_d : 0 < (2 : ℝ) ^ (jBar - i) * deltaHat := by positivity
        have hM_rpow : (Mρ ^ 2) ^ (1 / (1 + ρ)) = Mρ ^ (2 / (1 + ρ)) := by
          rw [← Real.rpow_natCast Mρ 2, ← Real.rpow_mul hMρ.le]; norm_num; ring_nf
        dsimp [a]
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (sq_nonneg Mρ) (Real.rpow_nonneg hpos_d.le _),
          ← Real.rpow_mul (Nat.cast_nonneg _), hM_rpow,
          ← Real.rpow_mul hpos_d.le, hdel,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hdeltaNext_pos.le,
          ← Real.rpow_mul (by norm_num),
          show (1 + 3 * ρ) * (1 / (1 + ρ)) = (1 + 3 * ρ) / (1 + ρ) by ring,
          show 2 * ρ * (1 / (1 + ρ)) = 2 * ρ / (1 + ρ) by ring,
          show -(i : ℝ) * (2 * ρ / (1 + ρ)) = -((i : ℝ) * (2 * ρ / (1 + ρ))) by ring,
          Real.rpow_neg (by norm_num)]
        have hpow_ne : (2 : ℝ) ^ ((i : ℝ) * (2 * ρ / (1 + ρ))) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hM_ne : Mρ ^ (2 / (1 + ρ)) ≠ 0 := (Real.rpow_pos_of_pos hMρ _).ne'
        have hD_ne : deltaNext ^ (2 * ρ / (1 + ρ)) ≠ 0 :=
          (Real.rpow_pos_of_pos hdeltaNext_pos _).ne'
        field_simp
      have ha_weighted_sum :
          ∑ i ∈ Finset.range (jBar + 1),
            (2 : ℝ) ^ ((i : ℝ) * (2 * ρ / (1 + ρ))) * a i ^ ((1 + 3 * ρ) / (1 + ρ)) < B := by
        have hcongr : ∑ i ∈ Finset.range (jBar + 1),
            (2 : ℝ) ^ ((i : ℝ) * (2 * ρ / (1 + ρ))) * a i ^ ((1 + 3 * ρ) / (1 + ρ)) =
            (Mρ ^ (2 / (1 + ρ)) * deltaNext ^ (2 * ρ / (1 + ρ))) *
              ∑ i ∈ Finset.range (jBar + 1),
                ((n (jBar - i) : ℝ) ^ (1 + 3 * ρ) /
                  (Mρ ^ 2 * ((2 : ℝ) ^ (jBar - i) * deltaHat) ^ (2 * ρ))) ^
                    (1 / (1 + ρ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [ha_rew i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
        have hreidx : ∑ i ∈ Finset.range (jBar + 1),
            ((n (jBar - i) : ℝ) ^ (1 + 3 * ρ) /
              (Mρ ^ 2 * ((2 : ℝ) ^ (jBar - i) * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ)) =
            ∑ j ∈ Finset.range (jBar + 1),
              ((n j : ℝ) ^ (1 + 3 * ρ) /
                (Mρ ^ 2 * ((2 : ℝ) ^ j * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ)) :=
          Finset.sum_bij (fun i _ ↦ jBar - i)
            (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun _ hi₁ _ hi₂ _ ↦ by
              have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
            (fun j hj ↦ ⟨jBar - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hcongr, hreidx]
        have hmoment_lt' :
            ∑ j ∈ Finset.range (jBar + 1),
              ((n j : ℝ) ^ (1 + 3 * ρ) /
                (Mρ ^ 2 * ((2 : ℝ) ^ j * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ)) <
              200 / (muNext * deltaNext) := by
          rwa [hprod_next]
        calc (Mρ ^ (2 / (1 + ρ)) * deltaNext ^ (2 * ρ / (1 + ρ))) *
              ∑ j ∈ Finset.range (jBar + 1),
                ((n j : ℝ) ^ (1 + 3 * ρ) /
                  (Mρ ^ 2 * ((2 : ℝ) ^ j * deltaHat) ^ (2 * ρ))) ^ (1 / (1 + ρ))
          _ < (Mρ ^ (2 / (1 + ρ)) * deltaNext ^ (2 * ρ / (1 + ρ))) *
              (200 / (muNext * deltaNext)) :=
            mul_lt_mul_of_pos_left hmoment_lt' (by positivity)
          _ = B := by dsimp [B]; ring
      have ha_sum : ∑ i ∈ Finset.range (jBar + 1), a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ B := by
        refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) ha_weighted_sum.le
        have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) * (2 * ρ / (1 + ρ))) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        exact le_mul_of_one_le_left
          (Real.rpow_nonneg (ha_nn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) _) h2ge
      have ha_cap : ∀ i ≤ jBar,
          a i ^ ((1 + 3 * ρ) / (1 + ρ)) ≤ 2 ^ (-(i : ℝ) * (2 * ρ / (1 + ρ))) * B := fun i hi ↦ by
        have hterm := Finset.single_le_sum (f := fun (k : ℕ) ↦
          (2 : ℝ) ^ ((k : ℝ) * (2 * ρ / (1 + ρ))) * a k ^ ((1 + 3 * ρ) / (1 + ρ)))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
        have hle := hterm.trans ha_weighted_sum.le
        have hneg2 : (2 : ℝ) ^ (-(i : ℝ) * (2 * ρ / (1 + ρ))) =
            ((2 : ℝ) ^ ((i : ℝ) * (2 * ρ / (1 + ρ))))⁻¹ := by
          rw [neg_mul, Real.rpow_neg (by norm_num)]
        rw [hneg2]
        exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr hle
      have hfive := sum_le_five_mul_rpow_of_moment_bound hρ0 hρ1 hB_pos ha_nn ha_sum ha_cap
      have hB_rpow_le : B ^ ((1 + ρ) / (1 + 3 * ρ)) ≤
          200 * holderComplexityScale ρ Mρ muNext deltaNext := by
        have hB_rew : B = (200 : ℝ) *
            (Mρ ^ (2 / (1 + ρ)) / (muNext * deltaNext ^ ((1 - ρ) / (1 + ρ)))) := by
          have hpow : deltaNext / deltaNext ^ (2 * ρ / (1 + ρ)) =
              deltaNext ^ ((1 - ρ) / (1 + ρ)) := by
            calc deltaNext / deltaNext ^ (2 * ρ / (1 + ρ))
              _ = deltaNext ^ (1 : ℝ) / deltaNext ^ (2 * ρ / (1 + ρ)) := by rw [Real.rpow_one]
              _ = deltaNext ^ (1 - 2 * ρ / (1 + ρ)) := (Real.rpow_sub hdeltaNext_pos _ _).symm
              _ = deltaNext ^ ((1 - ρ) / (1 + ρ)) := by congr 1; field_simp; ring
          dsimp [B]
          rw [show 200 * Mρ ^ (2 / (1 + ρ)) * deltaNext ^ (2 * ρ / (1 + ρ)) /
              (muNext * deltaNext) =
            200 * (Mρ ^ (2 / (1 + ρ)) / (muNext * (deltaNext / deltaNext ^ (2 * ρ / (1 + ρ))))) by
              have : deltaNext ^ (2 * ρ / (1 + ρ)) ≠ 0 :=
                (Real.rpow_pos_of_pos hdeltaNext_pos _).ne'
              field_simp, hpow]
        have h200_le : (200 : ℝ) ^ ((1 + ρ) / (1 + 3 * ρ)) ≤ 200 := by
          calc (200 : ℝ) ^ ((1 + ρ) / (1 + 3 * ρ))
            _ ≤ (200 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by rw [div_le_one h13ρ]; linarith)
            _ = 200 := Real.rpow_one 200
        have hscale_eq :
            (Mρ ^ (2 / (1 + ρ)) / (muNext * deltaNext ^ ((1 - ρ) / (1 + ρ)))) ^
              ((1 + ρ) / (1 + 3 * ρ)) = holderComplexityScale ρ Mρ muNext deltaNext := by
          have hM2 : (Mρ ^ 2) ^ (1 / (1 + 3 * ρ)) = Mρ ^ (2 / (1 + 3 * ρ)) := by
            rw [← Real.rpow_natCast Mρ 2, ← Real.rpow_mul hMρ.le]; norm_num; ring_nf
          rw [holderComplexityScale_def, Real.div_rpow (by positivity) (by positivity),
            Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (Real.rpow_nonneg hmuNext_pos.le _)
              (Real.rpow_nonneg hdeltaNext_pos.le _),
            Real.mul_rpow hmuNext_pos.le (Real.rpow_nonneg hdeltaNext_pos.le _),
            ← Real.rpow_mul hMρ.le, ← Real.rpow_mul hdeltaNext_pos.le,
            hM2, ← Real.rpow_mul hmuNext_pos.le, ← Real.rpow_mul hdeltaNext_pos.le]
          have e1 : 2 / (1 + ρ) * ((1 + ρ) / (1 + 3 * ρ)) = 2 / (1 + 3 * ρ) := by
            field_simp
          have e2 : (1 - ρ) / (1 + ρ) * ((1 + ρ) / (1 + 3 * ρ)) = (1 - ρ) * (1 / (1 + 3 * ρ)) := by
            field_simp
          have e3 : (1 + ρ) * (1 / (1 + 3 * ρ)) = (1 + ρ) / (1 + 3 * ρ) := by ring
          rw [e1, e2, e3]
        rw [hB_rew, Real.mul_rpow (by norm_num) (by positivity), hscale_eq]
        exact mul_le_mul_of_nonneg_right h200_le
          (holderComplexityScale_nonneg hmuNext_pos.le hdeltaNext_pos.le)
      have hsum_n_le : ∑ j ∈ Finset.range (jBar + 1), (n j : ℝ) ≤
          1000 * holderComplexityScale ρ Mρ muNext deltaNext := by
        have hreidx : ∑ j ∈ Finset.range (jBar + 1), (n j : ℝ) =
            ∑ i ∈ Finset.range (jBar + 1), a i :=
          Finset.sum_bij (fun j _ ↦ jBar - j)
            (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
            (fun _ hj₁ _ hj₂ _ ↦ by
              have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
            (fun i hi ↦ ⟨jBar - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
              by have hi_le : i ≤ jBar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega⟩)
            (fun i hi ↦ by
              have hi_le : i ≤ jBar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              dsimp [a]; rw [Nat.sub_sub_self hi_le])
        rw [hreidx]
        linarith
      have hemb_calls_le : (∑ j ∈ Finset.range (jBar + 1), (emb j).oracleCalls : ℝ) ≤
          2000 * holderComplexityScale ρ Mρ muNext deltaNext + 2 +
            2 * Real.logb 2 (prev.mu / muNext) := by
        have heach : ∀ j ∈ Finset.range (jBar + 1),
            ((emb j).oracleCalls : ℝ) ≤ 2 * (n j : ℝ) + 2 := fun j _ ↦ by
          dsimp [emb, n]; rw [ablwEmbeddedRun_snd]
          exact_mod_cast ablci_oracleCalls_le_two_mul_pred_add_two X f f' z
            (muHat / (2 : ℝ) ^ j) ((2 : ℝ) ^ j * deltaHat) m
            (ablwEmbeddedRun X f f' z muHat deltaHat m j).1
        have hsum_calls : (∑ j ∈ Finset.range (jBar + 1), (emb j).oracleCalls : ℝ) ≤
            2 * (∑ j ∈ Finset.range (jBar + 1), (n j : ℝ)) + 2 * ((jBar : ℝ) + 1) := by
          refine (Finset.sum_le_sum heach).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        have hlog_eq : Real.logb 2 (prev.mu / muNext) = (jBar : ℝ) := by
          have hdiv_pow : prev.mu / muNext = (2 : ℝ) ^ jBar := by
            dsimp [muNext, muHat] at hprev_mu ⊢; field_simp [hprev_mu.ne', hp_jBar]
          rw [hdiv_pow, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
        rw [hlog_eq]; linarith
      have hQ_hat_le : holderComplexityScale ρ Mρ muHat deltaHat ≤
          holderComplexityScale ρ Mρ muNext deltaNext :=
        holderComplexityScale_mono_of_mul_eq hρ0 hmuNext_pos
          (div_le_self hprev_mu.le (one_le_pow₀ (by norm_num))) hdeltaHat_pos hprod_next.symm
      have hcost_total : ((prev.cumOracleCalls + res₁.oracleCalls + res₂.oracleCalls +
            ∑ j ∈ Finset.range (jBar + 1), (emb j).oracleCalls : ℕ) : ℝ) -
          (prev.cumOracleCalls : ℝ) ≤
          2900 * holderComplexityScale ρ Mρ muNext deltaNext + 10 +
            2 * Real.logb 2 (prev.mu / muNext) := by
        push_cast
        linarith [hcost₁, hcost₂, h45, hQ_hat_le, hemb_calls_le]
      rw [hnext]
      exact ⟨hprod_eq, hz_X, by linarith, hfejer, hmuNext_pos, hdeltaNext_pos,
        div_le_self hprev_mu.le (one_le_pow₀ (by norm_num)),
        .inr ⟨hfz_lt, jBar, hjBar_cert, hjBar_min_false, rfl, rfl, hcost_total⟩, hcost_total⟩

private lemma ablwStep_delta_zero {X : Set E} {f : E → ℝ} {f' : E → E}
    {m : ℕ} {prev : AblwState E} (hprev_X : prev.xbar ∈ X) (hd0 : prev.delta = 0)
    (hg0 : f' prev.xbar = 0) :
    let next := ablwStep X f f' m prev
    next.xbar = prev.xbar ∧ next.mu = prev.mu ∧ next.delta = 0 ∧
      next.cumOracleCalls = prev.cumOracleCalls + 1 := by
  intro next
  dsimp [next, ablwStep]
  rw [hd0, mul_zero, zero_div]
  obtain ⟨hc, ho, _⟩ := ablci_delta_zero_of_subgrad_zero (X := X) (f := f) (f' := f')
    (xbar := prev.xbar) (μ := prev.mu) (m := m) hprev_X hg0
  rw [ite_eq_left hc, ho]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma ablw_delta_eq_zero_of_subgrad_zero {X : Set E} {f : E → ℝ} {f' : E → E}
    {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X) {μ₀ : ℝ} {m : ℕ} (hg0 : f' xbar₀ = 0) :
    ∀ k : ℕ, (ablw X f f' xbar₀ μ₀ m k).xbar = xbar₀ ∧
      (ablw X f f' xbar₀ μ₀ m k).mu = μ₀ ∧
      (ablw X f f' xbar₀ μ₀ m k).delta = 0 ∧
      (ablw X f f' xbar₀ μ₀ m k).cumOracleCalls = k + 1 := by
  intro k; induction k with
  | zero => simp [hg0]
  | succ j ih =>
    rw [ablw_succ]
    have hpx : (ablw X f f' xbar₀ μ₀ m j).xbar ∈ X := ih.1.symm ▸ hxbar₀
    have hpg : f' (ablw X f f' xbar₀ μ₀ m j).xbar = 0 := ih.1.symm ▸ hg0
    have hs := ablwStep_delta_zero (X := X) (f := f) (f' := f') (m := m) hpx ih.2.2.1 hpg
    refine ⟨hs.1.trans ih.1, hs.2.1.trans ih.2.1, hs.2.2.1, ?_⟩
    rw [hs.2.2.2, ih.2.2.2]

private lemma ablw_growth_free_all {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ,
      (ablw X f f' xbar₀ μ₀ m k).xbar ∈ X ∧
      0 < (ablw X f f' xbar₀ μ₀ m k).mu ∧
      0 ≤ (ablw X f f' xbar₀ μ₀ m k).delta ∧
      (ablw X f f' xbar₀ μ₀ m k).mu * (ablw X f f' xbar₀ μ₀ m k).delta =
        (3 / 4 : ℝ) ^ k * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) ∧
      (ablw X f f' xbar₀ μ₀ m k).xbar ∈ initSublevelSet X f xbar₀ := by
  by_cases hg0 : f' xbar₀ = 0
  · intro k
    have h0 := ablw_delta_eq_zero_of_subgrad_zero (X := X) (f := f) (f' := f') hxbar₀
      (μ₀ := μ₀) (m := m) hg0 k
    rw [h0.1, h0.2.1, h0.2.2.1, hg0, norm_zero]
    exact ⟨hxbar₀, hμ₀, le_rfl, by ring, self_mem_initSublevelSet f hxbar₀⟩
  · have hd0_pos : 0 < (ablw X f f' xbar₀ μ₀ m 0).delta := by
      simp only [ablw_zero]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0))) hμ₀
    intro k; induction k with
    | zero =>
      exact ⟨hxbar₀, hμ₀, hd0_pos.le, by simp [ablw_zero], self_mem_initSublevelSet f hxbar₀⟩
    | succ j ih =>
      have hd_pos : 0 < (ablw X f f' xbar₀ μ₀ m j).delta := by
        have hpos_prod : 0 < (3 / 4 : ℝ) ^ j * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) := by
          have : 0 < 2 * ‖f' xbar₀‖ ^ 2 / μ₀ := by simpa using hd0_pos
          positivity
        rw [← ih.2.2.2.1] at hpos_prod
        exact (mul_pos_iff_of_pos_left ih.2.1).mp hpos_prod
      have hc := ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm ih.1 ih.2.1 hd_pos
      dsimp only at hc
      rw [← ablw_succ] at hc
      have hsub : (ablw X f f' xbar₀ μ₀ m (j + 1)).xbar ∈ initSublevelSet X f xbar₀ :=
        mem_initSublevelSet_iff.mpr
          ⟨hc.2.1, hc.2.2.1.trans (mem_initSublevelSet_iff.mp ih.2.2.2.2).2⟩
      refine ⟨hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1.le, ?_, hsub⟩
      rw [hc.1, ih.2.2.2.1, pow_succ']; ring

/-- Center feasibility invariant (growth-free): every outer iterate `ablw ... k` lies in `X`. -/
theorem ablw_xbar_mem {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ablw X f f' xbar₀ μ₀ m k).xbar ∈ X :=
  (ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k).1

/-- Modulus positivity invariant (growth-free): `0 < (ablw ... k).mu` for all `k`. -/
theorem ablw_mu_pos {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < (ablw X f f' xbar₀ μ₀ m k).mu :=
  (ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k).2.1

/-- Gap-estimate nonnegativity invariant (growth-free): `0 ≤ (ablw ... k).delta` for all `k`. -/
theorem ablw_delta_nonneg {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ (ablw X f f' xbar₀ μ₀ m k).delta :=
  (ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k).2.2.1

/-- Initial sublevel-set invariance (growth-free): every outer center `(ablw ... k).xbar` remains
in `initSublevelSet X f xbar₀`. -/
theorem ablw_xbar_mem_initSublevelSet {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ablw X f f' xbar₀ μ₀ m k).xbar ∈ initSublevelSet X f xbar₀ :=
  (ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k).2.2.2.2

/-- Modulus estimate monotonicity: `(ablw ... k).mu` is antitone in `k` whenever `0 ≤ μ₀`. -/
theorem ablw_mu_antitone {X : Set E} {f : E → ℝ} {f' : E → E}
    {xbar₀ : E} {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) {m : ℕ} :
    Antitone fun k ↦ (ablw X f f' xbar₀ μ₀ m k).mu := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (ablw X f f' xbar₀ μ₀ m k).mu := by
    intro k; induction k with
    | zero => simpa using hμ₀
    | succ k ih =>
      rw [ablw_succ]; dsimp [ablwStep]
      split_ifs <;> positivity
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk := hnonneg k
  rw [ablw_succ]; dsimp [ablwStep]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact div_le_self hk (one_le_pow₀ (by norm_num))
  · exact le_rfl

/-- Cumulative oracle-evaluation count `(ablw ... k).cumOracleCalls` is monotone in `k`. -/
theorem ablw_cumOracleCalls_mono {X : Set E} {f : E → ℝ} {f' : E → E}
    {xbar₀ : E} {μ₀ : ℝ} {m : ℕ} :
    Monotone fun k ↦ (ablw X f f' xbar₀ μ₀ m k).cumOracleCalls := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [ablw_succ]; dsimp [ablwStep]
  split_ifs <;> dsimp only <;> omega

/-- Objective monotonicity (growth-free): `f (ablw ... k).xbar` is antitone in `k`. -/
theorem ablw_f_antitone {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) :
    Antitone fun k ↦ f (ablw X f f' xbar₀ μ₀ m k).xbar := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hg0 : f' xbar₀ = 0
  · obtain ⟨hxk, _⟩ := ablw_delta_eq_zero_of_subgrad_zero hxbar₀ hg0 k
    obtain ⟨hxk1, _⟩ := ablw_delta_eq_zero_of_subgrad_zero hxbar₀ hg0 (k + 1)
    rw [hxk, hxk1]
  · have hg := ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
    have hd_pos : 0 < (ablw X f f' xbar₀ μ₀ m k).delta := by
      have hp : 0 < (3 / 4 : ℝ) ^ k * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) :=
        mul_pos (pow_pos (by norm_num) k)
          (mul_pos hμ₀ (div_pos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0))) hμ₀))
      rw [← hg.2.2.2.1] at hp; exact (mul_pos_iff_of_pos_left hg.2.1).mp hp
    exact (ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm hg.1 hg.2.1 hd_pos).2.2.1

/-- Fejér monotonicity (growth-free): `Metric.infDist (ablw ... k).xbar (optSet X f)` is antitone
in `k`. -/
theorem ablw_fejer_monotone {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) :
    Antitone fun k ↦ Metric.infDist (ablw X f f' xbar₀ μ₀ m k).xbar (optSet X f) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hg0 : f' xbar₀ = 0
  · obtain ⟨hxk, _⟩ := ablw_delta_eq_zero_of_subgrad_zero hxbar₀ hg0 k
    obtain ⟨hxk1, _⟩ := ablw_delta_eq_zero_of_subgrad_zero hxbar₀ hg0 (k + 1)
    rw [hxk, hxk1]
  · have hg := ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
    have hd_pos : 0 < (ablw X f f' xbar₀ μ₀ m k).delta := by
      have hp : 0 < (3 / 4 : ℝ) ^ k * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) :=
        mul_pos (pow_pos (by norm_num) k)
          (mul_pos hμ₀ (div_pos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0))) hμ₀))
      rw [← hg.2.2.2.1] at hp; exact (mul_pos_iff_of_pos_left hg.2.1).mp hp
    exact (ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm
      hg.1 hg.2.1 hd_pos).2.2.2.1

/-- Outer product contraction identity (growth-free):
`(ablw ... k).mu * (ablw ... k).delta = (3 / 4) ^ k * (μ₀ * (ablw ... 0).delta)`. -/
theorem ablw_product_eq {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ablw X f f' xbar₀ μ₀ m k).mu * (ablw X f f' xbar₀ μ₀ m k).delta =
      (3 / 4 : ℝ) ^ k * (μ₀ * (ablw X f f' xbar₀ μ₀ m 0).delta) :=
  (ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k).2.2.2.1

/-- Growth-free single-step oracle-evaluation bound for `A-BLW` when `(ablw ... k).delta > 0`:
`N_{k+1} - N_k ≤ 2900 * Q_ρ(μ_{k+1}, Δ_{k+1}) + 10 + 2 * log₂(μ_k / μ_{k+1})`. -/
theorem ablw_step_oracleCalls_le {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk_delta : 0 < (ablw X f f' xbar₀ μ₀ m k).delta) :
    ((ablw X f f' xbar₀ μ₀ m (k + 1)).cumOracleCalls : ℝ) -
        ((ablw X f f' xbar₀ μ₀ m k).cumOracleCalls : ℝ) ≤
      2900 * holderComplexityScale ρ Mρ
          (ablw X f f' xbar₀ μ₀ m (k + 1)).mu (ablw X f f' xbar₀ μ₀ m (k + 1)).delta +
        10 + 2 * Real.logb 2
          ((ablw X f f' xbar₀ μ₀ m k).mu / (ablw X f f' xbar₀ μ₀ m (k + 1)).mu) := by
  have hg := ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
  exact (ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm
    hg.1 hg.2.1 hk_delta).2.2.2.2.2.2.2.2

/-- Growth-free outer step dichotomy (no quadratic-growth assumption required): every outer step `k`
with `0 < (ablw ... k).delta` either keeps `xbar_{k+1} = xbar_k` via the two-pass safety check or
strictly decreases `f` and enters the embedded halving search ending at `jBar`. -/
theorem ablw_step_dichotomy {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk_delta : 0 < (ablw X f f' xbar₀ μ₀ m k).delta) :
    let prev := ablw X f f' xbar₀ μ₀ m k
    let next := ablw X f f' xbar₀ μ₀ m (k + 1)
    (next.xbar = prev.xbar ∧ next.mu = prev.mu ∧ next.delta = 3 * prev.delta / 4) ∨
      (f next.xbar < f prev.xbar - 3 * (3 * prev.delta / 4) / 5 ∧
        (∃ jBar : ℕ,
          (ablwEmbeddedRun X f f' next.xbar prev.mu (3 * prev.delta / 4) m jBar).2.isCert =
            true ∧
          (∀ j < jBar,
            (ablwEmbeddedRun X f f' next.xbar prev.mu (3 * prev.delta / 4) m j).2.isCert =
              false) ∧
          next.mu = prev.mu / (2 : ℝ) ^ jBar ∧
          next.delta = (2 : ℝ) ^ jBar * (3 * prev.delta / 4))) := by
  have hg := ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
  have hc := ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm hg.1 hg.2.1 hk_delta
  rcases hc.2.2.2.2.2.2.2.1 with hstay | ⟨hlt, jBar, hcert, hmin, hmu, hdel, _⟩
  · exact .inl hstay
  · exact .inr ⟨hlt, jBar, hcert, hmin, hmu, hdel⟩

/-! ### Section 2 — Proposition 4.4 and Theorem 4.5 (Pointwise-QG & Anytime Complexity) -/

private lemma ablwStep_certified_and_mu_ge_quarter {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {m : ℕ} (hm : 1 ≤ m)
    {prev : AblwState E} {μStar : ℝ} (hμStar : 0 < μStar)
    (hprev_X : prev.xbar ∈ X) (hprev_qg : HasPointwiseQG X f μStar prev.xbar)
    (hprev_cert : IsCertifiedGap X f μStar prev.xbar prev.mu prev.delta)
    (hprev_mu_lb : μStar / 4 ≤ prev.mu) (hprev_delta : 0 < prev.delta)
    (hnext_qg : HasPointwiseQG X f μStar (ablwStep X f f' m prev).xbar) :
    let next := ablwStep X f f' m prev
    next.mu * next.delta = (3 / 4 : ℝ) * (prev.mu * prev.delta) ∧
      next.xbar ∈ X ∧ f next.xbar ≤ f prev.xbar ∧
      IsCertifiedGap X f μStar next.xbar next.mu next.delta ∧
      μStar / 4 ≤ next.mu ∧ 0 < next.delta ∧ next.mu ≤ prev.mu ∧
      Metric.infDist next.xbar (optSet X f) ≤ Metric.infDist prev.xbar (optSet X f) ∧
      ((next.cumOracleCalls : ℝ) - (prev.cumOracleCalls : ℝ)) ≤
        2900 * holderComplexityScale ρ Mρ next.mu next.delta + 10 +
          2 * Real.logb 2 (prev.mu / next.mu) := by
  intro next
  have hf' : IsSubgradOracleOn X f f' := (isHolderSmoothOracleOn_iff.mp hSmooth).2.2.2.1
  have hprev_mu : 0 < prev.mu := by linarith
  have hc := ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm hprev_X hprev_mu
    hprev_delta
  dsimp only at hc
  obtain ⟨hcert_next, hmu_next⟩ :
      IsCertifiedGap X f μStar next.xbar next.mu next.delta ∧ μStar / 4 ≤ next.mu := by
    rcases hc.2.2.2.2.2.2.2.1 with hstay | ⟨hf_lt, jBar, hjBar_cert, hjBar_min_false, hmu_eq,
        hdel_eq, _⟩
    · have hcert_stay : IsCertifiedGap X f μStar prev.xbar prev.mu (3 * prev.delta / 4) := by
        set muHat := prev.mu
        set deltaHat := 3 * prev.delta / 4
        have hdeltaHat_pos : 0 < deltaHat := by dsimp [deltaHat]; positivity
        have ha₀_prev : IsAffineMinorantOn X f (linearModel f f' prev.xbar) :=
          isAffineMinorantOn_linearModel hf' hprev_X
        set res₁ := ablci X f f' prev.xbar muHat deltaHat m (linearModel f f' prev.xbar)
        set res₂ := ablci X f f' prev.xbar muHat (4 * deltaHat / 5) m res₁.aPlus
        have hsafety := ablci_safe_two_pass hX_closed hX_conv hXstar hSmooth hprev_X hprev_mu
          hdeltaHat_pos hm ha₀_prev
        by_cases hc₁ : res₁.isCert = true
        · exact hsafety.2 hμStar hprev_qg (.inl hc₁)
        · have hf₁ : res₁.isCert = false := Bool.eq_false_iff.mpr hc₁
          by_cases hc₂ : res₂.isCert = true
          · exact hsafety.2 hμStar hprev_qg (.inr hc₂)
          · have hf₂ : res₂.isCert = false := Bool.eq_false_iff.mpr hc₂
            exfalso
            have hlt_false := (hsafety.1 hf₁ hf₂).2.1
            have hst : next.xbar = prev.xbar := hstay.1
            dsimp [next, ablwStep] at hst
            rw [ite_eq_right hc₁, ite_eq_right hc₂] at hst
            have hex : ∃ j, (ablwEmbeddedRun X f f' res₂.xPlus muHat deltaHat m j).2.isCert =
                true := by
              set gapZ := f res₂.xPlus - optVal X f
              let j₀ : ℕ := ⌊5 * gapZ / (4 * deltaHat)⌋₊ + 1
              have h1 : 5 * gapZ / (4 * deltaHat) < (j₀ : ℝ) := by
                dsimp [j₀]; push_cast; exact Nat.lt_floor_add_one _
              have h3 := h1.trans (nat_lt_two_pow j₀)
              rw [div_lt_iff₀ (by positivity)] at h3
              refine ⟨j₀, ?_⟩; rw [ablwEmbeddedRun_snd]
              exact ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth
                (hsafety.1 hf₁ hf₂).1 (by positivity) (by positivity) hm
                (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth (hsafety.1 hf₁ hf₂).1
                  hprev_mu hdeltaHat_pos hm j₀)
                (by dsimp [gapZ] at h3; linarith)
            rw [dite_eq_left hex] at hst
            change res₂.xPlus = prev.xbar at hst; rw [hst] at hlt_false; linarith
      rw [hstay.1, hstay.2.1, hstay.2.2]; exact ⟨hcert_stay, hprev_mu_lb⟩
    · refine ⟨?_, ?_⟩
      · rw [ablwEmbeddedRun_snd] at hjBar_cert
        rw [hmu_eq, hdel_eq]
        exact ablci_isCertifiedGap_of_isCert hX_closed hX_conv hXstar hSmooth hc.2.1
          hμStar hnext_qg (by positivity) (by positivity) hm
          (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hc.2.1 hprev_mu
            (by positivity) hm jBar)
          hjBar_cert
      · set muHat := prev.mu
        set deltaHat := 3 * prev.delta / 4
        have hdeltaHat_pos : 0 < deltaHat := by dsimp [deltaHat]; positivity
        rcases le_or_gt muHat μStar with hmu_le_star | hmu_gt_star
        · have hprev_gap : f prev.xbar - optVal X f ≤ prev.delta :=
            (isCertifiedGap_iff.mp hprev_cert).trans
              (max_le le_rfl (by rw [div_le_iff₀ hμStar]; nlinarith))
          have hz_gap : f next.xbar - optVal X f ≤ 4 * ((2 : ℝ) ^ 0 * deltaHat) / 5 := by
            simp only [pow_zero, one_mul]; dsimp [deltaHat] at hf_lt ⊢; linarith
          have hc0 : (ablwEmbeddedRun X f f' next.xbar muHat deltaHat m 0).2.isCert = true := by
            rw [ablwEmbeddedRun_snd]
            exact ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth hc.2.1
              (by positivity) (by positivity) hm
              (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hc.2.1 hprev_mu
                hdeltaHat_pos hm 0)
              hz_gap
          have hj0 : jBar = 0 := by
            by_contra hne0
            have hlt := hjBar_min_false 0 (Nat.pos_of_ne_zero hne0)
            rw [hc0] at hlt; cases hlt
          rw [hmu_eq, hj0, pow_zero, div_one]; exact hprev_mu_lb
        · set gapZ := f next.xbar - optVal X f
          have hprev_gap : f prev.xbar - optVal X f ≤ muHat * prev.delta / μStar :=
            (isCertifiedGap_iff.mp hprev_cert).trans
              (max_le (by rw [le_div_iff₀ hμStar]; nlinarith) le_rfl)
          have hgapZ_le : gapZ ≤ (4 / 3 : ℝ) * (muHat / μStar) * deltaHat := by
            have h1 : gapZ ≤ f prev.xbar - optVal X f := by dsimp [gapZ]; linarith
            have h2 : prev.delta = (4 / 3 : ℝ) * deltaHat := by dsimp [deltaHat]; ring
            exact h1.trans (hprev_gap.trans_eq (by rw [h2]; ring))
          have hjBar_pow : (2 : ℝ) ^ jBar ≤ 4 * muHat / μStar := by
            cases hj : jBar with
            | zero => rw [pow_zero, le_div_iff₀ hμStar]; linarith
            | succ m' =>
              have hm'_false := hjBar_min_false m' (by omega)
              rw [ablwEmbeddedRun_snd] at hm'_false
              have hm'_not : ¬ f next.xbar - optVal X f ≤
                  4 * ((2 : ℝ) ^ m' * deltaHat) / 5 := by
                intro hgap_m'
                have hc_m' := ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth
                  hc.2.1 (μ := muHat / (2 : ℝ) ^ m') (by positivity) (by positivity) hm
                  (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hc.2.1 hprev_mu
                    hdeltaHat_pos hm m')
                  hgap_m'
                rw [hc_m'] at hm'_false; cases hm'_false
              push Not at hm'_not
              have hdiv_45 : 4 * (2 : ℝ) ^ m' / 5 < (4 / 3 : ℝ) * (muHat / μStar) := by
                have hgap_lt : (4 * (2 : ℝ) ^ m' / 5) * deltaHat <
                    ((4 / 3 : ℝ) * (muHat / μStar)) * deltaHat := by
                  have h1 : (4 * (2 : ℝ) ^ m' / 5) * deltaHat = 4 * ((2 : ℝ) ^ m' * deltaHat) / 5 :=
                    by ring
                  have h2 : ((4 / 3 : ℝ) * (muHat / μStar)) * deltaHat =
                      (4 / 3 : ℝ) * (muHat / μStar) * deltaHat := by ring
                  linarith
                exact lt_of_mul_lt_mul_right hgap_lt hdeltaHat_pos.le
              have hm'_div : (2 : ℝ) ^ m' < (5 / 3 : ℝ) * (muHat / μStar) := by linarith
              rw [pow_succ, show 4 * muHat / μStar = 4 * (muHat / μStar) by ring]
              have hmu_div_pos : 0 < muHat / μStar := div_pos hprev_mu hμStar
              linarith
          rw [hmu_eq, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
          rw [le_div_iff₀ hμStar] at hjBar_pow
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) jBar]
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hcert_next, hmu_next, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.1, hc.2.2.2.2.2.2.2.2⟩

/-- **Pointwise-QG invariant for `A-BLW`**: if all outer centers `(ablw ... j).xbar` for `j ≤ k`
satisfy pointwise quadratic growth with modulus `μStar > 0` (`HasPointwiseQG X f μStar`) and
`μStar ≤ μ₀`, then every `j ≤ k` admits a valid certificate `IsCertifiedGap X f μStar ...` with
`μStar / 4 ≤ (ablw ... j).mu`. -/
theorem ablw_certified_and_mu_ge_quarter_of_pointwiseQG {X : Set E} {f : E → ℝ} {f' : E → E}
    {ρ Mρ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ μStar : ℝ} (hμ₀_le : μStar ≤ μ₀) (hμStar : 0 < μStar) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hqg : ∀ j ≤ k, HasPointwiseQG X f μStar (ablw X f f' xbar₀ μ₀ m j).xbar) :
    ∀ j ≤ k,
      IsCertifiedGap X f μStar (ablw X f f' xbar₀ μ₀ m j).xbar
        (ablw X f f' xbar₀ μ₀ m j).mu (ablw X f f' xbar₀ μ₀ m j).delta ∧
      μStar / 4 ≤ (ablw X f f' xbar₀ μ₀ m j).mu := by
  have hμ₀ : 0 < μ₀ := hμStar.trans_le hμ₀_le
  have hf' : IsSubgradOracleOn X f f' := (isHolderSmoothOracleOn_iff.mp hSmooth).2.2.2.1
  intro j hj
  induction j with
  | zero =>
    have hqg₀ := hqg 0 (Nat.zero_le k)
    have hpl₀ := hf'.sub_optVal_le_two_mul_norm_sq_div hXstar hxbar₀ hμStar hqg₀
    refine ⟨?_, by simp only [ablw_zero]; linarith⟩
    rw [isCertifiedGap_iff]; simp only [ablw_zero]
    refine hpl₀.trans (le_trans ?_ (le_max_right _ _))
    rw [show μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀) = 2 * ‖f' xbar₀‖ ^ 2 by field_simp [hμ₀.ne']]
  | succ s ih =>
    obtain ⟨hcert_prev, hmu_prev⟩ := ih (Nat.le_of_succ_le hj)
    by_cases hg0 : f' xbar₀ = 0
    · obtain ⟨hx, hmu, hd, _⟩ := ablw_delta_eq_zero_of_subgrad_zero hxbar₀ hg0 (s + 1)
      have hpl₀ :=
        hf'.sub_optVal_le_two_mul_norm_sq_div hXstar hxbar₀ hμStar (hqg 0 (Nat.zero_le k))
      rw [hg0, norm_zero, sq, mul_zero, mul_zero, zero_div] at hpl₀
      refine ⟨?_, ?_⟩
      · rw [isCertifiedGap_iff, hx, hmu, hd, mul_zero, zero_div, max_self]; exact hpl₀
      · rw [hmu]; linarith
    · have hg_s := ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm s
      have hd_prev : 0 < (ablw X f f' xbar₀ μ₀ m s).delta := by
        have hp : 0 < (3 / 4 : ℝ) ^ s * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) :=
          mul_pos (pow_pos (by norm_num) s)
            (mul_pos hμ₀ (div_pos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0))) hμ₀))
        rw [← hg_s.2.2.2.1] at hp; exact (mul_pos_iff_of_pos_left hg_s.2.1).mp hp
      have hs := ablwStep_certified_and_mu_ge_quarter hX_closed hX_conv hXstar hSmooth hm hμStar
        hg_s.1 (hqg s (Nat.le_of_succ_le hj)) hcert_prev hmu_prev hd_prev (hqg (s + 1) hj)
      dsimp only at hs; rw [← ablw_succ] at hs
      exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩

/-- **One outer iteration of `A-BLW`**: under Hölder smoothness and quadratic growth on
`initSublevelSet X f xbar₀`, if `prev.xbar ∈ initSublevelSet X f xbar₀` is certified at
`(prev.mu, prev.delta)` with `μStar / 4 ≤ prev.mu` and `0 < prev.delta`, then
`next := ablwStep X f f' m prev` contracts `mu * delta` by `3 / 4`, preserves `initSublevelSet`,
certification, `μStar / 4 ≤ next.mu`, `0 < next.delta`, and `next.mu ≤ prev.mu`, is Fejér
monotone, and uses at most `2900 * Q_ρ(next.mu, next.delta) + 10 + 2 * log₂(prev.mu / next.mu)`
first-order oracle evaluations. -/
theorem ablw_outer_step {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} {μStar : ℝ}
    (hqg : HasQuadraticGrowthOn X f xbar₀ μStar) {m : ℕ} (hm : 1 ≤ m)
    {prev : AblwState E} (hprev_sub : prev.xbar ∈ initSublevelSet X f xbar₀)
    (hprev_cert : IsCertifiedGap X f μStar prev.xbar prev.mu prev.delta)
    (hprev_mu_lb : μStar / 4 ≤ prev.mu) (hprev_delta : 0 < prev.delta) :
    let next := ablwStep X f f' m prev
    next.mu * next.delta = (3 / 4 : ℝ) * (prev.mu * prev.delta) ∧
      next.xbar ∈ initSublevelSet X f xbar₀ ∧
      IsCertifiedGap X f μStar next.xbar next.mu next.delta ∧
      μStar / 4 ≤ next.mu ∧ 0 < next.delta ∧ next.mu ≤ prev.mu ∧
      Metric.infDist next.xbar (optSet X f) ≤ Metric.infDist prev.xbar (optSet X f) ∧
      ((next.cumOracleCalls : ℝ) - (prev.cumOracleCalls : ℝ)) ≤
        2900 * holderComplexityScale ρ Mρ next.mu next.delta + 10 +
          2 * Real.logb 2 (prev.mu / next.mu) := by
  intro next
  have hμStar : 0 < μStar := (hasQuadraticGrowthOn_iff.mp hqg).1
  have hprev_X : prev.xbar ∈ X := (mem_initSublevelSet_iff.mp hprev_sub).1
  have hprev_qg : HasPointwiseQG X f μStar prev.xbar :=
    (hasQuadraticGrowthOn_iff.mp hqg).2 prev.xbar hprev_sub
  have hprev_mu : 0 < prev.mu := by linarith
  have hc := ablwStep_growth_free_core hX_closed hX_conv hXstar hSmooth hm hprev_X hprev_mu
    hprev_delta
  dsimp only at hc
  have hnext_sub : next.xbar ∈ initSublevelSet X f xbar₀ :=
    mem_initSublevelSet_iff.mpr
      ⟨hc.2.1, hc.2.2.1.trans (mem_initSublevelSet_iff.mp hprev_sub).2⟩
  have hs := ablwStep_certified_and_mu_ge_quarter hX_closed hX_conv hXstar hSmooth hm hμStar
    hprev_X hprev_qg hprev_cert hprev_mu_lb hprev_delta
    ((hasQuadraticGrowthOn_iff.mp hqg).2 next.xbar hnext_sub)
  dsimp only at hs
  exact ⟨hs.1, hnext_sub, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩

/-- Explicit universal leading complexity constant `250000` (bounding `2900 * (256 / 3)`) for
`A-BLW`. -/
@[expose] def ablwUniversalConst : ℝ := 250000

/-- Definitional unfolding of `ablwUniversalConst`. -/
theorem ablwUniversalConst_def : ablwUniversalConst = 250000 := rfl

/-- **Anytime oracle complexity of `A-BLW` under pointwise trajectory QG** (explicit constant):
if every center `(ablw ... j).xbar` up to `S_ε := blwStopIter μ₀ (ablw ... 0).delta μStar ε`
satisfies pointwise quadratic growth with modulus `μStar > 0` (`μStar ≤ μ₀`), then
`S_ε ≤ ⌈log_{4/3}(8 ‖f' xbar₀‖² / (μ^* ε))⌉_+`, `f (ablw ... S_ε).xbar - optVal X f ≤ ε`,
Fejér monotonicity holds for all `k ≥ 1`, and the cumulative oracle calls satisfy
`N_ε ≤ 250000 * holderStepFactor ρ S_ε * Q_ρ(μ^*, ε) + 10 * S_ε + 2 * log₂(4 μ₀ / μ^*) + 1`. -/
theorem ablw_complexity_of_pointwiseQG {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ μStar : ℝ} (hμ₀ : μStar ≤ μ₀) (hμStar : 0 < μStar) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hqg : ∀ j ≤ blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε,
      HasPointwiseQG X f μStar (ablw X f f' xbar₀ μ₀ m j).xbar) :
    blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε ≤
        Int.toNat ⌈Real.logb (4 / 3) (8 * ‖f' xbar₀‖ ^ 2 / (μStar * ε))⌉ ∧
      f (ablw X f f' xbar₀ μ₀ m
          (blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε)).xbar - optVal X f ≤ ε ∧
      (∀ k ≥ 1, Metric.infDist (ablw X f f' xbar₀ μ₀ m k).xbar (optSet X f) ≤
        Metric.infDist (ablw X f f' xbar₀ μ₀ m (k - 1)).xbar (optSet X f)) ∧
      ((ablw X f f' xbar₀ μ₀ m
          (blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε)).cumOracleCalls : ℝ) ≤
        ablwUniversalConst *
          holderStepFactor ρ (blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε) *
          holderComplexityScale ρ Mρ μStar ε +
          10 * (blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε : ℝ) +
          2 * Real.logb 2 (4 * μ₀ / μStar) + 1 := by
  set st := ablw X f f' xbar₀ μ₀ m
  set S_ε := blwStopIter μ₀ (st 0).delta μStar ε
  obtain ⟨hρ0, hρ1, hMρ, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hμ₀_pos : 0 < μ₀ := hμStar.trans_le hμ₀
  have hlog_ge_zero : 0 ≤ Real.logb 2 (4 * μ₀ / μStar) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hμStar]; linarith)
  have hQ_nn : 0 ≤ holderComplexityScale ρ Mρ μStar ε :=
    holderComplexityScale_nonneg hμStar.le hε.le
  have hF_nn : 0 ≤ holderStepFactor ρ S_ε := holderStepFactor_nonneg hρ1 S_ε
  have hfejer_clean : ∀ k ≥ 1, Metric.infDist (st k).xbar (optSet X f) ≤
      Metric.infDist (st (k - 1)).xbar (optSet X f) := fun k hk ↦ by
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [← hsub]
    exact ablw_fejer_monotone hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm (Nat.le_succ _)
  by_cases hg0 : f' xbar₀ = 0
  · have hd0 : (st 0).delta = 0 := by simp [st, hg0]
    have hS0 : S_ε = 0 := by simp [S_ε, hd0, blwStopIter_def]
    have hpl₀ := hf'.sub_optVal_le_two_mul_norm_sq_div hXstar hxbar₀ hμStar (hqg 0 (Nat.zero_le _))
    rw [hg0, norm_zero, sq, mul_zero, mul_zero, zero_div] at hpl₀
    refine ⟨by rw [hS0]; exact Nat.zero_le _, ?_, hfejer_clean, ?_⟩
    · rw [hS0]; simp only [st, ablw_zero]; linarith
    · rw [hS0]; simp only [st, ablw_zero, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
      have hnonneg : 0 ≤ ablwUniversalConst * holderStepFactor ρ S_ε *
          holderComplexityScale ρ Mρ μStar ε := by
        rw [ablwUniversalConst_def]; exact mul_nonneg (mul_nonneg (by norm_num) hF_nn) hQ_nn
      rw [hS0] at hnonneg; linarith
  · have hd0_pos : 0 < (st 0).delta := by
      simp only [st, ablw_zero]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0))) hμ₀_pos
    have hprod0 : μ₀ * (st 0).delta = 2 * ‖f' xbar₀‖ ^ 2 := by
      simp only [st, ablw_zero]; field_simp [hμ₀_pos.ne']
    have hS_le : S_ε ≤ Int.toNat ⌈Real.logb (4 / 3) (8 * ‖f' xbar₀‖ ^ 2 / (μStar * ε))⌉ :=
      blwStopIter_le (by rw [hprod0]; positivity) hprod0.le hμStar hε
    have hinv := ablw_certified_and_mu_ge_quarter_of_pointwiseQG hX_closed hX_conv hXstar
      hSmooth hxbar₀ hμ₀ hμStar hm hqg
    have hgf := fun k ↦ ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    have hgap_S : f (st S_ε).xbar - optVal X f ≤ ε := by
      obtain ⟨hcert_S, hmu_S⟩ := hinv S_ε le_rfl
      have hdelta_S := (hgf S_ε).2.2.1
      have h4 := hcert_S.gap_le_four_mul hμStar hdelta_S hmu_S
      have hprod_le : (st S_ε).mu * (st S_ε).delta ≤ μStar * ε / 4 := by
        rw [(hgf S_ε).2.2.2.1]
        exact three_fourths_pow_blwStopIter_mul_le (mul_pos hμ₀_pos hd0_pos).le hμStar hε
      calc f (st S_ε).xbar - optVal X f
        _ ≤ 4 * ((st S_ε).mu * (st S_ε).delta) / μStar := h4.trans_eq (by ring)
        _ ≤ 4 * (μStar * ε / 4) / μStar := div_le_div_of_nonneg_right (by linarith) hμStar.le
        _ = ε := by field_simp [hμStar.ne']
    refine ⟨hS_le, hgap_S, hfejer_clean, ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le S_ε) with hS0 | hS_pos
    · rw [← hS0]; simp only [st, ablw_zero, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
      have hnonneg : 0 ≤ ablwUniversalConst * holderStepFactor ρ S_ε *
          holderComplexityScale ρ Mρ μStar ε := by
        rw [ablwUniversalConst_def]; exact mul_nonneg (mul_nonneg (by norm_num) hF_nn) hQ_nn
      rw [← hS0] at hnonneg; linarith
    · have htel : ∀ K ≤ S_ε, ((st K).cumOracleCalls : ℝ) ≤
          1 + 2900 * ∑ k ∈ Finset.Icc 1 K, holderComplexityScale ρ Mρ (st k).mu (st k).delta +
            10 * (K : ℝ) + 2 * (Real.logb 2 (st 0).mu - Real.logb 2 (st K).mu) := by
        intro K hK; induction K with
        | zero => simp [st]
        | succ j ihK =>
          have ih' := ihK (Nat.le_of_succ_le hK)
          have hgj := hgf j
          have hdj_pos : 0 < (st j).delta := by
            have hp : 0 < (3 / 4 : ℝ) ^ j * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) :=
              mul_pos (pow_pos (by norm_num) j) (mul_pos hμ₀_pos hd0_pos)
            rw [← hgj.2.2.2.1] at hp; exact (mul_pos_iff_of_pos_left hgj.2.1).mp hp
          have hstep := ablw_step_oracleCalls_le hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos
            hm (k := j) hdj_pos
          have hmu_j_pos : 0 < (st j).mu := (hgf j).2.1
          have hmu_j1_pos : 0 < (st (j + 1)).mu := (hgf (j + 1)).2.1
          have hlog_div : Real.logb 2 ((st j).mu / (st (j + 1)).mu) =
              Real.logb 2 (st j).mu - Real.logb 2 (st (j + 1)).mu := by
            rw [Real.logb, Real.logb, Real.logb,
              Real.log_div hmu_j_pos.ne' hmu_j1_pos.ne', sub_div]
          rw [hlog_div] at hstep
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), mul_add]
          push_cast; linarith
      have htel_S := htel S_ε le_rfl
      have hmu_S_lb : μStar / 4 ≤ (st S_ε).mu := (hinv S_ε le_rfl).2
      have hmu_S_pos : 0 < (st S_ε).mu := (hgf S_ε).2.1
      have hlog_bound : Real.logb 2 (st 0).mu - Real.logb 2 (st S_ε).mu ≤
          Real.logb 2 (4 * μ₀ / μStar) := by
        have hdiv_eq : Real.logb 2 (st 0).mu - Real.logb 2 (st S_ε).mu =
            Real.logb 2 (μ₀ / (st S_ε).mu) := by
          simp only [st, ablw_zero]
          rw [Real.logb, Real.logb, Real.logb, Real.log_div hμ₀_pos.ne' hmu_S_pos.ne', sub_div]
        rw [hdiv_eq]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
          ((div_le_div_iff₀ hmu_S_pos hμStar).mpr (by nlinarith))
      have hprod_S_gt : 3 * μStar * ε / 16 < (st S_ε).mu * (st S_ε).delta := by
        rw [(hgf S_ε).2.2.2.1]
        exact lt_three_fourths_pow_blwStopIter_mul hS_pos (mul_pos hμ₀_pos hd0_pos) hμStar hε
      have h13ρ : 0 < 1 + 3 * ρ := by linarith
      have h1mρ : 0 ≤ 1 - ρ := by linarith
      have hQ_each : ∀ k ∈ Finset.Icc 1 S_ε,
          holderComplexityScale ρ Mρ (st k).mu (st k).delta ≤
            (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μStar ε *
              ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) := by
        intro k hk
        have hk_le : k ≤ S_ε := (Finset.mem_Icc.mp hk).2
        have hmu_k_lb : μStar / 4 ≤ (st k).mu := (hinv k hk_le).2
        have hmu_k_pos : 0 < (st k).mu := (hgf k).2.1
        have hdk_pos : 0 < (st k).delta := by
          have hp : 0 < (3 / 4 : ℝ) ^ k * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) :=
            mul_pos (pow_pos (by norm_num) k) (mul_pos hμ₀_pos hd0_pos)
          rw [← (hgf k).2.2.2.1] at hp; exact (mul_pos_iff_of_pos_left hmu_k_pos).mp hp
        have hprod_k_gt : (3 * μStar * ε / 16) * (4 / 3 : ℝ) ^ (S_ε - k) ≤
            (st k).mu * (st k).delta := by
          have hprod_rel : (st k).mu * (st k).delta =
              ((st S_ε).mu * (st S_ε).delta) * (4 / 3 : ℝ) ^ (S_ε - k) := by
            rw [(hgf k).2.2.2.1, (hgf S_ε).2.2.2.1, show (3 / 4 : ℝ) ^ S_ε =
                (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (S_ε - k) by
                  rw [← pow_add, Nat.add_sub_of_le hk_le]]
            have h34_43 : (3 / 4 : ℝ) ^ (S_ε - k) * (4 / 3 : ℝ) ^ (S_ε - k) = 1 := by
              rw [← mul_pow]; norm_num
            calc (3 / 4 : ℝ) ^ k * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀))
              _ = (3 / 4 : ℝ) ^ k * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) *
                  ((3 / 4 : ℝ) ^ (S_ε - k) * (4 / 3 : ℝ) ^ (S_ε - k)) := by rw [h34_43, mul_one]
              _ = (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (S_ε - k) *
                  (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) * (4 / 3 : ℝ) ^ (S_ε - k) := by ring
          rw [hprod_rel]
          exact mul_le_mul_of_nonneg_right hprod_S_gt.le (by positivity)
        have hQ_rew : holderComplexityScale ρ Mρ (st k).mu (st k).delta =
            (Mρ ^ 2 / ((st k).mu ^ (2 * ρ) * ((st k).mu * (st k).delta) ^ (1 - ρ))) ^
              (1 / (1 + 3 * ρ)) := by
          rw [holderComplexityScale_def]
          congr 2; rw [Real.mul_rpow hmu_k_pos.le hdk_pos.le, ← mul_assoc,
            ← Real.rpow_add hmu_k_pos]
          congr 2; ring
        have hQstar_rew : holderComplexityScale ρ Mρ μStar ε =
            (Mρ ^ 2 / (μStar ^ (2 * ρ) * (μStar * ε) ^ (1 - ρ))) ^ (1 / (1 + 3 * ρ)) := by
          rw [holderComplexityScale_def]
          congr 2; rw [Real.mul_rpow hμStar.le hε.le, ← mul_assoc, ← Real.rpow_add hμStar]
          congr 2; ring
        have hden_lb : (μStar / 4) ^ (2 * ρ) *
            ((3 * μStar * ε / 16) * (4 / 3 : ℝ) ^ (S_ε - k)) ^ (1 - ρ) ≤
            (st k).mu ^ (2 * ρ) * ((st k).mu * (st k).delta) ^ (1 - ρ) :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) hmu_k_lb (by positivity))
            (Real.rpow_le_rpow (by positivity) hprod_k_gt h1mρ) (by positivity) (by positivity)
        have hdiv_ub : Mρ ^ 2 / ((st k).mu ^ (2 * ρ) * ((st k).mu * (st k).delta) ^ (1 - ρ)) ≤
            4 ^ (2 * ρ) * (16 / 3 : ℝ) ^ (1 - ρ) *
              ((3 / 4 : ℝ) ^ (1 - ρ)) ^ (S_ε - k) *
              (Mρ ^ 2 / (μStar ^ (2 * ρ) * (μStar * ε) ^ (1 - ρ))) := by
          have hle := div_le_div_of_nonneg_left (sq_nonneg Mρ) (by positivity) hden_lb
          refine hle.trans_eq ?_
          rw [Real.div_rpow hμStar.le (by norm_num),
            Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow (by positivity) (by norm_num),
            ← Real.rpow_natCast (4 / 3 : ℝ) (S_ε - k), ← Real.rpow_mul (by norm_num)]
          have hpow_inv : ((4 / 3 : ℝ) ^ ((S_ε - k : ℕ) * (1 - ρ)))⁻¹ =
              ((3 / 4 : ℝ) ^ (1 - ρ)) ^ (S_ε - k) := by
            rw [← Real.inv_rpow (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]; norm_num
          have h316 : (3 * μStar * ε) ^ (1 - ρ) = (3 : ℝ) ^ (1 - ρ) * (μStar * ε) ^ (1 - ρ) := by
            rw [show 3 * μStar * ε = 3 * (μStar * ε) by ring,
              Real.mul_rpow (by norm_num) (by positivity)]
          have h163 : (16 / 3 : ℝ) ^ (1 - ρ) = (16 : ℝ) ^ (1 - ρ) / (3 : ℝ) ^ (1 - ρ) :=
            Real.div_rpow (by norm_num) (by norm_num) (1 - ρ)
          rw [h316, h163]
          calc Mρ ^ 2 / (μStar ^ (2 * ρ) / 4 ^ (2 * ρ) *
                (3 ^ (1 - ρ) * (μStar * ε) ^ (1 - ρ) / 16 ^ (1 - ρ) *
                  (4 / 3 : ℝ) ^ ((S_ε - k : ℕ) * (1 - ρ))))
            _ = 4 ^ (2 * ρ) * (16 ^ (1 - ρ) / 3 ^ (1 - ρ)) *
                ((4 / 3 : ℝ) ^ ((S_ε - k : ℕ) * (1 - ρ)))⁻¹ *
                (Mρ ^ 2 / (μStar ^ (2 * ρ) * (μStar * ε) ^ (1 - ρ))) := by
              have h43 : (4 / 3 : ℝ) ^ ((S_ε - k : ℕ) * (1 - ρ)) ≠ 0 :=
                (Real.rpow_pos_of_pos (by norm_num) _).ne'
              have hp4 : (4 : ℝ) ^ (2 * ρ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
              have hp16 : (16 : ℝ) ^ (1 - ρ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
              have hp3 : (3 : ℝ) ^ (1 - ρ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
              have hpmu : μStar ^ (2 * ρ) ≠ 0 := (Real.rpow_pos_of_pos hμStar _).ne'
              have hpmue : (μStar * ε) ^ (1 - ρ) ≠ 0 :=
                (Real.rpow_pos_of_pos (mul_pos hμStar hε) _).ne'
              field_simp
            _ = 4 ^ (2 * ρ) * (16 ^ (1 - ρ) / 3 ^ (1 - ρ)) *
                ((3 / 4 : ℝ) ^ (1 - ρ)) ^ (S_ε - k) *
                (Mρ ^ 2 / (μStar ^ (2 * ρ) * (μStar * ε) ^ (1 - ρ))) := by rw [hpow_inv]
        have hrpow :=
          Real.rpow_le_rpow (by positivity) hdiv_ub (by positivity : 0 ≤ 1 / (1 + 3 * ρ))
        rw [← hQ_rew, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← hQstar_rew] at hrpow
        have h4_le : ((4 : ℝ) ^ (2 * ρ)) ^ (1 / (1 + 3 * ρ)) *
            ((16 / 3 : ℝ) ^ (1 - ρ)) ^ (1 / (1 + 3 * ρ)) ≤ 16 / 3 := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          have h4_le1 : (4 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) ≤
              (16 / 3 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
          have hexp_le : 2 * ρ * (1 / (1 + 3 * ρ)) + (1 - ρ) * (1 / (1 + 3 * ρ)) ≤ 1 := by
            rw [← add_mul, mul_one_div, div_le_one h13ρ]; linarith
          calc (4 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) *
                (16 / 3 : ℝ) ^ ((1 - ρ) * (1 / (1 + 3 * ρ)))
            _ ≤ (16 / 3 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) *
                (16 / 3 : ℝ) ^ ((1 - ρ) * (1 / (1 + 3 * ρ))) :=
              mul_le_mul_of_nonneg_right h4_le1 (by positivity)
            _ = (16 / 3 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ)) + (1 - ρ) * (1 / (1 + 3 * ρ))) := by
              rw [← Real.rpow_add (by norm_num)]
            _ ≤ (16 / 3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            _ = 16 / 3 := Real.rpow_one _
        have hstep_pow : (((3 / 4 : ℝ) ^ (1 - ρ)) ^ (S_ε - k)) ^ (1 / (1 + 3 * ρ)) =
            ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) := by
          rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 - ρ)) (S_ε - k),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) (S_ε - k),
            ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hstep_pow] at hrpow
        calc holderComplexityScale ρ Mρ (st k).mu (st k).delta
          _ ≤ (((4 : ℝ) ^ (2 * ρ)) ^ (1 / (1 + 3 * ρ)) *
                ((16 / 3 : ℝ) ^ (1 - ρ)) ^ (1 / (1 + 3 * ρ))) *
              ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) *
              holderComplexityScale ρ Mρ μStar ε := hrpow
          _ ≤ (16 / 3 : ℝ) * ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) *
              holderComplexityScale ρ Mρ μStar ε :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4_le (by positivity)) hQ_nn
          _ = (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μStar ε *
              ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) := by ring
      have hsum_Q : ∑ k ∈ Finset.Icc 1 S_ε, holderComplexityScale ρ Mρ (st k).mu (st k).delta ≤
          (256 / 3 : ℝ) * holderStepFactor ρ S_ε * holderComplexityScale ρ Mρ μStar ε := by
        calc ∑ k ∈ Finset.Icc 1 S_ε, holderComplexityScale ρ Mρ (st k).mu (st k).delta
          _ ≤ ∑ k ∈ Finset.Icc 1 S_ε, (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μStar ε *
              ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) :=
            Finset.sum_le_sum hQ_each
          _ = (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μStar ε *
              ∑ k ∈ Finset.Icc 1 S_ε, ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (S_ε - k) := by
            rw [← Finset.mul_sum]
          _ ≤ (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μStar ε * (16 * holderStepFactor ρ S_ε) :=
            mul_le_mul_of_nonneg_left (sum_Icc_three_fourths_rpow_le hρ0 hρ1 S_ε) (by positivity)
          _ = (256 / 3 : ℝ) * holderStepFactor ρ S_ε * holderComplexityScale ρ Mρ μStar ε := by ring
      have h2900 : 2900 * ((256 / 3 : ℝ) * holderStepFactor ρ S_ε *
          holderComplexityScale ρ Mρ μStar ε) ≤
          ablwUniversalConst * holderStepFactor ρ S_ε * holderComplexityScale ρ Mρ μStar ε := by
        rw [ablwUniversalConst_def]
        have hconst : (2900 * (256 / 3 : ℝ)) ≤ 250000 := by norm_num
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst hF_nn) hQ_nn
        linarith
      linarith

/-- **Anytime optimal complexity of `A-BLW` (explicit universal constant)**: under
Hölder smoothness `IsHolderSmoothOracleOn ρ Mρ f f' X` and quadratic growth on the initial sublevel
set `HasQuadraticGrowthOn X f xbar₀ μStar` with `μStar ≤ μ₀`, `A-BLW` reaches `ε`-optimality at
outer step `S_ε`, preserves Fejér monotonicity at all `k ≥ 1`, and uses at most
`250000 * holderStepFactor ρ S_ε * Q_ρ(μ^*, ε) + 10 * S_ε + 2 * log₂(4 μ₀ / μ^*) + 1`
first-order oracle evaluations. -/
theorem ablw_anytime_complexity_explicit {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μStar : ℝ} (hqg : HasQuadraticGrowthOn X f xbar₀ μStar) {μ₀ : ℝ} (hμ₀ : μStar ≤ μ₀)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let st := ablw X f f' xbar₀ μ₀ m
    let S_ε := blwStopIter μ₀ (st 0).delta μStar ε
    S_ε ≤ Int.toNat ⌈Real.logb (4 / 3) (8 * ‖f' xbar₀‖ ^ 2 / (μStar * ε))⌉ ∧
      f (st S_ε).xbar - optVal X f ≤ ε ∧
      (∀ k ≥ 1, Metric.infDist (st k).xbar (optSet X f) ≤
        Metric.infDist (st (k - 1)).xbar (optSet X f)) ∧
      ((st S_ε).cumOracleCalls : ℝ) ≤
        ablwUniversalConst * holderStepFactor ρ S_ε * holderComplexityScale ρ Mρ μStar ε +
          10 * (S_ε : ℝ) + 2 * Real.logb 2 (4 * μ₀ / μStar) + 1 := by
  have hμStar : 0 < μStar := (hasQuadraticGrowthOn_iff.mp hqg).1
  have hμ₀_pos : 0 < μ₀ := hμStar.trans_le hμ₀
  have hqg_traj : ∀ j ≤ blwStopIter μ₀ (ablw X f f' xbar₀ μ₀ m 0).delta μStar ε,
      HasPointwiseQG X f μStar (ablw X f f' xbar₀ μ₀ m j).xbar := fun j _ ↦
    (hasQuadraticGrowthOn_iff.mp hqg).2 _
      (ablw_growth_free_all hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm j).2.2.2.2
  exact ablw_complexity_of_pointwiseQG hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hμStar hm hε
    hqg_traj

/-- **Anytime optimal complexity of `A-BLW` (existential universal constant)**: there exists a
universal constant `C : ℝ` (independent of `(E, X, f, f', xbar₀, ρ, Mρ, μStar, μ₀, m, ε)`)
bounding the cumulative first-order oracle complexity of `A-BLW` under `IsHolderSmoothOn` and
`HasQuadraticGrowthOn`. -/
theorem ablw_anytime_complexity :
    ∃ C : ℝ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ},
      IsClosed X → Convex ℝ X → (optSet X f).Nonempty → IsHolderSmoothOn ρ Mρ f X →
      (∀ x ∈ X, f' x ∈ Optimization.hilbertSubdiff f x) →
      ∀ {xbar₀ : E}, xbar₀ ∈ X →
      ∀ {μStar : ℝ}, HasQuadraticGrowthOn X f xbar₀ μStar → ∀ {μ₀ : ℝ}, μStar ≤ μ₀ →
      ∀ {m : ℕ}, 1 ≤ m → ∀ {ε : ℝ}, 0 < ε →
      let st := ablw X f f' xbar₀ μ₀ m
      let S_ε := blwStopIter μ₀ (st 0).delta μStar ε
      S_ε ≤ Int.toNat ⌈Real.logb (4 / 3) (8 * ‖f' xbar₀‖ ^ 2 / (μStar * ε))⌉ ∧
        f (st S_ε).xbar - optVal X f ≤ ε ∧
        (∀ k ≥ 1, Metric.infDist (st k).xbar (optSet X f) ≤
          Metric.infDist (st (k - 1)).xbar (optSet X f)) ∧
        ((st S_ε).cumOracleCalls : ℝ) ≤
          C * holderStepFactor ρ S_ε * holderComplexityScale ρ Mρ μStar ε +
            10 * (S_ε : ℝ) + 2 * Real.logb 2 (4 * μ₀ / μStar) + 1 := by
  refine ⟨ablwUniversalConst, ?_⟩
  intro E _ _ _ X f f' ρ Mρ hX_closed hX_conv hXstar hSmooth hf' xbar₀ hxbar₀ μStar hqg μ₀
    hμ₀ m hm ε hε
  exact ablw_anytime_complexity_explicit hX_closed hX_conv hXstar
    (hSmooth.isHolderSmoothOracleOn hf') hxbar₀ hqg hμ₀ hm hε

end OuterAlgorithm

end Papers.arxiv_2607_11878
