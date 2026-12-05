module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Definitions, Decay Exponents, Operators, and Dyadic Quantities for Binomial Phases

This module sets up the core definitions and algebraic identities for the $(2+1)$-dimensional
oscillatory integral operators with homogeneous binomial phase
\[
  \Phi(x, y, t) = x^{k - k_P} t^{k_P} + y^{k - k_Q} t^{k_Q},
  \qquad k \ge 3,\quad 1 \le k_P < k_Q < k,
\]
studied in Cho--Lee--Yang (`arXiv:2608.08683`).

## Main declarations

* `Papers.arxiv_2608_08683.rho1`, `Papers.arxiv_2608_08683.rho2`,
  `Papers.arxiv_2608_08683.rho3`, `Papers.arxiv_2608_08683.rhoStar`: candidate decay exponents
  $\rho_1, \rho_2, \rho_3$ and sharp decay exponent $\rho_* = \min\{\rho_1, \rho_2, \rho_3\}$.
* `Papers.arxiv_2608_08683.IsBorderlineA`, `Papers.arxiv_2608_08683.IsBorderlineB`,
  `Papers.arxiv_2608_08683.gammaExp`: critical parameter configurations and logarithmic
  exponent $\gamma \in \{0, 1\}$.
* `Papers.arxiv_2608_08683.thetaExp`, `Papers.arxiv_2608_08683.betaExp`: auxiliary summation
  exponents governing Region II and Region III of the dyadic triple sum.
* `Papers.arxiv_2608_08683.binomialPhase`, `Papers.arxiv_2608_08683.binomialOscIntegral`,
  `Papers.arxiv_2608_08683.binomialOscOp`: homogeneous binomial phase, pointwise integral, and
  bundled continuous linear operator $T_\lambda \colon L^2(\mathbb{R}) \to L^2(\mathbb{R}^2)$.
* `Papers.arxiv_2608_08683.dyadicA`, `Papers.arxiv_2608_08683.dyadicB`,
  `Papers.arxiv_2608_08683.dyadicC`, `Papers.arxiv_2608_08683.dyadicMin`,
  `Papers.arxiv_2608_08683.tripleSum`: dyadic size/oscillatory bounds $A_{\ell,m,n},
  B_{\ell,m,n}, C_{\ell,m,n}$, triple sum $S(\lambda)$, and logarithmic comparison equivalences.

## Source correspondence

* `L2-estimate.tex`:
  * `\label{eq:intro_phase}`, `\label{eq:intro_operator}` (lines 199--222):
    `binomialPhase`, `binomialOscIntegral`, `binomialOscOp`.
  * `\label{def:rho}`, `\label{eq:intro_parameters}`, `\label{eq:rho_star}`,
    `\label{eq:borderlineA}`, `\label{eq:borderlineB}` (lines 236--267):
    `rho1`, `rho2`, `rho3`, `rhoStar`, `IsBorderlineA`, `IsBorderlineB`.
  * `\label{eq:gamma_def}` (lines 286--293): `gammaExp`.
  * `\label{eq:defA}`--`\label{eq:defC}`, `\label{eq:triplesum_def}`, and Section 3 comparison
    equivalences (lines 771--795, 819--838):
    `dyadicA`, `dyadicB`, `dyadicC`, `dyadicMin`, `tripleSum`,
    `dyadicA_le_dyadicB_iff`, `dyadicA_le_dyadicC_iff`, `dyadicB_le_dyadicC_iff`.
  * `\label{eq:theta_def}`, `\label{eq:beta}` (lines 1513--1569): `thetaExp`, `betaExp`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_08683

/-! ### Decay Exponents and Critical Parameter Configurations -/

section Exponents

/-- First candidate decay exponent $\rho_1 = \frac{1}{2(k - k_P)} + \frac{1}{2(k - k_Q)}$. -/
def rho1 (k kP kQ : ℕ) : ℝ :=
  1 / (2 * ((k : ℝ) - kP)) + 1 / (2 * ((k : ℝ) - kQ))

lemma rho1_def (k kP kQ : ℕ) :
    rho1 k kP kQ = 1 / (2 * ((k : ℝ) - kP)) + 1 / (2 * ((k : ℝ) - kQ)) := by
  rw [rho1]

/-- Second candidate decay exponent
$\rho_2 = \frac{1}{2(k - k_P)} + \frac{1}{2k_Q}\bigl(1 - \frac{k_P}{k - k_P}\bigr)$. -/
def rho2 (k kP kQ : ℕ) : ℝ :=
  1 / (2 * ((k : ℝ) - kP)) + (1 / (2 * (kQ : ℝ))) * (1 - (kP : ℝ) / ((k : ℝ) - kP))

lemma rho2_def (k kP kQ : ℕ) :
    rho2 k kP kQ =
      1 / (2 * ((k : ℝ) - kP)) + (1 / (2 * (kQ : ℝ))) * (1 - (kP : ℝ) / ((k : ℝ) - kP)) := by
  rw [rho2]

/-- Third candidate decay exponent $\rho_3 = \frac{1}{2k_P}$. -/
def rho3 (kP : ℕ) : ℝ :=
  1 / (2 * (kP : ℝ))

lemma rho3_def (kP : ℕ) : rho3 kP = 1 / (2 * (kP : ℝ)) := by
  rw [rho3]

/-- Sharp decay exponent $\rho_* = \min\{\rho_1, \rho_2, \rho_3\}$. -/
def rhoStar (k kP kQ : ℕ) : ℝ :=
  min (rho1 k kP kQ) (min (rho2 k kP kQ) (rho3 kP))

lemma rhoStar_def (k kP kQ : ℕ) :
    rhoStar k kP kQ = min (rho1 k kP kQ) (min (rho2 k kP kQ) (rho3 kP)) := by
  rw [rhoStar]

/-- First critical parameter configuration $1 = \frac{k_P}{k - k_P} + \frac{k_Q}{k - k_Q}$. -/
def IsBorderlineA (k kP kQ : ℕ) : Prop :=
  (1 : ℝ) = (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ)

@[simp]
lemma isBorderlineA_iff (k kP kQ : ℕ) :
    IsBorderlineA k kP kQ ↔
      (1 : ℝ) = (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) := by
  rw [IsBorderlineA]

/-- Second critical parameter configuration $k = 2 k_P$. -/
def IsBorderlineB (k kP : ℕ) : Prop :=
  k = 2 * kP

@[simp]
lemma isBorderlineB_iff (k kP : ℕ) : IsBorderlineB k kP ↔ k = 2 * kP := by
  rw [IsBorderlineB]

/-- Logarithmic exponent $\gamma \in \{0, 1\}$ in the upper bound of the main theorem. -/
def gammaExp (k kP kQ : ℕ) : ℕ := by
  classical
  exact if k = 2 * kP then 1
    else if rhoStar k kP kQ = rho1 k kP kQ ∧ IsBorderlineA k kP kQ then 1
    else 0

lemma gammaExp_eq_one_iff (k kP kQ : ℕ) :
    gammaExp k kP kQ = 1 ↔
      k = 2 * kP ∨ (rhoStar k kP kQ = rho1 k kP kQ ∧ IsBorderlineA k kP kQ) := by
  classical
  rw [gammaExp]
  split_ifs with h1 h2 <;> simp_all

lemma gammaExp_eq_zero_iff (k kP kQ : ℕ) :
    gammaExp k kP kQ = 0 ↔
      k ≠ 2 * kP ∧ ¬ (rhoStar k kP kQ = rho1 k kP kQ ∧ IsBorderlineA k kP kQ) := by
  classical
  rw [gammaExp]
  split_ifs with h1 h2 <;> simp_all

/-- Auxiliary $m$-summation exponent
$\theta = \frac{1}{2} - \frac{(k - 2k_P)(k - k_Q)}{2k_Q(k - k_P)}$ in Regions II and III. -/
def thetaExp (k kP kQ : ℕ) : ℝ :=
  1 / 2 - ((k : ℝ) - 2 * kP) * ((k : ℝ) - kQ) / (2 * (kQ : ℝ) * ((k : ℝ) - kP))

lemma thetaExp_def (k kP kQ : ℕ) :
    thetaExp k kP kQ =
      1 / 2 - ((k : ℝ) - 2 * kP) * ((k : ℝ) - kQ) / (2 * (kQ : ℝ) * ((k : ℝ) - kP)) := by
  rw [thetaExp]

/-- Auxiliary $n$-summation exponent $\beta = \frac{k_Q - 1}{2} - \frac{k_Q - k_P}{2(k - k_P)}$
in Regions II and III. -/
def betaExp (k kP kQ : ℕ) : ℝ :=
  ((kQ : ℝ) - 1) / 2 - ((kQ : ℝ) - kP) / (2 * ((k : ℝ) - kP))

lemma betaExp_def (k kP kQ : ℕ) :
    betaExp k kP kQ =
      ((kQ : ℝ) - 1) / 2 - ((kQ : ℝ) - kP) / (2 * ((k : ℝ) - kP)) := by
  rw [betaExp]

lemma rho2_eq (k kP kQ : ℕ) (hPQ : kP < kQ) (hQk : kQ < k) :
    rho2 k kP kQ = ((kQ : ℝ) + k - 2 * kP) / (2 * (kQ : ℝ) * ((k : ℝ) - kP)) := by
  have hkP : (0 : ℝ) < (k : ℝ) - kP := by
    have : kP < k := hPQ.trans hQk
    exact sub_pos.mpr (by exact_mod_cast this)
  have hkQ : (0 : ℝ) < kQ := by
    have : 0 < kQ := Nat.zero_lt_of_lt hPQ
    exact_mod_cast this
  rw [rho2_def]
  field_simp
  ring

lemma rho1_pos {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) : 0 < rho1 k kP kQ := by
  have hkP : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  rw [rho1_def]
  positivity

lemma rho3_pos {kP : ℕ} (hkP : 1 ≤ kP) : 0 < rho3 kP := by
  have h0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  rw [rho3_def]
  positivity

lemma rho1_sub_rho2 (k kP kQ : ℕ) (hPQ : kP < kQ) (hQk : kQ < k) :
    rho1 k kP kQ - rho2 k kP kQ =
      (1 / (2 * (kQ : ℝ))) *
        ((kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1) := by
  have hkP : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  rw [rho1_def, rho2_eq k kP kQ hPQ hQk]
  field_simp
  ring

lemma rho2_sub_rho3 (k kP kQ : ℕ) (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) :
    rho2 k kP kQ - rho3 kP =
      ((k : ℝ) - 2 * kP) * ((kP : ℝ) - kQ) /
        (2 * (kP : ℝ) * (kQ : ℝ) * ((k : ℝ) - kP)) := by
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hksub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  rw [rho2_eq k kP kQ hPQ hQk, rho3_def]
  field_simp
  ring

lemma rho2_pos {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    0 < rho2 k kP kQ := by
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hksub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hnum : (0 : ℝ) < (kQ : ℝ) + k - 2 * kP := by
    have h1 : (kP : ℝ) < kQ := by exact_mod_cast hPQ
    have h2 : (kQ : ℝ) < k := by exact_mod_cast hQk
    linarith
  rw [rho2_eq k kP kQ hPQ hQk]
  positivity

lemma rhoStar_pos {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) :
    0 < rhoStar k kP kQ := by
  rw [rhoStar_def]
  exact lt_min (rho1_pos hPQ hQk) (lt_min (rho2_pos hPQ hQk) (rho3_pos hkP))

lemma rhoStar_le_rho1 (k kP kQ : ℕ) : rhoStar k kP kQ ≤ rho1 k kP kQ := by
  rw [rhoStar_def]; exact min_le_left _ _

lemma rhoStar_le_rho2 (k kP kQ : ℕ) : rhoStar k kP kQ ≤ rho2 k kP kQ := by
  rw [rhoStar_def]; exact (min_le_right _ _).trans (min_le_left _ _)

lemma rhoStar_le_rho3 (k kP kQ : ℕ) : rhoStar k kP kQ ≤ rho3 kP := by
  rw [rhoStar_def]; exact (min_le_right _ _).trans (min_le_right _ _)

lemma thetaExp_eq_borderline (k kP kQ : ℕ) (hPQ : kP < kQ) (hQk : kQ < k) :
    2 * (kQ : ℝ) / ((k : ℝ) - kQ) * thetaExp k kP kQ =
      (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1 := by
  have hkP : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  rw [thetaExp_def]
  field_simp
  ring

lemma thetaExp_eq_zero_iff {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    thetaExp k kP kQ = 0 ↔ IsBorderlineA k kP kQ := by
  have hkQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hfac : (2 * (kQ : ℝ) / ((k : ℝ) - kQ)) ≠ 0 := by positivity
  have hid := thetaExp_eq_borderline k kP kQ hPQ hQk
  rw [isBorderlineA_iff]
  constructor
  · intro h0
    rw [h0, mul_zero] at hid
    linarith
  · intro hA
    have hm : 2 * (kQ : ℝ) / ((k : ℝ) - kQ) * thetaExp k kP kQ = 0 := by
      rw [hid, ← hA, sub_self]
    exact (mul_eq_zero.mp hm).resolve_left hfac

lemma rho1_eq_rho2_iff {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    rho1 k kP kQ = rho2 k kP kQ ↔ IsBorderlineA k kP kQ := by
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hfac : (1 / (2 * (kQ : ℝ))) ≠ 0 := by positivity
  have hid := rho1_sub_rho2 k kP kQ hPQ hQk
  rw [isBorderlineA_iff]
  constructor
  · intro h
    have h0 : (1 / (2 * (kQ : ℝ))) *
        ((kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1) = 0 := by
      rw [← hid, h, sub_self]
    have h1 := (mul_eq_zero.mp h0).resolve_left hfac
    linarith
  · intro hA
    have h0 : rho1 k kP kQ - rho2 k kP kQ = 0 := by
      rw [hid, ← hA, sub_self, mul_zero]
    linarith

lemma rho1_lt_rho2_iff_theta_neg {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    rho1 k kP kQ < rho2 k kP kQ ↔ thetaExp k kP kQ < 0 := by
  have hkQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have h1 := rho1_sub_rho2 k kP kQ hPQ hQk
  have h2 := thetaExp_eq_borderline k kP kQ hPQ hQk
  have hpos1 : (0 : ℝ) < 1 / (2 * (kQ : ℝ)) := by positivity
  have hpos2 : (0 : ℝ) < 2 * (kQ : ℝ) / ((k : ℝ) - kQ) := by positivity
  rw [← sub_lt_zero, h1]
  constructor
  · intro h
    have hbr := neg_of_mul_neg_right h hpos1.le
    rw [← h2] at hbr
    exact neg_of_mul_neg_right hbr hpos2.le
  · intro ht
    have hbr : (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1 < 0 := by
      rw [← h2]
      exact mul_neg_of_pos_of_neg hpos2 ht
    exact mul_neg_of_pos_of_neg hpos1 hbr

lemma rho2_lt_rho1_iff_theta_pos {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    rho2 k kP kQ < rho1 k kP kQ ↔ 0 < thetaExp k kP kQ := by
  have hkQ : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have h1 := rho1_sub_rho2 k kP kQ hPQ hQk
  have h2 := thetaExp_eq_borderline k kP kQ hPQ hQk
  have hpos1 : (0 : ℝ) < 1 / (2 * (kQ : ℝ)) := by positivity
  have hpos2 : (0 : ℝ) < 2 * (kQ : ℝ) / ((k : ℝ) - kQ) := by positivity
  constructor
  · intro h
    have hsub : 0 < rho1 k kP kQ - rho2 k kP kQ := sub_pos.mpr h
    rw [h1] at hsub
    have hpos_br : 0 < (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1 :=
      pos_of_mul_pos_right hsub hpos1.le
    rw [← h2] at hpos_br
    exact pos_of_mul_pos_right hpos_br hpos2.le
  · intro ht
    have hpos_br : 0 < (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1 := by
      rw [← h2]
      exact mul_pos hpos2 ht
    have hsub : 0 < rho1 k kP kQ - rho2 k kP kQ := by
      rw [h1]
      exact mul_pos hpos1 hpos_br
    exact sub_pos.mp hsub

lemma betaExp_pos {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k) :
    0 < betaExp k kP kQ := by
  have h1 : (2 : ℝ) ≤ kQ := by exact_mod_cast Nat.succ_le_of_lt (hkP.trans_lt hPQ)
  have hksub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_lt : (kQ : ℝ) - kP < (k : ℝ) - kP := by
    have : (kQ : ℝ) < k := by exact_mod_cast hQk
    linarith
  have hfrac : ((kQ : ℝ) - kP) / ((k : ℝ) - kP) < 1 := (div_lt_one hksub).mpr hkQ_lt
  have hfrac2 : ((kQ : ℝ) - kP) / (2 * ((k : ℝ) - kP)) < 1 / 2 := by
    rw [mul_comm (2 : ℝ), ← div_div]
    linarith
  rw [betaExp_def]
  linarith

lemma not_isBorderlineA_of_le_two_mul {k kP kQ : ℕ} (hPQ : kP < kQ)
    (hQk : kQ < k) (hle : k ≤ 2 * kP) : ¬ IsBorderlineA k kP kQ := by
  have hkP0 : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ0 : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ_pos : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have h1 : (1 : ℝ) ≤ (kP : ℝ) / ((k : ℝ) - kP) := by
    rw [le_div_iff₀ hkP0, one_mul]
    have : (k : ℝ) ≤ 2 * kP := by exact_mod_cast hle
    linarith
  have h2 : (0 : ℝ) < (kQ : ℝ) / ((k : ℝ) - kQ) := div_pos hkQ_pos hkQ0
  rw [isBorderlineA_iff]
  linarith

lemma rhoStar_eq_rho3_of_le_two_mul {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ)
    (hQk : kQ < k) (hle : k ≤ 2 * kP) : rhoStar k kP kQ = rho3 kP := by
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hksub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hle_r : (k : ℝ) ≤ 2 * kP := by exact_mod_cast hle
  have hPQ_r : (kP : ℝ) < kQ := by exact_mod_cast hPQ
  have h23 : rho3 kP ≤ rho2 k kP kQ := by
    have hdiff := rho2_sub_rho3 k kP kQ hkP hPQ hQk
    have hnum : 0 ≤ ((k : ℝ) - 2 * kP) * ((kP : ℝ) - kQ) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle_r) (sub_nonpos.mpr hPQ_r.le)
    have hden : (0 : ℝ) < 2 * (kP : ℝ) * (kQ : ℝ) * ((k : ℝ) - kP) := by positivity
    linarith [div_nonneg hnum hden.le]
  have h21 : rho2 k kP kQ < rho1 k kP kQ := by
    have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
    have h1' : (1 : ℝ) ≤ (kP : ℝ) / ((k : ℝ) - kP) :=
      (le_div_iff₀ hksub).mpr (by linarith)
    have h2' : (0 : ℝ) < (kQ : ℝ) / ((k : ℝ) - kQ) := div_pos hkQ0 hkQ_sub
    have hdiff := rho1_sub_rho2 k kP kQ hPQ hQk
    have hpos_r : (0 : ℝ) < 1 / (2 * (kQ : ℝ)) := by positivity
    have hpos_br : 0 < (kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1 := by
      linarith
    linarith [mul_pos hpos_r hpos_br]
  rw [rhoStar_def, min_eq_right h23, min_eq_right (h23.trans h21.le)]

lemma rhoStar_eq_min_of_gt_two_mul {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ)
    (hQk : kQ < k) (hgt : 2 * kP < k) :
    rhoStar k kP kQ = min (rho1 k kP kQ) (rho2 k kP kQ) := by
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hksub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hgt_r : (2 * kP : ℝ) < k := by exact_mod_cast hgt
  have hPQ_r : (kP : ℝ) < kQ := by exact_mod_cast hPQ
  have h23 : rho2 k kP kQ < rho3 kP := by
    have hdiff := rho2_sub_rho3 k kP kQ hkP hPQ hQk
    have hnum : ((k : ℝ) - 2 * kP) * ((kP : ℝ) - kQ) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hgt_r) (sub_neg.mpr hPQ_r)
    have hden : (0 : ℝ) < 2 * (kP : ℝ) * (kQ : ℝ) * ((k : ℝ) - kP) := by positivity
    linarith [div_neg_of_neg_of_pos hnum hden]
  rw [rhoStar_def, min_eq_left h23.le]

lemma gammaExp_eq_one_of_eq_two_mul {k kP kQ : ℕ} (h : k = 2 * kP) :
    gammaExp k kP kQ = 1 :=
  (gammaExp_eq_one_iff k kP kQ).mpr (Or.inl h)

lemma gammaExp_eq_one_of_borderlineA {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ)
    (hQk : kQ < k) (hA : IsBorderlineA k kP kQ) :
    gammaExp k kP kQ = 1 := by
  have hgt : 2 * kP < k := by
    by_contra hle
    exact not_isBorderlineA_of_le_two_mul hPQ hQk (Nat.le_of_not_lt hle) hA
  have hr12 : rho1 k kP kQ = rho2 k kP kQ := (rho1_eq_rho2_iff hPQ hQk).mpr hA
  have hrStar : rhoStar k kP kQ = rho1 k kP kQ := by
    rw [rhoStar_eq_min_of_gt_two_mul hkP hPQ hQk hgt, hr12, min_self]
  exact (gammaExp_eq_one_iff k kP kQ).mpr (Or.inr ⟨hrStar, hA⟩)

lemma gammaExp_le_one (k kP kQ : ℕ) : gammaExp k kP kQ ≤ 1 := by
  classical
  rw [gammaExp]
  split_ifs <;> norm_num

lemma gammaExp_eq_zero_of_ne {k kP kQ : ℕ} (hne : k ≠ 2 * kP)
    (hnA : ¬ (rhoStar k kP kQ = rho1 k kP kQ ∧ IsBorderlineA k kP kQ)) :
    gammaExp k kP kQ = 0 :=
  (gammaExp_eq_zero_iff k kP kQ).mpr ⟨hne, hnA⟩

lemma rhoStar_cubic_3_1_2 : rhoStar 3 1 2 = 3 / 8 ∧ gammaExp 3 1 2 = 0 := by
  have h1 : rho1 3 1 2 = 3 / 4 := by rw [rho1_def]; norm_num
  have h2 : rho2 3 1 2 = 3 / 8 := by rw [rho2_def]; norm_num
  have h3 : rho3 1 = 1 / 2 := by rw [rho3_def]; norm_num
  have hs : rhoStar 3 1 2 = 3 / 8 := by
    rw [rhoStar_def, h1, h2, h3]
    norm_num
  refine ⟨hs, gammaExp_eq_zero_of_ne (by norm_num) ?_⟩
  intro ⟨h, _⟩
  rw [hs, h1] at h
  norm_num at h

end Exponents

/-! ### Homogeneous Binomial Phase and Oscillatory Integral Operator -/

section Operator

/-- Homogeneous binomial phase $\Phi(x, y, t) = x^{k - k_P} t^{k_P} + y^{k - k_Q} t^{k_Q}$. -/
def binomialPhase (k kP kQ : ℕ) (x y t : ℝ) : ℝ :=
  x ^ (k - kP) * t ^ kP + y ^ (k - kQ) * t ^ kQ

lemma binomialPhase_def (k kP kQ : ℕ) (x y t : ℝ) :
    binomialPhase k kP kQ x y t = x ^ (k - kP) * t ^ kP + y ^ (k - kQ) * t ^ kQ := by
  rw [binomialPhase]

lemma continuous_binomialPhase (k kP kQ : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ binomialPhase k kP kQ p.1.1 p.1.2 p.2) := by
  simp only [binomialPhase_def]
  exact ((continuous_fst.fst.pow (k - kP)).mul (continuous_snd.pow kP)).add
    ((continuous_fst.snd.pow (k - kQ)).mul (continuous_snd.pow kQ))

lemma contDiff_binomialPhase_xy (k kP kQ : ℕ) (y : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ binomialPhase k kP kQ p.1 y p.2) := by
  have h : (fun p : ℝ × ℝ ↦ binomialPhase k kP kQ p.1 y p.2) =
      fun p : ℝ × ℝ ↦ p.1 ^ (k - kP) * p.2 ^ kP + y ^ (k - kQ) * p.2 ^ kQ := by
    ext p; exact binomialPhase_def k kP kQ p.1 y p.2
  rw [h]
  exact (((contDiff_fst.pow (k - kP)).mul (contDiff_snd.pow kP)).add
    (contDiff_const.mul (contDiff_snd.pow kQ))).of_le le_top

lemma contDiff_binomialPhase_yx (k kP kQ : ℕ) (x : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ binomialPhase k kP kQ x p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ binomialPhase k kP kQ x p.1 p.2) =
      fun p : ℝ × ℝ ↦ x ^ (k - kP) * p.2 ^ kP + p.1 ^ (k - kQ) * p.2 ^ kQ := by
    ext p; exact binomialPhase_def k kP kQ x p.1 p.2
  rw [h]
  exact ((contDiff_const.mul (contDiff_snd.pow kP)).add
    ((contDiff_fst.pow (k - kQ)).mul (contDiff_snd.pow kQ))).of_le le_top

/-- Pointwise $(2+1)$-dimensional oscillatory integral
$(T_\lambda f)(x, y) = \int_{\mathbb{R}} e^{i \lambda \Phi(x, y, t)} a(x, y, t)
f(t)\,\mathrm{d}t$. -/
def binomialOscIntegral (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (((lam * binomialPhase k kP kQ x y t : ℝ) : ℂ) * Complex.I) *
    a (x, y, t) * f t

lemma binomialOscIntegral_def (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (f : ℝ → ℂ) (x y : ℝ) :
    binomialOscIntegral k kP kQ a lam f x y =
      ∫ t : ℝ, Complex.exp (((lam * binomialPhase k kP kQ x y t : ℝ) : ℂ) * Complex.I) *
        a (x, y, t) * f t := by
  rw [binomialOscIntegral]

private def binomialKernel (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (q : (ℝ × ℝ) × ℝ) : ℂ :=
  Complex.exp (((lam * binomialPhase k kP kQ q.1.1 q.1.2 q.2 : ℝ) : ℂ) * Complex.I) *
    a (q.1.1, q.1.2, q.2)

private lemma continuous_binomialKernel (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (ha : Continuous a) :
    Continuous (binomialKernel k kP kQ a lam) := by
  refine Continuous.mul ?_ (ha.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_snd)))
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_binomialPhase k kP kQ))).mul
      continuous_const)

private lemma hasCompactSupport_binomialKernel (k kP kQ : ℕ) {a : ℝ × ℝ × ℝ → ℂ} (lam : ℝ)
    (hsupp : HasCompactSupport a) :
    HasCompactSupport (binomialKernel k kP kQ a lam) := by
  let e : (ℝ × ℝ) × ℝ ≃ₜ ℝ × ℝ × ℝ := Homeomorph.prodAssoc ℝ ℝ ℝ
  have h1 : HasCompactSupport (fun q : (ℝ × ℝ) × ℝ ↦ a (q.1.1, q.1.2, q.2)) :=
    hsupp.comp_homeomorph e
  exact h1.mul_left

private def binomialKernelLp (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha : Continuous a) (hsupp : HasCompactSupport a) :
    Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) :=
  ((continuous_binomialKernel k kP kQ lam ha).memLp_of_hasCompactSupport
    (hasCompactSupport_binomialKernel k kP kQ lam hsupp)).toLp (binomialKernel k kP kQ a lam)

private lemma coeFn_binomialKernelLp (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha : Continuous a) (hsupp : HasCompactSupport a) :
    (binomialKernelLp k kP kQ a lam ha hsupp : (ℝ × ℝ) × ℝ → ℂ) =ᵐ[volume.prod volume]
      binomialKernel k kP kQ a lam :=
  MemLp.coeFn_toLp _

/-- Bundled continuous linear operator
$T_\lambda \colon L^2(\mathbb{R}; \mathbb{C}) \to L^2(\mathbb{R}^2; \mathbb{C})$ defined by
$(T_\lambda f)(x, y) = \int_{\mathbb{R}} e^{i \lambda \Phi(x, y, t)} a(x, y, t) f(t)\,\mathrm{d}t$
for continuous compactly supported $a$. -/
def binomialOscOp (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha : Continuous a) (hsupp : HasCompactSupport a) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  hilbertSchmidtIntegralCLM (binomialKernelLp k kP kQ a lam ha hsupp)

@[simp]
lemma binomialOscOp_proof_irrel (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha₁ ha₂ : Continuous a) (hsupp₁ hsupp₂ : HasCompactSupport a) :
    binomialOscOp k kP kQ a lam ha₁ hsupp₁ = binomialOscOp k kP kQ a lam ha₂ hsupp₂ :=
  rfl

/-- Almost-everywhere pointwise action of `binomialOscOp`. -/
theorem coeFn_binomialOscOp (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha : Continuous a) (hsupp : HasCompactSupport a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (binomialOscOp k kP kQ a lam ha hsupp f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ binomialOscIntegral k kP kQ a lam f p.1 p.2 := by
  have hK := coeFn_binomialKernelLp k kP kQ a lam ha hsupp
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (binomialKernelLp k kP kQ a lam ha hsupp) f,
    Measure.ae_ae_of_ae_prod hK] with p hp hKp
  dsimp only [binomialOscOp]
  rw [hp, binomialOscIntegral_def]
  refine integral_congr_ae (hKp.mono fun t ht ↦ ?_)
  dsimp only
  rw [ht, binomialKernel]

/-- Operator norm bound by the $L^2(\mathbb{R}^3)$ norm of the amplitude $a$. -/
theorem norm_binomialOscOp_le_eLpNorm (k kP kQ : ℕ) (a : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha : Continuous a) (hsupp : HasCompactSupport a) :
    ‖binomialOscOp k kP kQ a lam ha hsupp‖ ≤
      (eLpNorm (fun q : (ℝ × ℝ) × ℝ ↦ a (q.1.1, q.1.2, q.2)) 2
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ))).toReal := by
  have hle := norm_hilbertSchmidtIntegralCLM_apply_le (binomialKernelLp k kP kQ a lam ha hsupp)
  have hnorm_eq :
      ‖binomialKernelLp k kP kQ a lam ha hsupp‖ =
        (eLpNorm (fun q : (ℝ × ℝ) × ℝ ↦ a (q.1.1, q.1.2, q.2)) 2
          ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ))).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine (eLpNorm_congr_ae (coeFn_binomialKernelLp k kP kQ a lam ha hsupp)).trans ?_
    have hmeas : AEStronglyMeasurable (binomialKernel k kP kQ a lam) (volume.prod volume) :=
      (continuous_binomialKernel k kP kQ lam ha).aestronglyMeasurable
    refine eLpNorm_congr_norm_ae hmeas ?_ (.of_forall fun q ↦ ?_)
    · exact (ha.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
    · simp only [binomialKernel, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hle.trans_eq hnorm_eq

/-- Zero amplitude gives the zero operator. -/
theorem binomialOscOp_zero_amp (k kP kQ : ℕ) (lam : ℝ) :
    binomialOscOp k kP kQ 0 lam continuous_zero HasCompactSupport.zero = 0 := by
  have hK0 : binomialKernelLp k kP kQ 0 lam continuous_zero HasCompactSupport.zero = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_binomialKernelLp k kP kQ 0 lam continuous_zero HasCompactSupport.zero,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume.prod volume)] with q hq hz
    rw [hq, hz]
    simp [binomialKernel]
  dsimp only [binomialOscOp]
  rw [hK0, map_zero]

/-- Additivity of `binomialOscOp` in the amplitude. -/
theorem binomialOscOp_add_amp (k kP kQ : ℕ) (a₁ a₂ : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha₁ : Continuous a₁) (hs₁ : HasCompactSupport a₁)
    (ha₂ : Continuous a₂) (hs₂ : HasCompactSupport a₂) :
    binomialOscOp k kP kQ (a₁ + a₂) lam (ha₁.add ha₂) (hs₁.add hs₂) =
      binomialOscOp k kP kQ a₁ lam ha₁ hs₁ + binomialOscOp k kP kQ a₂ lam ha₂ hs₂ := by
  have hK : binomialKernelLp k kP kQ (a₁ + a₂) lam (ha₁.add ha₂) (hs₁.add hs₂) =
      binomialKernelLp k kP kQ a₁ lam ha₁ hs₁ + binomialKernelLp k kP kQ a₂ lam ha₂ hs₂ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_binomialKernelLp k kP kQ (a₁ + a₂) lam (ha₁.add ha₂) (hs₁.add hs₂),
      Lp.coeFn_add (binomialKernelLp k kP kQ a₁ lam ha₁ hs₁)
        (binomialKernelLp k kP kQ a₂ lam ha₂ hs₂),
      coeFn_binomialKernelLp k kP kQ a₁ lam ha₁ hs₁,
      coeFn_binomialKernelLp k kP kQ a₂ lam ha₂ hs₂] with q hq hadd h1 h2
    rw [hq, hadd, Pi.add_apply, h1, h2]
    simp only [binomialKernel, Pi.add_apply]
    ring
  dsimp only [binomialOscOp]
  rw [hK, map_add]

/-- Finite-sum linearity of `binomialOscOp` in the amplitude. -/
theorem binomialOscOp_sum_amp {ι : Type*} (s : Finset ι) (k kP kQ : ℕ)
    (a : ι → ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha : ∀ i ∈ s, Continuous (a i)) (hs : ∀ i ∈ s, HasCompactSupport (a i)) :
    ∃ (hsum_c : Continuous (∑ i ∈ s, a i)) (hsum_s : HasCompactSupport (∑ i ∈ s, a i)),
      binomialOscOp k kP kQ (∑ i ∈ s, a i) lam hsum_c hsum_s =
        ∑ i ∈ s.attach, binomialOscOp k kP kQ (a i.1) lam (ha i.1 i.2) (hs i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuous_zero, by simpa using HasCompactSupport.zero, ?_⟩
    simp only [Finset.sum_empty, Finset.attach_empty, binomialOscOp_zero_amp]
  | @insert i s hi ih =>
    obtain ⟨hc_s, hs_s, heq_s⟩ := ih
      (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    have hc_ins : Continuous (∑ j ∈ insert i s, a j) := by
      rw [Finset.sum_insert hi]
      exact (ha i (Finset.mem_insert_self i s)).add hc_s
    have hs_ins : HasCompactSupport (∑ j ∈ insert i s, a j) := by
      rw [Finset.sum_insert hi]
      exact (hs i (Finset.mem_insert_self i s)).add hs_s
    refine ⟨hc_ins, hs_ins, ?_⟩
    have h1 := binomialOscOp_add_amp k kP kQ (a i) (∑ j ∈ s, a j) lam
      (ha i (Finset.mem_insert_self i s)) (hs i (Finset.mem_insert_self i s)) hc_s hs_s
    have hrhs : ∑ j ∈ (insert i s).attach,
        binomialOscOp k kP kQ (a j.1) lam (ha j.1 j.2) (hs j.1 j.2) =
        binomialOscOp k kP kQ (a i) lam
          (ha i (Finset.mem_insert_self i s)) (hs i (Finset.mem_insert_self i s)) +
        ∑ j ∈ s.attach, binomialOscOp k kP kQ (a j.1) lam
          (ha j.1 (Finset.mem_insert_of_mem j.2)) (hs j.1 (Finset.mem_insert_of_mem j.2)) := by
      rw [Finset.attach_insert, Finset.sum_insert (by simp [hi]),
        Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))]
    rw [hrhs]
    simp only [Finset.sum_insert hi] at hc_ins hs_ins ⊢
    exact (binomialOscOp_proof_irrel _ _ _ _ _ _ _ _ _).trans (h1.trans (by rw [heq_s]))

/-- Congruence of `binomialOscOp` under almost-everywhere equality of amplitudes on
$\mathbb{R}^3$. -/
theorem binomialOscOp_congr_amp (k kP kQ : ℕ) (a₁ a₂ : ℝ × ℝ × ℝ → ℂ) (lam : ℝ)
    (ha₁ : Continuous a₁) (hs₁ : HasCompactSupport a₁)
    (ha₂ : Continuous a₂) (hs₂ : HasCompactSupport a₂)
    (heq : ∀ x y t : ℝ, x ≠ 0 → y ≠ 0 → t ≠ 0 → a₁ (x, y, t) = a₂ (x, y, t)) :
    binomialOscOp k kP kQ a₁ lam ha₁ hs₁ = binomialOscOp k kP kQ a₂ lam ha₂ hs₂ := by
  have hae : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)),
      a₁ (q.1.1, q.1.2, q.2) = a₂ (q.1.1, q.1.2, q.2) := by
    have hx0 : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)),
        q.1.1 ≠ 0 := by
      have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]; simp
      have h2 : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h1
      exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h2
    have hy0 : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)),
        q.1.2 ≠ 0 := by
      have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
        rw [ae_iff]; simp
      have h2 : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h1
      exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h2
    have ht0 : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)),
        q.2 ≠ 0 := by
      have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        rw [ae_iff]; simp
      exact Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h1
    filter_upwards [hx0, hy0, ht0] with q hx hy ht
    exact heq q.1.1 q.1.2 q.2 hx hy ht
  have hK : binomialKernelLp k kP kQ a₁ lam ha₁ hs₁ =
      binomialKernelLp k kP kQ a₂ lam ha₂ hs₂ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_binomialKernelLp k kP kQ a₁ lam ha₁ hs₁,
      coeFn_binomialKernelLp k kP kQ a₂ lam ha₂ hs₂, hae] with q h1 h2 hq
    rw [h1, h2, binomialKernel, binomialKernel, hq]
  dsimp only [binomialOscOp]
  rw [hK]

end Operator

/-! ### Dyadic Quantities and Triple Sum -/

section DyadicQuantities

/-- Size bound $A_{\ell, m, n} = 2^{(\ell + m + n) / 2}$. -/
def dyadicA (ℓ m n : ℤ) : ℝ :=
  (2 : ℝ) ^ (((ℓ + m + n : ℤ) : ℝ) / 2)

lemma dyadicA_def (ℓ m n : ℤ) : dyadicA ℓ m n = (2 : ℝ) ^ (((ℓ + m + n : ℤ) : ℝ) / 2) := by
  rw [dyadicA]

lemma dyadicA_pos (ℓ m n : ℤ) : 0 < dyadicA ℓ m n := by
  rw [dyadicA_def]; positivity

/-- First oscillatory bound
$B_{\ell, m, n} = (\lambda 2^{(k - k_P - 1)\ell} 2^{(k_P - 1)n})^{-1/2} 2^{m / 2}$. -/
def dyadicB (k kP : ℕ) (lam : ℝ) (ℓ m n : ℤ) : ℝ :=
  (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
    (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2)

lemma dyadicB_def (k kP : ℕ) (lam : ℝ) (ℓ m n : ℤ) :
    dyadicB k kP lam ℓ m n =
      (lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ℓ) * (2 : ℝ) ^ (((kP : ℝ) - 1) * n)) ^
        (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  rw [dyadicB]

lemma dyadicB_pos (k kP : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    0 < dyadicB k kP lam ℓ m n := by
  rw [dyadicB_def]
  positivity

/-- Second oscillatory bound
$C_{\ell, m, n} = (\lambda 2^{(k - k_Q - 1)m} 2^{(k_Q - 1)n})^{-1/2} 2^{\ell / 2}$. -/
def dyadicC (k kQ : ℕ) (lam : ℝ) (ℓ m n : ℤ) : ℝ :=
  (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
    (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) / 2)

lemma dyadicC_def (k kQ : ℕ) (lam : ℝ) (ℓ m n : ℤ) :
    dyadicC k kQ lam ℓ m n =
      (lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * m) * (2 : ℝ) ^ (((kQ : ℝ) - 1) * n)) ^
        (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
  rw [dyadicC]

lemma dyadicC_pos (k kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    0 < dyadicC k kQ lam ℓ m n := by
  rw [dyadicC_def]
  positivity

/-- Combined dyadic bound $\min\{A_{\ell,m,n}, B_{\ell,m,n}, C_{\ell,m,n}\}$. -/
def dyadicMin (k kP kQ : ℕ) (lam : ℝ) (ℓ m n : ℤ) : ℝ :=
  min (dyadicA ℓ m n) (min (dyadicB k kP lam ℓ m n) (dyadicC k kQ lam ℓ m n))

lemma dyadicMin_def (k kP kQ : ℕ) (lam : ℝ) (ℓ m n : ℤ) :
    dyadicMin k kP kQ lam ℓ m n =
      min (dyadicA ℓ m n) (min (dyadicB k kP lam ℓ m n) (dyadicC k kQ lam ℓ m n)) := by
  rw [dyadicMin]

lemma dyadicMin_nonneg (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    0 ≤ dyadicMin k kP kQ lam ℓ m n := by
  rw [dyadicMin_def]
  exact le_min (dyadicA_pos ℓ m n).le
    (le_min (dyadicB_pos k kP hlam ℓ m n).le (dyadicC_pos k kQ hlam ℓ m n).le)

/-- Nonnegative triple sum $S(\lambda) = \sum_{\ell, m, n \le 0}
\min\{A_{\ell,m,n}, B_{\ell,m,n}, C_{\ell,m,n}\}$. -/
def tripleSum (k kP kQ : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
    dyadicMin k kP kQ lam p.1.1 p.2.1.1 p.2.2.1

lemma tripleSum_def (k kP kQ : ℕ) (lam : ℝ) :
    tripleSum k kP kQ lam =
      ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        dyadicMin k kP kQ lam p.1.1 p.2.1.1 p.2.2.1 := by
  rw [tripleSum]

lemma dyadicB_eq_rpow (k kP : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicB k kP lam ℓ m n =
      (2 : ℝ) ^ ((-Real.logb 2 lam + (m : ℝ) - ((k : ℝ) - kP - 1) * ℓ -
        ((kP : ℝ) - 1) * n) / 2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlam_eq : lam = (2 : ℝ) ^ (Real.logb 2 lam) := (Real.rpow_logb h2 (by norm_num) hlam).symm
  rw [dyadicB_def]
  conv_lhs =>
    lhs
    lhs
    lhs
    rw [hlam_eq]
  rw [← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add h2]
  congr 1
  ring

lemma dyadicC_eq_rpow (k kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicC k kQ lam ℓ m n =
      (2 : ℝ) ^ ((-Real.logb 2 lam + (ℓ : ℝ) - ((k : ℝ) - kQ - 1) * m -
        ((kQ : ℝ) - 1) * n) / 2) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlam_eq : lam = (2 : ℝ) ^ (Real.logb 2 lam) := (Real.rpow_logb h2 (by norm_num) hlam).symm
  rw [dyadicC_def]
  conv_lhs =>
    lhs
    lhs
    lhs
    rw [hlam_eq]
  rw [← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add h2]
  congr 1
  ring

/-- Algebraic characterization $A_{\ell,m,n} \le B_{\ell,m,n} \iff
(k - k_P)\ell + k_P n \le -\log_2 \lambda$. -/
lemma dyadicA_le_dyadicB_iff (k kP : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicA ℓ m n ≤ dyadicB k kP lam ℓ m n ↔
      ((k : ℝ) - kP) * ℓ + (kP : ℝ) * n ≤ -Real.logb 2 lam := by
  rw [dyadicA_def, dyadicB_eq_rpow k kP hlam ℓ m n, Real.rpow_le_rpow_left_iff (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

/-- Algebraic characterization $A_{\ell,m,n} \le C_{\ell,m,n} \iff
(k - k_Q)m + k_Q n \le -\log_2 \lambda$. -/
lemma dyadicA_le_dyadicC_iff (k kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicA ℓ m n ≤ dyadicC k kQ lam ℓ m n ↔
      ((k : ℝ) - kQ) * m + (kQ : ℝ) * n ≤ -Real.logb 2 lam := by
  rw [dyadicA_def, dyadicC_eq_rpow k kQ hlam ℓ m n, Real.rpow_le_rpow_left_iff (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

/-- Algebraic characterization $B_{\ell,m,n} \le C_{\ell,m,n} \iff
(k - k_Q)m + (k_Q - k_P)n \le (k - k_P)\ell$. -/
lemma dyadicB_le_dyadicC_iff (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicB k kP lam ℓ m n ≤ dyadicC k kQ lam ℓ m n ↔
      ((k : ℝ) - kQ) * m + ((kQ : ℝ) - kP) * n ≤ ((k : ℝ) - kP) * ℓ := by
  rw [dyadicB_eq_rpow k kP hlam ℓ m n, dyadicC_eq_rpow k kQ hlam ℓ m n,
    Real.rpow_le_rpow_left_iff (by norm_num)]
  constructor <;> intro h <;> linarith

end DyadicQuantities

end Papers.arxiv_2608_08683
