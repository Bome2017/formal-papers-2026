module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted System Pohozaev Functionals and Positivity

This module formalizes the weighted system Pohozaev weights, component and coupled functionals,
derivative identities, asymptotic expansions near the origin and infinity, and strict positivity
for two-component equal-frequency cubic nonlinear Schrödinger radial ODEs in dimensions two and
three (`arXiv:2607.28279`).

## Main declarations

* Weights and functionals:
  `Papers.«arxiv-2607.28279».pohWeightA`, `Papers.«arxiv-2607.28279».pohWeightB`,
  `Papers.«arxiv-2607.28279».pohWeightC`, `Papers.«arxiv-2607.28279».pohCompJ`,
  `Papers.«arxiv-2607.28279».pohG`, `Papers.«arxiv-2607.28279».pohPotP`,
  `Papers.«arxiv-2607.28279».pohSumJ`, `Papers.«arxiv-2607.28279».pohCorrK` (with `_def`,
  `_apply`, positivity, derivative, and smoothness API lemmas).
* Component derivative identity: `Papers.«arxiv-2607.28279».lemma4_1`.
* Coupled functional derivative identity:
  `Papers.«arxiv-2607.28279».pohCorrK_contDiffOn_and_hasDerivAt`.
* Asymptotics at `0` and `∞`: `Papers.«arxiv-2607.28279».pohCorrK_asymptotics_zero`,
  `Papers.«arxiv-2607.28279».pohCompJ_tendsto_zero`,
  `Papers.«arxiv-2607.28279».pohWeightA_mul_P_sq_tendsto_zero`,
  `Papers.«arxiv-2607.28279».pohCorrK_tendsto_zero`.
* Strict positivity on `(0, ∞)`: `Papers.«arxiv-2607.28279».pohCorrK_pos_and_pohSumJ_pos`.

## Source correspondence

* `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`),
  Section 3 (`\label{section4}`, lines 484–856):
  * `\label{4-1}`: `pohWeightA`, `pohWeightB`, `pohWeightC`.
  * `\label{4-2}`: `pohCompJ`.
  * `\label{lemma4-1}`, `\label{4-3}`, `\label{4-4}`, `\label{4-5}`: `pohG`, `lemma4_1`.
  * `\label{4-6}`: `pohPotP`, `pohSumJ`, `pohCorrK`.
  * `\label{lemma4-2}`, `\label{4-7}`, `\label{4-8}`: `pohCorrK_contDiffOn_and_hasDerivAt`.
  * `\label{lemma4-3}`, `\label{4-9}`: `pohCorrK_asymptotics_zero`.
  * `\label{lemma4-3}`, `\label{4-10}`: `pohCompJ_tendsto_zero`,
    `pohWeightA_mul_P_sq_tendsto_zero`, `pohCorrK_tendsto_zero`.
  * `\label{prop4-4}`, `\label{4-11}`: `pohCorrK_pos_and_pohSumJ_pos`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Asymptotics Filter Set
open scoped Topology

/-! ### Weights and Pohozaev Functionals -/

section Definitions

/-- Primary radial Pohozaev weight `a(r) = r ^ (4m / 3)`. -/
def pohWeightA (m : ℕ) (r : ℝ) : ℝ := r ^ ((4 * (m : ℝ)) / 3)

/-- Unfolding identity for `pohWeightA`. -/
theorem pohWeightA_def (m : ℕ) : pohWeightA m = fun r ↦ r ^ ((4 * (m : ℝ)) / 3) := by rfl

@[simp, grind =]
theorem pohWeightA_apply (m : ℕ) (r : ℝ) : pohWeightA m r = r ^ ((4 * (m : ℝ)) / 3) := by rfl

/-- First auxiliary Pohozaev weight `b(r) = (m / (3r)) * a(r)`. -/
def pohWeightB (m : ℕ) (r : ℝ) : ℝ := (m : ℝ) / (3 * r) * pohWeightA m r

/-- Unfolding identity for `pohWeightB`. -/
theorem pohWeightB_def (m : ℕ) :
    pohWeightB m = fun r ↦ (m : ℝ) / (3 * r) * pohWeightA m r := by rfl

@[simp, grind =]
theorem pohWeightB_apply (m : ℕ) (r : ℝ) :
    pohWeightB m r = (m : ℝ) / (3 * r) * pohWeightA m r := by rfl

/-- Second auxiliary Pohozaev weight `c(r) = (m * (3 - m) / (9r^2)) * a(r)`. -/
def pohWeightC (m : ℕ) (r : ℝ) : ℝ :=
  (m : ℝ) * (3 - (m : ℝ)) / (9 * r ^ 2) * pohWeightA m r

/-- Unfolding identity for `pohWeightC`. -/
theorem pohWeightC_def (m : ℕ) :
    pohWeightC m = fun r ↦ (m : ℝ) * (3 - (m : ℝ)) / (9 * r ^ 2) * pohWeightA m r := by rfl

@[simp, grind =]
theorem pohWeightC_apply (m : ℕ) (r : ℝ) :
    pohWeightC m r = (m : ℝ) * (3 - (m : ℝ)) / (9 * r ^ 2) * pohWeightA m r := by rfl

/-- Component Pohozaev functional `J_i(r)` for potential `V` and radial profile `y`. -/
def pohCompJ (m : ℕ) (δ : ℝ) (V y : ℝ → ℝ) (r : ℝ) : ℝ :=
  (pohWeightA m r / 2) * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r +
    (pohWeightC m r / 2) * (y r) ^ 2 - (pohWeightA m r / 2) * V r * (y r) ^ 2 +
    (pohWeightA m r * δ / 4) * (y r) ^ 4

/-- Unfolding identity for `pohCompJ`. -/
theorem pohCompJ_def (m : ℕ) (δ : ℝ) (V y : ℝ → ℝ) :
    pohCompJ m δ V y = fun r ↦
      (pohWeightA m r / 2) * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r +
        (pohWeightC m r / 2) * (y r) ^ 2 - (pohWeightA m r / 2) * V r * (y r) ^ 2 +
        (pohWeightA m r * δ / 4) * (y r) ^ 4 := by rfl

@[simp, grind =]
theorem pohCompJ_apply (m : ℕ) (δ : ℝ) (V y : ℝ → ℝ) (r : ℝ) :
    pohCompJ m δ V y r =
      (pohWeightA m r / 2) * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r +
        (pohWeightC m r / 2) * (y r) ^ 2 - (pohWeightA m r / 2) * V r * (y r) ^ 2 +
        (pohWeightA m r * δ / 4) * (y r) ^ 4 := by rfl

/-- Common coefficient function `G(r)` appearing in `J_i'(r) = G(r) y_i(r)^2`. -/
def pohG (m : ℕ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  pohWeightA m r * (-(1 / 2 : ℝ) * deriv V r - ((m : ℝ) / (3 * r)) * V r +
    (m : ℝ) * (3 - (m : ℝ)) * (2 * (m : ℝ) - 3) / (27 * r ^ 3))

/-- Unfolding identity for `pohG`. -/
theorem pohG_def (m : ℕ) (V : ℝ → ℝ) :
    pohG m V = fun r ↦ pohWeightA m r * (-(1 / 2 : ℝ) * deriv V r - ((m : ℝ) / (3 * r)) * V r +
      (m : ℝ) * (3 - (m : ℝ)) * (2 * (m : ℝ) - 3) / (27 * r ^ 3)) := by rfl

@[simp, grind =]
theorem pohG_apply (m : ℕ) (V : ℝ → ℝ) (r : ℝ) :
    pohG m V r = pohWeightA m r * (-(1 / 2 : ℝ) * deriv V r - ((m : ℝ) / (3 * r)) * V r +
      (m : ℝ) * (3 - (m : ℝ)) * (2 * (m : ℝ) - 3) / (27 * r ^ 3)) := by rfl

/-- Weighted quadratic coupling potential `P(r) = θ₁ y₁(r)^2 + θ₂ y₂(r)^2`. -/
def pohPotP (θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  θ₁ * (y₁ r) ^ 2 + θ₂ * (y₂ r) ^ 2

/-- Unfolding identity for `pohPotP`. -/
theorem pohPotP_def (θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ) :
    pohPotP θ₁ θ₂ y₁ y₂ = fun r ↦ θ₁ * (y₁ r) ^ 2 + θ₂ * (y₂ r) ^ 2 := by rfl

@[simp, grind =]
theorem pohPotP_apply (θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (r : ℝ) :
    pohPotP θ₁ θ₂ y₁ y₂ r = θ₁ * (y₁ r) ^ 2 + θ₂ * (y₂ r) ^ 2 := by rfl

/-- Weighted sum Pohozaev functional `θ₁ J₁(r) + θ₂ J₂(r)`. -/
def pohSumJ (m : ℕ) (δ θ₁ θ₂ : ℝ) (V y₁ y₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  θ₁ * pohCompJ m δ V y₁ r + θ₂ * pohCompJ m δ V y₂ r

/-- Unfolding identity for `pohSumJ`. -/
theorem pohSumJ_def (m : ℕ) (δ θ₁ θ₂ : ℝ) (V y₁ y₂ : ℝ → ℝ) :
    pohSumJ m δ θ₁ θ₂ V y₁ y₂ = fun r ↦
      θ₁ * pohCompJ m δ V y₁ r + θ₂ * pohCompJ m δ V y₂ r := by rfl

@[simp, grind =]
theorem pohSumJ_apply (m : ℕ) (δ θ₁ θ₂ : ℝ) (V y₁ y₂ : ℝ → ℝ) (r : ℝ) :
    pohSumJ m δ θ₁ θ₂ V y₁ y₂ r =
      θ₁ * pohCompJ m δ V y₁ r + θ₂ * pohCompJ m δ V y₂ r := by rfl

/-- Corrected Pohozaev functional `K(r) = J(r) - (ε * a(r) / 4) * P(r)^2`. -/
def pohCorrK (m : ℕ) (δ ε θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  pohSumJ m δ θ₁ θ₂ (fun s ↦ 1 - ε * pohPotP θ₁ θ₂ y₁ y₂ s) y₁ y₂ r -
    (ε * pohWeightA m r / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2

/-- Unfolding identity for `pohCorrK`. -/
theorem pohCorrK_def (m : ℕ) (δ ε θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ) :
    pohCorrK m δ ε θ₁ θ₂ y₁ y₂ = fun r ↦
      pohSumJ m δ θ₁ θ₂ (fun s ↦ 1 - ε * pohPotP θ₁ θ₂ y₁ y₂ s) y₁ y₂ r -
        (ε * pohWeightA m r / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2 := by rfl

@[simp, grind =]
theorem pohCorrK_apply (m : ℕ) (δ ε θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ) (r : ℝ) :
    pohCorrK m δ ε θ₁ θ₂ y₁ y₂ r =
      pohSumJ m δ θ₁ θ₂ (fun s ↦ 1 - ε * pohPotP θ₁ θ₂ y₁ y₂ s) y₁ y₂ r -
        (ε * pohWeightA m r / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2 := by rfl

end Definitions

/-! ### Weight Regularity and Derivatives -/

section WeightProperties

/-- Strict positivity of `pohWeightA` on `(0, ∞)`. -/
theorem pohWeightA_pos (m : ℕ) {r : ℝ} (hr : 0 < r) : 0 < pohWeightA m r := by
  rw [pohWeightA_apply]
  exact Real.rpow_pos_of_pos hr ((4 * (m : ℝ)) / 3)

/-- Derivative of `pohWeightA` at `r > 0`. -/
theorem pohWeightA_hasDerivAt (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pohWeightA m) (4 * (m : ℝ) / (3 * r) * pohWeightA m r) r := by
  rw [pohWeightA_def]
  refine ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv ?_
  have hsub : r ^ ((4 * (m : ℝ)) / 3 - 1) = r ^ ((4 * (m : ℝ)) / 3) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  dsimp only [id_eq]
  rw [hsub]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp

/-- Derivative of `pohWeightB` at `r > 0`. -/
theorem pohWeightB_hasDerivAt (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pohWeightB m)
      (((m : ℝ) * (4 * (m : ℝ) - 3) / (9 * r ^ 2)) * pohWeightA m r) r := by
  rw [pohWeightB_def]
  have hinv : HasDerivAt (fun x ↦ (m : ℝ) / (3 * x)) (-((m : ℝ) / 3) * (r ^ 2)⁻¹) r := by
    have heq : (fun x ↦ (m : ℝ) / (3 * x)) = fun x ↦ ((m : ℝ) / 3) * x⁻¹ := by ext x; ring
    rw [heq]
    refine (((hasDerivAt_id r).inv hr.ne').const_mul ((m : ℝ) / 3)).congr_deriv ?_
    dsimp only [id_eq]
    ring
  refine (hinv.mul (pohWeightA_hasDerivAt m hr)).congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- Derivative of `pohWeightC` at `r > 0`. -/
theorem pohWeightC_hasDerivAt (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pohWeightC m)
      ((2 * (m : ℝ) * (3 - (m : ℝ)) * (2 * (m : ℝ) - 3) / (27 * r ^ 3)) * pohWeightA m r) r := by
  rw [pohWeightC_def]
  have hinv : HasDerivAt (fun x ↦ (m : ℝ) * (3 - (m : ℝ)) / (9 * x ^ 2))
      (-((m : ℝ) * (3 - (m : ℝ)) / 9) * ((2 * r) / (r ^ 2) ^ 2)) r := by
    have heq : (fun x ↦ (m : ℝ) * (3 - (m : ℝ)) / (9 * x ^ 2)) =
        fun x ↦ ((m : ℝ) * (3 - (m : ℝ)) / 9) * (x ^ 2)⁻¹ := by ext x; ring
    rw [heq]
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by ring)
    refine ((hsq.inv (pow_ne_zero 2 hr.ne')).const_mul
      ((m : ℝ) * (3 - (m : ℝ)) / 9)).congr_deriv ?_
    ring
  refine (hinv.mul (pohWeightA_hasDerivAt m hr)).congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- Smoothness of `pohWeightA` on `(0, ∞)` at any order `n`. -/
theorem pohWeightA_contDiffOn (m : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (pohWeightA m) (Set.Ioi 0) := by
  rw [pohWeightA_def]
  exact contDiffOn_id.rpow_const_of_ne fun _ hr ↦ (Set.mem_Ioi.mp hr).ne'

/-- Smoothness of `pohWeightB` on `(0, ∞)` at any order `n`. -/
theorem pohWeightB_contDiffOn (m : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (pohWeightB m) (Set.Ioi 0) := by
  rw [pohWeightB_def]
  exact (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
    fun _ hr ↦ mul_ne_zero three_ne_zero (Set.mem_Ioi.mp hr).ne').mul (pohWeightA_contDiffOn m)

/-- Smoothness of `pohWeightC` on `(0, ∞)` at any order `n`. -/
theorem pohWeightC_contDiffOn (m : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (pohWeightC m) (Set.Ioi 0) := by
  rw [pohWeightC_def]
  exact (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
    fun _ hr ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne')).mul
    (pohWeightA_contDiffOn m)

end WeightProperties

/-! ### Component and Coupled Derivative Identities -/

section DerivativeIdentities

private lemma hasDerivAt_of_contDiffOn_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt f (deriv f r) r :=
  ((hf.differentiableOn one_ne_zero) r hr).differentiableAt
    (isOpen_Ioi.mem_nhds hr) |>.hasDerivAt

private lemma pohCompJ_contDiffOn_and_hasDerivAt (m : ℕ) (δ : ℝ) (V y : ℝ → ℝ)
    (hV : ContDiffOn ℝ 1 V (Set.Ioi 0)) (hy : ContDiffOn ℝ 2 y (Set.Ioi 0))
    (hode : ∀ r : ℝ, 0 < r →
      deriv (deriv y) r + ((m : ℝ) / r) * deriv y r - V r * y r + δ * (y r) ^ 3 = 0) :
    ContDiffOn ℝ 1 (pohCompJ m δ V y) (Set.Ioi 0) ∧
      ∀ r : ℝ, 0 < r → HasDerivAt (pohCompJ m δ V y) (pohG m V r * (y r) ^ 2) r := by
  have hy1 : ContDiffOn ℝ 1 y (Set.Ioi 0) := hy.of_le (by norm_num)
  have hdy1 : ContDiffOn ℝ 1 (deriv y) (Set.Ioi 0) :=
    hy.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have ha1 : ContDiffOn ℝ 1 (pohWeightA m) (Set.Ioi 0) := pohWeightA_contDiffOn m
  have hb1 : ContDiffOn ℝ 1 (pohWeightB m) (Set.Ioi 0) := pohWeightB_contDiffOn m
  have hc1 : ContDiffOn ℝ 1 (pohWeightC m) (Set.Ioi 0) := pohWeightC_contDiffOn m
  refine ⟨?_, ?_⟩
  · rw [pohCompJ_def]
    exact ((((ha1.div_const 2).mul (hdy1.pow 2)).add ((hb1.mul hy1).mul hdy1)).add
      ((hc1.div_const 2).mul (hy1.pow 2))).sub
      (((ha1.div_const 2).mul hV).mul (hy1.pow 2)) |>.add
      (((ha1.mul (contDiffOn_const (c := δ))).div_const 4).mul (hy1.pow 4))
  · intro r hr
    have hVd := hasDerivAt_of_contDiffOn_one hV hr
    have hyd := hasDerivAt_of_contDiffOn_one hy1 hr
    have hdyd := hasDerivAt_of_contDiffOn_one hdy1 hr
    have ha := pohWeightA_hasDerivAt m hr
    have hb := pohWeightB_hasDerivAt m hr
    have hc := pohWeightC_hasDerivAt m hr
    have ht1 := (ha.div_const 2).mul (hdyd.pow 2)
    have ht2 := (hb.mul hyd).mul hdyd
    have ht3 := (hc.div_const 2).mul (hyd.pow 2)
    have ht4 := ((ha.div_const 2).mul hVd).mul (hyd.pow 2)
    have ht5 := ((ha.mul_const δ).div_const 4).mul (hyd.pow 4)
    rw [pohCompJ_def]
    refine ((((ht1.add ht2).add ht3).sub ht4).add ht5).congr_deriv ?_
    have hy'' : deriv (deriv y) r = -((m : ℝ) / r) * deriv y r + V r * y r - δ * (y r) ^ 3 := by
      linarith [hode r hr]
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hy'', pohWeightB_apply, pohWeightC_apply, pohG_apply]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring

/-- Smoothness and radial derivative identity `J'(r) = G(r) y(r)^2` for the component Pohozaev
functional along solutions of the radial equation for any `N : ℕ`. -/
theorem lemma4_1 (N : ℕ) (δ : ℝ) (V y : ℝ → ℝ)
    (hV : ContDiffOn ℝ 1 V (Set.Ioi 0)) (hy : ContDiffOn ℝ 2 y (Set.Ioi 0))
    (hode : ∀ r : ℝ, 0 < r →
      deriv (deriv y) r + (((N - 1 : ℕ) : ℝ) / r) * deriv y r - V r * y r + δ * (y r) ^ 3 = 0) :
    ContDiffOn ℝ 1 (pohCompJ (N - 1) δ V y) (Set.Ioi 0) ∧
      ∀ r : ℝ, 0 < r → HasDerivAt (pohCompJ (N - 1) δ V y) (pohG (N - 1) V r * (y r) ^ 2) r :=
  pohCompJ_contDiffOn_and_hasDerivAt (N - 1) δ V y hV hy hode

/-- Smoothness and exact radial derivative formula for the corrected Pohozaev functional
`pohCorrK` for any `N : ℕ`. -/
theorem pohCorrK_contDiffOn_and_hasDerivAt (N : ℕ) (δ ε θ₁ θ₂ : ℝ)
    (y₁ y₂ : ℝ → ℝ) (hy₁ : ContDiffOn ℝ 2 y₁ (Set.Ioi 0)) (hy₂ : ContDiffOn ℝ 2 y₂ (Set.Ioi 0))
    (hode₁ : ∀ r : ℝ, 0 < r →
      deriv (deriv y₁) r + (((N - 1 : ℕ) : ℝ) / r) * deriv y₁ r -
        (1 - ε * pohPotP θ₁ θ₂ y₁ y₂ r) * y₁ r + δ * (y₁ r) ^ 3 = 0)
    (hode₂ : ∀ r : ℝ, 0 < r →
      deriv (deriv y₂) r + (((N - 1 : ℕ) : ℝ) / r) * deriv y₂ r -
        (1 - ε * pohPotP θ₁ θ₂ y₁ y₂ r) * y₂ r + δ * (y₂ r) ^ 3 = 0) :
    ContDiffOn ℝ 1 (pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂) (Set.Ioi 0) ∧
      ∀ r : ℝ, 0 < r →
        HasDerivAt (pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂)
          ((((N - 1 : ℕ) : ℝ) * pohWeightA (N - 1) r * pohPotP θ₁ θ₂ y₁ y₂ r / (3 * r)) *
            ((3 - ((N - 1 : ℕ) : ℝ)) * (2 * ((N - 1 : ℕ) : ℝ) - 3) / (9 * r ^ 2) - 1)) r := by
  let V : ℝ → ℝ := fun s ↦ 1 - ε * pohPotP θ₁ θ₂ y₁ y₂ s
  have hy1_1 : ContDiffOn ℝ 1 y₁ (Set.Ioi 0) := hy₁.of_le (by norm_num)
  have hy2_1 : ContDiffOn ℝ 1 y₂ (Set.Ioi 0) := hy₂.of_le (by norm_num)
  have hP1 : ContDiffOn ℝ 1 (pohPotP θ₁ θ₂ y₁ y₂) (Set.Ioi 0) := by
    rw [pohPotP_def]
    exact (contDiffOn_const.mul (hy1_1.pow 2)).add (contDiffOn_const.mul (hy2_1.pow 2))
  have hV1 : ContDiffOn ℝ 1 V (Set.Ioi 0) := contDiffOn_const.sub (contDiffOn_const.mul hP1)
  have hJ1 := lemma4_1 N δ V y₁ hV1 hy₁ hode₁
  have hJ2 := lemma4_1 N δ V y₂ hV1 hy₂ hode₂
  refine ⟨?_, ?_⟩
  · rw [pohCorrK_def]
    have hsum1 : ContDiffOn ℝ 1 (pohSumJ (N - 1) δ θ₁ θ₂ V y₁ y₂) (Set.Ioi 0) := by
      rw [pohSumJ_def]
      exact (contDiffOn_const.mul hJ1.1).add (contDiffOn_const.mul hJ2.1)
    exact hsum1.sub
      (((contDiffOn_const.mul (pohWeightA_contDiffOn (N - 1))).div_const 4).mul (hP1.pow 2))
  · intro r hr
    have hPd := hasDerivAt_of_contDiffOn_one hP1 hr
    have hVd : HasDerivAt V (-ε * deriv (pohPotP θ₁ θ₂ y₁ y₂) r) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hPd.const_mul ε)).congr_deriv (by ring)
    have hsumd : HasDerivAt (pohSumJ (N - 1) δ θ₁ θ₂ V y₁ y₂)
        (θ₁ * (pohG (N - 1) V r * (y₁ r) ^ 2) + θ₂ * (pohG (N - 1) V r * (y₂ r) ^ 2)) r := by
      rw [pohSumJ_def]
      exact ((hJ1.2 r hr).const_mul θ₁).add ((hJ2.2 r hr).const_mul θ₂)
    have hcorrd :=
      (((pohWeightA_hasDerivAt (N - 1) hr).const_mul ε).div_const 4).mul (hPd.pow 2)
    rw [pohCorrK_def]
    refine (hsumd.sub hcorrd).congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [pohG_apply, pohPotP_apply, hVd.deriv]
    have hVval : V r = 1 - ε * (θ₁ * (y₁ r) ^ 2 + θ₂ * (y₂ r) ^ 2) := rfl
    rw [hVval]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring

end DerivativeIdentities

/-! ### Asymptotics at the Origin and Infinity -/

section Asymptotics

private lemma isBigO_sq_sub_const_of_sub_isBigO {f : ℝ → ℝ} {Y : ℝ} {l : Filter ℝ}
    (hf : (fun r ↦ f r - Y) =O[l] (fun r ↦ r ^ 2))
    (hr2 : (fun r : ℝ ↦ r ^ 2) =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun r ↦ (f r) ^ 2 - Y ^ 2) =O[l] (fun r ↦ r ^ 2) := by
  have hf_one : f =O[l] (fun _ ↦ (1 : ℝ)) :=
    ((hf.trans hr2).add (isBigO_const_one ℝ Y l)).congr_left fun r ↦ by ring
  exact (hf.mul (hf_one.add (isBigO_const_one ℝ Y l))).congr (fun r ↦ by ring)
    (fun r ↦ mul_one (r ^ 2))

private lemma isBigO_div_pow_nhdsGT {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ k)) :
    (fun r ↦ f r / r ^ k) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  refine (hf.mul (isBigO_refl (fun r : ℝ ↦ (r ^ k)⁻¹) (𝓝[>] (0 : ℝ)))).congr'
    (Eventually.of_forall fun r ↦ div_eq_mul_inv (f r) (r ^ k)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_inv_cancel₀ (pow_ne_zero k (Set.mem_Ioi.mp hr).ne')

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ r ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  simpa only [h0] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

/-- Small-radius asymptotic expansion of `pohCorrK` as `r → 0⁺`, together with
vanishing of the limit at `0⁺` when `N = 3`. -/
theorem pohCorrK_asymptotics_zero (N : ℕ) (hN : N = 2 ∨ N = 3)
    (δ ε θ₁ θ₂ Y₁ Y₂ : ℝ) (y₁ y₂ : ℝ → ℝ)
    (hy₁ : (fun r ↦ y₁ r - Y₁) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2))
    (hy₂ : (fun r ↦ y₂ r - Y₂) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2))
    (hdy₁ : deriv y₁ =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r))
    (hdy₂ : deriv y₂ =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r)) :
    ((fun r ↦ pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂ r -
        (((N - 1 : ℕ) : ℝ) * (3 - ((N - 1 : ℕ) : ℝ)) / 18) *
          (pohWeightA (N - 1) r / r ^ 2) * (θ₁ * Y₁ ^ 2 + θ₂ * Y₂ ^ 2))
        =O[𝓝[>] (0 : ℝ)] pohWeightA (N - 1)) ∧
      ((fun r ↦ pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂ r -
          (pohWeightA (N - 1) r / (9 * r ^ 2)) * (θ₁ * Y₁ ^ 2 + θ₂ * Y₂ ^ 2))
          =O[𝓝[>] (0 : ℝ)] pohWeightA (N - 1)) ∧
      (N = 3 → Tendsto (pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂) (𝓝[>] 0) (𝓝 0)) := by
  let l := 𝓝[>] (0 : ℝ)
  let m : ℕ := N - 1
  let P₀ : ℝ := θ₁ * Y₁ ^ 2 + θ₂ * Y₂ ^ 2
  have hr_one : (fun r : ℝ ↦ r) =O[l] (fun _ ↦ (1 : ℝ)) :=
    isBigO_const_of_tendsto continuousAt_id.continuousWithinAt.tendsto one_ne_zero
  have hr2_one : (fun r : ℝ ↦ r ^ 2) =O[l] (fun _ ↦ (1 : ℝ)) :=
    (hr_one.pow 2).congr_right fun _ ↦ one_pow 2
  have hy1_one : y₁ =O[l] (fun _ ↦ (1 : ℝ)) :=
    ((hy₁.trans hr2_one).add (isBigO_const_one ℝ Y₁ l)).congr_left fun r ↦ by ring
  have hy2_one : y₂ =O[l] (fun _ ↦ (1 : ℝ)) :=
    ((hy₂.trans hr2_one).add (isBigO_const_one ℝ Y₂ l)).congr_left fun r ↦ by ring
  have hP_sub : (fun r ↦ pohPotP θ₁ θ₂ y₁ y₂ r - P₀) =O[l] (fun r ↦ r ^ 2) :=
    (((isBigO_sq_sub_const_of_sub_isBigO hy₁ hr2_one).const_mul_left θ₁).add
      ((isBigO_sq_sub_const_of_sub_isBigO hy₂ hr2_one).const_mul_left θ₂)).congr_left
      fun r ↦ by simp only [pohPotP_apply, P₀]; ring
  have hP_one : pohPotP θ₁ θ₂ y₁ y₂ =O[l] (fun _ ↦ (1 : ℝ)) :=
    ((hP_sub.trans hr2_one).add (isBigO_const_one ℝ P₀ l)).congr_left fun r ↦ by ring
  let R : ℝ → ℝ := fun r ↦
    (θ₁ * (deriv y₁ r) ^ 2 + θ₂ * (deriv y₂ r) ^ 2) / 2 +
      ((m : ℝ) / 3) * ((θ₁ * y₁ r * deriv y₁ r + θ₂ * y₂ r * deriv y₂ r) / r) +
      ((m : ℝ) * (3 - (m : ℝ)) / 18) * ((pohPotP θ₁ θ₂ y₁ y₂ r - P₀) / r ^ 2) -
      (1 / 2 : ℝ) * (1 - ε * pohPotP θ₁ θ₂ y₁ y₂ r) * pohPotP θ₁ θ₂ y₁ y₂ r +
      (δ / 4) * (θ₁ * (y₁ r) ^ 4 + θ₂ * (y₂ r) ^ 4) - (ε / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2
  have hR_one : R =O[l] (fun _ ↦ (1 : ℝ)) := by
    have hT1 : (fun r ↦ (θ₁ * (deriv y₁ r) ^ 2 + θ₂ * (deriv y₂ r) ^ 2) / 2) =O[l]
        (fun _ ↦ (1 : ℝ)) :=
      (((((hdy₁.trans hr_one).pow 2).congr_right fun _ ↦ one_pow 2).const_mul_left θ₁).add
        ((((hdy₂.trans hr_one).pow 2).congr_right fun _ ↦
          one_pow 2).const_mul_left θ₂)).const_mul_left (1 / 2) |>.congr_left fun r ↦ by ring
    have hT2 : (fun r ↦ ((m : ℝ) / 3) *
        ((θ₁ * y₁ r * deriv y₁ r + θ₂ * y₂ r * deriv y₂ r) / r)) =O[l] (fun _ ↦ (1 : ℝ)) := by
      have hc : (fun r ↦ θ₁ * y₁ r * deriv y₁ r + θ₂ * y₂ r * deriv y₂ r) =O[l]
          (fun r ↦ r ^ 1) :=
        ((((hy1_one.mul hdy₁).congr_right fun r ↦ one_mul r).const_mul_left θ₁).add
          (((hy2_one.mul hdy₂).congr_right fun r ↦ one_mul r).const_mul_left θ₂)).congr
          (fun r ↦ by ring) (fun r ↦ (pow_one r).symm)
      exact ((isBigO_div_pow_nhdsGT hc).congr_left fun r ↦ by simp only [pow_one]).const_mul_left _
    have hT3 : (fun r ↦ ((m : ℝ) * (3 - (m : ℝ)) / 18) *
        ((pohPotP θ₁ θ₂ y₁ y₂ r - P₀) / r ^ 2)) =O[l] (fun _ ↦ (1 : ℝ)) :=
      (isBigO_div_pow_nhdsGT hP_sub).const_mul_left _
    have hT4 : (fun r ↦ (1 / 2 : ℝ) * (1 - ε * pohPotP θ₁ θ₂ y₁ y₂ r) *
        pohPotP θ₁ θ₂ y₁ y₂ r) =O[l] (fun _ ↦ (1 : ℝ)) :=
      ((((((isBigO_const_one ℝ (1 : ℝ) l).sub (hP_one.const_mul_left ε)).mul hP_one).congr_right
        fun _ ↦ one_mul 1)).const_mul_left (1 / 2)).congr_left fun r ↦ by ring
    have hT5 : (fun r ↦ (δ / 4) * (θ₁ * (y₁ r) ^ 4 + θ₂ * (y₂ r) ^ 4)) =O[l]
        (fun _ ↦ (1 : ℝ)) :=
      ((((hy1_one.pow 4).congr_right fun _ ↦ one_pow 4).const_mul_left θ₁).add
        (((hy2_one.pow 4).congr_right fun _ ↦ one_pow 4).const_mul_left θ₂)).const_mul_left _
    have hT6 : (fun r ↦ (ε / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2) =O[l] (fun _ ↦ (1 : ℝ)) :=
      ((hP_one.pow 2).congr_right fun _ ↦ one_pow 2).const_mul_left _
    exact ((((hT1.add hT2).add hT3).sub hT4).add hT5).sub hT6
  have h_first : (fun r ↦ pohCorrK m δ ε θ₁ θ₂ y₁ y₂ r -
      ((m : ℝ) * (3 - (m : ℝ)) / 18) * (pohWeightA m r / r ^ 2) * P₀) =O[l] pohWeightA m := by
    refine (((isBigO_refl (pohWeightA m) l).mul hR_one).congr_right fun r ↦ mul_one _).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_ne : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    simp only [pohCorrK_apply, pohSumJ_apply, pohCompJ_apply, pohWeightB_apply, pohWeightC_apply,
      pohPotP_apply, R, P₀]
    field_simp
    ring
  have hm_const : ((m : ℝ) * (3 - (m : ℝ)) / 18) = 1 / 9 := by
    rcases hN with rfl | rfl <;> norm_num [m]
  have h_second : (fun r ↦ pohCorrK m δ ε θ₁ θ₂ y₁ y₂ r -
      (pohWeightA m r / (9 * r ^ 2)) * P₀) =O[l] pohWeightA m :=
    h_first.congr_left fun r ↦ by rw [hm_const]; ring
  refine ⟨h_first, h_second, ?_⟩
  rintro rfl
  have hm_eq : m = 2 := rfl
  have hA_tend : Tendsto (pohWeightA 2) l (𝓝 0) := by
    rw [pohWeightA_def]
    exact tendsto_rpow_nhdsGT_zero (by norm_num)
  have hdiff_tend := (hm_eq ▸ h_second).trans_tendsto hA_tend
  have hmain_tend : Tendsto (fun r ↦ (pohWeightA 2 r / (9 * r ^ 2)) * P₀) l (𝓝 0) := by
    have hcongr : (fun r : ℝ ↦ r ^ (2 / 3 : ℝ) * (P₀ / 9)) =ᶠ[l]
        (fun r ↦ (pohWeightA 2 r / (9 * r ^ 2)) * P₀) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrpos : 0 < r := Set.mem_Ioi.mp hr
      have hexp : r ^ ((4 * ((2 : ℕ) : ℝ)) / 3) = r ^ (2 / 3 : ℝ) * r ^ 2 := by
        rw [show (4 * ((2 : ℕ) : ℝ)) / 3 = 2 / 3 + (2 : ℕ) by norm_num, Real.rpow_add hrpos,
          Real.rpow_natCast]
      rw [pohWeightA_apply, hexp]
      have hr_ne : r ≠ 0 := hrpos.ne'
      field_simp
    have ht : Tendsto (fun r : ℝ ↦ r ^ (2 / 3 : ℝ) * (P₀ / 9)) l (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2 / 3)).mul_const (P₀ / 9)
    exact ht.congr' hcongr
  simpa only [sub_add_cancel, add_zero] using hdiff_tend.add hmain_tend

private lemma abs_y_and_deriv_le_exp {y : ℝ → ℝ} {C κ r : ℝ} (hκ : 0 < κ) (hr : 1 ≤ r)
    (hy : ∀ s : ℝ, 1 ≤ s → |y s| + |deriv y s| ≤ C * Real.exp (-κ * s)) :
    |y r| ≤ C * Real.exp (-κ * r) ∧ |deriv y r| ≤ C * Real.exp (-κ * r) ∧
      Real.exp (-κ * r) ≤ 1 := by
  have hsum := hy r hr
  have hexp_le : Real.exp (-κ * r) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [hκ.le])
  exact ⟨by linarith [abs_nonneg (deriv y r)], by linarith [abs_nonneg (y r)], hexp_le⟩

private lemma sq_le_exp_of_abs_le {x C κ r : ℝ} (hx : |x| ≤ C * Real.exp (-κ * r)) :
    x ^ 2 ≤ C ^ 2 * Real.exp (-(2 * κ) * r) := by
  have hexp_sq : (Real.exp (-κ * r)) ^ 2 = Real.exp (-(2 * κ) * r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc x ^ 2 = |x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (-κ * r)) ^ 2 := by gcongr
    _ = C ^ 2 * Real.exp (-(2 * κ) * r) := by rw [mul_pow, hexp_sq]

private lemma abs_pohPotP_le_exp {θ₁ θ₂ C κ r : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hκ : 0 < κ) (hr : 1 ≤ r)
    (hy₁ : ∀ s : ℝ, 1 ≤ s → |y₁ s| + |deriv y₁ s| ≤ C * Real.exp (-κ * s))
    (hy₂ : ∀ s : ℝ, 1 ≤ s → |y₂ s| + |deriv y₂ s| ≤ C * Real.exp (-κ * s)) :
    |pohPotP θ₁ θ₂ y₁ y₂ r| ≤ (|θ₁| + |θ₂|) * C ^ 2 * Real.exp (-(2 * κ) * r) := by
  have h1sq := sq_le_exp_of_abs_le (abs_y_and_deriv_le_exp hκ hr hy₁).1
  have h2sq := sq_le_exp_of_abs_le (abs_y_and_deriv_le_exp hκ hr hy₂).1
  rw [pohPotP_apply]
  have hadd : |θ₁ * (y₁ r) ^ 2 + θ₂ * (y₂ r) ^ 2| ≤ |θ₁| * (y₁ r) ^ 2 + |θ₂| * (y₂ r) ^ 2 := by
    calc |θ₁ * (y₁ r) ^ 2 + θ₂ * (y₂ r) ^ 2|
        ≤ |θ₁ * (y₁ r) ^ 2| + |θ₂ * (y₂ r) ^ 2| := abs_add_le _ _
      _ = |θ₁| * (y₁ r) ^ 2 + |θ₂| * (y₂ r) ^ 2 := by rw [abs_mul, abs_sq, abs_mul, abs_sq]
  have h1 : |θ₁| * (y₁ r) ^ 2 ≤ |θ₁| * (C ^ 2 * Real.exp (-(2 * κ) * r)) := by gcongr
  have h2 : |θ₂| * (y₂ r) ^ 2 ≤ |θ₂| * (C ^ 2 * Real.exp (-(2 * κ) * r)) := by gcongr
  linarith

/-- Decay of `pohCompJ` to `0` at `∞` under exponential decay of `y` and `y'` and
asymptotic boundedness of `V`. -/
theorem pohCompJ_tendsto_zero (m : ℕ) (δ : ℝ) (V y : ℝ → ℝ)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hV : ∃ M : ℝ, ∀ᶠ r in atTop, |V r| ≤ M)
    (hy : ∀ r : ℝ, 1 ≤ r → |y r| + |deriv y r| ≤ C * Real.exp (-κ * r)) :
    Tendsto (pohCompJ m δ V y) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hV
  let K : ℝ := (1 / 2 + (m : ℝ) / 3 + |(m : ℝ) * (3 - (m : ℝ))| / 18 + max M 0 / 2) * C ^ 2 +
    (|δ| / 4) * C ^ 4
  have hK_tend : Tendsto (fun r : ℝ ↦ K * (pohWeightA m r * Real.exp (-(2 * κ) * r)))
      atTop (𝓝 0) := by
    have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4 * (m : ℝ)) / 3) (2 * κ)
      (by positivity)
    simpa only [pohWeightA_def, mul_zero] using hbase.const_mul K
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK_tend)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hM] with r hr hVr
  obtain ⟨hy_le, hdy_le, hexp_le⟩ := abs_y_and_deriv_le_exp hκ hr hy
  have ha_pos : 0 < pohWeightA m r := pohWeightA_pos m (lt_of_lt_of_le zero_lt_one hr)
  have hysq := sq_le_exp_of_abs_le hy_le
  have hdysq := sq_le_exp_of_abs_le hdy_le
  have hexp_sq : (Real.exp (-κ * r)) ^ 2 = Real.exp (-(2 * κ) * r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hy_dy : |y r| * |deriv y r| ≤ C ^ 2 * Real.exp (-(2 * κ) * r) := by
    calc |y r| * |deriv y r| ≤ (C * Real.exp (-κ * r)) * (C * Real.exp (-κ * r)) := by gcongr
      _ = C ^ 2 * Real.exp (-(2 * κ) * r) := by rw [← sq, mul_pow, hexp_sq]
  have hy4 : (y r) ^ 4 ≤ C ^ 4 * Real.exp (-(2 * κ) * r) := by
    have hexp4 : (Real.exp (-κ * r)) ^ 4 ≤ Real.exp (-(2 * κ) * r) := by
      have hsq1 : (Real.exp (-κ * r)) ^ 2 ≤ 1 := by
        nlinarith [hexp_le, Real.exp_pos (-κ * r)]
      have hsq2 : ((Real.exp (-κ * r)) ^ 2) ^ 2 ≤ (Real.exp (-κ * r)) ^ 2 := by
        nlinarith [hsq1, sq_nonneg (Real.exp (-κ * r))]
      rw [show (Real.exp (-κ * r)) ^ 4 = ((Real.exp (-κ * r)) ^ 2) ^ 2 by ring]
      exact hsq2.trans_eq hexp_sq
    calc (y r) ^ 4 = ((y r) ^ 2) ^ 2 := by ring
      _ = (|y r| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |y r| ^ 4 := by ring
      _ ≤ (C * Real.exp (-κ * r)) ^ 4 := by gcongr
      _ = C ^ 4 * (Real.exp (-κ * r)) ^ 4 := by rw [mul_pow]
      _ ≤ C ^ 4 * Real.exp (-(2 * κ) * r) := by gcongr
  have hb_le : |pohWeightB m r| ≤ ((m : ℝ) / 3) * pohWeightA m r := by
    rw [pohWeightB_apply, abs_mul, abs_of_pos ha_pos, abs_div,
      abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos (by positivity : 0 < 3 * r)]
    have hdiv_le : (m : ℝ) / (3 * r) ≤ (m : ℝ) / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact mul_le_mul_of_nonneg_right hdiv_le ha_pos.le
  have hc_le : |pohWeightC m r| ≤ (|(m : ℝ) * (3 - (m : ℝ))| / 9) * pohWeightA m r := by
    rw [pohWeightC_apply, abs_mul, abs_of_pos ha_pos, abs_div,
      abs_of_pos (by positivity : 0 < 9 * r ^ 2)]
    have hr2_ge : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have hdiv_le : |(m : ℝ) * (3 - (m : ℝ))| / (9 * r ^ 2) ≤ |(m : ℝ) * (3 - (m : ℝ))| / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg ((m : ℝ) * (3 - (m : ℝ)))]
    exact mul_le_mul_of_nonneg_right hdiv_le ha_pos.le
  have hV_max : |V r| ≤ max M 0 := le_trans hVr (le_max_left M 0)
  have hC0 : 0 ≤ C := hC.le
  rw [Real.norm_eq_abs, pohCompJ_apply]
  have htri : |pohWeightA m r / 2 * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r +
      pohWeightC m r / 2 * (y r) ^ 2 - pohWeightA m r / 2 * V r * (y r) ^ 2 +
      pohWeightA m r * δ / 4 * (y r) ^ 4| ≤
      |pohWeightA m r / 2 * (deriv y r) ^ 2| + |pohWeightB m r * y r * deriv y r| +
      |pohWeightC m r / 2 * (y r) ^ 2| + |pohWeightA m r / 2 * V r * (y r) ^ 2| +
      |pohWeightA m r * δ / 4 * (y r) ^ 4| := by
    linarith [abs_add_le (pohWeightA m r / 2 * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r +
      pohWeightC m r / 2 * (y r) ^ 2 - pohWeightA m r / 2 * V r * (y r) ^ 2)
      (pohWeightA m r * δ / 4 * (y r) ^ 4),
      abs_sub (pohWeightA m r / 2 * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r +
      pohWeightC m r / 2 * (y r) ^ 2) (pohWeightA m r / 2 * V r * (y r) ^ 2),
      abs_add_le (pohWeightA m r / 2 * (deriv y r) ^ 2 + pohWeightB m r * y r * deriv y r)
      (pohWeightC m r / 2 * (y r) ^ 2),
      abs_add_le (pohWeightA m r / 2 * (deriv y r) ^ 2) (pohWeightB m r * y r * deriv y r)]
  have h1 : |pohWeightA m r / 2 * (deriv y r) ^ 2| ≤
      (pohWeightA m r / 2) * (C ^ 2 * Real.exp (-(2 * κ) * r)) := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  have h2 : |pohWeightB m r * y r * deriv y r| ≤
      ((m : ℝ) / 3 * pohWeightA m r) * (C ^ 2 * Real.exp (-(2 * κ) * r)) := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul hb_le hy_dy (by positivity) (by positivity)
  have h3 : |pohWeightC m r / 2 * (y r) ^ 2| ≤
      ((|(m : ℝ) * (3 - (m : ℝ))| / 9 * pohWeightA m r) / 2) *
        (C ^ 2 * Real.exp (-(2 * κ) * r)) := by
    rw [abs_mul, abs_div, abs_two, abs_sq]
    exact mul_le_mul (div_le_div_of_nonneg_right hc_le two_pos.le) hysq
      (sq_nonneg _) (by positivity)
  have h4 : |pohWeightA m r / 2 * V r * (y r) ^ 2| ≤
      (pohWeightA m r / 2) * (max M 0) * (C ^ 2 * Real.exp (-(2 * κ) * r)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < pohWeightA m r / 2), abs_sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hV_max (by positivity)) hysq
      (sq_nonneg _) (by positivity)
  have h5 : |pohWeightA m r * δ / 4 * (y r) ^ 4| ≤
      (pohWeightA m r * |δ| / 4) * (C ^ 4 * Real.exp (-(2 * κ) * r)) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (4 : ℝ)), abs_mul,
      abs_of_pos ha_pos, abs_of_nonneg (by positivity : 0 ≤ (y r) ^ 4)]; gcongr
  linarith [show (pohWeightA m r / 2) * (C ^ 2 * Real.exp (-(2 * κ) * r)) +
      ((m : ℝ) / 3 * pohWeightA m r) * (C ^ 2 * Real.exp (-(2 * κ) * r)) +
      ((|(m : ℝ) * (3 - (m : ℝ))| / 9 * pohWeightA m r) / 2) *
        (C ^ 2 * Real.exp (-(2 * κ) * r)) +
      (pohWeightA m r / 2) * (max M 0) * (C ^ 2 * Real.exp (-(2 * κ) * r)) +
      (pohWeightA m r * |δ| / 4) * (C ^ 4 * Real.exp (-(2 * κ) * r)) =
      K * (pohWeightA m r * Real.exp (-(2 * κ) * r)) by dsimp [K]; ring]

/-- Decay of `a(r) * P(r)^2` to `0` at `∞` under exponential decay of `y₁, y₂`. -/
theorem pohWeightA_mul_P_sq_tendsto_zero (m : ℕ) (θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hy₁ : ∀ r : ℝ, 1 ≤ r → |y₁ r| + |deriv y₁ r| ≤ C * Real.exp (-κ * r))
    (hy₂ : ∀ r : ℝ, 1 ≤ r → |y₂ r| + |deriv y₂ r| ≤ C * Real.exp (-κ * r)) :
    Tendsto (fun r ↦ pohWeightA m r * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2) atTop (𝓝 0) := by
  let K : ℝ := ((|θ₁| + |θ₂|) * C ^ 2) ^ 2
  have hK_tend : Tendsto (fun r : ℝ ↦ K * (pohWeightA m r * Real.exp (-(4 * κ) * r)))
      atTop (𝓝 0) := by
    have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4 * (m : ℝ)) / 3) (4 * κ)
      (by positivity)
    simpa only [pohWeightA_def, mul_zero] using hbase.const_mul K
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK_tend)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have ha_pos : 0 < pohWeightA m r := pohWeightA_pos m (lt_of_lt_of_le zero_lt_one hr)
  have hP := abs_pohPotP_le_exp (θ₁ := θ₁) (θ₂ := θ₂) hκ hr hy₁ hy₂
  have hexp4 : (Real.exp (-(2 * κ) * r)) ^ 2 = Real.exp (-(4 * κ) * r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hC0 : 0 ≤ C := hC.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos, abs_pow]
  calc pohWeightA m r * |pohPotP θ₁ θ₂ y₁ y₂ r| ^ 2
      ≤ pohWeightA m r * ((|θ₁| + |θ₂|) * C ^ 2 * Real.exp (-(2 * κ) * r)) ^ 2 := by gcongr
    _ = K * (pohWeightA m r * Real.exp (-(4 * κ) * r)) := by dsimp [K]; rw [mul_pow, hexp4]; ring

/-- Decay of `pohCorrK` to `0` at `∞` under exponential decay of `y₁, y₂` and their
derivatives. -/
theorem pohCorrK_tendsto_zero (m : ℕ) (δ ε θ₁ θ₂ : ℝ) (y₁ y₂ : ℝ → ℝ)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hy₁ : ∀ r : ℝ, 1 ≤ r → |y₁ r| + |deriv y₁ r| ≤ C * Real.exp (-κ * r))
    (hy₂ : ∀ r : ℝ, 1 ≤ r → |y₂ r| + |deriv y₂ r| ≤ C * Real.exp (-κ * r)) :
    Tendsto (pohCorrK m δ ε θ₁ θ₂ y₁ y₂) atTop (𝓝 0) := by
  let V : ℝ → ℝ := fun s ↦ 1 - ε * pohPotP θ₁ θ₂ y₁ y₂ s
  have hV_bdd : ∃ M : ℝ, ∀ᶠ r in atTop, |V r| ≤ M := by
    refine ⟨1 + |ε| * (|θ₁| + |θ₂|) * C ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hP := abs_pohPotP_le_exp (θ₁ := θ₁) (θ₂ := θ₂) hκ hr hy₁ hy₂
    have hexp_le : Real.exp (-(2 * κ) * r) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [hκ.le])
    have hP1 : |pohPotP θ₁ θ₂ y₁ y₂ r| ≤ (|θ₁| + |θ₂|) * C ^ 2 := by
      calc |pohPotP θ₁ θ₂ y₁ y₂ r| ≤ (|θ₁| + |θ₂|) * C ^ 2 * Real.exp (-(2 * κ) * r) := hP
        _ ≤ (|θ₁| + |θ₂|) * C ^ 2 * 1 := by gcongr
        _ = (|θ₁| + |θ₂|) * C ^ 2 := mul_one _
    have hsub : |V r| ≤ 1 + |ε| * |pohPotP θ₁ θ₂ y₁ y₂ r| := by
      simpa only [abs_one, abs_mul] using abs_sub (1 : ℝ) (ε * pohPotP θ₁ θ₂ y₁ y₂ r)
    nlinarith [abs_nonneg ε]
  have hJ1 := pohCompJ_tendsto_zero m δ V y₁ hC hκ hV_bdd hy₁
  have hJ2 := pohCompJ_tendsto_zero m δ V y₂ hC hκ hV_bdd hy₂
  have hP2 := pohWeightA_mul_P_sq_tendsto_zero m θ₁ θ₂ y₁ y₂ hC hκ hy₁ hy₂
  rw [pohCorrK_def]
  have hsum : Tendsto (pohSumJ m δ θ₁ θ₂ V y₁ y₂) atTop (𝓝 0) := by
    rw [pohSumJ_def]
    simpa only [mul_zero, add_zero] using (hJ1.const_mul θ₁).add (hJ2.const_mul θ₂)
  have hcorr : Tendsto (fun r ↦ (ε * pohWeightA m r / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2)
      atTop (𝓝 0) := by
    have hcongr : (fun r ↦ (ε / 4) * (pohWeightA m r * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2)) =
        (fun r ↦ (ε * pohWeightA m r / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2) := by ext r; ring
    rw [← hcongr]
    simpa only [mul_zero] using hP2.const_mul (ε / 4)
  simpa only [sub_zero] using hsum.sub hcorr

end Asymptotics

/-! ### Positivity on `(0, ∞)` -/

section Positivity

private lemma pos_of_strictAntiOn_Ici_atTop {f : ℝ → ℝ} {a r : ℝ}
    (hanti : StrictAntiOn f (Set.Ici a)) (har : a ≤ r) (htend : Tendsto f atTop (𝓝 0)) :
    0 < f r := by
  have hr1 : f (r + 1) < f r :=
    hanti (Set.mem_Ici.mpr har) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hle : ∀ᶠ s in atTop, f s ≤ f (r + 1) := by
    filter_upwards [eventually_ge_atTop (r + 1)] with s hs
    exact hanti.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hs
  linarith [le_of_tendsto htend hle]

private lemma deriv_dim2_neg {K P : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hP : 0 < P s)
    (hKd : HasDerivAt K
      ((((2 - 1 : ℕ) : ℝ) * pohWeightA (2 - 1) s * P s / (3 * s)) *
        ((3 - ((2 - 1 : ℕ) : ℝ)) * (2 * ((2 - 1 : ℕ) : ℝ) - 3) / (9 * s ^ 2) - 1)) s) :
    deriv K s < 0 := by
  rw [hKd.deriv]
  have ha : 0 < pohWeightA 1 s := pohWeightA_pos 1 hs
  have hcoef : ((((2 - 1 : ℕ) : ℝ) * pohWeightA (2 - 1) s * P s / (3 * s)) *
      ((3 - ((2 - 1 : ℕ) : ℝ)) * (2 * ((2 - 1 : ℕ) : ℝ) - 3) / (9 * s ^ 2) - 1)) =
      (pohWeightA 1 s * P s / (3 * s)) * (-(2 / (9 * s ^ 2)) - 1) := by
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21, Nat.cast_one]
    ring
  rw [hcoef]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith [show 0 < 2 / (9 * s ^ 2) by positivity])

private lemma deriv_dim3_formula {K P : ℝ → ℝ} {s : ℝ}
    (hKd : HasDerivAt K
      ((((3 - 1 : ℕ) : ℝ) * pohWeightA (3 - 1) s * P s / (3 * s)) *
        ((3 - ((3 - 1 : ℕ) : ℝ)) * (2 * ((3 - 1 : ℕ) : ℝ) - 3) / (9 * s ^ 2) - 1)) s) :
    deriv K s = (2 * pohWeightA 2 s * P s / (3 * s)) * (1 / (9 * s ^ 2) - 1) := by
  rw [hKd.deriv]; norm_num

/-- Strict positivity of both `pohCorrK` and `pohSumJ` on `(0, ∞)` in
dimensions `2` and `3`. -/
theorem pohCorrK_pos_and_pohSumJ_pos (N : ℕ) (hN : N = 2 ∨ N = 3)
    (δ ε θ₁ θ₂ : ℝ) (hε : 0 < ε) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (y₁ y₂ : ℝ → ℝ)
    (hy_pos : ∀ r : ℝ, 0 < r → 0 < y₁ r ∧ 0 < y₂ r)
    (hK_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂)
        ((((N - 1 : ℕ) : ℝ) * pohWeightA (N - 1) r * pohPotP θ₁ θ₂ y₁ y₂ r / (3 * r)) *
          ((3 - ((N - 1 : ℕ) : ℝ)) * (2 * ((N - 1 : ℕ) : ℝ) - 3) / (9 * r ^ 2) - 1)) r)
    (hK_atTop : Tendsto (pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂) atTop (𝓝 0))
    (hK_zero : N = 3 → Tendsto (pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂) (𝓝[>] 0) (𝓝 0)) :
    ∀ r : ℝ, 0 < r →
      0 < pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂ r ∧
        0 < pohSumJ (N - 1) δ θ₁ θ₂ (fun s ↦ 1 - ε * pohPotP θ₁ θ₂ y₁ y₂ s) y₁ y₂ r := by
  let K := pohCorrK (N - 1) δ ε θ₁ θ₂ y₁ y₂
  have hK_cont : ContinuousOn K (Set.Ioi 0) :=
    fun r hr ↦ (hK_deriv r hr).continuousAt.continuousWithinAt
  have hP_pos : ∀ r : ℝ, 0 < r → 0 < pohPotP θ₁ θ₂ y₁ y₂ r := fun r hr ↦ by
    obtain ⟨hy1, hy2⟩ := hy_pos r hr; rw [pohPotP_apply]; positivity
  have hK_pos : ∀ r : ℝ, 0 < r → 0 < K r := by
    rcases hN with rfl | rfl
    · intro r hr
      have hanti : StrictAntiOn K (Set.Ici (r / 2)) :=
        strictAntiOn_of_deriv_neg (convex_Ici (r / 2))
          (hK_cont.mono fun s hs ↦ show 0 < s by linarith [Set.mem_Ici.mp hs])
          fun s hs ↦ by
            rw [interior_Ici] at hs
            have hs_pos : 0 < s := by linarith [Set.mem_Ioi.mp hs]
            exact deriv_dim2_neg hs_pos (hP_pos s hs_pos) (hK_deriv s hs_pos)
      exact pos_of_strictAntiOn_Ici_atTop hanti (by linarith) hK_atTop
    · intro r hr
      by_cases hr_le : r ≤ 1 / 3
      · have hmono : StrictMonoOn K (Set.Ioc 0 (1 / 3 : ℝ)) := by
          refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 3))
            (hK_cont.mono Set.Ioc_subset_Ioi_self) fun s hs ↦ ?_
          rw [interior_Ioc] at hs
          have hs0 : 0 < s := hs.1
          rw [deriv_dim3_formula (hK_deriv s hs0)]
          have ha : 0 < pohWeightA 2 s := pohWeightA_pos 2 hs0
          have hP : 0 < pohPotP θ₁ θ₂ y₁ y₂ s := hP_pos s hs0
          have hsq : 9 * s ^ 2 < 1 := by nlinarith [hs0, hs.2]
          exact mul_pos (by positivity) (sub_pos.mpr ((one_lt_div (by positivity)).mpr hsq))
        have hlt : K (r / 2) < K r := hmono ⟨by linarith, by linarith⟩ ⟨hr, hr_le⟩ (by linarith)
        have hle_nhds : ∀ᶠ s in 𝓝[>] (0 : ℝ), K s ≤ K (r / 2) := by
          have hmem : Set.Ioo (0 : ℝ) (r / 2) ∈ 𝓝[>] (0 : ℝ) :=
            inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
          filter_upwards [hmem] with s hs
          exact (hmono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith, by linarith⟩ hs.2).le
        linarith [le_of_tendsto (hK_zero rfl) hle_nhds]
      · have hanti : StrictAntiOn K (Set.Ici (1 / 3 : ℝ)) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici (1 / 3))
            (hK_cont.mono fun s hs ↦ lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hs))
            fun s hs ↦ ?_
          rw [interior_Ici] at hs
          have hs_pos : 0 < s := lt_trans (by norm_num) hs
          rw [deriv_dim3_formula (hK_deriv s hs_pos)]
          have ha : 0 < pohWeightA 2 s := pohWeightA_pos 2 hs_pos
          have hP : 0 < pohPotP θ₁ θ₂ y₁ y₂ s := hP_pos s hs_pos
          have hsq : 1 < 9 * s ^ 2 := by nlinarith [Set.mem_Ioi.mp hs]
          exact mul_neg_of_pos_of_neg (by positivity)
            (sub_neg.mpr ((div_lt_one (by positivity)).mpr hsq))
        exact pos_of_strictAntiOn_Ici_atTop hanti (le_of_not_ge hr_le) hK_atTop
  intro r hr
  refine ⟨hK_pos r hr, ?_⟩
  have hKval := pohCorrK_apply (N - 1) δ ε θ₁ θ₂ y₁ y₂ r
  have ha : 0 < pohWeightA (N - 1) r := pohWeightA_pos (N - 1) hr
  have hcorr_nonneg : 0 ≤ (ε * pohWeightA (N - 1) r / 4) * (pohPotP θ₁ θ₂ y₁ y₂ r) ^ 2 := by
    positivity
  linarith [hK_pos r hr]

end Positivity

end Papers.arxiv_2607_28279
