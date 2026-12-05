module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.GamblerRuin.GeneratingFunction
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reflected Simple Symmetric Random Walk Generating Functions

This module formalizes the hitting-time generating function for a simple symmetric random walk on
`ℤ` with a reflecting barrier at `-a` (`a ≥ 0`), together with the hyperbolic parameterization and
near-critical asymptotic expansion used in the study of the range of the once-reinforced random
walk on the half-line.

## Main declarations

* `Papers.«arxiv-2602.10721».rParam`, `Papers.«arxiv-2602.10721».rParamNeg`: characteristic roots
  `r_s = (1 + √(1 - s²)) / s` and `r₂(s) = (1 - √(1 - s²)) / s` for `s ∈ (0, 1)`.
* `Papers.«arxiv-2602.10721».reflectedWalkGenFun`: closed-form generating function
  `(r_s^x + r_s^{-(2a+x)}) / (r_s^b + r_s^{-(2a+b)})`.
* `Papers.«arxiv-2602.10721».reflectedWalkKernel`, `Papers.«arxiv-2602.10721».IsReflectedSSWalk`:
  Markov kernel on `ℤ` with deterministic reflection `-a ↦ -a + 1` and symmetric `±1` steps above
  `-a`, and the general filtration-adapted process predicate.
* `Papers.«arxiv-2602.10721».reflectedWalkKernel_hitBeforeGenFun_eq`,
  `Papers.«arxiv-2602.10721».reflectedWalk_hitTime_pgf`: almost-sure finiteness of the first
  hitting time `T_b` and the exact generating function formula for any `IsReflectedSSWalk`.
* `Papers.«arxiv-2602.10721».gFun`, `Papers.«arxiv-2602.10721».GFun`,
  `Papers.«arxiv-2602.10721».dFun`, `Papers.«arxiv-2602.10721».phiFun`,
  `Papers.«arxiv-2602.10721».fFun`: auxiliary generating functions, hyperbolic identities, and
  quantitative near-`1` asymptotic bounds for `f_t = d_{1-t}`.

## Source correspondence

* Section 2.1 (Lemma 2.2, `\label{lem-3.2}` and equations `(2.3)`–`(2.13)` in
  `Hu-Ma-Song-Wang-3-6-1.tex`, `arXiv:2602.10721v2`):
  `rParam`, `rParamNeg`, `reflectedWalkGenFun`, `reflectedWalkKernel`, `IsReflectedSSWalk`,
  `reflectedWalk_hitTime_pgf`, `gFun`, `GFun`.
* Section 3 (equations `(3.1)`–`(3.4)`):
  `dFun`, `phiFun`, `cosh_dFun`, `sinh_dFun`, `tanh_eq_phiFun`, `gFun_eq_cosh_sub_tanh_sinh`,
  `gFun_eq_phiFun`, `GFun_eq_phiFun`, `fFun`, `abs_fFun_sub_sqrt_le`, `fFun_isBigO_sub_sqrt`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2602_10721

/-! ### 1. Characteristic parameters and reflected-walk generating function -/

section ParametersAndFormula

/-- Characteristic parameter `r_s = (1 + √(1 - s²)) / s` for the reflected random walk. -/
noncomputable def rParam (s : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - s ^ 2)) / s

/-- Definitional unfolding of `rParam`. -/
theorem rParam_def (s : ℝ) :
    rParam s = (1 + Real.sqrt (1 - s ^ 2)) / s := by rfl

/-- Reciprocal characteristic parameter `r₂(s) = (1 - √(1 - s²)) / s`. -/
noncomputable def rParamNeg (s : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - s ^ 2)) / s

/-- Definitional unfolding of `rParamNeg`. -/
theorem rParamNeg_def (s : ℝ) :
    rParamNeg s = (1 - Real.sqrt (1 - s ^ 2)) / s := by rfl

/-- Closed-form hitting-time generating function
`(r_s^x + r_s^{-(2a+x)}) / (r_s^b + r_s^{-(2a+b)})` from starting state `x` to target `b`
with reflecting barrier at `-a`. -/
noncomputable def reflectedWalkGenFun (a b x : ℤ) (s : ℝ) : ℝ :=
  ((rParam s) ^ x + (rParam s) ^ (-(2 * a + x))) /
    ((rParam s) ^ b + (rParam s) ^ (-(2 * a + b)))

/-- Definitional unfolding of `reflectedWalkGenFun`. -/
theorem reflectedWalkGenFun_def (a b x : ℤ) (s : ℝ) :
    reflectedWalkGenFun a b x s =
      ((rParam s) ^ x + (rParam s) ^ (-(2 * a + x))) /
        ((rParam s) ^ b + (rParam s) ^ (-(2 * a + b))) := by rfl

private lemma one_sub_sq_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < 1 - s ^ 2 := by
  nlinarith

/-- For `s ∈ (0, 1)`, `1 < rParam s`. -/
theorem one_lt_rParam {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 1 < rParam s := by
  rw [rParam_def, one_lt_div hs0]
  have hsq : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hs0 hs1)
  linarith

/-- For `s ∈ (0, 1)`, `0 < rParam s`. -/
theorem rParam_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < rParam s :=
  zero_lt_one.trans (one_lt_rParam hs0 hs1)

/-- For `s ∈ (0, 1)`, `rParam s ≠ 0`. -/
theorem rParam_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : rParam s ≠ 0 :=
  (rParam_pos hs0 hs1).ne'

/-- Product relation `rParam s * rParamNeg s = 1` for `s ∈ (0, 1)`. -/
theorem rParam_mul_rParamNeg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rParam s * rParamNeg s = 1 := by
  rw [rParam_def, rParamNeg_def]
  have hsq : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 :=
    Real.sq_sqrt (one_sub_sq_pos hs0 hs1).le
  field_simp [hs0.ne']
  linear_combination -hsq

/-- For `s ∈ (0, 1)`, `rParamNeg s = (rParam s)⁻¹`. -/
theorem rParamNeg_eq_inv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rParamNeg s = (rParam s)⁻¹ :=
  eq_inv_of_mul_eq_one_right (rParam_mul_rParamNeg hs0 hs1)

/-- For `s ∈ (0, 1)`, `0 < rParamNeg s`. -/
theorem rParamNeg_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < rParamNeg s := by
  rw [rParamNeg_eq_inv hs0 hs1]
  exact inv_pos.mpr (rParam_pos hs0 hs1)

/-- For `s ∈ (0, 1)`, `rParamNeg s < 1`. -/
theorem rParamNeg_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : rParamNeg s < 1 := by
  rw [rParamNeg_eq_inv hs0 hs1]
  exact inv_lt_one_of_one_lt₀ (one_lt_rParam hs0 hs1)

/-- Sum of reciprocals `rParam s + (rParam s)⁻¹ = 2 / s` for `s ∈ (0, 1)`. -/
theorem rParam_add_inv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rParam s + (rParam s)⁻¹ = 2 / s := by
  rw [← rParamNeg_eq_inv hs0 hs1, rParam_def, rParamNeg_def]
  ring

/-- Characteristic quadratic identity `r_s = (s / 2) * r_s² + s / 2` for `s ∈ (0, 1)`. -/
theorem rParam_quadratic {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rParam s = (s / 2) * (rParam s) ^ 2 + s / 2 := by
  have h := rParam_add_inv hs0 hs1
  have hr : rParam s ≠ 0 := rParam_ne_zero hs0 hs1
  field_simp [hs0.ne', hr] at h ⊢
  linarith

/-- Characteristic quadratic identity for `rParamNeg s` when `s ∈ (0, 1)`. -/
theorem rParamNeg_quadratic {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rParamNeg s = (s / 2) * (rParamNeg s) ^ 2 + s / 2 := by
  have h := rParam_add_inv hs0 hs1
  rw [← rParamNeg_eq_inv hs0 hs1] at h
  have hr : rParamNeg s ≠ 0 := (rParamNeg_pos hs0 hs1).ne'
  have hinv : (rParamNeg s)⁻¹ = rParam s := by
    rw [rParamNeg_eq_inv hs0 hs1, inv_inv]
  have h' : (rParamNeg s)⁻¹ + rParamNeg s = 2 / s := by linarith
  field_simp [hs0.ne', hr] at h' ⊢
  linarith

/-- Boundary reflection identity `1 - s * r_s = s * r_s⁻¹ - 1` for `s ∈ (0, 1)`. -/
theorem one_sub_mul_rParam {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    1 - s * rParam s = s * (rParam s)⁻¹ - 1 := by
  have h := rParam_add_inv hs0 hs1
  have h2 : s * (rParam s + (rParam s)⁻¹) = 2 := by
    rw [h]
    field_simp [hs0.ne']
  linarith

/-- Boundary reflection identity for `rParamNeg s` when `s ∈ (0, 1)`. -/
theorem one_sub_mul_rParamNeg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    1 - s * rParamNeg s = s * (rParamNeg s)⁻¹ - 1 := by
  rw [rParamNeg_eq_inv hs0 hs1, inv_inv]
  linarith [one_sub_mul_rParam hs0 hs1]

/-- Positivity of the denominator in `reflectedWalkGenFun` for `s ∈ (0, 1)`. -/
theorem reflectedWalkGenFun_denom_pos (a b : ℤ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < (rParam s) ^ b + (rParam s) ^ (-(2 * a + b)) := by
  have hr : 0 < rParam s := rParam_pos hs0 hs1
  positivity

/-- Boundary value at the target `x = b`: `reflectedWalkGenFun a b b s = 1`. -/
@[simp, grind =]
theorem reflectedWalkGenFun_self (a b : ℤ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    reflectedWalkGenFun a b b s = 1 := by
  rw [reflectedWalkGenFun_def]
  exact div_self (reflectedWalkGenFun_denom_pos a b hs0 hs1).ne'

/-- Left reflecting boundary equation `U_{-a}(s) = s * U_{-a+1}(s)`. -/
theorem reflectedWalkGenFun_neg_boundary (a b : ℤ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    reflectedWalkGenFun a b (-a) s = s * reflectedWalkGenFun a b (-a + 1) s := by
  have hr : rParam s ≠ 0 := rParam_ne_zero hs0 hs1
  have hadd : rParam s + (rParam s)⁻¹ = 2 / s := rParam_add_inv hs0 hs1
  have hexp1 : -(2 * a + -a) = -a := by ring
  have hexp3 : -(2 * a + (-a + 1)) = -a + (-1 : ℤ) := by ring
  rw [reflectedWalkGenFun_def, reflectedWalkGenFun_def, hexp1, hexp3,
    zpow_add₀ hr (-a) 1, zpow_add₀ hr (-a) (-1), zpow_one, zpow_neg_one]
  have hnum : (rParam s) ^ (-a) + (rParam s) ^ (-a) =
      s * ((rParam s) ^ (-a) * rParam s + (rParam s) ^ (-a) * (rParam s)⁻¹) := by
    calc (rParam s) ^ (-a) + (rParam s) ^ (-a)
        = (rParam s) ^ (-a) * 2 := by ring
      _ = (rParam s) ^ (-a) * (s * (2 / s)) := by field_simp [hs0.ne']
      _ = (rParam s) ^ (-a) * (s * (rParam s + (rParam s)⁻¹)) := by rw [← hadd]
      _ = s * ((rParam s) ^ (-a) * rParam s + (rParam s) ^ (-a) * (rParam s)⁻¹) := by ring
  rw [hnum, mul_div_assoc']

/-- Interior discounted harmonic recurrence for `reflectedWalkGenFun`. -/
theorem reflectedWalkGenFun_recurrence (a b x : ℤ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    reflectedWalkGenFun a b x s =
      (s / 2) * reflectedWalkGenFun a b (x + 1) s +
        (s / 2) * reflectedWalkGenFun a b (x - 1) s := by
  have hr : rParam s ≠ 0 := rParam_ne_zero hs0 hs1
  have hadd : (s / 2) * (rParam s + (rParam s)⁻¹) = 1 := by
    rw [rParam_add_inv hs0 hs1]; field_simp [hs0.ne']
  have hz : ∀ y : ℤ,
      (s / 2) * (rParam s) ^ (y + 1) + (s / 2) * (rParam s) ^ (y - 1) = (rParam s) ^ y := by
    intro y
    rw [sub_eq_add_neg, zpow_add₀ hr y 1, zpow_add₀ hr y (-1), zpow_one, zpow_neg_one]
    calc (s / 2) * ((rParam s) ^ y * rParam s) + (s / 2) * ((rParam s) ^ y * (rParam s)⁻¹)
        = (rParam s) ^ y * ((s / 2) * (rParam s + (rParam s)⁻¹)) := by ring
      _ = (rParam s) ^ y * 1 := by rw [hadd]
      _ = (rParam s) ^ y := mul_one _
  have h1 := hz x
  have h2 := hz (-(2 * a + x))
  have hm1 : -(2 * a + (x + 1)) = -(2 * a + x) - 1 := by ring
  have hp1 : -(2 * a + (x - 1)) = -(2 * a + x) + 1 := by ring
  rw [reflectedWalkGenFun_def, reflectedWalkGenFun_def, reflectedWalkGenFun_def, hm1, hp1]
  set D := (rParam s) ^ b + (rParam s) ^ (-(2 * a + b))
  calc ((rParam s) ^ x + (rParam s) ^ (-(2 * a + x))) / D
      = (((s / 2) * (rParam s) ^ (x + 1) + (s / 2) * (rParam s) ^ (x - 1)) +
          ((s / 2) * (rParam s) ^ (-(2 * a + x) + 1) +
            (s / 2) * (rParam s) ^ (-(2 * a + x) - 1))) / D := by rw [h1, h2]
    _ = (s / 2) * (((rParam s) ^ (x + 1) + (rParam s) ^ (-(2 * a + x) - 1)) / D) +
          (s / 2) * (((rParam s) ^ (x - 1) + (rParam s) ^ (-(2 * a + x) + 1)) / D) := by ring

/-- Nonnegativity of `reflectedWalkGenFun` for `s ∈ (0, 1)`. -/
theorem reflectedWalkGenFun_nonneg (a b x : ℤ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 ≤ reflectedWalkGenFun a b x s := by
  have hr : 0 < rParam s := rParam_pos hs0 hs1
  rw [reflectedWalkGenFun_def]
  positivity

private lemma zpow_add_neg_mono {r : ℝ} (hr : 1 ≤ r) {u v : ℤ} (hu : 0 ≤ u) (huv : u ≤ v) :
    r ^ u + r ^ (-u) ≤ r ^ v + r ^ (-v) := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hdiff :
      (r ^ v + r ^ (-v)) - (r ^ u + r ^ (-u)) =
        (r ^ v - r ^ u) * (1 - r ^ (-(u + v))) := by
    have hne : r ≠ 0 := hrpos.ne'
    have h1 : r ^ v * r ^ (-(u + v)) = r ^ (-u) := by
      rw [← zpow_add₀ hne]; congr 1; ring
    have h2 : r ^ u * r ^ (-(u + v)) = r ^ (-v) := by
      rw [← zpow_add₀ hne]; congr 1; ring
    linarith
  have hpow1 : r ^ u ≤ r ^ v := by
    have hv : 0 ≤ v := hu.trans huv
    lift u to ℕ using hu
    lift v to ℕ using hv
    simp only [zpow_natCast]
    exact pow_le_pow_right₀ hr (Int.ofNat_le.mp huv)
  have hpow2 : r ^ (-(u + v)) ≤ 1 := by
    have huv0 : 0 ≤ u + v := by omega
    lift (u + v) to ℕ using huv0 with k hk
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  linarith [mul_nonneg (sub_nonneg.mpr hpow1) (sub_nonneg.mpr hpow2)]

/-- Upper bound `reflectedWalkGenFun a b x s ≤ 1` for `-a ≤ x ≤ b` and `s ∈ (0, 1)`. -/
theorem reflectedWalkGenFun_le_one {a b x : ℤ} (hax : -a ≤ x) (hxb : x ≤ b)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    reflectedWalkGenFun a b x s ≤ 1 := by
  rw [reflectedWalkGenFun_def]
  refine (div_le_one (reflectedWalkGenFun_denom_pos a b hs0 hs1)).mpr ?_
  have hr : rParam s ≠ 0 := rParam_ne_zero hs0 hs1
  have h1lt : 1 ≤ rParam s := (one_lt_rParam hs0 hs1).le
  have hfact : ∀ y : ℤ, (rParam s) ^ y + (rParam s) ^ (-(2 * a + y)) =
      (rParam s) ^ (-a) * ((rParam s) ^ (y + a) + (rParam s) ^ (-(y + a))) := fun y ↦ by
    rw [mul_add, ← zpow_add₀ hr, ← zpow_add₀ hr]
    congr 2 <;> ring
  rw [hfact x, hfact b]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (rParam_pos hs0 hs1).le _)
  exact zpow_add_neg_mono h1lt (by omega) (by omega)

/-- Limit `reflectedWalkGenFun a b x s → 1` as `s → 1⁻`. -/
theorem tendsto_reflectedWalkGenFun_one (a b x : ℤ) :
    Tendsto (fun s ↦ reflectedWalkGenFun a b x s) (𝓝[<] 1) (𝓝 1) := by
  have hr_cont : ContinuousAt rParam 1 := by
    have hnum : ContinuousAt (fun s : ℝ ↦ 1 + Real.sqrt (1 - s ^ 2)) 1 :=
      continuousAt_const.add ((continuous_const.sub (continuous_pow 2)).sqrt.continuousAt)
    have hr_fn : ((fun s : ℝ ↦ 1 + Real.sqrt (1 - s ^ 2)) / id) = rParam := rfl
    have hdiv := hnum.div continuousAt_id (by norm_num)
    rwa [hr_fn] at hdiv
  have hr1 : rParam 1 = 1 := by norm_num [rParam_def]
  have hpow : ∀ z : ℤ, Tendsto (fun s ↦ (rParam s) ^ z) (𝓝 1) (𝓝 1) := fun z ↦ by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ z) (rParam 1) :=
      continuousAt_zpow₀ _ _ (Or.inl (by norm_num [hr1]))
    have hcomp : ContinuousAt (fun s ↦ (rParam s) ^ z) 1 := hc.comp hr_cont
    simpa [hr1] using hcomp.tendsto
  have hgen : Tendsto (fun s ↦ reflectedWalkGenFun a b x s) (𝓝 1) (𝓝 1) := by
    have hnum := (hpow x).add (hpow (-(2 * a + x)))
    have hden := (hpow b).add (hpow (-(2 * a + b)))
    have hdiv := hnum.div hden (by norm_num)
    have hfn :
        ((fun s ↦ (rParam s) ^ x + (rParam s) ^ (-(2 * a + x))) /
          (fun s ↦ (rParam s) ^ b + (rParam s) ^ (-(2 * a + b)))) =
          fun s ↦ reflectedWalkGenFun a b x s := by
      ext s; exact (reflectedWalkGenFun_def a b x s).symm
    change Tendsto
      ((fun s ↦ (rParam s) ^ x + (rParam s) ^ (-(2 * a + x))) /
        (fun s ↦ (rParam s) ^ b + (rParam s) ^ (-(2 * a + b)))) (𝓝 1) (𝓝 ((1 + 1) / (1 + 1)))
      at hdiv
    rw [hfn] at hdiv
    simpa using hdiv
  exact hgen.mono_left nhdsWithin_le_nhds

/-- **Discrete Neumann–Dirichlet uniqueness**: any function `u : ℤ → ℝ` on `[-a, b]` solving the
reflection boundary condition at `-a`, the unit Dirichlet condition at `b`, and the interior
discounted harmonic equation agrees with `reflectedWalkGenFun a b · s` on `[-a, b]`. -/
theorem eq_reflectedWalkGenFun_of_recurrence {a b : ℤ} (hab : -a < b)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {u : ℤ → ℝ}
    (hub : u b = 1) (hua : u (-a) = s * u (-a + 1))
    (hrec : ∀ z : ℤ, -a < z → z < b → u z = (s / 2) * u (z + 1) + (s / 2) * u (z - 1)) :
    ∀ z : ℤ, -a ≤ z → z ≤ b → u z = reflectedWalkGenFun a b z s := by
  let v : ℤ → ℝ := fun z ↦ reflectedWalkGenFun a b z s
  let d : ℤ → ℝ := fun z ↦ u z - v z
  let I : Finset ℤ := Finset.Icc (-a) b
  have hne : I.Nonempty := ⟨b, Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩⟩
  let M : ℝ := I.sup' hne fun z ↦ |d z|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (d b))
    (Finset.le_sup' (fun z ↦ |d z|) (Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩))
  have hvb : v b = 1 := reflectedWalkGenFun_self a b hs0 hs1
  have hva : v (-a) = s * v (-a + 1) := reflectedWalkGenFun_neg_boundary a b hs0 hs1
  have hM_bound : ∀ z ∈ I, |d z| ≤ |s| * M := fun z hz ↦ by
    rw [Finset.mem_Icc] at hz
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · simp only [d, hub, hvb, sub_self, abs_zero]; positivity
    · rcases eq_or_lt_of_le hz.1 with rfl | hza
      · have hd_a : d (-a) = s * d (-a + 1) := by dsimp only [d]; linarith
        have hle1 : |d (-a + 1)| ≤ M :=
          Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [hd_a, abs_mul]
        exact mul_le_mul_of_nonneg_left hle1 (abs_nonneg s)
      · have hle1 : |d (z + 1)| ≤ M :=
          Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hle2 : |d (z - 1)| ≤ M :=
          Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hvz := reflectedWalkGenFun_recurrence a b z hs0 hs1
        have hdz : d z = (s / 2) * d (z + 1) + (s / 2) * d (z - 1) := by
          dsimp only [d]; linarith [hrec z hza hzb, hvz]
        calc |d z|
            ≤ |(s / 2) * d (z + 1)| + |(s / 2) * d (z - 1)| := by
              rw [hdz]; exact abs_add_le _ _
          _ = (|s| / 2) * |d (z + 1)| + (|s| / 2) * |d (z - 1)| := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (|s| / 2) * M + (|s| / 2) * M := by
              have hs_half : 0 ≤ |s| / 2 := by positivity
              nlinarith
          _ = |s| * M := by ring
  have hsabs : |s| < 1 := abs_lt.mpr ⟨by linarith, hs1⟩
  have hM_zero : M = 0 := by nlinarith [Finset.sup'_le hne _ hM_bound]
  intro z hza hzb
  have hdz_le : |d z| ≤ 0 :=
    hM_zero ▸ Finset.le_sup' (fun y ↦ |d y|) (Finset.mem_Icc.mpr ⟨hza, hzb⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdz_le (abs_nonneg _)))

end ParametersAndFormula

/-! ### 2. Reflected simple symmetric random walk kernel, process, and Lemma 3.2 -/

section ReflectedWalkProcess

/-- Transition kernel on `ℤ` of the simple symmetric random walk with reflecting barrier at `-a`:
from any `z ≤ -a` it jumps deterministically to `-a + 1`; from `z > -a` it moves to `z + 1` or
`z - 1` each with probability `1 / 2`. -/
noncomputable def reflectedWalkKernel (a : ℤ) : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun z ↦
    if z ≤ -a then Measure.dirac (-a + 1)
    else bernoulliMeasure (z + 1) (z - 1) ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `reflectedWalkKernel`. -/
theorem reflectedWalkKernel_def (a : ℤ) :
    reflectedWalkKernel a = Kernel.ofFunOfCountable fun z ↦
      if z ≤ -a then Measure.dirac (-a + 1)
      else bernoulliMeasure (z + 1) (z - 1) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rfl

/-- Application of `reflectedWalkKernel` on `z`. -/
theorem reflectedWalkKernel_apply (a z : ℤ) :
    reflectedWalkKernel a z =
      if z ≤ -a then Measure.dirac (-a + 1)
      else bernoulliMeasure (z + 1) (z - 1) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rfl

instance (a : ℤ) : IsMarkovKernel (reflectedWalkKernel a) :=
  ⟨fun z ↦ by rw [reflectedWalkKernel_apply]; split_ifs <;> infer_instance⟩

/-- At or below `-a`, `reflectedWalkKernel a` moves deterministically to `-a + 1`. -/
@[simp, grind =]
theorem reflectedWalkKernel_apply_of_le (a : ℤ) {z : ℤ} (hz : z ≤ -a) :
    reflectedWalkKernel a z = Measure.dirac (-a + 1) := by
  rw [reflectedWalkKernel_apply, ite_eq_left hz]

/-- At the barrier `-a`, `reflectedWalkKernel a (-a)` is `Measure.dirac (-a + 1)`. -/
@[grind =]
theorem reflectedWalkKernel_apply_neg (a : ℤ) :
    reflectedWalkKernel a (-a) = Measure.dirac (-a + 1) :=
  reflectedWalkKernel_apply_of_le a le_rfl

/-- Strictly above `-a`, `reflectedWalkKernel a z` is the symmetric Bernoulli step `z ± 1`. -/
theorem reflectedWalkKernel_apply_of_gt (a : ℤ) {z : ℤ} (hz : -a < z) :
    reflectedWalkKernel a z =
      bernoulliMeasure (z + 1) (z - 1) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [reflectedWalkKernel_apply, ite_eq_right (not_le.mpr hz)]

/-- Integral against `reflectedWalkKernel a` at `-a`. -/
theorem integral_reflectedWalkKernel_neg (a : ℤ) (f : ℤ → ℝ) :
    ∫ y, f y ∂reflectedWalkKernel a (-a) = f (-a + 1) := by
  rw [reflectedWalkKernel_apply_neg, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]

/-- Integral against `reflectedWalkKernel a` strictly above `-a`. -/
theorem integral_reflectedWalkKernel_of_gt (a : ℤ) {z : ℤ} (hz : -a < z) (f : ℤ → ℝ) :
    ∫ y, f y ∂reflectedWalkKernel a z = (1 / 2 : ℝ) * f (z + 1) + (1 / 2 : ℝ) * f (z - 1) := by
  rw [reflectedWalkKernel_apply_of_gt a hz, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  change (1 / 2 : ℝ) * f (z + 1) + (1 - (1 / 2 : ℝ)) * f (z - 1) = _
  ring

/-- Transition probability to `-a + 1` from `-a`. -/
theorem reflectedWalkKernel_apply_singleton_neg (a : ℤ) :
    (reflectedWalkKernel a (-a)).real {-a + 1} = 1 := by
  rw [reflectedWalkKernel_apply_neg, measureReal_def]
  simp

/-- Transition probability to `z + 1` from `z > -a`. -/
theorem reflectedWalkKernel_apply_singleton_add_one (a : ℤ) {z : ℤ} (hz : -a < z) :
    (reflectedWalkKernel a z).real {z + 1} = 1 / 2 := by
  rw [reflectedWalkKernel_apply_of_gt a hz, measureReal_def,
    bernoulliMeasure_apply_of_mem_of_notMem ⟨1 / 2, by norm_num, by norm_num⟩
      (measurableSet_singleton _) (by simp) (by simp; omega)]
  simp

/-- Transition probability to `z - 1` from `z > -a`. -/
theorem reflectedWalkKernel_apply_singleton_sub_one (a : ℤ) {z : ℤ} (hz : -a < z) :
    (reflectedWalkKernel a z).real {z - 1} = 1 / 2 := by
  rw [reflectedWalkKernel_apply_of_gt a hz, measureReal_def,
    bernoulliMeasure_apply_of_notMem_of_mem ⟨1 / 2, by norm_num, by norm_num⟩
      (measurableSet_singleton _) (by simp; omega) (by simp)]
  norm_num

/-- **Generating function for the canonical reflected walk kernel**: for `-a ≤ x ≤ b` and
`s ∈ (0, 1)`, `(reflectedWalkKernel a).hitBeforeGenFun {b} ∅ x s = reflectedWalkGenFun a b x s`. -/
theorem reflectedWalkKernel_hitBeforeGenFun_eq {a b x : ℤ} (hax : -a ≤ x) (hxb : x ≤ b)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (reflectedWalkKernel a).hitBeforeGenFun {b} ∅ x s = reflectedWalkGenFun a b x s := by
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · rw [Kernel.hitBeforeGenFun_of_mem_left _ MeasurableSet.of_discrete MeasurableSet.of_discrete
      (Set.mem_singleton _), reflectedWalkGenFun_self a x hs0 hs1]
  · have hab : -a < b := lt_of_le_of_lt hax hlt
    have hsabs : |s| < 1 := abs_lt.mpr ⟨by linarith, hs1⟩
    let u : ℤ → ℝ := fun z ↦ (reflectedWalkKernel a).hitBeforeGenFun {b} ∅ z s
    have hub : u b = 1 :=
      Kernel.hitBeforeGenFun_of_mem_left _ MeasurableSet.of_discrete MeasurableSet.of_discrete
        (Set.mem_singleton b) s
    have hua : u (-a) = s * u (-a + 1) := by
      have ha_not : -a ∉ ({b} : Set ℤ) ∪ ∅ := by simp [hab.ne]
      dsimp only [u]
      rw [Kernel.hitBeforeGenFun_eq_mul_integral _ MeasurableSet.of_discrete
        MeasurableSet.of_discrete ha_not hsabs, integral_reflectedWalkKernel_neg]
    have hrec : ∀ z : ℤ, -a < z → z < b →
        u z = (s / 2) * u (z + 1) + (s / 2) * u (z - 1) := fun z hza hzb ↦ by
      have hz_not : z ∉ ({b} : Set ℤ) ∪ ∅ := by simp [hzb.ne]
      dsimp only [u]
      rw [Kernel.hitBeforeGenFun_eq_mul_integral _ MeasurableSet.of_discrete
        MeasurableSet.of_discrete hz_not hsabs, integral_reflectedWalkKernel_of_gt a hza]
      ring
    exact eq_reflectedWalkGenFun_of_recurrence hab hs0 hs1 hub hua hrec x hax hxb

/-- Helper evaluating `s ^ τ` on `WithTop ℕ`, returning `0` when `τ = ⊤` (the `s ∈ (0, 1)`
limit convention `s ^ ∞ = 0`). -/
noncomputable def hitTimePow (s : ℝ) (τ : WithTop ℕ) : ℝ :=
  match τ with
  | ⊤ => 0
  | (n : ℕ) => s ^ n

/-- At `⊤`, `hitTimePow s ⊤ = 0`. -/
@[simp, grind =]
theorem hitTimePow_top (s : ℝ) : hitTimePow s ⊤ = 0 := by rfl

/-- At a finite time `(n : WithTop ℕ)`, `hitTimePow s n = s ^ n`. -/
@[simp, grind =]
theorem hitTimePow_coe (s : ℝ) (n : ℕ) : hitTimePow s (n : WithTop ℕ) = s ^ n := by rfl

private lemma hitBeforeAtEvent_singleton_empty (b : ℤ) (n : ℕ) :
    hitBeforeAtEvent ({b} : Set ℤ) ∅ n =
      {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω = (n : WithTop ℕ)} := by
  ext ω
  rw [hitBeforeAtEvent_def, Set.union_empty, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hne : hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤ := by
    rw [h]; exact WithTop.coe_ne_top
  have hmem := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℤ) ↦ w k)
    (s := {b}) (n := 0) (ω := ω) hne
  have huntop : (hittingAfter (fun k w ↦ w k) {b} 0 ω).untopA = n := by rw [h]; rfl
  rwa [huntop] at hmem

private lemma hittingAfter_eq_coe_iff {Ω : Type*} (Z : ℕ → Ω → ℤ) (b : ℤ) (n : ℕ) (ω : Ω) :
    hittingAfter Z {b} 0 ω = (n : WithTop ℕ) ↔
      (∀ k < n, Z k ω ≠ b) ∧ Z n ω = b := by
  constructor
  · intro h
    have hne : hittingAfter Z {b} 0 ω ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
    have huntop : (hittingAfter Z {b} 0 ω).untopA = n := by rw [h]; rfl
    have hmem : Z n ω = b := by
      have hm := hittingAfter_mem_set_of_ne_top (u := Z) (s := {b}) (n := 0) (ω := ω) hne
      rw [huntop, Set.mem_singleton_iff] at hm
      exact hm
    refine ⟨fun k hk hkb ↦ ?_, hmem⟩
    have hle : hittingAfter Z {b} 0 ω ≤ (k : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le k) (by simpa using hkb)
    rw [h] at hle
    exact not_le_of_gt hk (WithTop.coe_le_coe.mp hle)
  · rintro ⟨havoid, hnb⟩
    refine le_antisymm (hittingAfter_le_of_mem (Nat.zero_le n) (by simpa using hnb)) ?_
    by_contra hlt
    push Not at hlt
    cases h : hittingAfter Z {b} 0 ω with
    | top => rw [h] at hlt; exact not_top_lt hlt
    | coe k =>
      rw [h] at hlt
      have hkn : k < n := WithTop.coe_lt_coe.mp hlt
      have hne : hittingAfter Z {b} 0 ω ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
      have huntop : (hittingAfter Z {b} 0 ω).untopA = k := by rw [h]; rfl
      have hk : Z k ω = b := by
        have hm := hittingAfter_mem_set_of_ne_top (u := Z) (s := {b}) (n := 0) (ω := ω) hne
        rw [huntop, Set.mem_singleton_iff] at hm
        exact hm
      exact havoid k hkn hk

private lemma measurableSet_hittingAfter_eq_coe {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℤ} (hZ : ∀ n, Measurable (Z n)) (b : ℤ) (n : ℕ) :
    MeasurableSet {ω : Ω | hittingAfter Z {b} 0 ω = (n : WithTop ℕ)} := by
  have heq : {ω : Ω | hittingAfter Z {b} 0 ω = (n : WithTop ℕ)} =
      (⋂ k : Fin n, Z k.1 ⁻¹' ({b} : Set ℤ)ᶜ) ∩ Z n ⁻¹' ({b} : Set ℤ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, hittingAfter_eq_coe_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact and_congr_left' ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun k : Fin n ↦
    (hZ k.1) MeasurableSet.of_discrete).inter ((hZ n) MeasurableSet.of_discrete)

private lemma integral_hitTimePow_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℤ} (hZ : ∀ n, Measurable (Z n)) (b : ℤ)
    {s : ℝ} (hs : |s| < 1) :
    ∫ ω, hitTimePow s (hittingAfter Z {b} 0 ω) ∂P =
      ∑' n : ℕ, P.real {ω | hittingAfter Z {b} 0 ω = (n : WithTop ℕ)} * s ^ n := by
  let A : ℕ → Set Ω := fun n ↦ {ω | hittingAfter Z {b} 0 ω = (n : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_hittingAfter_eq_coe hZ b n
  have hfun : (fun ω ↦ hitTimePow s (hittingAfter Z {b} 0 ω)) =
      fun ω ↦ ∑' n : ℕ, (A n).indicator (fun _ ↦ s ^ n) ω := by
    ext ω
    cases h : hittingAfter Z {b} 0 ω with
    | top =>
      have hzero : ∀ n : ℕ, (A n).indicator (fun _ ↦ s ^ n) ω = 0 := fun n ↦ by
        apply Set.indicator_of_notMem
        simp [A, h]
      simp [hitTimePow_top, hzero]
    | coe m =>
      change s ^ m = ∑' n : ℕ, (A n).indicator (fun _ ↦ s ^ n) ω
      rw [tsum_eq_single m]
      · exact (Set.indicator_of_mem (show ω ∈ A m from h) (fun _ ↦ s ^ m)).symm
      · intro n hn
        exact Set.indicator_of_notMem
          (show ω ∉ A n from fun heq ↦ hn (WithTop.coe_inj.mp (heq.symm.trans h)))
          (fun _ ↦ s ^ n)
  rw [hfun]
  have hinter : ∑' n : ℕ, ∫⁻ ω, ‖(A n).indicator (fun _ ↦ s ^ n) ω‖ₑ ∂P ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ ω, ‖(A n).indicator (fun _ ↦ s ^ n) ω‖ₑ ∂P ≤
        ENNReal.ofReal (|s| ^ n) := fun n ↦ by
      calc ∫⁻ ω, ‖(A n).indicator (fun _ ↦ s ^ n) ω‖ₑ ∂P
          ≤ ∫⁻ _ω, ENNReal.ofReal (|s| ^ n) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            by_cases hω : ω ∈ A n
            · simp [Set.indicator_of_mem hω, Real.eNorm_eq_ofReal_abs]
            · simp [Set.indicator_of_notMem hω]
        _ = ENNReal.ofReal (|s| ^ n) := by simp
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg s) _)
      (summable_geometric_of_lt_one (abs_nonneg s) hs)]
    exact ENNReal.ofReal_lt_top
  rw [integral_tsum (fun n ↦ (measurable_const.indicator (hA_meas n)).aestronglyMeasurable) hinter]
  refine tsum_congr fun n ↦ ?_
  rw [integral_indicator_const (s ^ n) (hA_meas n), smul_eq_mul, measureReal_def]

/-- Under the canonical reflected walk law started at `x` with `-a ≤ x ≤ b`, the hitting time
of `b` is almost surely finite. -/
theorem reflectedWalkKernel_ae_hittingAfter_ne_top {a b x : ℤ} (hax : -a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (reflectedWalkKernel a),
      hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤ := by
  let P : Measure (ℕ → ℤ) := markovChainLaw (Measure.dirac x) (reflectedWalkKernel a)
  let A : ℕ → Set (ℕ → ℤ) :=
    fun n ↦ {ω | hittingAfter (fun k w ↦ w k) {b} 0 ω = (n : WithTop ℕ)}
  let p : ℕ → ℝ := fun n ↦ P.real (A n)
  let seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    constructor
    · dsimp only [seq]; rw [sub_pos, div_lt_one hk]; linarith
    · dsimp only [seq]; linarith [one_div_pos.mpr hk]
  have hseq_lim : Tendsto seq atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ (hseq_mem k).2⟩
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  have h_pgf : ∀ k : ℕ, ∑' n : ℕ, p n * (seq k) ^ n = reflectedWalkGenFun a b x (seq k) := by
    intro k
    have h1 := reflectedWalkKernel_hitBeforeGenFun_eq hax hxb (hseq_mem k).1 (hseq_mem k).2
    rw [Kernel.hitBeforeGenFun_def] at h1
    refine (tsum_congr fun n ↦ ?_).trans h1
    simp only [p, A, Kernel.hitBeforeAtProb_def, hitBeforeAtEvent_singleton_empty, P]
  have hp_nonneg : ∀ n, 0 ≤ p n := fun _ ↦ measureReal_nonneg
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) :=
    fun n ↦ measurableSet_hittingAfter_eq_coe (fun k ↦ measurable_pi_apply k) b n
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro ω hm hn
    exact hmn (WithTop.coe_inj.mp (hm.symm.trans hn))
  have hUnion : (⋃ n : ℕ, A n) =
      {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} := by
    ext ω
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
    cases hittingAfter (fun k w ↦ w k) {b} 0 ω <;> simp
  have hp_summable : Summable p := by
    refine summable_of_sum_le (c := 1) hp_nonneg (fun s ↦ ?_)
    have hdisj_s : (s : Set ℕ).PairwiseDisjoint A := fun i _ j _ hij ↦ hA_disj hij
    rw [← measureReal_biUnion_finset hdisj_s (fun n _ ↦ hA_meas n)]
    exact measureReal_le_one
  have hp_sum_eq : ∑' n : ℕ, p n =
      P.real {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} := by
    have hmeas : P {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} = ∑' n : ℕ, P (A n) := by
      rw [← hUnion]
      exact measure_iUnion hA_disj hA_meas
    rw [measureReal_def, hmeas, ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _]
    rfl
  have hlim_lhs : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, p n * (seq k) ^ n) atTop (𝓝 (∑' n : ℕ, p n)) := by
    refine tendsto_tsum_of_dominated_convergence hp_summable (fun n ↦ ?_)
      (Eventually.of_forall fun k n ↦ ?_)
    · have h1 : Tendsto (fun k : ℕ ↦ (seq k) ^ n) atTop (𝓝 ((1 : ℝ) ^ n)) :=
        (hseq_lim.mono_right nhdsWithin_le_nhds).pow n
      simpa using tendsto_const_nhds.mul h1
    · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp_nonneg n),
        abs_of_pos (hseq_mem k).1]
      exact mul_le_of_le_one_right (hp_nonneg n) (pow_le_one₀ (hseq_mem k).1.le (hseq_mem k).2.le)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, p n * (seq k) ^ n) atTop (𝓝 1) := by
    simp_rw [h_pgf]
    exact (tendsto_reflectedWalkGenFun_one a b x).comp hseq_lim
  have hsum1 : ∑' n : ℕ, p n = 1 := tendsto_nhds_unique hlim_lhs hlim_rhs
  have hprob1 : P.real {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} = 1 :=
    hp_sum_eq.symm.trans hsum1
  have hmeas_ne : MeasurableSet {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} := by
    rw [← hUnion]
    exact MeasurableSet.iUnion hA_meas
  have hP1 : P {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} = 1 := by
    rw [measureReal_def] at hprob1
    have hne : P {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤} ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_one_iff _).mp hprob1
  rw [ae_iff]
  change P {ω : ℕ → ℤ | hittingAfter (fun k w ↦ w k) {b} 0 ω ≠ ⊤}ᶜ = 0
  rw [measure_compl hmeas_ne (measure_ne_top _ _), hP1, measure_univ, tsub_self]

/-- Predicate asserting that `Z = (Z_n)_{n ≥ 0}` on `(Ω, P, ℱ)` is a simple symmetric random walk
on `ℤ` starting at `x` with reflecting barrier at `-a` (`Z_n = -a ↦ Z_{n+1} = -a + 1`, and
`Z_n > -a ↦ Z_{n+1} = Z_n ± 1` each with conditional probability `1 / 2`). -/
def IsReflectedSSWalk {Ω : Type*} {mΩ : MeasurableSpace Ω} (a x : ℤ)
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℤ) : Prop :=
  Adapted ℱ Z ∧
    (∀ᵐ ω ∂P, Z 0 ω = x) ∧
    IsMarkovChain ℱ Z (reflectedWalkKernel a) P

/-- Definitional unfolding of `IsReflectedSSWalk`. -/
theorem isReflectedSSWalk_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (a x : ℤ)
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → ℤ) :
    IsReflectedSSWalk a x P ℱ Z ↔
      Adapted ℱ Z ∧ (∀ᵐ ω ∂P, Z 0 ω = x) ∧ IsMarkovChain ℱ Z (reflectedWalkKernel a) P := by
  rfl

/-- Constructor for `IsReflectedSSWalk` from the explicit piecewise conditional probabilities at
`-a` and strictly above `-a`. -/
theorem isReflectedSSWalk_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ} {a x : ℤ}
    (hadapt : Adapted ℱ Z) (hinit : ∀ᵐ ω ∂P, Z 0 ω = x) (hge : ∀ n, ∀ᵐ ω ∂P, -a ≤ Z n ω)
    (hup : ∀ n, P[(fun ω ↦ if Z (n + 1) ω = Z n ω + 1 then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
      fun ω ↦ if Z n ω = -a then 1 else 1 / 2)
    (hdown : ∀ n, P[(fun ω ↦ if Z (n + 1) ω = Z n ω - 1 then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
      fun ω ↦ if Z n ω = -a then 0 else 1 / 2) :
    IsReflectedSSWalk a x P ℱ Z := by
  classical
  refine ⟨hadapt, hinit, ⟨hadapt, fun n f hf ⟨C, hC⟩ ↦ ?_⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  have hZm : ∀ k, Measurable (Z k) := fun k ↦ (hadapt k).mono (ℱ.le k) le_rfl
  let U : Ω → ℝ := fun ω ↦ if Z (n + 1) ω = Z n ω + 1 then 1 else 0
  let D : Ω → ℝ := fun ω ↦ if Z (n + 1) ω = Z n ω - 1 then 1 else 0
  have hEU : MeasurableSet {ω | Z (n + 1) ω = Z n ω + 1} :=
    measurableSet_eq_fun (hZm (n + 1)) ((hZm n).add_const 1)
  have hED : MeasurableSet {ω | Z (n + 1) ω = Z n ω - 1} :=
    measurableSet_eq_fun (hZm (n + 1)) ((hZm n).sub_const 1)
  have hU_meas : Measurable U := measurable_const.ite hEU measurable_const
  have hD_meas : Measurable D := measurable_const.ite hED measurable_const
  have hU_int : Integrable U P :=
    ⟨hU_meas.aestronglyMeasurable, .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
      dsimp only [U]; split_ifs <;> norm_num)⟩
  have hD_int : Integrable D P :=
    ⟨hD_meas.aestronglyMeasurable, .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
      dsimp only [D]; split_ifs <;> norm_num)⟩
  have hUD_le : ∀ ω, U ω + D ω ≤ 1 := fun ω ↦ by
    dsimp only [U, D]
    split_ifs with h1 h2
    · omega
    · norm_num
    · norm_num
    · norm_num
  have hUD_int_eq : ∫ ω, (1 - (U ω + D ω)) ∂P = 0 := by
    have hsum1 : ∫ ω, U ω ∂P = ∫ ω, (if Z n ω = -a then (1 : ℝ) else 1 / 2) ∂P := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_congr_ae (hup n)
    have hsum2 : ∫ ω, D ω ∂P = ∫ ω, (if Z n ω = -a then (0 : ℝ) else 1 / 2) ∂P := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_congr_ae (hdown n)
    have hR1 : Integrable (fun ω ↦ if Z n ω = -a then (1 : ℝ) else 1 / 2) P :=
      ⟨(measurable_const.ite (measurableSet_eq_fun (hZm n) measurable_const)
        measurable_const).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)⟩
    have hR2 : Integrable (fun ω ↦ if Z n ω = -a then (0 : ℝ) else 1 / 2) P :=
      ⟨(measurable_const.ite (measurableSet_eq_fun (hZm n) measurable_const)
        measurable_const).aestronglyMeasurable,
        .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)⟩
    have hadd_rhs :
        (fun ω ↦ (if Z n ω = -a then (1 : ℝ) else 1 / 2) +
          (if Z n ω = -a then (0 : ℝ) else 1 / 2)) = fun _ ↦ (1 : ℝ) := by
      ext ω; split_ifs <;> norm_num
    have hsub : ∫ ω, (1 - (U ω + D ω)) ∂P =
        ∫ ω, (1 : ℝ) ∂P - ∫ ω, (U ω + D ω) ∂P :=
      integral_sub (integrable_const 1) (hU_int.add hD_int)
    have hadd : ∫ ω, (U ω + D ω) ∂P = ∫ ω, U ω ∂P + ∫ ω, D ω ∂P :=
      integral_add hU_int hD_int
    rw [hsub, hadd, hsum1, hsum2, ← integral_add hR1 hR2, hadd_rhs, sub_self]
  have hUD_ae : ∀ᵐ ω ∂P, U ω + D ω = 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (hUD_le ω))
      ((integrable_const 1).sub (hU_int.add hD_int))).mp hUD_int_eq
    filter_upwards [h0] with ω hω
    change 1 - (U ω + D ω) = 0 at hω
    linarith
  have hstep_ae : ∀ᵐ ω ∂P, Z (n + 1) ω = Z n ω + 1 ∨ Z (n + 1) ω = Z n ω - 1 := by
    filter_upwards [hUD_ae] with ω hω
    rcases eq_or_ne (Z (n + 1) ω) (Z n ω + 1) with h1 | h1
    · exact Or.inl h1
    · rcases eq_or_ne (Z (n + 1) ω) (Z n ω - 1) with h2 | h2
      · exact Or.inr h2
      · simp [U, D, h1, h2] at hω
  let g₁ : Ω → ℝ := fun ω ↦ f (Z n ω + 1)
  let g₂ : Ω → ℝ := fun ω ↦ f (Z n ω - 1)
  have hg₁_sm : StronglyMeasurable[ℱ n] g₁ :=
    (hf.comp ((hadapt n).add_const 1)).stronglyMeasurable
  have hg₂_sm : StronglyMeasurable[ℱ n] g₂ :=
    (hf.comp ((hadapt n).sub_const 1)).stronglyMeasurable
  have hg₁U_int : Integrable (fun ω ↦ g₁ ω * U ω) P :=
    ⟨((hg₁_sm.mono (ℱ.le n)).mul hU_meas.stronglyMeasurable).aestronglyMeasurable,
      .of_bounded (C := C) (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_eq_abs (U ω)]
        have hUabs : |U ω| ≤ 1 := by dsimp only [U]; split_ifs <;> norm_num
        exact (mul_le_mul (hC _) hUabs (abs_nonneg _) hC0).trans (by simp))⟩
  have hg₂D_int : Integrable (fun ω ↦ g₂ ω * D ω) P :=
    ⟨((hg₂_sm.mono (ℱ.le n)).mul hD_meas.stronglyMeasurable).aestronglyMeasurable,
      .of_bounded (C := C) (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_eq_abs (D ω)]
        have hDabs : |D ω| ≤ 1 := by dsimp only [D]; split_ifs <;> norm_num
        exact (mul_le_mul (hC _) hDabs (abs_nonneg _) hC0).trans (by simp))⟩
  have hf_ae : (fun ω ↦ f (Z (n + 1) ω)) =ᵐ[P] fun ω ↦ g₁ ω * U ω + g₂ ω * D ω := by
    filter_upwards [hstep_ae] with ω hω
    rcases hω with h1 | h2
    · have hne : Z (n + 1) ω ≠ Z n ω - 1 := by omega
      have hU1 : U ω = 1 := ite_eq_left h1
      have hD0 : D ω = 0 := ite_eq_right hne
      simp only [g₁, h1, hU1, hD0, mul_one, mul_zero, add_zero]
    · have hne : Z (n + 1) ω ≠ Z n ω + 1 := by omega
      have hU0 : U ω = 0 := ite_eq_right hne
      have hD1 : D ω = 1 := ite_eq_left h2
      simp only [g₂, h2, hU0, hD1, mul_zero, mul_one, zero_add]
  have hce1 := condExp_congr_ae (m := ℱ n) hf_ae
  have hce2 := condExp_add hg₁U_int hg₂D_int (ℱ n)
  have hce3 := condExp_mul_of_stronglyMeasurable_left hg₁_sm hg₁U_int hU_int
  have hce4 := condExp_mul_of_stronglyMeasurable_left hg₂_sm hg₂D_int hD_int
  have hce_comb : P[fun ω ↦ f (Z (n + 1) ω) | ℱ n] =ᵐ[P]
      fun ω ↦ g₁ ω * P[U | ℱ n] ω + g₂ ω * P[D | ℱ n] ω := by
    refine hce1.trans (hce2.trans ?_)
    filter_upwards [hce3, hce4] with ω h1 h2
    rw [Pi.add_apply]
    change P[g₁ * U | ℱ n] ω + P[g₂ * D | ℱ n] ω = _
    rw [h1, h2]
    rfl
  filter_upwards [hce_comb, hup n, hdown n, hge n] with ω hω huω hdω hgeω
  rw [hω, huω, hdω]
  rcases eq_or_lt_of_le hgeω with heq | hgt
  · have hZ : Z n ω = -a := heq.symm
    rw [ite_eq_left hZ, ite_eq_left hZ, hZ, integral_reflectedWalkKernel_neg]
    simp [g₁, hZ]
  · have hne : Z n ω ≠ -a := hgt.ne'
    rw [ite_eq_right hne, ite_eq_right hne, integral_reflectedWalkKernel_of_gt a hgt]
    dsimp only [g₁, g₂]
    ring

/-- The canonical coordinate process under
`markovChainLaw (Measure.dirac x) (reflectedWalkKernel a)` satisfies `IsReflectedSSWalk a x`. -/
theorem isReflectedSSWalk_markovChainLaw (a x : ℤ) :
    IsReflectedSSWalk a x (markovChainLaw (Measure.dirac x) (reflectedWalkKernel a))
      Filtration.piLE (fun n (ω : ℕ → ℤ) ↦ ω n) :=
  ⟨Filtration.adapted_piLE,
    markovChainLaw_dirac_ae_apply_zero (reflectedWalkKernel a) x,
    isMarkovChain_markovChainLaw (Measure.dirac x) (reflectedWalkKernel a)⟩

/-- Any `IsReflectedSSWalk a x P ℱ Z` on a probability space has path law equal to
`markovChainLaw (Measure.dirac x) (reflectedWalkKernel a)`. -/
theorem IsReflectedSSWalk.hasLaw_markovChainLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    {a x : ℤ} (hZ : IsReflectedSSWalk a x P ℱ Z) :
    HasLaw (fun ω n ↦ Z n ω) (markovChainLaw (Measure.dirac x) (reflectedWalkKernel a)) P := by
  let : TopologicalSpace ℤ := ⊥
  let : DiscreteTopology ℤ := ⟨rfl⟩
  let : BorelSpace ℤ := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_unique fun s _ ↦ s.to_countable.measurableSet⟩
  have hZm : ∀ n, StronglyMeasurable (Z n) := fun n ↦
    ((hZ.1 n).mono (ℱ.le n) le_rfl).stronglyMeasurable
  have hle : Filtration.natural Z hZm ≤ ℱ := fun k ↦
    iSup_le fun j ↦ iSup_le fun hj ↦
      ((hZ.1 j).mono (ℱ.mono hj) le_rfl).comap_le
  have hmc : IsMarkovChain (Filtration.natural Z hZm) Z (reflectedWalkKernel a) P :=
    hZ.2.2.mono hle (Filtration.stronglyAdapted_natural hZm).adapted
  have hmap0 : P.map (Z 0) = Measure.dirac x := by
    rw [Measure.map_congr hZ.2.1, Measure.map_const, measure_univ, one_smul]
  exact (hasLaw_markovChainLaw_iff_isMarkovChain_natural (Measure.dirac x) hZm).mpr ⟨hmap0, hmc⟩

/-- **Generating function of the hitting time `T_b` for a reflected simple symmetric random walk**:
for integers `a ≥ 0` (encoded as `a : ℕ`) and `-(a : ℤ) ≤ x ≤ b`, any reflected simple symmetric
random walk `Z` starting at `x` with reflecting barrier at `-a` hits `b` almost surely in finite
time and for every `s ∈ (0, 1)` satisfies
`E_x[s^{T_b}] = (r_s^x + r_s^{-(2a+x)}) / (r_s^b + r_s^{-(2a+b)})`. -/
theorem reflectedWalk_hitTime_pgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℤ}
    {a : ℕ} {b x : ℤ} (hax : -(a : ℤ) ≤ x) (hxb : x ≤ b)
    (hZ : IsReflectedSSWalk (a : ℤ) x P ℱ Z) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∀ᵐ ω ∂P, hittingAfter Z {b} 0 ω ≠ ⊤) ∧
      ∫ ω, hitTimePow s (hittingAfter Z {b} 0 ω) ∂P = reflectedWalkGenFun (a : ℤ) b x s := by
  have hlaw := hZ.hasLaw_markovChainLaw
  have hZm : ∀ n, Measurable (Z n) := fun n ↦ (hZ.1 n).mono (ℱ.le n) le_rfl
  have hpath : Measurable (fun ω n ↦ Z n ω) := Measurable.of_eval hZm
  have h_ae : ∀ᵐ ω ∂P, hittingAfter Z {b} 0 ω ≠ ⊤ := by
    have hcan := reflectedWalkKernel_ae_hittingAfter_ne_top (a := (a : ℤ)) hax hxb
    have hm : MeasurableSet {w : ℕ → ℤ | hittingAfter (fun k u ↦ u k) {b} 0 w ≠ ⊤} := by
      have hU : {w : ℕ → ℤ | hittingAfter (fun k u ↦ u k) {b} 0 w ≠ ⊤} =
          ⋃ n : ℕ, {w : ℕ → ℤ | hittingAfter (fun k u ↦ u k) {b} 0 w = (n : WithTop ℕ)} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        cases hittingAfter (fun k u ↦ u k) {b} 0 w <;> simp
      rw [hU]
      exact MeasurableSet.iUnion fun n ↦
        measurableSet_hittingAfter_eq_coe (fun k ↦ measurable_pi_apply k) b n
    have heq : (fun ω ↦ hittingAfter Z {b} 0 ω ≠ ⊤) =
        fun ω ↦ hittingAfter (fun k u ↦ u k) {b} 0 (fun n ↦ Z n ω) ≠ ⊤ := rfl
    rw [heq]
    exact (hlaw.ae_iff (measurableSet_setOfPred.1 hm)).2 hcan
  have hsabs : |s| < 1 := abs_lt.mpr ⟨by linarith, hs1⟩
  have hint :
      ∫ ω, hitTimePow s (hittingAfter Z {b} 0 ω) ∂P = reflectedWalkGenFun (a : ℤ) b x s := by
    rw [integral_hitTimePow_eq_tsum P hZm b hsabs]
    have hprob : ∀ n : ℕ, P.real {ω | hittingAfter Z {b} 0 ω = (n : WithTop ℕ)} =
        (reflectedWalkKernel (a : ℤ)).hitBeforeAtProb {b} ∅ x n := fun n ↦ by
      rw [Kernel.hitBeforeAtProb_def, hitBeforeAtEvent_singleton_empty, measureReal_def,
        measureReal_def, ← hlaw.map_eq, Measure.map_apply hpath
          (measurableSet_hittingAfter_eq_coe (fun k ↦ measurable_pi_apply k) b n)]
      rfl
    simp_rw [hprob]
    rw [← Kernel.hitBeforeGenFun_def]
    exact reflectedWalkKernel_hitBeforeGenFun_eq hax hxb hs0 hs1
  exact ⟨h_ae, hint⟩

end ReflectedWalkProcess

/-! ### 3. Auxiliary generating functions, hyperbolic forms, and near-critical expansion -/

section HyperbolicAndAsymptotics

/-- Auxiliary generating function `g_x(s) = (r_s^(x-1) + r_s^(1-x)) / (r_s^x + r_s^(-x))` for
real `x` and `s ∈ (0, 1)`. -/
noncomputable def gFun (x s : ℝ) : ℝ :=
  ((rParam s) ^ (x - 1) + (rParam s) ^ (1 - x)) / ((rParam s) ^ x + (rParam s) ^ (-x))

/-- Definitional unfolding of `gFun`. -/
theorem gFun_def (x s : ℝ) :
    gFun x s =
      ((rParam s) ^ (x - 1) + (rParam s) ^ (1 - x)) / ((rParam s) ^ x + (rParam s) ^ (-x)) := by
  rfl

/-- Auxiliary generating function `G_x(s) = s / (1 + c - c * s * g_x(s))` for reinforcement
parameter `c > 0`, real `x`, and `s ∈ (0, 1)`. -/
noncomputable def GFun (c x s : ℝ) : ℝ :=
  s / (1 + c - c * s * gFun x s)

/-- Definitional unfolding of `GFun`. -/
theorem GFun_def (c x s : ℝ) :
    GFun c x s = s / (1 + c - c * s * gFun x s) := by rfl

/-- Logarithmic parameter `d_s = log r_s`. -/
noncomputable def dFun (s : ℝ) : ℝ :=
  Real.log (rParam s)

/-- Definitional unfolding of `dFun`. -/
theorem dFun_def (s : ℝ) : dFun s = Real.log (rParam s) := by rfl

/-- Hyperbolic tangent rescaling `φ(u) = (e^u - 1) / (e^u + 1)`. -/
noncomputable def phiFun (u : ℝ) : ℝ :=
  (Real.exp u - 1) / (Real.exp u + 1)

/-- Definitional unfolding of `phiFun`. -/
theorem phiFun_def (u : ℝ) : phiFun u = (Real.exp u - 1) / (Real.exp u + 1) := by rfl

/-- Near-critical parameter `f_t = d_{1-t}` for `t = 1 - s`. -/
noncomputable def fFun (t : ℝ) : ℝ :=
  dFun (1 - t)

/-- Definitional unfolding of `fFun`. -/
theorem fFun_def (t : ℝ) : fFun t = dFun (1 - t) := by rfl

/-- At `x = 0`, `gFun 0 s = s⁻¹` for `s ∈ (0, 1)`. -/
theorem gFun_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : gFun 0 s = s⁻¹ := by
  rw [gFun_def, zero_sub, sub_zero, neg_zero, Real.rpow_zero, Real.rpow_neg_one, Real.rpow_one,
    add_comm ((rParam s)⁻¹), rParam_add_inv hs0 hs1]
  field_simp [hs0.ne']
  norm_num

/-- For integer `i ≥ 1`, `gFun (i : ℝ) s` coincides with `reflectedWalkGenFun 0 i (i - 1) s`. -/
theorem gFun_natCast_eq_reflectedWalkGenFun (i : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    gFun (i : ℝ) s = reflectedWalkGenFun 0 (i : ℤ) ((i : ℤ) - 1) s := by
  have hr : 0 < rParam s := rParam_pos hs0 hs1
  rw [gFun_def, reflectedWalkGenFun_def]
  have h1 : (i : ℝ) - 1 = (((i : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
  have h2 : 1 - (i : ℝ) = ((-(2 * (0 : ℤ) + ((i : ℤ) - 1)) : ℤ) : ℝ) := by push_cast; ring
  have h3 : (i : ℝ) = ((i : ℤ) : ℝ) := by push_cast; rfl
  have h4 : -(i : ℝ) = ((-(2 * (0 : ℤ) + (i : ℤ)) : ℤ) : ℝ) := by push_cast; ring
  rw [h1, h2, h4, h3, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast]

/-- Positivity of `dFun s` for `s ∈ (0, 1)`. -/
theorem dFun_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < dFun s :=
  Real.log_pos (one_lt_rParam hs0 hs1)

/-- `Real.cosh (dFun s) = s⁻¹` for `s ∈ (0, 1)`. -/
theorem cosh_dFun {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : Real.cosh (dFun s) = s⁻¹ := by
  have hr : 0 < rParam s := rParam_pos hs0 hs1
  rw [dFun_def, Real.cosh_eq, Real.exp_log hr, Real.exp_neg, Real.exp_log hr,
    rParam_add_inv hs0 hs1]
  ring

/-- `Real.sinh (dFun s) = √(1 - s²) / s` for `s ∈ (0, 1)`. -/
theorem sinh_dFun {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.sinh (dFun s) = Real.sqrt (1 - s ^ 2) / s := by
  have hr : 0 < rParam s := rParam_pos hs0 hs1
  rw [dFun_def, Real.sinh_eq, Real.exp_log hr, Real.exp_neg, Real.exp_log hr,
    ← rParamNeg_eq_inv hs0 hs1, rParam_def, rParamNeg_def]
  ring

/-- Identity `Real.tanh u = phiFun (2 * u)` for all `u : ℝ`. -/
theorem tanh_eq_phiFun (u : ℝ) : Real.tanh u = phiFun (2 * u) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, phiFun_def]
  have hpos : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have h2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
    rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
  rw [h2, hneg]
  field_simp [hpos]

/-- Hyperbolic identity `g_x(s) = cosh(d_s) - tanh(x * d_s) * sinh(d_s)`. -/
theorem gFun_eq_cosh_sub_tanh_sinh (x : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    gFun x s = Real.cosh (dFun s) - Real.tanh (x * dFun s) * Real.sinh (dFun s) := by
  have hr : 0 < rParam s := rParam_pos hs0 hs1
  have hrpow : ∀ y : ℝ, (rParam s) ^ y = Real.exp (y * dFun s) := fun y ↦ by
    rw [Real.rpow_def_of_pos hr, dFun_def, mul_comm]
  rw [gFun_def, hrpow (x - 1), hrpow (1 - x), hrpow x, hrpow (-x)]
  have hnum : Real.exp ((x - 1) * dFun s) + Real.exp ((1 - x) * dFun s) =
      2 * Real.cosh (x * dFun s - dFun s) := by
    rw [Real.cosh_eq, show -(x * dFun s - dFun s) = (1 - x) * dFun s by ring,
      show x * dFun s - dFun s = (x - 1) * dFun s by ring]
    ring
  have hden : Real.exp (x * dFun s) + Real.exp ((-x) * dFun s) =
      2 * Real.cosh (x * dFun s) := by
    rw [Real.cosh_eq, show (-x) * dFun s = -(x * dFun s) by ring]
    ring
  have hcosh_sub : Real.cosh (x * dFun s - dFun s) =
      Real.cosh (x * dFun s) * Real.cosh (dFun s) -
        Real.sinh (x * dFun s) * Real.sinh (dFun s) := by
    rw [sub_eq_add_neg, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]
    ring
  have hcosh_pos : Real.cosh (x * dFun s) ≠ 0 := (Real.cosh_pos _).ne'
  rw [hnum, hden, hcosh_sub, Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_pos]

/-- Hyperbolic-to-`φ` identity `g_x(s) = s⁻¹ * (1 - φ(2 * x * d_s) * √(1 - s²))`. -/
theorem gFun_eq_phiFun (x : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    gFun x s = s⁻¹ * (1 - phiFun (2 * x * dFun s) * Real.sqrt (1 - s ^ 2)) := by
  rw [gFun_eq_cosh_sub_tanh_sinh x hs0 hs1, cosh_dFun hs0 hs1, sinh_dFun hs0 hs1,
    tanh_eq_phiFun, show 2 * (x * dFun s) = 2 * x * dFun s by ring]
  ring

/-- Closed-form expression `G_x(s) = s / (1 + c * φ(2 * x * d_s) * √(1 - s²))`. -/
theorem GFun_eq_phiFun (c x : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    GFun c x s = s / (1 + c * phiFun (2 * x * dFun s) * Real.sqrt (1 - s ^ 2)) := by
  rw [GFun_def, gFun_eq_phiFun x hs0 hs1]
  have heq : 1 + c - c * s * (s⁻¹ * (1 - phiFun (2 * x * dFun s) * Real.sqrt (1 - s ^ 2))) =
      1 + c * phiFun (2 * x * dFun s) * Real.sqrt (1 - s ^ 2) := by
    field_simp [hs0.ne']
    ring
  rw [heq]

/-- Nonnegativity of `phiFun u` for `0 ≤ u`. -/
theorem phiFun_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phiFun u := by
  rw [phiFun_def]
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h2 : 0 < Real.exp u + 1 := by positivity
  exact div_nonneg (sub_nonneg.mpr h1) h2.le

/-- Positivity of `phiFun u` for `0 < u`. -/
theorem phiFun_pos {u : ℝ} (hu : 0 < u) : 0 < phiFun u := by
  rw [phiFun_def]
  have h1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h2 : 0 < Real.exp u + 1 := by positivity
  exact div_pos (sub_pos.mpr h1) h2

/-- Strict upper bound `phiFun u < 1` for all `u : ℝ`. -/
theorem phiFun_lt_one (u : ℝ) : phiFun u < 1 := by
  rw [phiFun_def, div_lt_one (by positivity)]
  linarith

/-- Monotonicity of `phiFun`. -/
theorem phiFun_mono : Monotone phiFun := by
  intro u v huv
  have h1 : phiFun u = 1 - 2 / (Real.exp u + 1) := by
    rw [phiFun_def]; field_simp [(by positivity : Real.exp u + 1 ≠ 0)]; ring
  have h2 : phiFun v = 1 - 2 / (Real.exp v + 1) := by
    rw [phiFun_def]; field_simp [(by positivity : Real.exp v + 1 ≠ 0)]; ring
  rw [h1, h2]
  have hle : Real.exp u + 1 ≤ Real.exp v + 1 := by linarith [Real.exp_le_exp.mpr huv]
  have hdiv : 2 / (Real.exp v + 1) ≤ 2 / (Real.exp u + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
  linarith

/-- `GFun c x s` is strictly positive for `c ≥ 0`, `x ≥ 0`, and `s ∈ (0, 1)`. -/
theorem GFun_pos {c x s : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < GFun c x s := by
  rw [GFun_eq_phiFun c x hs0 hs1]
  have hphi : 0 ≤ phiFun (2 * x * dFun s) :=
    phiFun_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) (dFun_pos hs0 hs1).le)
  have hsq : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have hden : 0 < 1 + c * phiFun (2 * x * dFun s) * Real.sqrt (1 - s ^ 2) := by positivity
  exact div_pos hs0 hden

/-- `GFun c x s ≤ s` for `c ≥ 0`, `x ≥ 0`, and `s ∈ (0, 1)`. -/
theorem GFun_le_self {c x s : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s < 1) :
    GFun c x s ≤ s := by
  rw [GFun_eq_phiFun c x hs0 hs1]
  have hphi : 0 ≤ phiFun (2 * x * dFun s) :=
    phiFun_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) (dFun_pos hs0 hs1).le)
  have hsq : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have hden : 1 ≤ 1 + c * phiFun (2 * x * dFun s) * Real.sqrt (1 - s ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hc hphi) hsq]
  exact div_le_self hs0.le hden

/-- Global `(1 / 2)`-Lipschitz bound for `phiFun`: `|phiFun u - phiFun v| ≤ (1 / 2) * |u - v|`. -/
theorem abs_phiFun_sub_le (u v : ℝ) : |phiFun u - phiFun v| ≤ (1 / 2 : ℝ) * |u - v| := by
  have hderiv : ∀ w : ℝ, HasDerivAt phiFun (2 * Real.exp w / (Real.exp w + 1) ^ 2) w := fun w ↦ by
    have hnum : HasDerivAt (fun t ↦ Real.exp t - 1) (Real.exp w) w :=
      (Real.hasDerivAt_exp w).sub_const 1
    have hden : HasDerivAt (fun t ↦ Real.exp t + 1) (Real.exp w) w :=
      (Real.hasDerivAt_exp w).add_const 1
    have hne : Real.exp w + 1 ≠ 0 := by positivity
    have hd : HasDerivAt (fun t ↦ (Real.exp t - 1) / (Real.exp t + 1))
        ((Real.exp w * (Real.exp w + 1) - (Real.exp w - 1) * Real.exp w) /
          (Real.exp w + 1) ^ 2) w := hnum.div hden hne
    have hfn : (fun t ↦ (Real.exp t - 1) / (Real.exp t + 1)) = phiFun := by
      ext t; exact (phiFun_def t).symm
    rw [hfn] at hd
    exact hd.congr_deriv (by ring)
  have hbound : ∀ w : ℝ, ‖2 * Real.exp w / (Real.exp w + 1) ^ 2‖ ≤ 1 / 2 := fun w ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : 4 * Real.exp w ≤ (Real.exp w + 1) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp w - 1)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ ↦ (hderiv w).hasDerivWithinAt) (fun w _ ↦ hbound w) convex_univ
    (Set.mem_univ v) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using hlip

/-- Uniform lower bound `min (u / 4) (1 / 4) ≤ phiFun u` for `u ≥ 0`. -/
theorem min_le_phiFun {u : ℝ} (hu : 0 ≤ u) : min (u / 4) (1 / 4 : ℝ) ≤ phiFun u := by
  by_cases hu1 : u ≤ 1
  · refine min_le_of_left_le ?_
    rw [phiFun_def]
    have hnum : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have hden : Real.exp u + 1 ≤ 4 := by
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith [Real.exp_le_exp.mpr hu1]
    calc u / 4 ≤ (Real.exp u - 1) / 4 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ (Real.exp u - 1) / (Real.exp u + 1) :=
        div_le_div_of_nonneg_left (le_trans hu hnum) (by positivity) hden
  · refine min_le_of_right_le ?_
    have h1u : 1 ≤ u := le_of_not_ge hu1
    refine le_trans ?_ (phiFun_mono h1u)
    rw [phiFun_def]
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma log_one_add_ge {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let F : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousOn F (Set.Ici 0) := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact (((continuousAt_const.add continuousAt_id).log ht1).sub
      (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
  have hF_deriv : ∀ t : ℝ, 0 < t → HasDerivAt F (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      have h1 := ((hasDerivAt_id t).const_add 1).log ht1
      exact h1.congr_deriv (by simp [one_div])
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      exact h.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - t) t :=
      (hasDerivAt_id t).sub hsq
    have hsub := hlog.sub hpoly
    have hfn : (fun u ↦ Real.log (1 + u)) - (fun u : ℝ ↦ u - u ^ 2 / 2) = F := rfl
    rw [hfn] at hsub
    refine hsub.congr_deriv ?_
    field_simp [ht1]
    ring
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦
        (hF_deriv t (by simpa [interior_Ici] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(hF_deriv t ht0).deriv]
        positivity)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  rw [hF0] at hle
  dsimp only [F] at hle
  linarith

private lemma log_one_add_le {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  let G : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hG0 : G 0 = 0 := by simp [G]
  have hcont : ContinuousOn G (Set.Ici 0) := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact (((continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2)).add
      ((continuousAt_id.pow 3).div_const 3)).sub
      ((continuousAt_const.add continuousAt_id).log ht1)).continuousWithinAt
  have hG_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt G (t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      have h1 := ((hasDerivAt_id t).const_add 1).log ht1
      exact h1.congr_deriv (by simp [one_div])
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3) (1 - t + t ^ 2) t :=
      ((hasDerivAt_id t).sub h2).add h3
    have hsub := hpoly.sub hlog
    have hfn : (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3) - (fun u ↦ Real.log (1 + u)) = G := rfl
    rw [hfn] at hsub
    refine hsub.congr_deriv ?_
    field_simp [ht1]
    ring
  have hmono : MonotoneOn G (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦
        (hG_deriv t (by simpa [interior_Ici] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        rw [(hG_deriv t ht0).deriv]
        positivity)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  rw [hG0] at hle
  dsimp only [G] at hle
  linarith

private lemma neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + t ^ 2 := by
  let H : ℝ → ℝ := fun u ↦ u + u ^ 2 + Real.log (1 - u)
  have hH0 : H 0 = 0 := by simp [H]
  have hcont : ContinuousOn H (Set.Icc 0 (1 / 2)) := fun u hu ↦ by
    have hu1 : 1 - u ≠ 0 := by linarith [(Set.mem_Icc.mp hu).2]
    exact ((continuousAt_id.add (continuousAt_id.pow 2)).add
      ((continuousAt_const.sub continuousAt_id).log hu1)).continuousWithinAt
  have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt H (u * (1 - 2 * u) / (1 - u)) u := fun u hu ↦ by
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hlog : HasDerivAt (fun v ↦ Real.log (1 - v)) (-1 / (1 - u)) u := by
      have hid := (hasDerivAt_id u).const_sub 1
      have h1 := hid.log hu1
      have hfn : (fun y ↦ Real.log (1 - id y)) = fun v ↦ Real.log (1 - v) := rfl
      rw [hfn] at h1
      exact h1.congr_deriv (by simp)
    have hpoly : HasDerivAt (fun v : ℝ ↦ v + v ^ 2) (1 + 2 * u) u := by
      have h1 := (hasDerivAt_id u).add (hasDerivAt_pow 2 u)
      have hfn : (id + fun x : ℝ ↦ x ^ 2) = fun v : ℝ ↦ v + v ^ 2 := rfl
      rw [hfn] at h1
      exact h1.congr_deriv (by ring)
    have hadd := hpoly.add hlog
    have hfn : (fun v : ℝ ↦ v + v ^ 2) + (fun v ↦ Real.log (1 - v)) = H := rfl
    rw [hfn] at hadd
    refine hadd.congr_deriv ?_
    field_simp [hu1]
    ring
  have hmono : MonotoneOn H (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
      (fun u hu ↦
        (hH_deriv u (by simpa [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu' : u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hu
        rw [(hH_deriv u hu').deriv]
        have h1 : 0 < 1 - u := by linarith [hu'.2]
        have h2 : 0 ≤ 1 - 2 * u := by linarith [hu'.2]
        exact div_nonneg (mul_nonneg hu'.1.le h2) h1.le)
  have hle := hmono (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.mpr ⟨ht0, ht1⟩) ht0
  rw [hH0] at hle
  dsimp only [H] at hle
  linarith

/-- Explicit representation `fFun t = -log(1 - t) + log(1 + √(t(2 - t)))` for `t < 1`. -/
theorem fFun_eq_sub_log {t : ℝ} (ht1 : t < 1) :
    fFun t = -Real.log (1 - t) + Real.log (1 + Real.sqrt (t * (2 - t))) := by
  rw [fFun_def, dFun_def, rParam_def]
  have hsq : 1 - (1 - t) ^ 2 = t * (2 - t) := by ring
  have hnum : 0 < 1 + Real.sqrt (t * (2 - t)) := by positivity
  have hden : 0 < 1 - t := sub_pos.mpr ht1
  rw [hsq, Real.log_div hnum.ne' hden.ne']
  ring

/-- Lower bound `√(t * (2 - t)) ≤ fFun t` for `t ∈ (0, 1)`. -/
theorem sqrt_le_fFun {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.sqrt (t * (2 - t)) ≤ fFun t := by
  rw [fFun_eq_sub_log ht1]
  set y := Real.sqrt (t * (2 - t))
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hysq : y ^ 2 = t * (2 - t) := Real.sq_sqrt (by nlinarith)
  have hlog1 : t ≤ -Real.log (1 - t) := by
    have := Real.log_le_sub_one_of_pos (sub_pos.mpr ht1)
    linarith
  have hlog2 := log_one_add_ge hy0
  nlinarith [sq_nonneg t]

/-- Quantitative near-critical expansion for `fFun`: for `t ∈ (0, 1 / 2]`,
`|fFun t - √(2 * t)| ≤ 3 * t ^ (3 / 2 : ℝ)`. -/
theorem abs_fFun_sub_sqrt_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |fFun t - Real.sqrt (2 * t)| ≤ 3 * t ^ (3 / 2 : ℝ) := by
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht1 (by norm_num)
  set y := Real.sqrt (t * (2 - t))
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hysq : y ^ 2 = t * (2 - t) := Real.sq_sqrt (by nlinarith)
  have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hy_le : y ≤ Real.sqrt (2 * t) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_diff : Real.sqrt (2 * t) - y ≤ t * Real.sqrt t := by
    have hpos_sum : 0 < Real.sqrt (2 * t) + y := by positivity
    have hsq2 : (Real.sqrt (2 * t)) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    have hdiff : Real.sqrt (2 * t) - y = t ^ 2 / (Real.sqrt (2 * t) + y) := by
      field_simp [hpos_sum.ne']
      nlinarith
    have hsqrt2t : Real.sqrt (2 * t) = Real.sqrt 2 * Real.sqrt t := by
      rw [Real.sqrt_mul (by norm_num)]
    have h1_le_sqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hden_ge : Real.sqrt t ≤ Real.sqrt (2 * t) + y := by
      rw [hsqrt2t]
      nlinarith [Real.sqrt_nonneg t]
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    calc Real.sqrt (2 * t) - y
        = t ^ 2 / (Real.sqrt (2 * t) + y) := hdiff
      _ ≤ t ^ 2 / Real.sqrt t := div_le_div_of_nonneg_left (sq_nonneg t) hst_pos hden_ge
      _ = t * Real.sqrt t := by
        have htsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
        field_simp [hst_pos.ne']
        nlinarith
  have hlow : -(3 * t ^ (3 / 2 : ℝ)) ≤ fFun t - Real.sqrt (2 * t) := by
    have h1 := sqrt_le_fFun ht0 ht_lt1
    have htr : 0 ≤ t * Real.sqrt t := by positivity
    rw [hrpow]
    linarith
  have hup : fFun t - Real.sqrt (2 * t) ≤ 3 * t ^ (3 / 2 : ℝ) := by
    rw [fFun_eq_sub_log ht_lt1]
    have hlog1 := neg_log_one_sub_le ht0.le ht1
    have hlog2 := log_one_add_le hy0
    have hy3 : y ^ 3 ≤ (Real.sqrt (2 * t)) ^ 3 := pow_le_pow_left₀ hy0 hy_le 3
    have hsqrt3 : (Real.sqrt (2 * t)) ^ 3 = 2 * Real.sqrt 2 * (t * Real.sqrt t) := by
      have hsq2 : (Real.sqrt (2 * t)) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
      have hsqrt2t : Real.sqrt (2 * t) = Real.sqrt 2 * Real.sqrt t := Real.sqrt_mul (by norm_num) t
      calc (Real.sqrt (2 * t)) ^ 3
          = (Real.sqrt (2 * t)) ^ 2 * Real.sqrt (2 * t) := by ring
        _ = (2 * t) * (Real.sqrt 2 * Real.sqrt t) := by rw [hsq2, hsqrt2t]
        _ = 2 * Real.sqrt 2 * (t * Real.sqrt t) := by ring
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      have h8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h8]
      exact Real.sqrt_le_sqrt (by norm_num)
    have ht2_le : t ^ 2 ≤ t * Real.sqrt t := by
      have hts : t ≤ Real.sqrt t := by
        have h1 : t ^ 2 ≤ t := by nlinarith
        calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0.le).symm
          _ ≤ Real.sqrt t := Real.sqrt_le_sqrt h1
      nlinarith
    have htr : 0 ≤ t * Real.sqrt t := by positivity
    rw [hrpow]
    nlinarith
  exact abs_le.mpr ⟨hlow, hup⟩

/-- Big-`O` near-critical asymptotic for `fFun`: `fFun t - √(2 * t) = O(t^(3/2))` as
`t → 0⁺`. -/
theorem fFun_isBigO_sub_sqrt :
    (fun t : ℝ ↦ fFun t - Real.sqrt (2 * t)) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (3 / 2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact abs_fFun_sub_sqrt_le ht.1 ht.2.le

end HyperbolicAndAsymptotics

end Papers.arxiv_2602_10721
