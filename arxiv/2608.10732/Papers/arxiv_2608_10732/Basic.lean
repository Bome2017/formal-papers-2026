module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-Phase Self-Similar Stefan Problems on the Half-Line: Basic Definitions

Core analytic and physical definitions for `arXiv:2608.10732`: the scaled error function `stefanF`
and its inverse `stefanFInv`, and the physical parameter structure `StefanParams` together with
solution-type selection `StefanParams.dirichletType` and fictive phase insertion
`StefanParams.insertPhase`.

## Main declarations

- `Papers.arxiv_2608_10732.stefanF`, `Papers.arxiv_2608_10732.stefanFInv`: scaled error
  function `F(ξ) = erf(ξ / 2)` and its inverse `F⁻¹(y) = 2 erfInv(y)` on `(-1, 1)`.
- `Papers.arxiv_2608_10732.StefanParams`: strictly increasing unbounded phase temperatures `u`,
  positive diffusivities `a`, positive conductivities `k`, and nonnegative latent heats `d`.
- `Papers.arxiv_2608_10732.StefanParams.dirichletType`,
  `Papers.arxiv_2608_10732.StefanParams.insertPhase`: solution type `n` for `u_n < u_D ≤ u_{n+1}`
  and fictive phase insertion.

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1, Eqs. `\eqref{1}`–`\eqref{3}`: `stefanF`, `stefanFInv`, `StefanParams`,
  `StefanParams.dirichletType`.
- Section 1.2: `StefanParams.insertPhase`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Scaled error function `F` and its inverse -/

/-- Scaled error function `F(ξ) = erf (ξ / 2) = (√π)⁻¹ ∫_0^ξ exp(-s^2 / 4) ds`. -/
def stefanF (x : ℝ) : ℝ := TauCeti.Real.erf (x / 2)

/-- Defining formula for `stefanF`. -/
theorem stefanF_def (x : ℝ) : stefanF x = TauCeti.Real.erf (x / 2) := rfl

/-- Integral representation `stefanF x = (√π)⁻¹ * ∫ s in 0..x, exp (-s ^ 2 / 4)`. -/
theorem stefanF_eq_integral (x : ℝ) :
    stefanF x = (Real.sqrt Real.pi)⁻¹ * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4) := by
  rw [stefanF_def, TauCeti.Real.erf_def]
  have hcomp := intervalIntegral.integral_comp_div (f := fun t : ℝ ↦ Real.exp (-t ^ 2))
    (a := (0 : ℝ)) (b := x) two_ne_zero
  simp only [zero_div] at hcomp
  have hfn : (fun t : ℝ ↦ Real.exp (-(t / 2) ^ 2)) = fun t : ℝ ↦ Real.exp (-t ^ 2 / 4) := by
    ext t; ring_nf
  rw [hfn] at hcomp
  rw [hcomp, smul_eq_mul]
  ring

@[simp, grind =]
theorem stefanF_zero : stefanF 0 = 0 := by simp [stefanF_def]

@[simp, grind =]
theorem stefanF_neg (x : ℝ) : stefanF (-x) = -stefanF x := by
  simp [stefanF_def, neg_div]

/-- Identity `1 - stefanF x = TauCeti.Real.erfc (x / 2)`. -/
theorem one_sub_stefanF_eq_erfc (x : ℝ) : 1 - stefanF x = TauCeti.Real.erfc (x / 2) := by
  rw [stefanF_def, TauCeti.Real.erfc_def]

/-- Strict derivative of `stefanF` at `x`: `(√π)⁻¹ * exp (-x ^ 2 / 4)`. -/
theorem hasStrictDerivAt_stefanF (x : ℝ) :
    HasStrictDerivAt stefanF ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4)) x := by
  rw [funext stefanF_def]
  have h := (TauCeti.Real.hasStrictDerivAt_erf (x / 2)).comp x
    ((hasStrictDerivAt_id x).div_const 2)
  refine h.congr_deriv ?_
  rw [show -(x / 2) ^ 2 = -x ^ 2 / 4 by ring]
  ring

/-- Derivative of `stefanF` at `x`. -/
theorem hasDerivAt_stefanF (x : ℝ) :
    HasDerivAt stefanF ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4)) x :=
  (hasStrictDerivAt_stefanF x).hasDerivAt

@[simp]
theorem deriv_stefanF (x : ℝ) :
    deriv stefanF x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) :=
  (hasDerivAt_stefanF x).deriv

/-- `stefanF` is differentiable everywhere on `ℝ`. -/
theorem differentiable_stefanF : Differentiable ℝ stefanF :=
  fun x ↦ (hasDerivAt_stefanF x).differentiableAt

/-- `stefanF` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stefanF : Continuous stefanF :=
  differentiable_stefanF.continuous

/-- Positivity of `deriv stefanF x` for all `x : ℝ`. -/
theorem deriv_stefanF_pos (x : ℝ) : 0 < deriv stefanF x := by
  rw [deriv_stefanF]; positivity

/-- Bound `deriv stefanF x < 1` for all `x : ℝ`. -/
theorem deriv_stefanF_lt_one (x : ℝ) : deriv stefanF x < 1 := by
  rw [deriv_stefanF]
  have hpi : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hexp : Real.exp (-x ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hinv : (Real.sqrt Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi
  nlinarith [Real.exp_pos (-x ^ 2 / 4)]

/-- Strict derivative of `deriv stefanF` at `x`: `-(x / 2) * deriv stefanF x`. -/
theorem hasDerivAt_deriv_stefanF (x : ℝ) :
    HasDerivAt (deriv stefanF) (-(x / 2) * deriv stefanF x) x := by
  have hf : deriv stefanF = fun t ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2 / 4) :=
    funext deriv_stefanF
  rw [hf]
  dsimp only
  have hpoly : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-(x / 2)) x := by
    simpa [mul_comm] using (((hasDerivAt_pow 2 x).neg).div_const 4).congr_deriv (by ring)
  refine (hpoly.exp.const_mul (Real.sqrt Real.pi)⁻¹).congr_deriv ?_
  ring

/-- Second derivative identity `deriv (deriv stefanF) x = -(x / 2) * deriv stefanF x`. -/
theorem deriv2_stefanF (x : ℝ) :
    deriv (deriv stefanF) x = -(x / 2) * deriv stefanF x :=
  (hasDerivAt_deriv_stefanF x).deriv

/-- Smoothness (`C^n` for every `n : ℕ∞`) of `stefanF` on `ℝ`. -/
@[fun_prop]
theorem contDiff_stefanF {n : ℕ∞} : ContDiff ℝ n stefanF := by
  have htop : ContDiff ℝ (⊤ : ℕ∞) stefanF := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨differentiable_stefanF, ?_⟩
    rw [show deriv stefanF = fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2 / 4) from
      funext deriv_stefanF]
    fun_prop
  exact htop.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `stefanF` is strictly increasing on `ℝ`. -/
theorem strictMono_stefanF : StrictMono stefanF :=
  strictMono_of_deriv_pos deriv_stefanF_pos

/-- `stefanF x > 0` for `x > 0`. -/
theorem stefanF_pos {x : ℝ} (hx : 0 < x) : 0 < stefanF x := by
  simpa using strictMono_stefanF hx

/-- `stefanF x ≥ 0` for `x ≥ 0`. -/
theorem stefanF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ stefanF x := by
  simpa using strictMono_stefanF.monotone hx

/-- `stefanF x < 1` for all `x : ℝ`. -/
theorem stefanF_lt_one (x : ℝ) : stefanF x < 1 :=
  TauCeti.Real.erf_lt_one (x / 2)

/-- `-1 < stefanF x` for all `x : ℝ`. -/
theorem neg_one_lt_stefanF (x : ℝ) : -1 < stefanF x :=
  TauCeti.Real.neg_one_lt_erf (x / 2)

/-- Limit `stefanF x → 1` as `x → +∞`. -/
theorem tendsto_stefanF_atTop : Tendsto stefanF atTop (𝓝 1) :=
  TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const two_pos)

/-- Limit `stefanF x → -1` as `x → -∞`. -/
theorem tendsto_stefanF_atBot : Tendsto stefanF atBot (𝓝 (-1)) :=
  TauCeti.Real.tendsto_erf_atBot.comp (tendsto_id.atBot_div_const two_pos)

/-- `stefanF` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitz_stefanF : LipschitzWith 1 stefanF :=
  lipschitzWith_of_nnNorm_deriv_le differentiable_stefanF fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg
      (deriv_stefanF_pos x).le]
    exact (deriv_stefanF_lt_one x).le

/-- Quantitative Lipschitz inequality `|stefanF x - stefanF y| ≤ |x - y|`. -/
theorem abs_stefanF_sub_le (x y : ℝ) : |stefanF x - stefanF y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitz_stefanF.dist_le_mul x y

/-- Monotone difference inequality `stefanF x - stefanF y ≤ x - y` for `y ≤ x`. -/
theorem stefanF_sub_le {x y : ℝ} (hyx : y ≤ x) : stefanF x - stefanF y ≤ x - y := by
  have h := abs_stefanF_sub_le x y
  rwa [abs_of_nonneg (sub_nonneg.mpr (strictMono_stefanF.monotone hyx)),
    abs_of_nonneg (sub_nonneg.mpr hyx)] at h

/-- Inverse of `stefanF` on `(-1, 1)`, given by `stefanFInv y = 2 * Real.erfInv y`
(and totalized to `0` outside `(-1, 1)`). -/
def stefanFInv (y : ℝ) : ℝ := 2 * Real.erfInv y

/-- Defining formula for `stefanFInv`. -/
theorem stefanFInv_def (y : ℝ) : stefanFInv y = 2 * Real.erfInv y := rfl

@[simp, grind =]
theorem stefanFInv_zero : stefanFInv 0 = 0 := by simp [stefanFInv_def]

@[simp, grind =]
theorem stefanFInv_neg (y : ℝ) : stefanFInv (-y) = -stefanFInv y := by
  simp [stefanFInv_def]

@[simp, grind =]
theorem stefanF_stefanFInv {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    stefanF (stefanFInv y) = y := by
  rw [stefanF_def, stefanFInv_def, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.erf_erfInv hy

@[simp, grind =]
theorem stefanFInv_stefanF (x : ℝ) : stefanFInv (stefanF x) = x := by
  rw [stefanFInv_def, stefanF_def, Real.erfInv_erf]
  ring

@[simp, grind =]
theorem stefanFInv_pos_iff {y : ℝ} : 0 < stefanFInv y ↔ y ∈ Set.Ioo 0 1 := by
  rw [stefanFInv_def, mul_pos_iff_of_pos_left two_pos, Real.erfInv_pos_iff]

/-- Order equivalence `stefanFInv y ≤ x ↔ y ≤ stefanF x` for `y ∈ (-1, 1)`. -/
theorem stefanFInv_le_iff {x y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    stefanFInv y ≤ x ↔ y ≤ stefanF x := by
  conv_rhs => rw [← stefanF_stefanFInv hy]
  exact strictMono_stefanF.le_iff_le.symm

/-- Strict order equivalence `stefanFInv y < x ↔ y < stefanF x` for `y ∈ (-1, 1)`. -/
theorem stefanFInv_lt_iff {x y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    stefanFInv y < x ↔ y < stefanF x := by
  conv_rhs => rw [← stefanF_stefanFInv hy]
  exact strictMono_stefanF.lt_iff_lt.symm

/-- Strict monotonicity of `stefanFInv` on `(-1, 1)`. -/
theorem strictMonoOn_stefanFInv : StrictMonoOn stefanFInv (Set.Ioo (-1) 1) :=
  fun _ ha _ hb hab ↦ mul_lt_mul_of_pos_left (Real.strictMonoOn_erfInv ha hb hab) two_pos

/-- Continuity of `stefanFInv` on `(-1, 1)`. -/
theorem continuousOn_stefanFInv : ContinuousOn stefanFInv (Set.Ioo (-1) 1) :=
  continuousOn_const.mul Real.continuousOn_erfInv

/-- Continuity of `stefanFInv` at any point of `(-1, 1)`. -/
theorem continuousAt_stefanFInv {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousAt stefanFInv y :=
  continuousOn_stefanFInv.continuousAt (Ioo_mem_nhds hy.1 hy.2)

/-- `stefanFInv y → +∞` as `y → 1⁻`. -/
theorem tendsto_stefanFInv_nhdsLT_one : Tendsto stefanFInv (𝓝[<] 1) atTop :=
  tendsto_const_nhds.pos_mul_atTop two_pos Real.tendsto_erfInv_nhdsLT_one

/-! ### Multi-phase Stefan problem parameters, solution type, and fictive phase insertion -/

/-- Physical parameters of a multi-phase Stefan problem on the half-line (`EPanov1.tex` §1):
initial temperature `u 0`, strictly increasing phase-transition temperatures `u i` tending to
`+∞`, positive phase diffusivities `a i > 0`, positive conductivities `k i > 0`, and
nonnegative latent specific heats `d i ≥ 0` for `1 ≤ i`. -/
@[ext]
structure StefanParams where
  /-- Initial temperature `u 0` and phase-transition temperatures `u i` (`i ≥ 1`). -/
  u : ℕ → ℝ
  /-- Diffusivity constants `a i > 0` for each phase `i`. -/
  a : ℕ → ℝ
  /-- Thermal conductivities `k i > 0` for each phase `i`. -/
  k : ℕ → ℝ
  /-- Latent specific heats (Stefan numbers) `d i ≥ 0` on phase transitions `i ≥ 1`. -/
  d : ℕ → ℝ
  /-- Phase-transition temperatures are strictly increasing. -/
  u_strictMono : StrictMono u
  /-- Phase-transition temperatures are unbounded above. -/
  u_tendsto : Tendsto u atTop atTop
  /-- All phase diffusivities are strictly positive. -/
  a_pos : ∀ i, 0 < a i
  /-- All phase thermal conductivities are strictly positive. -/
  k_pos : ∀ i, 0 < k i
  /-- All latent heats (`i ≥ 1`) are nonnegative. -/
  d_nonneg : ∀ i, 1 ≤ i → 0 ≤ d i

namespace StefanParams

/-- Strict temperature step `p.u i < p.u (i + 1)`. -/
theorem u_lt_succ (p : StefanParams) (i : ℕ) : p.u i < p.u (i + 1) :=
  p.u_strictMono (Nat.lt_succ_self i)

/-- Positive temperature jump `0 < p.u (i + 1) - p.u i`. -/
theorem u_sub_pos (p : StefanParams) (i : ℕ) : 0 < p.u (i + 1) - p.u i :=
  sub_pos.mpr (p.u_lt_succ i)

/-- Strict monotonicity of `p.u`. -/
theorem u_lt_of_lt (p : StefanParams) {i j : ℕ} (hij : i < j) : p.u i < p.u j :=
  p.u_strictMono hij

/-- Monotonicity of `p.u`. -/
theorem u_le_of_le (p : StefanParams) {i j : ℕ} (hij : i ≤ j) : p.u i ≤ p.u j :=
  p.u_strictMono.monotone hij

/-- For every `r : ℝ`, there exists `n : ℕ` with `r ≤ p.u (n + 1)`. -/
theorem exists_le_u_succ (p : StefanParams) (r : ℝ) : ∃ n : ℕ, r ≤ p.u (n + 1) := by
  obtain ⟨m, hm⟩ := (p.u_tendsto.eventually (eventually_ge_atTop r)).exists
  exact ⟨m, hm.trans (p.u_le_of_le (Nat.le_succ m))⟩

/-- Solution type `n : ℕ` determined by `p.u n < uD ≤ p.u (n + 1)` when `p.u 0 < uD`. -/
def dirichletType (p : StefanParams) (uD : ℝ) : ℕ :=
  sInf {n : ℕ | uD ≤ p.u (n + 1)}

/-- Defining formula for `StefanParams.dirichletType`. -/
theorem dirichletType_def (p : StefanParams) (uD : ℝ) :
    dirichletType p uD = sInf {n : ℕ | uD ≤ p.u (n + 1)} := rfl

/-- Upper bound `uD ≤ p.u (p.dirichletType uD + 1)` for every `uD : ℝ`. -/
theorem le_u_dirichletType_succ (p : StefanParams) (uD : ℝ) :
    uD ≤ p.u (p.dirichletType uD + 1) := by
  have hne : {n : ℕ | uD ≤ p.u (n + 1)}.Nonempty := p.exists_le_u_succ uD
  exact Nat.sInf_mem hne

/-- Lower strict bound `p.u (p.dirichletType uD) < uD` whenever `p.u 0 < uD`. -/
theorem u_dirichletType_lt (p : StefanParams) {uD : ℝ} (huD : p.u 0 < uD) :
    p.u (p.dirichletType uD) < uD := by
  cases h : p.dirichletType uD with
  | zero => exact huD
  | succ m =>
    have hlt : m < sInf {n : ℕ | uD ≤ p.u (n + 1)} := by
      rw [← dirichletType_def, h]; exact Nat.lt_succ_self m
    exact lt_of_not_ge (Nat.notMem_of_lt_sInf hlt)

/-- Uniqueness of the solution type `n` satisfying `p.u n < uD ≤ p.u (n + 1)`. -/
theorem dirichletType_eq_of_mem {p : StefanParams} {uD : ℝ} {n : ℕ}
    (hlo : p.u n < uD) (hhi : uD ≤ p.u (n + 1)) : p.dirichletType uD = n := by
  have hu0 : p.u 0 < uD := (p.u_le_of_le (Nat.zero_le n)).trans_lt hlo
  have h1 := p.u_dirichletType_lt hu0
  have h2 := p.le_u_dirichletType_succ uD
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : p.u (p.dirichletType uD + 1) ≤ p.u n := p.u_le_of_le (Nat.succ_le_of_lt hlt)
    linarith
  · have : p.u (n + 1) ≤ p.u (p.dirichletType uD) := p.u_le_of_le (Nat.succ_le_of_lt hgt)
    linarith

@[simp]
theorem dirichletType_u_succ (p : StefanParams) (n : ℕ) :
    p.dirichletType (p.u (n + 1)) = n :=
  p.dirichletType_eq_of_mem (p.u_lt_succ n) le_rfl

/-- Inserts a fictive phase-transition temperature `uStar ∈ (p.u i, p.u (i + 1))` with latent
heat `0` and matching diffusivity `p.a i` and conductivity `p.k i`. -/
def insertPhase (p : StefanParams) (i : ℕ) (uStar : ℝ) (hlo : p.u i < uStar)
    (hhi : uStar < p.u (i + 1)) : StefanParams where
  u j := if j ≤ i then p.u j else if j = i + 1 then uStar else p.u (j - 1)
  a j := if j ≤ i then p.a j else p.a (j - 1)
  k j := if j ≤ i then p.k j else p.k (j - 1)
  d j := if j ≤ i then p.d j else if j = i + 1 then 0 else p.d (j - 1)
  u_strictMono := by
    intro m n hmn
    dsimp only
    by_cases hm1 : m ≤ i <;> by_cases hn1 : n ≤ i
    · rw [ite_eq_left hm1, ite_eq_left hn1]
      exact p.u_strictMono hmn
    · rw [ite_eq_left hm1, ite_eq_right hn1]
      by_cases hn2 : n = i + 1
      · rw [ite_eq_left hn2]
        exact (p.u_le_of_le hm1).trans_lt hlo
      · rw [ite_eq_right hn2]
        exact p.u_strictMono (by omega)
    · exfalso; omega
    · rw [ite_eq_right hm1, ite_eq_right hn1]
      by_cases hm2 : m = i + 1
      · rw [ite_eq_left hm2, ite_eq_right (by omega : n ≠ i + 1)]
        exact hhi.trans_le (p.u_le_of_le (by omega))
      · rw [ite_eq_right hm2, ite_eq_right (by omega : n ≠ i + 1)]
        exact p.u_strictMono (by omega)
  u_tendsto := by
    refine tendsto_atTop_atTop.2 fun b ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 p.u_tendsto b
    refine ⟨max N (i + 1) + 1, fun j hj ↦ ?_⟩
    have hj_gt : ¬j ≤ i := by omega
    have hj_ne : j ≠ i + 1 := by omega
    rw [ite_eq_right hj_gt, ite_eq_right hj_ne]
    exact hN (j - 1) (by omega)
  a_pos j := by split_ifs <;> exact p.a_pos _
  k_pos j := by split_ifs <;> exact p.k_pos _
  d_nonneg j hj := by
    by_cases h1 : j ≤ i
    · rw [ite_eq_left h1]; exact p.d_nonneg j hj
    · rw [ite_eq_right h1]
      by_cases h2 : j = i + 1
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]; exact p.d_nonneg (j - 1) (by omega)

@[simp]
theorem insertPhase_u_le (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : j ≤ i) :
    (p.insertPhase i uStar hlo hhi).u j = p.u j :=
  ite_eq_left hj

@[simp]
theorem insertPhase_u_mid (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} :
    (p.insertPhase i uStar hlo hhi).u (i + 1) = uStar := by
  change (if i + 1 ≤ i then p.u (i + 1) else if i + 1 = i + 1 then uStar else p.u (i + 1 - 1)) =
    uStar
  rw [ite_eq_right (by omega), ite_eq_left rfl]

@[simp]
theorem insertPhase_u_gt (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : i + 1 < j) :
    (p.insertPhase i uStar hlo hhi).u j = p.u (j - 1) := by
  change (if j ≤ i then p.u j else if j = i + 1 then uStar else p.u (j - 1)) = p.u (j - 1)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp]
theorem insertPhase_a_le (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : j ≤ i) :
    (p.insertPhase i uStar hlo hhi).a j = p.a j :=
  ite_eq_left hj

@[simp]
theorem insertPhase_a_gt (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : i < j) :
    (p.insertPhase i uStar hlo hhi).a j = p.a (j - 1) :=
  ite_eq_right (by omega)

@[simp]
theorem insertPhase_k_le (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : j ≤ i) :
    (p.insertPhase i uStar hlo hhi).k j = p.k j :=
  ite_eq_left hj

@[simp]
theorem insertPhase_k_gt (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : i < j) :
    (p.insertPhase i uStar hlo hhi).k j = p.k (j - 1) :=
  ite_eq_right (by omega)

@[simp]
theorem insertPhase_d_le (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : j ≤ i) :
    (p.insertPhase i uStar hlo hhi).d j = p.d j :=
  ite_eq_left hj

@[simp]
theorem insertPhase_d_mid (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} :
    (p.insertPhase i uStar hlo hhi).d (i + 1) = 0 := by
  change (if i + 1 ≤ i then p.d (i + 1) else if i + 1 = i + 1 then 0 else p.d (i + 1 - 1)) = 0
  rw [ite_eq_right (by omega), ite_eq_left rfl]

@[simp]
theorem insertPhase_d_gt (p : StefanParams) {i : ℕ} {uStar : ℝ} {hlo : p.u i < uStar}
    {hhi : uStar < p.u (i + 1)} {j : ℕ} (hj : i + 1 < j) :
    (p.insertPhase i uStar hlo hhi).d j = p.d (j - 1) := by
  change (if j ≤ i then p.d j else if j = i + 1 then 0 else p.d (j - 1)) = p.d (j - 1)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end StefanParams

end Papers.arxiv_2608_10732

end
