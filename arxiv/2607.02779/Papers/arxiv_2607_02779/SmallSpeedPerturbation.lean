module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_02779.Equilibria

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small Wave-Speed Perturbation Expansion ($|c| \ll 1$)

This module formalizes the $|c| \ll 1$ asymptotic perturbation analysis of the phase-plane ODE
$$
W(U) \frac{\mathrm{d}W}{\mathrm{d}U} = -c W(U) - U(1 - U), \qquad W(1) = 0,
$$
and the resulting mass-conserving boundary-condition matching $W(U^*) = -c U^*$ for the
nondimensional Fisher–KPP moving-boundary model:

1. Leading-order ($\mathcal{O}(1)$) exact zero-speed solution
   $W_0(U) = -(1 - U)\sqrt{(1 + 2U)/3}$, its ODE $W_0(U) W_0'(U) = -U(1 - U)$, its conservation
   along the zero-speed Hamiltonian level set $H(U, W_0(U)) = 1/6$, and uniqueness of the
   nonnegative steady state $U^* = 1$.
2. First-order ($\mathcal{O}(c)$) correction $W_1(U)$, its smooth removable-singularity extension
   $W_1^{\mathrm{smooth}}(U)$ across $U = 1$ with $\lim_{U \to 1} W_1(U) = 0$, and the exact
   $\mathcal{O}(c)$ phase-plane ODE $\frac{\mathrm{d}}{\mathrm{d}U}(W_0 W_1^{\mathrm{smooth}}) =
   -W_0$.
3. Taylor expansions of $W_0$ and $W_1^{\mathrm{smooth}}$ at $U = 1$, unique coefficient matching
   $U^*(c) = 1 - c + \frac{1}{6} c^2 + \mathcal{O}(c^3)$, IVT existence of a small-$|c|$ root of
   the $\mathcal{O}(c)$ truncated boundary equation, and asymptotic inversion
   $c = -(U^* - 1) + \frac{1}{6}(U^* - 1)^2 + \mathcal{O}((U^* - 1)^3)$.

## Main declarations

* `Papers.arxiv_2607_02779.smallPertW0`, `Papers.arxiv_2607_02779.smallPertW1`,
  `Papers.arxiv_2607_02779.smallPertW1Smooth`, `Papers.arxiv_2607_02779.smallPertTrunc1`
* `Papers.arxiv_2607_02779.smallPertW1_eq_smooth`,
  `Papers.arxiv_2607_02779.hasDerivAt_smallPertW0`,
  `Papers.arxiv_2607_02779.hasDerivAt_smallPertW0_one`,
  `Papers.arxiv_2607_02779.smallPertW0_ode`,
  `Papers.arxiv_2607_02779.hamiltonianZero_smallPertW0`,
  `Papers.arxiv_2607_02779.smallPertW0_eq_zero_iff`
* `Papers.arxiv_2607_02779.hasDerivAt_smallPertW1Smooth`,
  `Papers.arxiv_2607_02779.hasDerivAt_smallPertW1Smooth_one`,
  `Papers.arxiv_2607_02779.tendsto_smallPertW1_one`,
  `Papers.arxiv_2607_02779.hasDerivAt_smallPertW0_mul_W1Smooth`,
  `Papers.arxiv_2607_02779.smallPertW1Smooth_ode`
* `Papers.arxiv_2607_02779.smallPertW0_taylor_isBigO`,
  `Papers.arxiv_2607_02779.smallPertW1Smooth_taylor_isBigO`,
  `Papers.arxiv_2607_02779.smallPertFront_coeff_unique`,
  `Papers.arxiv_2607_02779.exists_smallPertTrunc1_root_isBigO`,
  `Papers.arxiv_2607_02779.smallPertFront_inversion`

## Source correspondence

Formalizes Section 2.4 of Georgia R. Weatherley, Adrianne L. Jenner, and
Michael C. Dallaston, *Invading and receding travelling waves of the Fisher-KPP equation with a
mass-conserving, moving boundary* (`arXiv:2607.02779`).

## Formalization Notes

None.
-/

public section

open Filter Topology Asymptotics

namespace Papers.arxiv_2607_02779

/-! ### 1. Coefficients and smooth extension for $|c| \ll 1$ -/

/-- Leading-order ($\mathcal{O}(1)$) solution $W_0(U) = -(1 - U)\sqrt{(1 + 2U)/3}$
of the phase-plane ODE for $|c| \ll 1$ (exact for $c = 0$). -/
noncomputable def smallPertW0 (U : ℝ) : ℝ :=
  -(1 - U) * Real.sqrt ((1 + 2 * U) / 3)

/-- First-order ($\mathcal{O}(c)$) coefficient
$W_1(U) = \dfrac{-(U - 2)(1 + 2U)^{3/2} - \sqrt{27}}{5 (U - 1) \sqrt{1 + 2U}}$
in the $|c| \ll 1$ perturbation expansion of $W(U)$. -/
noncomputable def smallPertW1 (U : ℝ) : ℝ :=
  (-(U - 2) * (1 + 2 * U) ^ ((3 : ℝ) / 2) - Real.sqrt 27) /
    (5 * (U - 1) * Real.sqrt (1 + 2 * U))

/-- Smooth removable-singularity extension of `smallPertW1` across $U = 1$:
writing $s = \sqrt{1 + 2 U}$,
$$
W_1^{\mathrm{smooth}}(U)
  = -\frac{(s - \sqrt{3})(s^3 + 2\sqrt{3}\,s^2 + 4 s + 2\sqrt{3})}{5 s (s + \sqrt{3})}.
$$ -/
noncomputable def smallPertW1Smooth (U : ℝ) : ℝ :=
  let s := Real.sqrt (1 + 2 * U);
  -((s - Real.sqrt 3) * (s ^ 3 + 2 * Real.sqrt 3 * s ^ 2 + 4 * s + 2 * Real.sqrt 3)) /
    (5 * s * (s + Real.sqrt 3))

/-- The $\mathcal{O}(c)$ truncation $W_0(U) + c W_1^{\mathrm{smooth}}(U)$ of the $|c| \ll 1$
perturbation expansion of $W(U)$. -/
noncomputable def smallPertTrunc1 (c U : ℝ) : ℝ :=
  smallPertW0 U + c * smallPertW1Smooth U

lemma smallPertW0_def (U : ℝ) :
    smallPertW0 U = -(1 - U) * Real.sqrt ((1 + 2 * U) / 3) := by
  rfl

lemma smallPertW1_def (U : ℝ) :
    smallPertW1 U =
      (-(U - 2) * (1 + 2 * U) ^ ((3 : ℝ) / 2) - Real.sqrt 27) /
        (5 * (U - 1) * Real.sqrt (1 + 2 * U)) := by
  rfl

lemma smallPertW1Smooth_def (U : ℝ) :
    smallPertW1Smooth U =
      -((Real.sqrt (1 + 2 * U) - Real.sqrt 3) *
          (Real.sqrt (1 + 2 * U) ^ 3 + 2 * Real.sqrt 3 * Real.sqrt (1 + 2 * U) ^ 2 +
            4 * Real.sqrt (1 + 2 * U) + 2 * Real.sqrt 3)) /
        (5 * Real.sqrt (1 + 2 * U) * (Real.sqrt (1 + 2 * U) + Real.sqrt 3)) := by
  rfl

lemma smallPertTrunc1_def (c U : ℝ) :
    smallPertTrunc1 c U = smallPertW0 U + c * smallPertW1Smooth U := by
  rfl

@[simp]
lemma smallPertW0_one : smallPertW0 1 = 0 := by
  rw [smallPertW0_def]
  simp

@[simp]
lemma smallPertW1Smooth_one : smallPertW1Smooth 1 = 0 := by
  rw [smallPertW1Smooth_def]
  have h3 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
  rw [h3, sub_self, zero_mul, neg_zero, zero_div]

@[simp]
lemma smallPertTrunc1_one (c : ℝ) : smallPertTrunc1 c 1 = 0 := by
  rw [smallPertTrunc1_def, smallPertW0_one, smallPertW1Smooth_one]
  ring

/-- For every $U > -1/2$ with $U \ne 1$, the raw formula `smallPertW1 U` coincides with its
factored smooth extension `smallPertW1Smooth U`. -/
theorem smallPertW1_eq_smooth {U : ℝ} (hU : -1 / 2 < U) (hne : U ≠ 1) :
    smallPertW1 U = smallPertW1Smooth U := by
  have hpos : 0 < 1 + 2 * U := by linarith
  set s : ℝ := Real.sqrt (1 + 2 * U)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 1 + 2 * U := Real.sq_sqrt (le_of_lt hpos)
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_cb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, hr3_sq, mul_comm]
  have hr27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    have : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hrpow : (1 + 2 * U) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    have h1 : (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
    rw [h1, Real.rpow_mul (le_of_lt hpos), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hU_eq : U = (s ^ 2 - 1) / 2 := by linarith
  have hs_ne_r3 : s - Real.sqrt 3 ≠ 0 := by
    intro h
    have : s = Real.sqrt 3 := sub_eq_zero.mp h
    have : s ^ 2 = 3 := by rw [this, hr3_sq]
    exact hne (by linarith)
  have hden2 : 5 * s * (s + Real.sqrt 3) ≠ 0 := by positivity
  rw [smallPertW1_def, smallPertW1Smooth_def]
  change (-(U - 2) * (1 + 2 * U) ^ ((3 : ℝ) / 2) - Real.sqrt 27) / (5 * (U - 1) * s) =
    -((s - Real.sqrt 3) * (s ^ 3 + 2 * Real.sqrt 3 * s ^ 2 + 4 * s + 2 * Real.sqrt 3)) /
      (5 * s * (s + Real.sqrt 3))
  rw [hrpow, hr27, hU_eq]
  rw [div_eq_div_iff (by
    have h1 : (s ^ 2 - 1) / 2 - 1 = (s - Real.sqrt 3) * (s + Real.sqrt 3) / 2 := by
      nlinarith [hr3_sq]
    rw [h1]
    have hsp : s + Real.sqrt 3 ≠ 0 := by positivity
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero hs_ne_r3 hsp) (by norm_num)))
      (ne_of_gt hs_pos)) hden2]
  have hkey : -((s ^ 2 - 1) / 2 - 2) * s ^ 3 - 3 * Real.sqrt 3 =
      -(1 / 2) * (s - Real.sqrt 3) ^ 2 *
        (s ^ 3 + 2 * Real.sqrt 3 * s ^ 2 + 4 * s + 2 * Real.sqrt 3) := by
    ring_nf
    rw [hr3_cb, hr3_sq]
    ring
  have hU1 : (s ^ 2 - 1) / 2 - 1 = (1 / 2) * (s - Real.sqrt 3) * (s + Real.sqrt 3) := by
    nlinarith [hr3_sq]
  rw [hkey, hU1]
  ring

/-! ### 2. Derivatives, exact ODEs, and Hamiltonian conservation -/

private lemma hasDerivAt_sqrt_one_add_two_mul {U : ℝ} (hU : -1 / 2 < U) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * x)) (1 / Real.sqrt (1 + 2 * U)) U := by
  have hpos : 0 < 1 + 2 * U := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 U := by
    have h := ((hasDerivAt_id' U).const_mul 2).const_add (1 : ℝ)
    convert h using 1
    ring
  have hsq := hlin.sqrt (ne_of_gt hpos)
  convert hsq using 1
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Derivative of `smallPertW0` at every $U > -1/2$. -/
lemma hasDerivAt_smallPertW0 {U : ℝ} (hU : -1 / 2 < U) :
    HasDerivAt smallPertW0 (U / Real.sqrt ((1 + 2 * U) / 3)) U := by
  have hpos3 : 0 < (1 + 2 * U) / 3 := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ -(1 - x)) 1 U := by
    have h := ((hasDerivAt_id' U).const_sub (1 : ℝ)).neg
    have hfun : (-(fun x : ℝ ↦ 1 - x)) = (fun x : ℝ ↦ -(1 - x)) := rfl
    rw [hfun] at h
    convert h using 1
    ring
  have harg : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x) / 3) (2 / 3) U := by
    have h := (((hasDerivAt_id' U).const_mul 2).const_add (1 : ℝ)).div_const 3
    convert h using 1
    ring
  have hrt := harg.sqrt (ne_of_gt hpos3)
  have hmul := hlin.mul hrt
  set r : ℝ := Real.sqrt ((1 + 2 * U) / 3)
  have hrt_pos : 0 < r := Real.sqrt_pos.mpr hpos3
  have hrt_sq : r ^ 2 = (1 + 2 * U) / 3 := Real.sq_sqrt (le_of_lt hpos3)
  have hfun : (fun x : ℝ ↦ -(1 - x)) * (fun x : ℝ ↦ Real.sqrt ((1 + 2 * x) / 3)) =
      smallPertW0 := by
    ext x
    simp [smallPertW0_def]
  rw [hfun] at hmul
  convert hmul using 1
  field_simp [ne_of_gt hrt_pos]
  nlinarith [hrt_sq]

/-- At $U = 1$, `smallPertW0` has derivative $1$. -/
theorem hasDerivAt_smallPertW0_one : HasDerivAt smallPertW0 1 1 := by
  have h := hasDerivAt_smallPertW0 (U := 1) (by norm_num)
  have h3 : ((1 : ℝ) + 2 * 1) / 3 = 1 := by norm_num
  rw [h3, Real.sqrt_one, div_one] at h
  exact h

/-- `smallPertW0` satisfies the exact $\mathcal{O}(1)$ phase-plane ODE
$W_0(U) W_0'(U) = -U (1 - U)$ for all $U > -1/2$. -/
theorem smallPertW0_ode {U : ℝ} (hU : -1 / 2 < U) :
    smallPertW0 U * deriv smallPertW0 U = -U * (1 - U) := by
  have hpos3 : 0 < (1 + 2 * U) / 3 := by linarith
  set r : ℝ := Real.sqrt ((1 + 2 * U) / 3)
  have hrt_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos3)
  rw [(hasDerivAt_smallPertW0 hU).deriv, smallPertW0_def]
  change -(1 - U) * r * (U / r) = -U * (1 - U)
  field_simp [hrt_ne]

/-- For every $U \ge -1/2$, the zero-speed phase-plane graph `(U, smallPertW0 U)` lies on the
Hamiltonian level set $H(U, W_0(U)) = 1/6$ passing through the saddle equilibrium $(1, 0)$. -/
theorem hamiltonianZero_smallPertW0 {U : ℝ} (hU : -1 / 2 ≤ U) :
    hamiltonianZero U (smallPertW0 U) = 1 / 6 := by
  have hnonneg : 0 ≤ (1 + 2 * U) / 3 := by linarith
  rw [hamiltonianZero_def, smallPertW0_def, mul_pow, Real.sq_sqrt hnonneg]
  ring

/-- For $U \ge 0$, $W_0(U) = 0 \iff U = 1$, confirming that $U^* = 1$ is the unique nonnegative
steady-state front density for $c = 0$. -/
theorem smallPertW0_eq_zero_iff {U : ℝ} (hU : 0 ≤ U) :
    smallPertW0 U = 0 ↔ U = 1 := by
  have hpos3 : 0 < (1 + 2 * U) / 3 := by linarith
  have hrt_ne : Real.sqrt ((1 + 2 * U) / 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos3)
  rw [smallPertW0_def]
  constructor
  · intro h
    have h1 : -(1 - U) = 0 := (mul_eq_zero.mp h).resolve_right hrt_ne
    linarith
  · rintro rfl
    ring

/-- Derivative of `smallPertW1Smooth` at every $U > -1/2$. -/
lemma hasDerivAt_smallPertW1Smooth {U : ℝ} (hU : -1 / 2 < U) :
    HasDerivAt smallPertW1Smooth
      (-(((4 * Real.sqrt (1 + 2 * U) ^ 3 + 3 * Real.sqrt 3 * Real.sqrt (1 + 2 * U) ^ 2 -
            4 * Real.sqrt (1 + 2 * U) - 2 * Real.sqrt 3) *
            (Real.sqrt (1 + 2 * U) * (Real.sqrt (1 + 2 * U) + Real.sqrt 3)) -
          ((Real.sqrt (1 + 2 * U) - Real.sqrt 3) *
            (Real.sqrt (1 + 2 * U) ^ 3 + 2 * Real.sqrt 3 * Real.sqrt (1 + 2 * U) ^ 2 +
              4 * Real.sqrt (1 + 2 * U) + 2 * Real.sqrt 3)) *
            (2 * Real.sqrt (1 + 2 * U) + Real.sqrt 3)) /
        (5 * (Real.sqrt (1 + 2 * U) * (Real.sqrt (1 + 2 * U) + Real.sqrt 3)) ^ 2)) /
        Real.sqrt (1 + 2 * U)) U := by
  set s : ℝ := Real.sqrt (1 + 2 * U)
  have hpos : 0 < 1 + 2 * U := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_ne : 5 * s * (s + Real.sqrt 3) ≠ 0 := by positivity
  let N : ℝ → ℝ := fun t ↦
    (t - Real.sqrt 3) * (t ^ 3 + 2 * Real.sqrt 3 * t ^ 2 + 4 * t + 2 * Real.sqrt 3)
  let D : ℝ → ℝ := fun t ↦ 5 * t * (t + Real.sqrt 3)
  have hN : HasDerivAt N
      (4 * s ^ 3 + 3 * Real.sqrt 3 * s ^ 2 - 4 * s - 2 * Real.sqrt 3) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - Real.sqrt 3) 1 s :=
      (hasDerivAt_id' s).sub_const (Real.sqrt 3)
    have h2 : HasDerivAt
        (fun t : ℝ ↦ t ^ 3 + 2 * Real.sqrt 3 * t ^ 2 + 4 * t + 2 * Real.sqrt 3)
        (3 * s ^ 2 + 4 * Real.sqrt 3 * s + 4) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3) ((3 : ℕ) * s ^ (3 - 1)) s := hasDerivAt_pow 3 s
      have hb : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt 3 * t ^ 2)
          (2 * Real.sqrt 3 * ((2 : ℕ) * s ^ (2 - 1))) s :=
        (hasDerivAt_pow 2 s).const_mul (2 * Real.sqrt 3)
      have hc : HasDerivAt (fun t : ℝ ↦ 4 * t) (4 * 1) s := (hasDerivAt_id' s).const_mul 4
      have hab : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 2 * Real.sqrt 3 * t ^ 2)
          ((3 : ℕ) * s ^ (3 - 1) + 2 * Real.sqrt 3 * ((2 : ℕ) * s ^ (2 - 1))) s := ha.add hb
      have habc : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 2 * Real.sqrt 3 * t ^ 2 + 4 * t)
          ((3 : ℕ) * s ^ (3 - 1) + 2 * Real.sqrt 3 * ((2 : ℕ) * s ^ (2 - 1)) + 4 * 1) s :=
        hab.add hc
      have hd := habc.add_const (2 * Real.sqrt 3)
      convert hd using 1
      ring
    have hm := h1.mul h2
    have hfunN : (fun t : ℝ ↦ t - Real.sqrt 3) *
        (fun t : ℝ ↦ t ^ 3 + 2 * Real.sqrt 3 * t ^ 2 + 4 * t + 2 * Real.sqrt 3) = N := rfl
    rw [hfunN] at hm
    convert hm using 1
    have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hr3_sq]
    ring
  have hD : HasDerivAt D (5 * (2 * s + Real.sqrt 3)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 s := by
      have h := (hasDerivAt_id' s).const_mul 5
      convert h using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt 3) 1 s :=
      (hasDerivAt_id' s).add_const (Real.sqrt 3)
    have hm := h1.mul h2
    have hfunD : (fun t : ℝ ↦ 5 * t) * (fun t : ℝ ↦ t + Real.sqrt 3) = D := rfl
    rw [hfunD] at hm
    convert hm using 1
    ring
  have hquot := (hN.neg).div hD hden_ne
  have hcomp := hquot.comp U (hasDerivAt_sqrt_one_add_two_mul hU)
  have hfun : ((-N / D) ∘ fun x : ℝ ↦ Real.sqrt (1 + 2 * x)) = smallPertW1Smooth := by
    ext x
    simp [N, D, smallPertW1Smooth_def]
  rw [hfun] at hcomp
  convert hcomp using 1
  simp only [Pi.neg_apply, N, D]
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsp_ne : s + Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs_ne, hsp_ne]
  ring

/-- `smallPertW1Smooth` has derivative $-1/2$ at $U = 1$. -/
theorem hasDerivAt_smallPertW1Smooth_one :
    HasDerivAt smallPertW1Smooth (-1 / 2) 1 := by
  have h := hasDerivAt_smallPertW1Smooth (U := 1) (by norm_num)
  have h3 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  convert h using 1
  rw [h3]
  field_simp [hr3_ne]
  ring_nf
  rw [hr3_sq]
  ring

/-- The raw formula `smallPertW1` tends to $0$ as $U \to 1$ ($U \ne 1$), showing that $U = 1$
is a removable singularity with value `smallPertW1Smooth 1 = 0`. -/
theorem tendsto_smallPertW1_one :
    Tendsto smallPertW1 (𝓝[≠] 1) (𝓝 0) := by
  have hcont : ContinuousAt smallPertW1Smooth 1 :=
    hasDerivAt_smallPertW1Smooth_one.continuousAt
  have ht : Tendsto smallPertW1Smooth (𝓝[≠] 1) (𝓝 0) := by
    rw [← smallPertW1Smooth_one]
    exact hcont.continuousWithinAt
  refine ht.congr' ?_
  have hgt : ∀ᶠ U in 𝓝 (1 : ℝ), -1 / 2 < U :=
    IsOpen.eventually_mem isOpen_Ioi (by norm_num : (-1 / 2 : ℝ) < 1)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hgt, self_mem_nhdsWithin] with U hU hne
  exact (smallPertW1_eq_smooth hU hne).symm

/-- Exact $\mathcal{O}(c)$ product-form ODE: for all $U > -1/2$,
$$
\frac{\mathrm{d}}{\mathrm{d}U}\bigl(W_0(U)\,W_1^{\mathrm{smooth}}(U)\bigr) = -W_0(U).
$$ -/
theorem hasDerivAt_smallPertW0_mul_W1Smooth {U : ℝ} (hU : -1 / 2 < U) :
    HasDerivAt (fun x ↦ smallPertW0 x * smallPertW1Smooth x) (-smallPertW0 U) U := by
  have hpos : 0 < 1 + 2 * U := by linarith
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set s : ℝ := Real.sqrt (1 + 2 * U)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 1 + 2 * U := Real.sq_sqrt (le_of_lt hpos)
  have hprod : ∀ x : ℝ, -1 / 2 < x →
      smallPertW0 x * smallPertW1Smooth x =
        (-(x - 2) * Real.sqrt (1 + 2 * x) ^ 3 - 3 * Real.sqrt 3) / (5 * Real.sqrt 3) := by
    intro x hx
    have hxpos : 0 < 1 + 2 * x := by linarith
    set t : ℝ := Real.sqrt (1 + 2 * x)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hxpos
    have ht_sq : t ^ 2 = 1 + 2 * x := Real.sq_sqrt (le_of_lt hxpos)
    have hrt_div : Real.sqrt ((1 + 2 * x) / 3) = t / Real.sqrt 3 := by
      rw [Real.sqrt_div (le_of_lt hxpos)]
    rw [smallPertW0_def, smallPertW1Smooth_def, hrt_div]
    change -(1 - x) * (t / Real.sqrt 3) *
        (-((t - Real.sqrt 3) *
            (t ^ 3 + 2 * Real.sqrt 3 * t ^ 2 + 4 * t + 2 * Real.sqrt 3)) /
          (5 * t * (t + Real.sqrt 3))) =
      (-(x - 2) * t ^ 3 - 3 * Real.sqrt 3) / (5 * Real.sqrt 3)
    have hx_eq : x = (t ^ 2 - 1) / 2 := by linarith
    rw [hx_eq]
    have hr3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hr3_pos
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have htp_ne : t + Real.sqrt 3 ≠ 0 := by positivity
    field_simp [ht_ne, htp_ne, hr3_ne]
    ring_nf
    rw [hr3_sq]
    ring
  have h_ev : (fun x ↦ smallPertW0 x * smallPertW1Smooth x) =ᶠ[𝓝 U]
      (fun x ↦
        (-(x - 2) * Real.sqrt (1 + 2 * x) ^ 3 - 3 * Real.sqrt 3) / (5 * Real.sqrt 3)) := by
    filter_upwards [IsOpen.eventually_mem isOpen_Ioi hU] with x hx
    exact hprod x hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_ev
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x - 2)) (-1) U :=
    ((hasDerivAt_id' U).sub_const (2 : ℝ)).neg
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * x) ^ 3)
      (3 * s ^ 2 * (1 / s)) U := by
    have h := (hasDerivAt_pow 3 s).comp U (hasDerivAt_sqrt_one_add_two_mul hU)
    have hfun : ((fun x : ℝ ↦ x ^ 3) ∘ fun x : ℝ ↦ Real.sqrt (1 + 2 * x)) =
        (fun x : ℝ ↦ Real.sqrt (1 + 2 * x) ^ 3) := rfl
    rw [hfun] at h
    convert h using 1
  have h3 : HasDerivAt
      (fun x : ℝ ↦
        (-(x - 2) * Real.sqrt (1 + 2 * x) ^ 3 - 3 * Real.sqrt 3) / (5 * Real.sqrt 3))
      ((-1 * s ^ 3 + -(U - 2) * (3 * s ^ 2 * (1 / s))) / (5 * Real.sqrt 3)) U :=
    ((h1.mul h2).sub_const (3 * Real.sqrt 3)).div_const (5 * Real.sqrt 3)
  convert h3 using 1
  rw [smallPertW0_def, Real.sqrt_div (le_of_lt hpos)]
  change -(-(1 - U) * (s / Real.sqrt 3)) =
    (-1 * s ^ 3 + -(U - 2) * (3 * s ^ 2 * (1 / s))) / (5 * Real.sqrt 3)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hr3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hr3_pos
  field_simp [hs_ne, hr3_ne]
  nlinarith [hs_sq]

/-- Expanded $\mathcal{O}(c)$ phase-plane ODE: for all $U > -1/2$,
$$
W_0(U) (W_1^{\mathrm{smooth}})'(U) + W_1^{\mathrm{smooth}}(U) W_0'(U) = -W_0(U).
$$ -/
theorem smallPertW1Smooth_ode {U : ℝ} (hU : -1 / 2 < U) :
    smallPertW0 U * deriv smallPertW1Smooth U +
      smallPertW1Smooth U * deriv smallPertW0 U = -smallPertW0 U := by
  have hd0 := hasDerivAt_smallPertW0 hU
  have hd1 := hasDerivAt_smallPertW1Smooth hU
  have hmul := hd0.mul hd1
  have hprod := hasDerivAt_smallPertW0_mul_W1Smooth hU
  have heq := hmul.unique hprod
  rw [hd0.deriv, hd1.deriv]
  linarith

/-! ### 3. Taylor expansions, front-density matching, IVT root, and inversion -/

/-- Quadratic Taylor expansion of `smallPertW0` at $U = 1$:
$W_0(1 + \varepsilon) = \varepsilon + \frac{1}{3}\varepsilon^2 + \mathcal{O}(\varepsilon^3)$
as $\varepsilon \to 0$. -/
theorem smallPertW0_taylor_isBigO :
    (fun ε : ℝ ↦ smallPertW0 (1 + ε) - (ε + ε ^ 2 / 3))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hball : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < 1 / 2 := by
    have hmem : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hmem] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [hball] with ε hε
  have habs := abs_lt.mp hε
  have hpos : 0 < 1 + 2 * ε / 3 := by linarith
  set r : ℝ := Real.sqrt (1 + 2 * ε / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = 1 + 2 * ε / 3 := Real.sq_sqrt (le_of_lt hpos)
  have hr_ge : 1 / 2 ≤ r := by
    have : (1 / 2 : ℝ) ^ 2 ≤ r ^ 2 := by rw [hr_sq]; linarith
    nlinarith
  have hW0 : smallPertW0 (1 + ε) = ε * r := by
    rw [smallPertW0_def]
    have harg : (1 + 2 * (1 + ε)) / 3 = 1 + 2 * ε / 3 := by ring
    rw [harg]
    ring
  have hden_pos : 0 < r + (1 + ε / 3) := by linarith
  have hr_diff : r - (1 + ε / 3) = -(ε ^ 2 / 9) / (r + (1 + ε / 3)) := by
    rw [eq_div_iff (ne_of_gt hden_pos)]
    nlinarith [hr_sq]
  rw [hW0, Real.norm_eq_abs, Real.norm_eq_abs]
  have hmul : ε * r - (ε + ε ^ 2 / 3) = ε * (r - (1 + ε / 3)) := by ring
  rw [hmul, hr_diff, abs_mul, abs_div, abs_neg, abs_of_pos hden_pos]
  have hden_ge : 1 ≤ r + (1 + ε / 3) := by linarith
  have hsq : |ε ^ 2 / 9| = ε ^ 2 / 9 := abs_of_nonneg (by positivity)
  rw [hsq]
  have hcube : |ε ^ 3| = |ε| * ε ^ 2 := by
    rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
  rw [hcube, one_mul]
  have h1 : (ε ^ 2 / 9) / (r + (1 + ε / 3)) ≤ ε ^ 2 := by
    calc (ε ^ 2 / 9) / (r + (1 + ε / 3))
        ≤ (ε ^ 2 / 9) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
      _ = ε ^ 2 / 9 := div_one _
      _ ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ε)

/-- Linear Taylor expansion of `smallPertW1Smooth` at $U = 1$:
$W_1^{\mathrm{smooth}}(1 + \varepsilon) = -\frac{1}{2}\varepsilon + \mathcal{O}(\varepsilon^2)$
as $\varepsilon \to 0$. -/
theorem smallPertW1Smooth_taylor_isBigO :
    (fun ε : ℝ ↦ smallPertW1Smooth (1 + ε) - (-ε / 2))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_cb : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, hr3_sq, mul_comm]
  have hr3_gt1 : 1 < Real.sqrt 3 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hr3_sq]; norm_num
    nlinarith
  have hr3_lt2 : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by rw [hr3_sq]; norm_num
    nlinarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, ?_⟩
  have hball : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < 1 / 2 := by
    have hmem : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hmem] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [hball] with ε hε
  have habs := abs_lt.mp hε
  have hpos : 0 < 3 + 2 * ε := by linarith
  set s : ℝ := Real.sqrt (3 + 2 * ε)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 3 + 2 * ε := Real.sq_sqrt (le_of_lt hpos)
  have hs_ge1 : 1 ≤ s := by
    have : (1 : ℝ) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; linarith
    nlinarith
  have hs_le2 : s ≤ 2 := by
    have : s ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [hs_sq]; linarith
    nlinarith
  have hε_eq : ε = (s - Real.sqrt 3) * (s + Real.sqrt 3) / 2 := by
    nlinarith [hs_sq, hr3_sq]
  have hW1 : smallPertW1Smooth (1 + ε) =
      -((s - Real.sqrt 3) * (s ^ 3 + 2 * Real.sqrt 3 * s ^ 2 + 4 * s + 2 * Real.sqrt 3)) /
        (5 * s * (s + Real.sqrt 3)) := by
    rw [smallPertW1Smooth_def]
    have : 1 + 2 * (1 + ε) = 3 + 2 * ε := by ring
    rw [this]
  have hexact : smallPertW1Smooth (1 + ε) - (-ε / 2) =
      (s - Real.sqrt 3) ^ 2 * (s ^ 2 + 3 * Real.sqrt 3 * s + 8) /
        (20 * s * (s + Real.sqrt 3)) := by
    rw [hW1, hε_eq]
    field_simp [ne_of_gt hs_pos, (by positivity : s + Real.sqrt 3 ≠ 0)]
    ring_nf
    rw [hr3_cb, hr3_sq]
    ring
  rw [hexact, Real.norm_eq_abs, Real.norm_eq_abs]
  have hnum_pos : 0 < s ^ 2 + 3 * Real.sqrt 3 * s + 8 := by positivity
  have hden_pos : 0 < 20 * s * (s + Real.sqrt 3) := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hnum_pos, abs_of_pos hden_pos,
    abs_of_nonneg (sq_nonneg ε)]
  have hdiff_sq : (s - Real.sqrt 3) ^ 2 ≤ ε ^ 2 := by
    have hsum_ge2 : 2 ≤ s + Real.sqrt 3 := by linarith
    have heq : (s - Real.sqrt 3) ^ 2 * (s + Real.sqrt 3) ^ 2 = 4 * ε ^ 2 := by
      nlinarith [hε_eq]
    have h4le : 4 ≤ (s + Real.sqrt 3) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (s - Real.sqrt 3)]
  have hnum_le : s ^ 2 + 3 * Real.sqrt 3 * s + 8 ≤ 24 := by nlinarith
  have hden_ge : 40 ≤ 20 * s * (s + Real.sqrt 3) := by nlinarith
  calc (s - Real.sqrt 3) ^ 2 * (s ^ 2 + 3 * Real.sqrt 3 * s + 8) / (20 * s * (s + Real.sqrt 3))
      ≤ ε ^ 2 * 24 / 40 := by
        have htop : (s - Real.sqrt 3) ^ 2 * (s ^ 2 + 3 * Real.sqrt 3 * s + 8) ≤ ε ^ 2 * 24 :=
          mul_le_mul hdiff_sq hnum_le (le_of_lt hnum_pos) (sq_nonneg ε)
        calc (s - Real.sqrt 3) ^ 2 * (s ^ 2 + 3 * Real.sqrt 3 * s + 8) /
              (20 * s * (s + Real.sqrt 3))
            ≤ (ε ^ 2 * 24) / (20 * s * (s + Real.sqrt 3)) :=
              div_le_div_of_nonneg_right htop (le_of_lt hden_pos)
          _ ≤ (ε ^ 2 * 24) / 40 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    _ ≤ 10 * ε ^ 2 := by nlinarith [sq_nonneg ε]

/-- Small-$|c|$ coefficient matching at $U = 1$: requiring the truncated boundary-condition
residual $W_0(U^*(c)) + c W_1^{\mathrm{smooth}}(U^*(c)) + c U^*(c)$ at
$U^*(c) = 1 + c u_1 + c^2 u_2$ to be $o(c^2)$ as $c \to 0$ uniquely determines
$u_1 = -1$ and $u_2 = 1/6$. -/
theorem smallPertFront_coeff_unique {u1 u2 : ℝ}
    (ho : (fun c : ℝ ↦
      smallPertW0 (1 + c * u1 + c ^ 2 * u2) +
        c * smallPertW1Smooth (1 + c * u1 + c ^ 2 * u2) -
        (-c * (1 + c * u1 + c ^ 2 * u2)))
      =o[𝓝 0] (fun c : ℝ ↦ c ^ 2)) :
    u1 = -1 ∧ u2 = 1 / 6 := by
  let ε : ℝ → ℝ := fun c ↦ c * u1 + c ^ 2 * u2
  have hε_tend : Tendsto ε (𝓝 0) (𝓝 0) := by
    have h : Continuous ε := by fun_prop
    simpa [ε] using h.tendsto 0
  have hW0_O : (fun c : ℝ ↦ smallPertW0 (1 + ε c) - (ε c + ε c ^ 2 / 3))
      =O[𝓝 0] (fun c : ℝ ↦ ε c ^ 3) :=
    smallPertW0_taylor_isBigO.comp_tendsto hε_tend
  have hW1_O : (fun c : ℝ ↦ smallPertW1Smooth (1 + ε c) - (-ε c / 2))
      =O[𝓝 0] (fun c : ℝ ↦ ε c ^ 2) :=
    smallPertW1Smooth_taylor_isBigO.comp_tendsto hε_tend
  have hε_O : ε =O[𝓝 0] (fun c : ℝ ↦ c) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|u1| + |u2|, ?_⟩
    have hball : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with c hc
      simpa [Real.dist_eq] using hc
    filter_upwards [hball] with c hc
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |c * u1 + c ^ 2 * u2| ≤ |c * u1| + |c ^ 2 * u2| := abs_add_le _ _
    have h2 : |c * u1| = |u1| * |c| := by rw [abs_mul, mul_comm]
    have h3 : |c ^ 2 * u2| ≤ |u2| * |c| := by
      rw [abs_mul, pow_two, abs_mul]
      have : |c| * |c| ≤ |c| := by nlinarith [abs_nonneg c]
      nlinarith [abs_nonneg u2]
    linarith
  have hε2_O : (fun c : ℝ ↦ ε c ^ 2) =O[𝓝 0] (fun c : ℝ ↦ c ^ 2) := by
    simpa [pow_two] using hε_O.mul hε_O
  have hε3_O : (fun c : ℝ ↦ ε c ^ 3) =O[𝓝 0] (fun c : ℝ ↦ c ^ 3) := by
    simpa [pow_succ, pow_two, mul_assoc] using (hε_O.mul hε_O).mul hε_O
  have hR0_O : (fun c : ℝ ↦ smallPertW0 (1 + ε c) - (ε c + ε c ^ 2 / 3))
      =O[𝓝 0] (fun c : ℝ ↦ c ^ 3) := hW0_O.trans hε3_O
  have hR1_O : (fun c : ℝ ↦ c * (smallPertW1Smooth (1 + ε c) - (-ε c / 2)))
      =O[𝓝 0] (fun c : ℝ ↦ c ^ 3) := by
    have h := (Asymptotics.isBigO_refl (fun c : ℝ ↦ c) (𝓝 0)).mul (hW1_O.trans hε2_O)
    simpa [pow_succ, pow_two, mul_assoc, mul_comm] using h
  have hpoly_O : (fun c : ℝ ↦ (2 * u1 * u2 / 3 + u2 / 2) * c ^ 3 + (u2 ^ 2 / 3) * c ^ 4)
      =O[𝓝 0] (fun c : ℝ ↦ c ^ 3) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|2 * u1 * u2 / 3 + u2 / 2| + |u2 ^ 2 / 3|, ?_⟩
    have hball : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with c hc
      simpa [Real.dist_eq] using hc
    filter_upwards [hball] with c hc
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_add_le ((2 * u1 * u2 / 3 + u2 / 2) * c ^ 3) ((u2 ^ 2 / 3) * c ^ 4)
    have h2 : |(2 * u1 * u2 / 3 + u2 / 2) * c ^ 3| = |2 * u1 * u2 / 3 + u2 / 2| * |c ^ 3| :=
      abs_mul _ _
    have h3 : |(u2 ^ 2 / 3) * c ^ 4| ≤ |u2 ^ 2 / 3| * |c ^ 3| := by
      rw [abs_mul, show c ^ 4 = c ^ 3 * c by ring, abs_mul]
      have : |c ^ 3| * |c| ≤ |c ^ 3| := by nlinarith [abs_nonneg (c ^ 3)]
      nlinarith [abs_nonneg (u2 ^ 2 / 3)]
    linarith
  have hc3_o_c2 : (fun c : ℝ ↦ c ^ 3) =o[𝓝 0] (fun c : ℝ ↦ c ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro K hK
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hK] with c hc
    have hclt : |c| < K := by simpa [Real.dist_eq] using hc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show c ^ 3 = c * c ^ 2 by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hclt) (abs_nonneg _)
  have hlin_o : (fun c : ℝ ↦ (u1 + 1) * c + (u2 + u1 ^ 2 / 3 + u1 / 2) * c ^ 2)
      =o[𝓝 0] (fun c : ℝ ↦ c ^ 2) := by
    have hR0_o := hR0_O.trans_isLittleO hc3_o_c2
    have hR1_o := hR1_O.trans_isLittleO hc3_o_c2
    have hp_o := hpoly_O.trans_isLittleO hc3_o_c2
    have hcomb := ((ho.sub hR0_o).sub hR1_o).sub hp_o
    refine hcomb.congr' (Filter.Eventually.of_forall fun c ↦ ?_) EventuallyEq.rfl
    dsimp only
    have h1 : 1 + c * u1 + c ^ 2 * u2 = 1 + ε c := by
      simp only [ε]
      ring
    rw [h1]
    simp only [ε]
    ring
  set A : ℝ := u1 + 1
  set B : ℝ := u2 + u1 ^ 2 / 3 + u1 / 2
  have hA : A = 0 := by
    by_contra hAne
    have hApos : 0 < |A| := abs_pos.mpr hAne
    have hev := (Asymptotics.isLittleO_iff.mp hlin_o) (c := 1) zero_lt_one
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hbound⟩ := hev
    set t : ℝ := min (δ / 2) (|A| / (2 * (|B| + 2)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hbt := hbound ht_lt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg t)] at hbt
    have htri : |A| * t ≤ |A * t + B * t ^ 2| + |B| * t ^ 2 := by
      have h1 : |A| * t = |A * t| := by rw [abs_mul, abs_of_pos ht_pos]
      have h2 : |B| * t ^ 2 = |B * t ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      have h3 : |A * t| ≤ |A * t + B * t ^ 2| + |B * t ^ 2| := by
        have hsub := abs_sub (A * t + B * t ^ 2) (B * t ^ 2)
        rwa [add_sub_cancel_right] at hsub
      linarith
    have htle : t ≤ |A| / (2 * (|B| + 2)) := min_le_right _ _
    have hmul_le : (|B| + 1) * t < |A| := by
      have h1 : t * (2 * (|B| + 2)) ≤ |A| := (le_div_iff₀ (by positivity)).mp htle
      nlinarith [abs_nonneg B]
    nlinarith
  have hB : B = 0 := by
    by_contra hBne
    have hBpos : 0 < |B| := abs_pos.mpr hBne
    have hev := (Asymptotics.isLittleO_iff.mp hlin_o) (c := |B| / 2) (by positivity)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hbound⟩ := hev
    set t : ℝ := δ / 2 with ht_def
    have ht_pos : 0 < t := by positivity
    have ht_lt : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos, ht_def]
      linarith
    have hbt := hbound ht_lt
    rw [hA, zero_mul, zero_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg t)] at hbt
    have ht2_pos : 0 < t ^ 2 := by positivity
    nlinarith
  have hu1 : u1 = -1 := by linarith
  have hu2 : u2 = 1 / 6 := by
    have hB' : u2 + u1 ^ 2 / 3 + u1 / 2 = 0 := hB
    rw [hu1] at hB'
    linarith
  exact ⟨hu1, hu2⟩

/-- Existence of a small-$|c|$ front-density root $U^*(c)$ of the $\mathcal{O}(c)$ truncated
boundary-condition equation $W_0(U^*) + c W_1^{\mathrm{smooth}}(U^*) = -c U^*$ satisfying
$U^*(c) = 1 - c + \frac{1}{6} c^2 + \mathcal{O}(c^3)$ as $c \to 0$. -/
theorem exists_smallPertTrunc1_root_isBigO :
    ∃ Ustar : ℝ → ℝ,
      (∀ᶠ c in 𝓝 (0 : ℝ),
        smallPertW0 (Ustar c) + c * smallPertW1Smooth (Ustar c) = -c * Ustar c) ∧
      (fun c ↦ Ustar c - (1 - c + c ^ 2 / 6)) =O[𝓝 0] (fun c ↦ c ^ 3) := by
  have hW0_ev := Asymptotics.isBigO_iff.mp smallPertW0_taylor_isBigO
  have hW1_ev := Asymptotics.isBigO_iff.mp smallPertW1Smooth_taylor_isBigO
  obtain ⟨C0, hC0⟩ := hW0_ev
  obtain ⟨C1, hC1⟩ := hW1_ev
  rw [Metric.eventually_nhds_iff] at hC0 hC1
  obtain ⟨δ0, hδ0, hB0⟩ := hC0
  obtain ⟨δ1, hδ1, hB1⟩ := hC1
  set K : ℝ := 8 * |C0| + 4 * |C1| + 2
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min (min (δ0 / 2) (δ1 / 2)) (min (1 / 4) (1 / (4 * K + 20)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hroot : ∀ c : ℝ, |c| < δ →
      ∃ U ∈ Set.Icc (1 - c + c ^ 2 / 6 - K * |c| ^ 3) (1 - c + c ^ 2 / 6 + K * |c| ^ 3),
        smallPertW0 U + c * smallPertW1Smooth U + c * U = 0 := by
    intro c hc
    have hc_lt14 : |c| < 1 / 4 :=
      lt_of_lt_of_le hc (le_trans (min_le_right _ _) (min_le_left _ _))
    have hc_ltK : |c| < 1 / (4 * K + 20) :=
      lt_of_lt_of_le hc (le_trans (min_le_right _ _) (min_le_right _ _))
    have hc_lt_d0 : |c| < δ0 / 2 :=
      lt_of_lt_of_le hc (le_trans (min_le_left _ _) (min_le_left _ _))
    have hc_lt_d1 : |c| < δ1 / 2 :=
      lt_of_lt_of_le hc (le_trans (min_le_left _ _) (min_le_right _ _))
    have hKc_lt : K * |c| < 1 / 4 := by
      have h1 : |c| * (4 * K + 20) < 1 := (lt_div_iff₀ (by positivity)).mp hc_ltK
      nlinarith [abs_nonneg c]
    have hab : 1 - c + c ^ 2 / 6 - K * |c| ^ 3 ≤ 1 - c + c ^ 2 / 6 + K * |c| ^ 3 := by
      have : 0 ≤ K * |c| ^ 3 := by positivity
      linarith
    have hlo_gt : -1 / 2 < 1 - c + c ^ 2 / 6 - K * |c| ^ 3 := by
      have h1 : K * |c| ^ 3 ≤ |c| / 4 := by
        have : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
        nlinarith [abs_nonneg c, sq_nonneg |c|]
      have hc_le : c ≤ |c| := le_abs_self c
      nlinarith [sq_nonneg c, abs_nonneg c]
    have hcont : ContinuousOn (fun U ↦ smallPertW0 U + c * smallPertW1Smooth U + c * U)
        (Set.Icc (1 - c + c ^ 2 / 6 - K * |c| ^ 3) (1 - c + c ^ 2 / 6 + K * |c| ^ 3)) := by
      intro U hU
      have hUgt : -1 / 2 < U := lt_of_lt_of_le hlo_gt hU.1
      have hd0 : ContinuousAt smallPertW0 U := (hasDerivAt_smallPertW0 hUgt).continuousAt
      have hd1 : ContinuousAt smallPertW1Smooth U :=
        (hasDerivAt_smallPertW1Smooth hUgt).continuousAt
      exact ((hd0.add (continuousAt_const.mul hd1)).add
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    have hrem : ∀ η : ℝ, |η| = K * |c| ^ 3 →
        |smallPertW0 (1 + (-c + c ^ 2 / 6 + η)) +
            c * smallPertW1Smooth (1 + (-c + c ^ 2 / 6 + η)) +
            c * (1 + (-c + c ^ 2 / 6 + η)) - η| ≤
          (8 * |C0| + 4 * |C1| + 1) * |c| ^ 3 := by
      intro η hη
      set ε : ℝ := -c + c ^ 2 / 6 + η
      have hε_le : |ε| ≤ 2 * |c| := by
        have htri : |ε| ≤ |-c| + |c ^ 2 / 6| + |η| := by
          have h1 := abs_add_le (-c + c ^ 2 / 6) η
          have h2 := abs_add_le (-c) (c ^ 2 / 6)
          linarith
        have hc2_le : |c ^ 2 / 6| ≤ |c| / 4 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 6), ← sq_abs]
          nlinarith [abs_nonneg c]
        have hη_le : |η| ≤ |c| / 4 := by
          rw [hη]
          have : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
          nlinarith [abs_nonneg c, sq_nonneg |c|]
        rw [abs_neg] at htri
        linarith
      have hε_d0 : dist ε 0 < δ0 := by
        rw [Real.dist_eq, sub_zero]
        linarith
      have hε_d1 : dist ε 0 < δ1 := by
        rw [Real.dist_eq, sub_zero]
        linarith
      have h0 := hB0 hε_d0
      have h1 := hB1 hε_d1
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h0 h1
      have hR0 : |smallPertW0 (1 + ε) - (ε + ε ^ 2 / 3)| ≤ 8 * |C0| * |c| ^ 3 := by
        have hpow : |ε ^ 3| ≤ 8 * |c| ^ 3 := by
          rw [abs_pow]
          have := pow_le_pow_left₀ (abs_nonneg ε) hε_le 3
          linarith
        calc |smallPertW0 (1 + ε) - (ε + ε ^ 2 / 3)|
            ≤ C0 * |ε ^ 3| := h0
          _ ≤ |C0| * |ε ^ 3| := mul_le_mul_of_nonneg_right (le_abs_self C0) (abs_nonneg _)
          _ ≤ |C0| * (8 * |c| ^ 3) := mul_le_mul_of_nonneg_left hpow (abs_nonneg C0)
          _ = 8 * |C0| * |c| ^ 3 := by ring
      have hR1 : |c * (smallPertW1Smooth (1 + ε) - (-ε / 2))| ≤ 4 * |C1| * |c| ^ 3 := by
        rw [abs_mul]
        have hpow : |ε ^ 2| ≤ 4 * |c| ^ 2 := by
          rw [abs_pow]
          have := pow_le_pow_left₀ (abs_nonneg ε) hε_le 2
          linarith
        have h1' : |smallPertW1Smooth (1 + ε) - (-ε / 2)| ≤ 4 * |C1| * |c| ^ 2 := by
          calc |smallPertW1Smooth (1 + ε) - (-ε / 2)|
              ≤ C1 * |ε ^ 2| := h1
            _ ≤ |C1| * |ε ^ 2| := mul_le_mul_of_nonneg_right (le_abs_self C1) (abs_nonneg _)
            _ ≤ |C1| * (4 * |c| ^ 2) := mul_le_mul_of_nonneg_left hpow (abs_nonneg C1)
            _ = 4 * |C1| * |c| ^ 2 := by ring
        calc |c| * |smallPertW1Smooth (1 + ε) - (-ε / 2)|
            ≤ |c| * (4 * |C1| * |c| ^ 2) := mul_le_mul_of_nonneg_left h1' (abs_nonneg c)
          _ = 4 * |C1| * |c| ^ 3 := by ring
      have hP_id : (ε + ε ^ 2 / 3) + c * (-ε / 2) + c * (1 + ε) - η =
          -(c ^ 3 / 36) + c ^ 4 / 108 + η * (-c / 6 + c ^ 2 / 9) + η ^ 2 / 3 := by
        simp only [ε]
        ring
      have hP_le : |(ε + ε ^ 2 / 3) + c * (-ε / 2) + c * (1 + ε) - η| ≤ |c| ^ 3 := by
        rw [hP_id]
        have htri : |-(c ^ 3 / 36) + c ^ 4 / 108 + η * (-c / 6 + c ^ 2 / 9) + η ^ 2 / 3| ≤
            |-(c ^ 3 / 36)| + |c ^ 4 / 108| + |η * (-c / 6 + c ^ 2 / 9)| + |η ^ 2 / 3| := by
          have ha :=
            abs_add_le (-(c ^ 3 / 36) + c ^ 4 / 108 + η * (-c / 6 + c ^ 2 / 9)) (η ^ 2 / 3)
          have hb := abs_add_le (-(c ^ 3 / 36) + c ^ 4 / 108) (η * (-c / 6 + c ^ 2 / 9))
          have hc' := abs_add_le (-(c ^ 3 / 36)) (c ^ 4 / 108)
          linarith
        have hc3_nn : 0 ≤ |c| ^ 3 := pow_nonneg (abs_nonneg c) 3
        have hP1 : |-(c ^ 3 / 36)| = |c| ^ 3 / 36 := by
          rw [abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
        have hP2 : |c ^ 4 / 108| ≤ |c| ^ 3 / 108 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 108)]
          have hc4 : |c| ^ 4 ≤ |c| ^ 3 := by
            rw [pow_succ]
            exact mul_le_of_le_one_right hc3_nn (by linarith)
          linarith
        have hP3 : |η * (-c / 6 + c ^ 2 / 9)| ≤ |c| ^ 3 / 4 := by
          rw [abs_mul, hη]
          have hfac : |-c / 6 + c ^ 2 / 9| ≤ |c| / 3 := by
            have ha := abs_add_le (-c / 6) (c ^ 2 / 9)
            rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
              abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at ha
            have hc2 : |c| ^ 2 ≤ |c| := by
              rw [sq]
              exact mul_le_of_le_one_right (abs_nonneg c) (by linarith)
            have hc_nn : 0 ≤ |c| := abs_nonneg c
            linarith
          calc K * |c| ^ 3 * |-c / 6 + c ^ 2 / 9|
              ≤ K * |c| ^ 3 * (|c| / 3) :=
                mul_le_mul_of_nonneg_left hfac (by positivity)
            _ = (K * |c|) * (|c| ^ 3 / 3) := by ring
            _ ≤ (1 / 4) * (|c| ^ 3 / 3) :=
                mul_le_mul_of_nonneg_right (le_of_lt hKc_lt) (by positivity)
            _ ≤ |c| ^ 3 / 4 := by linarith
        have hP4 : |η ^ 2 / 3| ≤ |c| ^ 3 / 4 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3), hη]
          have hKc2 : K * |c| ^ 2 ≤ 1 / 4 := by
            have h1 : K * |c| ^ 2 = (K * |c|) * |c| := by ring
            rw [h1]
            exact le_trans (mul_le_of_le_one_right (by positivity) (by linarith)) (le_of_lt hKc_lt)
          have hprod : (K * |c|) * (K * |c| ^ 2) ≤ (1 / 4) * (1 / 4) :=
            mul_le_mul (le_of_lt hKc_lt) hKc2 (by positivity) (by norm_num)
          calc (K * |c| ^ 3) ^ 2 / 3
              = ((K * |c|) * (K * |c| ^ 2)) * |c| ^ 3 / 3 := by ring
            _ ≤ ((1 / 4) * (1 / 4)) * |c| ^ 3 / 3 := by
                have := mul_le_mul_of_nonneg_right hprod hc3_nn
                linarith
            _ ≤ |c| ^ 3 / 4 := by linarith
        linarith
      have hdecomp : smallPertW0 (1 + ε) + c * smallPertW1Smooth (1 + ε) + c * (1 + ε) - η =
          (smallPertW0 (1 + ε) - (ε + ε ^ 2 / 3)) +
            c * (smallPertW1Smooth (1 + ε) - (-ε / 2)) +
            ((ε + ε ^ 2 / 3) + c * (-ε / 2) + c * (1 + ε) - η) := by ring
      rw [hdecomp]
      have htri1 := abs_add_le
        ((smallPertW0 (1 + ε) - (ε + ε ^ 2 / 3)) +
          c * (smallPertW1Smooth (1 + ε) - (-ε / 2)))
        ((ε + ε ^ 2 / 3) + c * (-ε / 2) + c * (1 + ε) - η)
      have htri2 := abs_add_le
        (smallPertW0 (1 + ε) - (ε + ε ^ 2 / 3))
        (c * (smallPertW1Smooth (1 + ε) - (-ε / 2)))
      linarith
    have hFa : smallPertW0 (1 - c + c ^ 2 / 6 - K * |c| ^ 3) +
        c * smallPertW1Smooth (1 - c + c ^ 2 / 6 - K * |c| ^ 3) +
        c * (1 - c + c ^ 2 / 6 - K * |c| ^ 3) ≤ 0 := by
      have hrew : 1 - c + c ^ 2 / 6 - K * |c| ^ 3 = 1 + (-c + c ^ 2 / 6 + -(K * |c| ^ 3)) := by
        ring
      rw [hrew]
      have hb := hrem (-(K * |c| ^ 3)) (by rw [abs_neg, abs_of_nonneg (by positivity)])
      have hle := (abs_le.mp hb).2
      have : (8 * |C0| + 4 * |C1| + 1) * |c| ^ 3 ≤ K * |c| ^ 3 := by
        have hK_ge : 8 * |C0| + 4 * |C1| + 1 ≤ K := by
          simp only [K]
          linarith
        exact mul_le_mul_of_nonneg_right hK_ge (pow_nonneg (abs_nonneg c) 3)
      linarith
    have hFb : 0 ≤ smallPertW0 (1 - c + c ^ 2 / 6 + K * |c| ^ 3) +
        c * smallPertW1Smooth (1 - c + c ^ 2 / 6 + K * |c| ^ 3) +
        c * (1 - c + c ^ 2 / 6 + K * |c| ^ 3) := by
      have hrew : 1 - c + c ^ 2 / 6 + K * |c| ^ 3 = 1 + (-c + c ^ 2 / 6 + K * |c| ^ 3) := by ring
      rw [hrew]
      have hb := hrem (K * |c| ^ 3) (abs_of_nonneg (by positivity))
      have hle := (abs_le.mp hb).1
      have : (8 * |C0| + 4 * |C1| + 1) * |c| ^ 3 ≤ K * |c| ^ 3 := by
        have hK_ge : 8 * |C0| + 4 * |C1| + 1 ≤ K := by
          simp only [K]
          linarith
        exact mul_le_mul_of_nonneg_right hK_ge (pow_nonneg (abs_nonneg c) 3)
      linarith
    exact intermediate_value_Icc hab hcont ⟨hFa, hFb⟩
  classical
  let Ustar : ℝ → ℝ := fun c ↦
    if hc : |c| < δ then (hroot c hc).choose else 1
  refine ⟨Ustar, ?_, ?_⟩
  · rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun c hc ↦ ?_⟩
    have hc' : |c| < δ := by simpa [Real.dist_eq] using hc
    have hspec := (hroot c hc').choose_spec
    have hUeq : Ustar c = (hroot c hc').choose := by simp only [Ustar, hc', ↓reduceDIte]
    rw [hUeq]
    linarith [hspec.2]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨K, ?_⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun c hc ↦ ?_⟩
    have hc' : |c| < δ := by simpa [Real.dist_eq] using hc
    have hspec := (hroot c hc').choose_spec
    have hUeq : Ustar c = (hroot c hc').choose := by simp only [Ustar, hc', ↓reduceDIte]
    rw [hUeq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_le]
    exact ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩

/-- Asymptotic inversion of the $|c| \ll 1$ front-density expansion:
for any function $U^*(c)$ satisfying $U^*(c) = 1 - c + \frac{1}{6} c^2 + \mathcal{O}(c^3)$
as $c \to 0$, we have
$$
c = -(U^*(c) - 1) + \frac{1}{6}(U^*(c) - 1)^2 + \mathcal{O}\bigl((U^*(c) - 1)^3\bigr)
\qquad (c \to 0).
$$ -/
theorem smallPertFront_inversion {Ustar : ℝ → ℝ}
    (hU : (fun c : ℝ ↦ Ustar c - (1 - c + c ^ 2 / 6)) =O[𝓝 0] (fun c : ℝ ↦ c ^ 3)) :
    (fun c : ℝ ↦ c - (-(Ustar c - 1) + (Ustar c - 1) ^ 2 / 6))
      =O[𝓝 0] (fun c : ℝ ↦ (Ustar c - 1) ^ 3) := by
  rw [Asymptotics.isBigO_iff] at hU ⊢
  obtain ⟨C, hC⟩ := hU
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hB⟩ := hC
  set K : ℝ := 8 * (|C| + 1 / 2 + 1 / 12 + |C| ^ 2 / 6 + 1)
  refine ⟨K, ?_⟩
  rw [Metric.eventually_nhds_iff]
  set δ' : ℝ := min δ (min (1 / 4) (1 / (4 * (|C| + 1))))
  refine ⟨δ', lt_min hδ (lt_min (by norm_num) (by positivity)), ?_⟩
  intro c hc
  have hc_abs : |c| < δ' := by simpa [Real.dist_eq] using hc
  have hc_d : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hc_abs (min_le_left _ _)
  have hc14 : |c| < 1 / 4 :=
    lt_of_lt_of_le hc_abs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcC : |c| < 1 / (4 * (|C| + 1)) :=
    lt_of_lt_of_le hc_abs (le_trans (min_le_right _ _) (min_le_right _ _))
  have hBc := hB hc_d
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hBc ⊢
  set r : ℝ := Ustar c - (1 - c + c ^ 2 / 6)
  have hr : |r| ≤ |C| * |c| ^ 3 := by
    have h1 : |c ^ 3| = |c| ^ 3 := abs_pow c 3
    rw [h1] at hBc
    exact le_trans hBc (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hr_le : |r| ≤ |c| / 4 := by
    have h1 : |C| * |c| ≤ 1 / 4 := by
      have : |c| * (4 * (|C| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hcC
      nlinarith [abs_nonneg C, abs_nonneg c]
    calc |r| ≤ |C| * |c| ^ 3 := hr
      _ = (|C| * |c|) * |c| ^ 2 := by ring
      _ ≤ (1 / 4) * |c| := by
        have : |c| ^ 2 ≤ |c| := by nlinarith [abs_nonneg c]
        nlinarith [abs_nonneg c]
      _ = |c| / 4 := by ring
  set e : ℝ := Ustar c - 1
  have he_eq : e = -c + c ^ 2 / 6 + r := by
    simp only [e, r]
    ring
  have he_ge : |c| / 2 ≤ |e| := by
    have h1 : |c| ≤ |e| + |c ^ 2 / 6 + r| := by
      have : -c = e - (c ^ 2 / 6 + r) := by linarith [he_eq]
      have h2 := abs_sub e (c ^ 2 / 6 + r)
      rw [← this, abs_neg] at h2
      exact h2
    have h2 : |c ^ 2 / 6 + r| ≤ |c| ^ 2 / 6 + |r| := by
      have hadd := abs_add_le (c ^ 2 / 6) r
      have hsq : |c ^ 2 / 6| = |c| ^ 2 / 6 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 6), sq_abs]
      linarith
    have h3 : |c| ^ 2 / 6 ≤ |c| / 4 := by nlinarith [abs_nonneg c]
    linarith
  have hident : c - (-e + e ^ 2 / 6) =
      r + c ^ 3 / 18 - c ^ 4 / 216 + r * c / 3 - r * c ^ 2 / 18 - r ^ 2 / 6 := by
    rw [he_eq]
    ring
  rw [hident]
  have htri : |r + c ^ 3 / 18 - c ^ 4 / 216 + r * c / 3 - r * c ^ 2 / 18 - r ^ 2 / 6| ≤
      |r| + |c ^ 3 / 18| + |c ^ 4 / 216| + |r * c / 3| + |r * c ^ 2 / 18| + |r ^ 2 / 6| := by
    have h1 := abs_sub (r + c ^ 3 / 18 - c ^ 4 / 216 + r * c / 3 - r * c ^ 2 / 18) (r ^ 2 / 6)
    have h2 := abs_sub (r + c ^ 3 / 18 - c ^ 4 / 216 + r * c / 3) (r * c ^ 2 / 18)
    have h3 := abs_add_le (r + c ^ 3 / 18 - c ^ 4 / 216) (r * c / 3)
    have h4 := abs_sub (r + c ^ 3 / 18) (c ^ 4 / 216)
    have h5 := abs_add_le r (c ^ 3 / 18)
    linarith
  have hc3_nonneg : 0 ≤ |c| ^ 3 := by positivity
  have ht1 : |c ^ 3 / 18| ≤ (1 / 2) * |c| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
    linarith
  have ht2 : |c ^ 4 / 216| ≤ (1 / 12) * |c| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 216)]
    have : |c| ^ 4 ≤ |c| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg c) 3]
    linarith
  have ht3 : |r * c / 3| ≤ |c| ^ 3 / 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : |r| * |c| ≤ |c| ^ 3 := by
      calc |r| * |c| ≤ (|C| * |c| ^ 3) * |c| := mul_le_mul_of_nonneg_right hr (abs_nonneg c)
        _ = (|C| * |c|) * |c| ^ 3 := by ring
        _ ≤ 1 * |c| ^ 3 := by
          have : |C| * |c| ≤ 1 := by
            have : |c| * (4 * (|C| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hcC
            nlinarith [abs_nonneg C, abs_nonneg c]
          exact mul_le_mul_of_nonneg_right this hc3_nonneg
        _ = |c| ^ 3 := one_mul _
    linarith
  have ht4 : |r * c ^ 2 / 18| ≤ |c| ^ 3 / 3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
    have : |r| * |c| ^ 2 ≤ |c| ^ 3 := by
      calc |r| * |c| ^ 2 ≤ (|c| / 4) * |c| ^ 2 := mul_le_mul_of_nonneg_right hr_le (sq_nonneg _)
        _ ≤ |c| ^ 3 := by nlinarith
    linarith
  have ht5 : |r ^ 2 / 6| ≤ (|C| ^ 2 / 6) * |c| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hsq : |r| ^ 2 ≤ (|C| * |c| ^ 3) ^ 2 := by nlinarith [abs_nonneg r]
    have h6 : |c| ^ 6 ≤ |c| ^ 3 := by
      have : |c| ^ 3 ≤ 1 := by nlinarith [sq_nonneg |c|, abs_nonneg c]
      nlinarith
    have : (|C| * |c| ^ 3) ^ 2 ≤ |C| ^ 2 * |c| ^ 3 := by
      calc (|C| * |c| ^ 3) ^ 2 = |C| ^ 2 * |c| ^ 6 := by ring
        _ ≤ |C| ^ 2 * |c| ^ 3 := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
    linarith
  have htop : |r + c ^ 3 / 18 - c ^ 4 / 216 + r * c / 3 - r * c ^ 2 / 18 - r ^ 2 / 6| ≤
      (|C| + 1 / 2 + 1 / 12 + |C| ^ 2 / 6 + 1) * |c| ^ 3 := by
    linarith
  have he3 : |c| ^ 3 ≤ 8 * |e ^ 3| := by
    rw [abs_pow]
    have : (|c| / 2) ^ 3 ≤ |e| ^ 3 := pow_le_pow_left₀ (by positivity) he_ge 3
    linarith
  calc |r + c ^ 3 / 18 - c ^ 4 / 216 + r * c / 3 - r * c ^ 2 / 18 - r ^ 2 / 6|
      ≤ (|C| + 1 / 2 + 1 / 12 + |C| ^ 2 / 6 + 1) * |c| ^ 3 := htop
    _ ≤ (|C| + 1 / 2 + 1 / 12 + |C| ^ 2 / 6 + 1) * (8 * |e ^ 3|) :=
        mul_le_mul_of_nonneg_left he3 (by positivity)
    _ = K * |e ^ 3| := by
        simp only [K]
        ring

end Papers.arxiv_2607_02779
