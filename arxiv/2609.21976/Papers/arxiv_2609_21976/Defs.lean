module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Building Blocks and Aggregated Potential for MORM

This module formalizes the public parameters, piecewise scalar potential, asymmetric power weights,
and aggregated $\ell_{c-1}$ potential for **Multiplicatively Optimistic Regret Matching** (`MORM`)
under standard Lean axioms:

- **Parameters**: `Papers.arxiv_2609_21976.mormScale` ($c = 2 + \log d$) and
  `Papers.arxiv_2609_21976.mormEta` ($\eta = 1 / (32 \sqrt{n})$).
- **Scalar potential and derivative**: `Papers.arxiv_2609_21976.scalarPotential` ($f$),
  `Papers.arxiv_2609_21976.scalarPotentialDeriv` ($f'$), convexity, $1$-Lipschitzness of $f$,
  $2$-Lipschitzness of $f'$, and logarithmic Lipschitz stability.
- **Asymmetric power weights**: `Papers.arxiv_2609_21976.weightFn` ($a_c$),
  `Papers.arxiv_2609_21976.weightLogDeriv` ($a_c' / a_c$), strict monotonicity, and logarithmic
  $1$-Lipschitz stability.
- **Aggregated potential and coordinate gradient**: `Papers.arxiv_2609_21976.potential` ($\Psi$)
  and `Papers.arxiv_2609_21976.gradPotential` ($\partial_a \Psi$), positivity, origin value
  $\Psi(\vec{0}) = c |\mathcal{A}_i|^{1/(c-1)} < 3c$, and coordinate certificate
  $c + \vec{U}[a] \le \Psi(\vec{U})$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2.2: equations `\eqref{eq:parameters}`, `\eqref{eq:potential}`, `\eqref{eq:weight}`,
  `\eqref{eq:gradient}`, and Remark 2.3 (monotonicity and positivity of $a_c$).
- Section 4.1 and Appendix B.1–B.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real
open scoped NNReal

/-! ### Parameters `c = 2 + log d` and `η = 1 / (32 √n)` -/

section Parameters

/-- Scale parameter $c = 2 + \log d$ for action-cardinality bound $d \ge 2$. -/
noncomputable def mormScale (d : ℕ) : ℝ :=
  2 + Real.log d

/-- Definitional equation for `mormScale`. -/
theorem mormScale_def (d : ℕ) : mormScale d = 2 + Real.log d := by
  rfl

/-- For $d \ge 2$, the scale parameter satisfies $2 < c$. -/
theorem two_lt_mormScale {d : ℕ} (hd : 2 ≤ d) : 2 < mormScale d := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  rw [mormScale_def]
  linarith [Real.log_pos hd1]

/-- For $d \ge 2$, $1 < c - 1$. -/
theorem one_lt_mormScale_sub_one {d : ℕ} (hd : 2 ≤ d) : 1 < mormScale d - 1 := by
  linarith [two_lt_mormScale hd]

/-- For $d \ge 2$, $0 < c - 2$. -/
theorem zero_lt_mormScale_sub_two {d : ℕ} (hd : 2 ≤ d) : 0 < mormScale d - 2 := by
  linarith [two_lt_mormScale hd]

/-- For $1 \le k \le d$ and $d \ge 2$, $k^{1 / (c - 1)} < 3$. -/
theorem card_rpow_inv_mormScale_lt_three {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (k : ℝ) ^ (1 / (mormScale d - 1)) < 3 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkd_real : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hc1 : 0 < mormScale d - 1 := by linarith [two_lt_mormScale hd]
  rw [mormScale_def, show 2 + Real.log d - 1 = 1 + Real.log d by ring] at hc1 ⊢
  rw [Real.rpow_def_of_pos hk_pos, mul_one_div]
  have hlog : Real.log k / (1 + Real.log d) < 1 := by
    rw [div_lt_one hc1]
    exact (Real.log_le_log hk_pos hkd_real).trans_lt (lt_one_add _)
  exact (Real.exp_lt_exp.mpr hlog).trans (Real.exp_one_lt_d9.trans (by norm_num))

/-- Linear logarithmic bound $2 + \log d \le (1 + 2 / \log 2) \log d$ for $d \ge 2$. -/
theorem mormScale_le_const_mul_log {d : ℕ} (hd : 2 ≤ d) :
    mormScale d ≤ (1 + 2 / Real.log 2) * Real.log d := by
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) h2d
  rw [mormScale_def]
  have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith
  linarith

/-- Self-play learning rate $\eta = 1 / (32 \sqrt{n})$ for an $n$-player game. -/
noncomputable def mormEta (n : ℕ) : ℝ :=
  1 / (32 * Real.sqrt n)

/-- Definitional equation for `mormEta`. -/
theorem mormEta_def (n : ℕ) : mormEta n = 1 / (32 * Real.sqrt n) := by
  rfl

/-- Strict positivity of `mormEta n` for $n \ge 1$. -/
theorem mormEta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mormEta n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [mormEta_def]
  positivity

/-- Upper bound `mormEta n ≤ 1 / 32` for $n \ge 1$. -/
theorem mormEta_le {n : ℕ} (hn : 1 ≤ n) : mormEta n ≤ 1 / 32 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn1
  rw [mormEta_def]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Exact identity $n \eta^2 = 1 / 1024$ for $n \ge 1$. -/
theorem mul_mormEta_sq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * (mormEta n) ^ 2 = 1 / 1024 := by
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mormEta_def]
  field_simp [hn_ne]
  rw [Real.sq_sqrt hn_nonneg]
  ring

end Parameters

/-! ### Scalar potential `f`, derivative `f'`, and asymmetric power weight `a_c` -/

section ScalarFunctions

/-- Piecewise scalar building block $f(z) = (1 - z)^{-1}$ for $z \le 0$ and $1 + z$ for
$z \ge 0$. -/
noncomputable def scalarPotential (z : ℝ) : ℝ :=
  if z ≤ 0 then (1 - z)⁻¹ else 1 + z

/-- Definitional equation for `scalarPotential`. -/
theorem scalarPotential_def (z : ℝ) :
    scalarPotential z = if z ≤ 0 then (1 - z)⁻¹ else 1 + z := by
  rfl

/-- Evaluation of `scalarPotential` on $z \le 0$. -/
theorem scalarPotential_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    scalarPotential z = (1 - z)⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

/-- Evaluation of `scalarPotential` on $z \ge 0$. -/
theorem scalarPotential_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    scalarPotential z = 1 + z := by
  rcases hz.lt_or_eq with hz' | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz' h).elim
  · norm_num [scalarPotential_def]

/-- Value of `scalarPotential` at the origin. -/
@[simp]
theorem scalarPotential_zero : scalarPotential 0 = 1 := by
  norm_num [scalarPotential_def]

/-- Strict positivity of `scalarPotential` everywhere on $\mathbb{R}$. -/
theorem scalarPotential_pos (z : ℝ) : 0 < scalarPotential z := by
  rw [scalarPotential_def]
  split_ifs with hz
  · exact inv_pos.mpr (by linarith)
  · linarith

/-- Linear lower bound $1 + z \le f(z)$ for all $z \in \mathbb{R}$. -/
theorem one_add_le_scalarPotential (z : ℝ) : 1 + z ≤ scalarPotential z := by
  rw [scalarPotential_def]
  split_ifs with hz
  · have h1z : 0 < 1 - z := by linarith
    calc
      1 + z = (1 + z) * (1 - z) * (1 - z)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h1z.ne', mul_one]
      _ ≤ 1 * (1 - z)⁻¹ := by
        gcongr
        nlinarith [sq_nonneg z]
      _ = (1 - z)⁻¹ := one_mul _
  · exact le_rfl

/-- Upper bound $f(z) \le 1$ on $z \le 0$. -/
theorem scalarPotential_le_one_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    scalarPotential z ≤ 1 := by
  rw [scalarPotential_of_nonpos hz]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Lower bound $1 \le f(z)$ on $z \ge 0$. -/
theorem one_le_scalarPotential_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ scalarPotential z := by
  rw [scalarPotential_of_nonneg hz]
  linarith

/-- Strict inequality $1 < f(z)$ on $z > 0$. -/
theorem one_lt_scalarPotential_of_pos {z : ℝ} (hz : 0 < z) :
    1 < scalarPotential z := by
  rw [scalarPotential_of_nonneg hz.le]
  linarith

/-- Derivative $f'(z) = (1 - z)^{-2}$ for $z \le 0$ and $1$ for $z \ge 0$. -/
noncomputable def scalarPotentialDeriv (z : ℝ) : ℝ :=
  if z ≤ 0 then (1 - z)⁻¹ ^ 2 else 1

/-- Definitional equation for `scalarPotentialDeriv`. -/
theorem scalarPotentialDeriv_def (z : ℝ) :
    scalarPotentialDeriv z = if z ≤ 0 then (1 - z)⁻¹ ^ 2 else 1 := by
  rfl

/-- Evaluation of `scalarPotentialDeriv` on $z \le 0$. -/
theorem scalarPotentialDeriv_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    scalarPotentialDeriv z = (1 - z)⁻¹ ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

/-- Evaluation of `scalarPotentialDeriv` on $z \ge 0$. -/
theorem scalarPotentialDeriv_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    scalarPotentialDeriv z = 1 := by
  rcases hz.lt_or_eq with hz' | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz' h).elim
  · norm_num [scalarPotentialDeriv_def]

/-- Value of `scalarPotentialDeriv` at the origin. -/
@[simp]
theorem scalarPotentialDeriv_zero : scalarPotentialDeriv 0 = 1 := by
  norm_num [scalarPotentialDeriv_def]

/-- Algebraic identity $f'(z) = \min\{f(z)^2, 1\}$. -/
theorem scalarPotentialDeriv_eq_min (z : ℝ) :
    scalarPotentialDeriv z = min (scalarPotential z ^ 2) 1 := by
  rw [scalarPotential_def, scalarPotentialDeriv_def]
  split_ifs with hz
  · have hpos : 0 < (1 - z)⁻¹ := inv_pos.mpr (by linarith)
    have hle : (1 - z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h1 : (1 - z)⁻¹ ^ 2 ≤ 1 := by nlinarith
    exact (min_eq_left h1).symm
  · have h1 : 1 ≤ (1 + z) ^ 2 := by nlinarith
    exact (min_eq_right h1).symm

/-- Strict positivity $0 < f'(z)$ everywhere on $\mathbb{R}$. -/
theorem scalarPotentialDeriv_pos (z : ℝ) : 0 < scalarPotentialDeriv z := by
  rw [scalarPotentialDeriv_def]
  split_ifs with hz
  · exact sq_pos_of_pos (inv_pos.mpr (by linarith))
  · exact zero_lt_one

/-- Uniform upper bound $f'(z) \le 1$ everywhere on $\mathbb{R}$. -/
theorem scalarPotentialDeriv_le_one (z : ℝ) : scalarPotentialDeriv z ≤ 1 := by
  rw [scalarPotentialDeriv_eq_min]
  exact min_le_right _ _

/-- Differentiability of `scalarPotential` everywhere with derivative `scalarPotentialDeriv`. -/
theorem hasDerivAt_scalarPotential (z : ℝ) :
    HasDerivAt scalarPotential (scalarPotentialDeriv z) z := by
  have hneg : ∀ x < 0, HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - x)⁻¹ ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    convert h1.inv (by linarith : 1 - x ≠ 0) using 1
    field_simp
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [scalarPotentialDeriv_of_nonpos hz.le]
    exact (hneg z hz).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hz) fun x hx ↦ scalarPotential_of_nonpos hx.le)
  · rw [scalarPotentialDeriv_zero]
    have hleft : HasDerivWithinAt scalarPotential 1 (Set.Iic 0) 0 := by
      have h0 : HasDerivWithinAt (fun t : ℝ ↦ (1 - t)⁻¹) 1 (Set.Iic 0) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
        convert h1.inv (by norm_num : (1 - (0 : ℝ)) ≠ 0) |>.hasDerivWithinAt using 1
        norm_num
      exact h0.congr (fun x hx ↦ scalarPotential_of_nonpos hx) (by norm_num)
    have hright : HasDerivWithinAt scalarPotential 1 (Set.Ici 0) 0 := by
      have h0 : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Set.Ici 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt
      exact h0.congr (fun x hx ↦ scalarPotential_of_nonneg hx) (by norm_num)
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · rw [scalarPotentialDeriv_of_nonneg hz.le]
    exact ((hasDerivAt_id z).const_add 1).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz) fun x hx ↦ scalarPotential_of_nonneg hx.le)

/-- Continuity of `scalarPotentialDeriv`. -/
theorem continuous_scalarPotentialDeriv : Continuous scalarPotentialDeriv := by
  have hcont : Continuous scalarPotential :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_scalarPotential z).continuousAt
  have hsq : Continuous (fun z ↦ scalarPotential z ^ 2) := hcont.pow 2
  simpa only [funext scalarPotentialDeriv_eq_min] using hsq.min continuous_const

/-- Helper: $2$-Lipschitz bound for `scalarPotentialDeriv` on $(-\infty, 0]$. -/
private lemma abs_scalarPotentialDeriv_sub_le_two_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |scalarPotentialDeriv x - scalarPotentialDeriv y| ≤ 2 * |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (scalarPotentialDeriv x), abs_sub_comm x y]
    exact this hy hx (not_le.mp hle).le
  have hd : ∀ z ∈ Set.Icc x y,
      HasDerivWithinAt scalarPotentialDeriv (2 * (1 - z)⁻¹ ^ 3) (Set.Icc x y) z := by
    intro z hz
    have hz0 : z ≤ 0 := hz.2.trans hy
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
      convert hlin.inv (by linarith : 1 - z ≠ 0) using 1
      field_simp
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹ ^ 2) (2 * (1 - z)⁻¹ ^ 3) z := by
      convert h1.pow 2 using 1
      ring
    exact hpow.hasDerivWithinAt.congr (fun t ht ↦ scalarPotentialDeriv_of_nonpos (ht.2.trans hy))
      (scalarPotentialDeriv_of_nonpos hz0)
  have hnorm : ∀ z ∈ Set.Icc x y, ‖2 * (1 - z)⁻¹ ^ 3‖ ≤ (2 : ℝ) := by
    intro z hz
    have hz0 : z ≤ 0 := hz.2.trans hy
    have hinv_nn : 0 ≤ (1 - z)⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv_le : (1 - z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hpow_le : (1 - z)⁻¹ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hinv_nn hinv_le 3
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm (convex_Icc x y)
    (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  rw [abs_sub_comm (scalarPotentialDeriv x), abs_sub_comm x y]
  simpa [Real.norm_eq_abs] using hmvt

/-- Global $2$-Lipschitz bound for `scalarPotentialDeriv`. -/
theorem lipschitzWith_scalarPotentialDeriv : LipschitzWith 2 scalarPotentialDeriv := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · exact abs_scalarPotentialDeriv_sub_le_two_nonpos hx hy
  · have h1 := abs_scalarPotentialDeriv_sub_le_two_nonpos hx le_rfl
    rw [scalarPotentialDeriv_of_nonneg hy, ← scalarPotentialDeriv_zero]
    exact h1.trans (by
      rw [sub_zero, abs_of_nonpos hx, abs_of_nonpos (by linarith)]
      linarith)
  · have h1 := abs_scalarPotentialDeriv_sub_le_two_nonpos hy le_rfl
    rw [scalarPotentialDeriv_of_nonneg hx, ← scalarPotentialDeriv_zero, abs_sub_comm]
    exact h1.trans (by
      rw [sub_zero, abs_of_nonpos hy, abs_of_nonneg (by linarith)]
      linarith)
  · rw [scalarPotentialDeriv_of_nonneg hx, scalarPotentialDeriv_of_nonneg hy, sub_self, abs_zero]
    positivity

/-- Convexity of `scalarPotential` on $\mathbb{R}$. -/
theorem convexOn_scalarPotential : ConvexOn ℝ Set.univ scalarPotential := by
  have hcont : ContinuousOn scalarPotential Set.univ :=
    (continuous_iff_continuousAt.mpr
      fun z ↦ (hasDerivAt_scalarPotential z).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ scalarPotential (interior Set.univ) :=
    fun z _ ↦ (hasDerivAt_scalarPotential z).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hcont hdiff ?_
  intro x _ y _ hxy
  rw [(hasDerivAt_scalarPotential x).deriv, (hasDerivAt_scalarPotential y).deriv]
  rw [scalarPotentialDeriv_def, scalarPotentialDeriv_def]
  split_ifs with hx hy hy
  · have h1 : 0 < 1 - y := by linarith
    have hinv : (1 - x)⁻¹ ≤ (1 - y)⁻¹ := inv_anti₀ h1 (by linarith)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv 2
  · have hpos : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
    have hle : (1 - x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  · exfalso; linarith
  · exact le_rfl

/-- Global $1$-Lipschitz bound for `scalarPotential`. -/
theorem lipschitzWith_scalarPotential : LipschitzWith 1 scalarPotential := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun z ↦ (hasDerivAt_scalarPotential z).differentiableAt) fun z ↦ ?_
  rw [(hasDerivAt_scalarPotential z).deriv, Real.nnNorm_of_nonneg (scalarPotentialDeriv_pos z).le]
  exact_mod_cast scalarPotentialDeriv_le_one z

/-- Asymmetric power weight $a_c(z) = (1 - z / c)^{-c}$ for $z \le 0$ and $(1 + z / c)^{c - 2}$
for $z \ge 0$. -/
noncomputable def weightFn (c z : ℝ) : ℝ :=
  if z ≤ 0 then (1 - z / c) ^ (-c) else (1 + z / c) ^ (c - 2)

/-- Definitional equation for `weightFn`. -/
theorem weightFn_def (c z : ℝ) :
    weightFn c z = if z ≤ 0 then (1 - z / c) ^ (-c) else (1 + z / c) ^ (c - 2) := by
  rfl

/-- Evaluation of `weightFn` on $z \le 0$. -/
theorem weightFn_of_nonpos {c z : ℝ} (hz : z ≤ 0) :
    weightFn c z = (1 - z / c) ^ (-c) :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

/-- Evaluation of `weightFn` on $z \ge 0$. -/
theorem weightFn_of_nonneg {c z : ℝ} (hz : 0 ≤ z) :
    weightFn c z = (1 + z / c) ^ (c - 2) := by
  rcases hz.lt_or_eq with hz' | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz' h).elim
  · norm_num [weightFn_def]

/-- Value of `weightFn` at the origin. -/
@[simp]
theorem weightFn_zero (c : ℝ) : weightFn c 0 = 1 := by
  norm_num [weightFn_def]

/-- Strict positivity of `weightFn c z` for $c > 0$. -/
theorem weightFn_pos {c : ℝ} (hc : 0 < c) (z : ℝ) : 0 < weightFn c z := by
  rw [weightFn_def]
  split_ifs with hz
  · have h1 : 0 < 1 - z / c := by
      have hzc : z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hc.le
      linarith
    exact Real.rpow_pos_of_pos h1 (-c)
  · have hz' : 0 < z := not_le.mp hz
    have h1 : 0 < 1 + z / c := by positivity
    exact Real.rpow_pos_of_pos h1 (c - 2)

/-- Strict monotonicity of `weightFn c` on $\mathbb{R}$ when $2 < c$. -/
theorem strictMono_weightFn {c : ℝ} (hc : 2 < c) : StrictMono (weightFn c) := by
  have hc_pos : 0 < c := by linarith
  have hc2 : 0 < c - 2 := by linarith
  have hneg : ∀ {x y : ℝ}, x < y → y ≤ 0 → weightFn c x < weightFn c y := by
    intro x y hxy hy
    rw [weightFn_of_nonpos (hxy.le.trans hy), weightFn_of_nonpos hy]
    have h1y : 0 < 1 - y / c := by
      have hyc : y / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy hc_pos.le
      linarith
    have hlt : 1 - y / c < 1 - x / c := by
      have hdiv : x / c < y / c := div_lt_div_of_pos_right hxy hc_pos
      linarith
    exact Real.rpow_lt_rpow_of_neg h1y hlt (by linarith)
  have hpos : ∀ {x y : ℝ}, 0 ≤ x → x < y → weightFn c x < weightFn c y := by
    intro x y hx hxy
    rw [weightFn_of_nonneg hx, weightFn_of_nonneg (hx.trans hxy.le)]
    have h1x : 0 ≤ 1 + x / c := by positivity
    have hlt : 1 + x / c < 1 + y / c := by
      have hdiv : x / c < y / c := div_lt_div_of_pos_right hxy hc_pos
      linarith
    exact Real.rpow_lt_rpow h1x hlt hc2
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · exact hneg hxy hy
  · rcases le_or_gt 0 x with hx | hx
    · exact hpos hx hxy
    · exact (hneg hx le_rfl).trans (hpos le_rfl hy)

/-- Factorization $f(z / c)^{c - 2} f'(z / c) = a_c(z)$ for $c > 0$. -/
theorem scalarPotential_rpow_mul_deriv {c : ℝ} (hc : 0 < c) (z : ℝ) :
    scalarPotential (z / c) ^ (c - 2) * scalarPotentialDeriv (z / c) = weightFn c z := by
  rcases le_or_gt z 0 with hz | hz
  · have hzc : z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hc.le
    rw [scalarPotential_of_nonpos hzc, scalarPotentialDeriv_of_nonpos hzc, weightFn_of_nonpos hz]
    have h1 : 0 < 1 - z / c := by linarith
    rw [show ((1 - z / c)⁻¹) ^ (2 : ℕ) = (1 - z / c)⁻¹ ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_add (inv_pos.mpr h1), show c - 2 + 2 = c by ring, Real.inv_rpow h1.le,
      ← Real.rpow_neg h1.le]
  · have hzc : 0 ≤ z / c := div_nonneg hz.le hc.le
    rw [scalarPotential_of_nonneg hzc, scalarPotentialDeriv_of_nonneg hzc, weightFn_of_nonneg hz.le,
      mul_one]

/-- One-sided logarithmic derivative of $a_c(z)$, taking the left branch at $z = 0$. -/
noncomputable def weightLogDeriv (c z : ℝ) : ℝ :=
  if z ≤ 0 then (1 - z / c)⁻¹ else (c - 2) / (c + z)

/-- Definitional equation for `weightLogDeriv`. -/
theorem weightLogDeriv_def (c z : ℝ) :
    weightLogDeriv c z = if z ≤ 0 then (1 - z / c)⁻¹ else (c - 2) / (c + z) := by
  rfl

/-- Evaluation of `weightLogDeriv` on $z \le 0$. -/
theorem weightLogDeriv_of_nonpos {c z : ℝ} (hz : z ≤ 0) :
    weightLogDeriv c z = (1 - z / c)⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

/-- Evaluation of `weightLogDeriv` on $z > 0$. -/
theorem weightLogDeriv_of_pos {c z : ℝ} (hz : 0 < z) :
    weightLogDeriv c z = (c - 2) / (c + z) :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hz h).elim

/-- Uniform bounds $0 \le a_c'(z) / a_c(z) \le 1$ when $c \ge 2$. -/
theorem weightLogDeriv_nonneg_le_one {c : ℝ} (hc : 2 ≤ c) (z : ℝ) :
    0 ≤ weightLogDeriv c z ∧ weightLogDeriv c z ≤ 1 := by
  have hc_pos : 0 < c := by linarith
  rw [weightLogDeriv_def]
  split_ifs with hz
  · have hzc : z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hc_pos.le
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  · have hz' : 0 < z := not_le.mp hz
    have hcz : 0 < c + z := by linarith
    refine ⟨div_nonneg (by linarith) hcz.le, ?_⟩
    rw [div_le_one hcz]
    linarith

/-- Differentiability of `weightFn c` on $(-\infty, 0]$ when $c > 0$. -/
theorem hasDerivWithinAt_weightFn_Iic {c : ℝ} (hc : 0 < c) {z : ℝ} (hz : z ≤ 0) :
    HasDerivWithinAt (weightFn c) (weightFn c z * (1 - z / c)⁻¹) (Set.Iic 0) z := by
  have h1 : 0 < 1 - z / c := by
    have hzc : z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hc.le
    linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / c) (-c⁻¹) z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).mul_const c⁻¹).const_sub 1
  have hrpow :
      HasDerivWithinAt (fun x : ℝ ↦ (1 - x / c) ^ (-c))
        ((-c⁻¹) * (-c) * (1 - z / c) ^ (-c - 1)) (Set.Iic 0) z :=
    (hlin.rpow_const (p := -c) (Or.inl h1.ne')).hasDerivWithinAt
  have hrhs : (-c⁻¹) * (-c) * (1 - z / c) ^ (-c - 1) = weightFn c z * (1 - z / c)⁻¹ := by
    rw [weightFn_of_nonpos hz, show -c - 1 = -c + (-1) by ring, Real.rpow_add h1,
      Real.rpow_neg_one]
    field_simp [hc.ne']
  rw [hrhs] at hrpow
  exact hrpow.congr (fun x hx ↦ weightFn_of_nonpos hx) (weightFn_of_nonpos hz)

/-- Differentiability of `weightFn c` on $[0, \infty)$ when $c > 0$. -/
theorem hasDerivWithinAt_weightFn_Ici {c : ℝ} (hc : 0 < c) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (weightFn c) (weightFn c z * ((c - 2) / (c + z))) (Set.Ici 0) z := by
  have h1 : 0 < 1 + z / c := by positivity
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x / c) c⁻¹ z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).mul_const c⁻¹).const_add 1
  have hrpow :
      HasDerivWithinAt (fun x : ℝ ↦ (1 + x / c) ^ (c - 2))
        (c⁻¹ * (c - 2) * (1 + z / c) ^ (c - 2 - 1)) (Set.Ici 0) z :=
    (hlin.rpow_const (p := c - 2) (Or.inl h1.ne')).hasDerivWithinAt
  have hrhs :
      c⁻¹ * (c - 2) * (1 + z / c) ^ (c - 2 - 1) = weightFn c z * ((c - 2) / (c + z)) := by
    rw [weightFn_of_nonneg hz, show c - 2 - 1 = (c - 2) + (-1) by ring, Real.rpow_add h1,
      Real.rpow_neg_one]
    have hcz : c + z ≠ 0 := by linarith
    field_simp [hc.ne', h1.ne', hcz]
  rw [hrhs] at hrpow
  exact hrpow.congr (fun x hx ↦ weightFn_of_nonneg hx) (weightFn_of_nonneg hz)

/-- Differentiability of `weightFn c` at any nonzero point $z \ne 0$ when $c > 0$. -/
theorem hasDerivAt_weightFn_of_ne_zero {c : ℝ} (hc : 0 < c) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (weightFn c) (weightFn c z * weightLogDeriv c z) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [weightLogDeriv_of_nonpos hlt.le]
    exact (hasDerivWithinAt_weightFn_Iic hc hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · rw [weightLogDeriv_of_pos hgt]
    exact (hasDerivWithinAt_weightFn_Ici hc hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- Continuity of `weightFn c` on $\mathbb{R}$ when $c > 0$. -/
theorem continuous_weightFn {c : ℝ} (hc : 0 < c) : Continuous (weightFn c) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact ((hasDerivWithinAt_weightFn_Iic hc hz.le).continuousWithinAt.continuousAt
      (Iic_mem_nhds hz))
  · have hleft : ContinuousWithinAt (weightFn c) (Set.Iic 0) 0 :=
      (hasDerivWithinAt_weightFn_Iic hc le_rfl).continuousWithinAt
    have hright : ContinuousWithinAt (weightFn c) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_weightFn_Ici hc le_rfl).continuousWithinAt
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.continuousAt Filter.univ_mem
  · exact ((hasDerivWithinAt_weightFn_Ici hc hz.le).continuousWithinAt.continuousAt
      (Ici_mem_nhds hz))

/-- Helper: $1$-Lipschitz bound on `log ∘ weightFn c` on each closed half-line. -/
private lemma abs_log_weightFn_sub_le_on_half {c : ℝ} (hc : 2 ≤ c) {x y : ℝ}
    (hxy : (x ≤ 0 ∧ y ≤ 0) ∨ (0 ≤ x ∧ 0 ≤ y)) :
    |Real.log (weightFn c x) - Real.log (weightFn c y)| ≤ |x - y| := by
  have hc_pos : 0 < c := by linarith
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.log (weightFn c x)), abs_sub_comm x y]
    exact this (hxy.imp And.symm And.symm) (not_le.mp hle).le
  rcases hxy with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
  · have hd : ∀ z ∈ Set.Icc x y,
        HasDerivWithinAt (fun t ↦ Real.log (weightFn c t)) ((1 - z / c)⁻¹) (Set.Icc x y) z := by
      intro z hz
      have hz0 : z ≤ 0 := hz.2.trans hy0
      have hlog := (hasDerivWithinAt_weightFn_Iic hc_pos hz0).log (weightFn_pos hc_pos z).ne'
      rw [mul_div_cancel_left₀ _ (weightFn_pos hc_pos z).ne'] at hlog
      exact hlog.mono (fun t ht ↦ ht.2.trans hy0)
    have hnorm : ∀ z ∈ Set.Icc x y, ‖(1 - z / c)⁻¹‖ ≤ (1 : ℝ) := by
      intro z hz
      have hz0 : z ≤ 0 := hz.2.trans hy0
      have h1 : 0 ≤ (1 - z / c)⁻¹ :=
        inv_nonneg.mpr (by linarith [div_nonpos_of_nonpos_of_nonneg hz0 hc_pos.le])
      rw [Real.norm_of_nonneg h1]
      exact (weightLogDeriv_of_nonpos hz0) ▸ (weightLogDeriv_nonneg_le_one hc z).2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ Real.log (weightFn c t)) hd hnorm (convex_Icc x y) (Set.left_mem_Icc.mpr hle)
      (Set.right_mem_Icc.mpr hle)
    rw [abs_sub_comm (Real.log (weightFn c x)), abs_sub_comm x y]
    simpa [Real.norm_eq_abs] using hmvt
  · have hd : ∀ z ∈ Set.Icc x y, HasDerivWithinAt (fun t ↦ Real.log (weightFn c t))
        ((c - 2) / (c + z)) (Set.Icc x y) z := by
      intro z hz
      have hz0 : 0 ≤ z := hx0.trans hz.1
      have hlog := (hasDerivWithinAt_weightFn_Ici hc_pos hz0).log (weightFn_pos hc_pos z).ne'
      rw [mul_div_cancel_left₀ _ (weightFn_pos hc_pos z).ne'] at hlog
      exact hlog.mono (fun t ht ↦ hx0.trans ht.1)
    have hnorm : ∀ z ∈ Set.Icc x y, ‖(c - 2) / (c + z)‖ ≤ (1 : ℝ) := by
      intro z hz
      have hz0 : 0 ≤ z := hx0.trans hz.1
      have hcz : 0 < c + z := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) hcz.le), div_le_one hcz]
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ Real.log (weightFn c t)) hd hnorm (convex_Icc x y) (Set.left_mem_Icc.mpr hle)
      (Set.right_mem_Icc.mpr hle)
    rw [abs_sub_comm (Real.log (weightFn c x)), abs_sub_comm x y]
    simpa [Real.norm_eq_abs] using hmvt

/-- Multiplicative stability of `weightFn c`:
$|\log(a_c(z) / a_c(w))| \le |z - w|$ for $c \ge 2$. -/
theorem abs_log_weightFn_div_le {c : ℝ} (hc : 2 ≤ c) (z w : ℝ) :
    |Real.log (weightFn c z / weightFn c w)| ≤ |z - w| := by
  have hc_pos : 0 < c := by linarith
  rw [Real.log_div (weightFn_pos hc_pos z).ne' (weightFn_pos hc_pos w).ne']
  rcases le_total z 0 with hz | hz <;> rcases le_total w 0 with hw | hw
  · exact abs_log_weightFn_sub_le_on_half hc (Or.inl ⟨hz, hw⟩)
  · have h1 := abs_log_weightFn_sub_le_on_half hc (x := z) (y := 0) (Or.inl ⟨hz, le_rfl⟩)
    have h2 := abs_log_weightFn_sub_le_on_half hc (x := 0) (y := w) (Or.inr ⟨le_rfl, hw⟩)
    calc
      |Real.log (weightFn c z) - Real.log (weightFn c w)|
        ≤ |Real.log (weightFn c z) - Real.log (weightFn c 0)| +
            |Real.log (weightFn c 0) - Real.log (weightFn c w)| := abs_sub_le _ _ _
      _ ≤ |z - 0| + |0 - w| := add_le_add h1 h2
      _ = -z + w := by rw [sub_zero, zero_sub, abs_of_nonpos hz, abs_neg, abs_of_nonneg hw]
      _ = |z - w| := by rw [abs_of_nonpos (by linarith), neg_sub, sub_eq_add_neg, add_comm]
  · have h1 := abs_log_weightFn_sub_le_on_half hc (x := z) (y := 0) (Or.inr ⟨hz, le_rfl⟩)
    have h2 := abs_log_weightFn_sub_le_on_half hc (x := 0) (y := w) (Or.inl ⟨le_rfl, hw⟩)
    calc
      |Real.log (weightFn c z) - Real.log (weightFn c w)|
        ≤ |Real.log (weightFn c z) - Real.log (weightFn c 0)| +
            |Real.log (weightFn c 0) - Real.log (weightFn c w)| := abs_sub_le _ _ _
      _ ≤ |z - 0| + |0 - w| := add_le_add h1 h2
      _ = z - w := by rw [sub_zero, zero_sub, abs_of_nonneg hz, abs_neg, abs_of_nonpos hw]; ring
      _ = |z - w| := (abs_of_nonneg (by linarith)).symm
  · exact abs_log_weightFn_sub_le_on_half hc (Or.inr ⟨hz, hw⟩)

/-- Multiplicative stability of `scalarPotential`: $|\log(f(z) / f(w))| \le |z - w|$. -/
theorem abs_log_scalarPotential_div_le (z w : ℝ) :
    |Real.log (scalarPotential z / scalarPotential w)| ≤ |z - w| := by
  rw [Real.log_div (scalarPotential_pos z).ne' (scalarPotential_pos w).ne']
  have hd : ∀ t ∈ Set.univ, HasDerivWithinAt (fun x ↦ Real.log (scalarPotential x))
      (scalarPotentialDeriv t / scalarPotential t) Set.univ t :=
    fun t _ ↦ ((hasDerivAt_scalarPotential t).log (scalarPotential_pos t).ne').hasDerivWithinAt
  have hnorm : ∀ t ∈ Set.univ, ‖scalarPotentialDeriv t / scalarPotential t‖ ≤ (1 : ℝ) := by
    intro t _
    have hpos : 0 ≤ scalarPotentialDeriv t / scalarPotential t :=
      div_nonneg (scalarPotentialDeriv_pos t).le (scalarPotential_pos t).le
    rw [Real.norm_of_nonneg hpos, div_le_one (scalarPotential_pos t), scalarPotential_def,
      scalarPotentialDeriv_def]
    split_ifs with ht
    · have h1 : 1 ≤ 1 - t := by linarith
      rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ h1)
    · linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ Real.log (scalarPotential x)) (x := z) (y := w) hd
    (fun t _ ↦ hnorm t trivial) convex_univ trivial trivial
  rw [abs_sub_comm (Real.log (scalarPotential z)), abs_sub_comm z w]
  simpa [Real.norm_eq_abs] using hmvt

end ScalarFunctions

/-! ### Aggregated potential `Ψ` and gradient weights `∂_a Ψ` -/

section PotentialAndGradient

/-- Potential $\Psi(\vec{U}) = c \left(\sum_a f(\vec{U}[a] / c)^{c - 1}\right)^{1 / (c - 1)}$. -/
noncomputable def potential (c : ℝ) {A : Type*} [Fintype A] (U : A → ℝ) : ℝ :=
  c * (∑ a, scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1))

/-- Definitional equation for `potential`. -/
theorem potential_def (c : ℝ) {A : Type*} [Fintype A] (U : A → ℝ) :
    potential c U = c * (∑ a, scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
  rfl

/-- Strict positivity of `potential c U` for $c > 1$ on nonempty action sets. -/
theorem potential_pos {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ) :
    0 < potential c U := by
  have hc_pos : 0 < c := by linarith
  have hsum : 0 < ∑ a, scalarPotential (U a / c) ^ (c - 1) :=
    Finset.sum_pos (fun a _ ↦ Real.rpow_pos_of_pos (scalarPotential_pos (U a / c)) (c - 1))
      Finset.univ_nonempty
  rw [potential_def]
  exact mul_pos hc_pos (Real.rpow_pos_of_pos hsum (1 / (c - 1)))

/-- Value of `potential c` at the origin $\vec{0}$. -/
theorem potential_zero (c : ℝ) {A : Type*} [Fintype A] :
    potential c (0 : A → ℝ) = c * (Fintype.card A : ℝ) ^ (1 / (c - 1)) := by
  rw [potential_def]
  simp only [Pi.zero_apply, zero_div, scalarPotential_zero, Real.one_rpow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Strict upper bound $\Psi(\vec{0}) < 3 c$ for $c = 2 + \log d$, $d \ge 2$, and nonempty
action set with $|\mathcal{A}| \le d$. -/
theorem potential_zero_lt_three_mul {d : ℕ} (hd : 2 ≤ d) {A : Type*} [Fintype A] [Nonempty A]
    (hcard : Fintype.card A ≤ d) :
    potential (mormScale d) (0 : A → ℝ) < 3 * mormScale d := by
  have hc : 0 < mormScale d := by linarith [two_lt_mormScale hd]
  have hrpow := card_rpow_inv_mormScale_lt_three hd Fintype.card_pos hcard
  rw [potential_zero]
  nlinarith

/-- Coordinate dominance $f(\vec{U}[a] / c) \le \Psi(\vec{U}) / c$ for $c > 1$. -/
theorem scalarPotential_le_potential_div {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A]
    (U : A → ℝ) (a : A) :
    scalarPotential (U a / c) ≤ potential c U / c := by
  have hc_pos : 0 < c := by linarith
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  rw [potential_def, mul_div_cancel_left₀ _ hc_pos.ne']
  have hterm : scalarPotential (U a / c) ^ (c - 1) ≤
      ∑ b, scalarPotential (U b / c) ^ (c - 1) :=
    Finset.single_le_sum (fun b _ ↦ Real.rpow_nonneg (scalarPotential_pos (U b / c)).le (c - 1))
      (Finset.mem_univ a)
  calc
    scalarPotential (U a / c)
      = (scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
          rw [← Real.rpow_mul (scalarPotential_pos (U a / c)).le, mul_one_div_cancel hc1.ne',
            Real.rpow_one]
    _ ≤ (∑ b, scalarPotential (U b / c) ^ (c - 1)) ^ (1 / (c - 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (scalarPotential_pos (U a / c)).le _) hterm
            (one_div_nonneg.mpr hc1.le)

/-- Potential regret certificate $c + \vec{U}[a] \le \Psi(\vec{U})$ for $c > 1$. -/
theorem add_le_potential {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] (U : A → ℝ) (a : A) :
    c + U a ≤ potential c U := by
  have hc_pos : 0 < c := by linarith
  have h1 : 1 + U a / c ≤ potential c U / c :=
    (one_add_le_scalarPotential (U a / c)).trans (scalarPotential_le_potential_div hc U a)
  calc
    c + U a = c * (1 + U a / c) := by field_simp [hc_pos.ne']
    _ ≤ c * (potential c U / c) := mul_le_mul_of_nonneg_left h1 hc_pos.le
    _ = potential c U := mul_div_cancel₀ _ hc_pos.ne'

/-- Partial derivative weight
$\partial_a \Psi(\vec{U}) = (\Psi(\vec{U}) / c)^{2 - c} a_c(\vec{U}[a])$. -/
noncomputable def gradPotential (c : ℝ) {A : Type*} [Fintype A] (U : A → ℝ) (a : A) : ℝ :=
  (potential c U / c) ^ (2 - c) * weightFn c (U a)

/-- Definitional equation for `gradPotential`. -/
theorem gradPotential_def (c : ℝ) {A : Type*} [Fintype A] (U : A → ℝ) (a : A) :
    gradPotential c U a = (potential c U / c) ^ (2 - c) * weightFn c (U a) := by
  rfl

/-- Strict positivity $0 < \partial_a \Psi(\vec{U})$ for $c > 1$. -/
theorem gradPotential_pos {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) (a : A) :
    0 < gradPotential c U a := by
  have hc_pos : 0 < c := by linarith
  rw [gradPotential_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (potential_pos hc U) hc_pos) (2 - c))
    (weightFn_pos hc_pos (U a))

end PotentialAndGradient

end Papers.arxiv_2609_21976
