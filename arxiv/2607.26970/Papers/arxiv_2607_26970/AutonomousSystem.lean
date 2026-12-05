module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Autonomous ODE System and First-Integral Analysis

This module establishes the slope-parametrized autonomous ordinary differential equation system,
the reduced second-order scalar meridian ODE predicate, and the exact first-integral existence,
uniqueness, sign, and quadratic Taylor asymptotic theory for the unperturbed singular solution
with $R(0) = a$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_26970.radialFactorOfRadius`, `Papers.arxiv_2607_26970.odeTimeRHS`,
  `Papers.arxiv_2607_26970.IsODESystemSolution`: the slope-parametrized autonomous ODE system.
* `Papers.arxiv_2607_26970.meridianFactorA`, `Papers.arxiv_2607_26970.meridianMapB`,
  `Papers.arxiv_2607_26970.SatisfiesMeridianODE`: the scalar second-order meridian equation and
  radial transport components.
* `Papers.arxiv_2607_26970.odeDelta`, `Papers.arxiv_2607_26970.odeTime`,
  `Papers.arxiv_2607_26970.odeRadius`, `Papers.arxiv_2607_26970.odeScriptA`,
  `Papers.arxiv_2607_26970.exists_unique_isODESystemSolution`,
  `Papers.arxiv_2607_26970.odeScriptA_isLittleO_sq`: existence, uniqueness, sign bounds, and
  quadratic Taylor asymptotic $\mathcal{A}(s) = s^2 / 2 + o(s^2)$ for the unperturbed autonomous
  ODE solution.

## Source correspondence

* Section 3.1: `meridianFactorA`, `meridianMapB`,
  `SatisfiesMeridianODE`.
* Section 3.2:
  `IsODESystemSolution`, `odeDelta`, `odeTime`, `odeRadius`, `odeScriptA`,
  `exists_unique_isODESystemSolution`, `odeScriptA_isLittleO_sq`.
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace Papers.arxiv_2607_26970

/-! ### Autonomous ODE system and scalar meridian equation -/

/-- Radial contraction factor `1 - a / (r * √(1 + s^2))` expressed in slope parameter `s` and
radius `r`. -/
def radialFactorOfRadius (a s r : ℝ) : ℝ :=
  1 - a / (r * √(1 + s ^ 2))

@[simp, grind =]
theorem radialFactorOfRadius_def (a s r : ℝ) :
    radialFactorOfRadius a s r = 1 - a / (r * √(1 + s ^ 2)) := by rfl

/-- Right-hand side `a * A^(n - 1) / ((lam - A^(n - 1)) * (1 + s^2)^(3 / 2))` for `dt / ds` in the
autonomous ODE system. -/
def odeTimeRHS (n : ℕ) (a lam s r : ℝ) : ℝ :=
  let A := radialFactorOfRadius a s r
  a * A ^ (n - 1) / ((lam - A ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))

@[simp, grind =]
theorem odeTimeRHS_def (n : ℕ) (a lam s r : ℝ) :
    odeTimeRHS n a lam s r =
      a * radialFactorOfRadius a s r ^ (n - 1) /
        ((lam - radialFactorOfRadius a s r ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- Smooth solution `(t, R)` on `(-δ, δ)` of the autonomous slope-parametrized ODE system with
initial conditions `t(0) = 0` and `R(0) = r₀`. -/
structure IsODESystemSolution (n : ℕ) (a lam r₀ δ : ℝ) (t R : ℝ → ℝ) : Prop where
  contDiffOn_t : ContDiffOn ℝ ∞ t (Set.Ioo (-δ) δ)
  contDiffOn_R : ContDiffOn ℝ ∞ R (Set.Ioo (-δ) δ)
  R_pos : ∀ s ∈ Set.Ioo (-δ) δ, 0 < R s
  denom_ne_zero : ∀ s ∈ Set.Ioo (-δ) δ, radialFactorOfRadius a s (R s) ^ (n - 1) ≠ lam
  t_zero : t 0 = 0
  R_zero : R 0 = r₀
  hasDerivAt_t : ∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt t (odeTimeRHS n a lam s (R s)) s
  hasDerivAt_R : ∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt R (s * odeTimeRHS n a lam s (R s)) s

/-- Radial transport factor `1 - a / (r * √(1 + dr^2))` for a meridian function `r(t)` with first
derivative `dr`. -/
def meridianFactorA (a r dr : ℝ) : ℝ :=
  1 - a / (r * √(1 + dr ^ 2))

@[simp, grind =]
theorem meridianFactorA_def (a r dr : ℝ) :
    meridianFactorA a r dr = 1 - a / (r * √(1 + dr ^ 2)) := by rfl

/-- Axial transport component `t + a * dr / √(1 + dr^2)` for a meridian function `r(t)` with first
derivative `dr`. -/
def meridianMapB (a t dr : ℝ) : ℝ :=
  t + a * dr / √(1 + dr ^ 2)

@[simp, grind =]
theorem meridianMapB_def (a t dr : ℝ) :
    meridianMapB a t dr = t + a * dr / √(1 + dr ^ 2) := by rfl

/-- Predicate that a meridian `r : ℝ → ℝ` satisfies the reduced second-order rotational optimal
transport ordinary differential equation on a set `I`. -/
def SatisfiesMeridianODE (n : ℕ) (a lam : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    (1 - a / (r t * √(1 + deriv r t ^ 2))) ^ (n - 1) *
      (1 + a * deriv (deriv r) t / (1 + deriv r t ^ 2) ^ ((3 : ℝ) / 2)) = lam

theorem satisfiesMeridianODE_iff (n : ℕ) (a lam : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    SatisfiesMeridianODE n a lam I r ↔
      ∀ t ∈ I,
        (1 - a / (r t * √(1 + deriv r t ^ 2))) ^ (n - 1) *
          (1 + a * deriv (deriv r) t / (1 + deriv r t ^ 2) ^ ((3 : ℝ) / 2)) = lam := by
  rfl

/-! ### Private inverse-function combinator on compact and open intervals -/

private theorem image_Icc_of_strictMonoOn {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) :
    f '' Set.Icc u v = Set.Icc (f u) (f v) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono.monotoneOn (Set.left_mem_Icc.2 huv) hx hx.1,
      hmono.monotoneOn hx (Set.right_mem_Icc.2 huv) hx.2⟩
  · exact intermediate_value_Icc huv hcont

private def iccOrderIso {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) :
    Set.Icc u v ≃o Set.Icc (f u) (f v) :=
  (hmono.orderIso f (Set.Icc u v)).trans
    (Set.orderIsoOfEq _ _ (image_Icc_of_strictMonoOn huv hcont hmono))

/-- Continuous inverse of a strictly increasing continuous function `f : ℝ → ℝ` on `[u, v]`,
extended by endpoint projection outside `[f u, f v]` (defaulting to `0` when invalid). -/
def iccInv (f : ℝ → ℝ) (u v : ℝ) : ℝ → ℝ := by
  classical
  exact if h : u < v ∧ ContinuousOn f (Set.Icc u v) ∧ StrictMonoOn f (Set.Icc u v) then
    let iso := iccOrderIso h.1.le h.2.1 h.2.2
    have hfu : f u ≤ f v :=
      (h.2.2 (Set.left_mem_Icc.2 h.1.le) (Set.right_mem_Icc.2 h.1.le) h.1).le
    Subtype.val ∘ Set.IccExtend hfu iso.symm
  else
    0

private theorem iccInv_eq {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) :
    iccInv f u v = Subtype.val ∘ Set.IccExtend
      (hmono (Set.left_mem_Icc.2 huv.le) (Set.right_mem_Icc.2 huv.le) huv).le
      (iccOrderIso huv.le hcont hmono).symm := by
  have h : u < v ∧ ContinuousOn f (Set.Icc u v) ∧ StrictMonoOn f (Set.Icc u v) :=
    ⟨huv, hcont, hmono⟩
  unfold iccInv
  split_ifs
  rfl

theorem iccInv_mem_Icc {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) (y : ℝ) :
    iccInv f u v y ∈ Set.Icc u v := by
  rw [iccInv_eq huv hcont hmono]; exact Subtype.coe_prop _

theorem continuous_iccInv {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) :
    Continuous (iccInv f u v) := by
  rw [iccInv_eq huv hcont hmono]
  exact continuous_subtype_val.comp (iccOrderIso huv.le hcont hmono).symm.continuous.Icc_extend'

theorem strictMonoOn_iccInv_Icc {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) :
    StrictMonoOn (iccInv f u v) (Set.Icc (f u) (f v)) := by
  rw [iccInv_eq huv hcont hmono]
  exact (Subtype.strictMono_coe _).comp_strictMonoOn
    ((iccOrderIso huv.le hcont hmono).symm.strictMono.strictMonoOn_IccExtend _)

theorem apply_iccInv {f : ℝ → ℝ} {u v y : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v))
    (hy : y ∈ Set.Icc (f u) (f v)) :
    f (iccInv f u v y) = y := by
  have hfu := (hmono (Set.left_mem_Icc.2 huv.le) (Set.right_mem_Icc.2 huv.le) huv).le
  rw [iccInv_eq huv hcont hmono, Function.comp_apply, Set.IccExtend_of_mem hfu _ hy]
  exact congrArg Subtype.val ((iccOrderIso huv.le hcont hmono).apply_symm_apply ⟨y, hy⟩)

theorem iccInv_apply {f : ℝ → ℝ} {u v x : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v))
    (hx : x ∈ Set.Icc u v) :
    iccInv f u v (f x) = x :=
  hmono.injOn (iccInv_mem_Icc huv hcont hmono (f x)) hx <| apply_iccInv huv hcont hmono
    ⟨hmono.monotoneOn (Set.left_mem_Icc.2 huv.le) hx hx.1,
      hmono.monotoneOn hx (Set.right_mem_Icc.2 huv.le) hx.2⟩

theorem iccInv_mem_Ioo {f : ℝ → ℝ} {u v y : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v))
    (hy : y ∈ Set.Ioo (f u) (f v)) :
    iccInv f u v y ∈ Set.Ioo u v := by
  have hfu : f u < f v := hmono (Set.left_mem_Icc.2 huv.le) (Set.right_mem_Icc.2 huv.le) huv
  have hsm := strictMonoOn_iccInv_Icc huv hcont hmono
  refine ⟨?_, ?_⟩
  · simpa [iccInv_apply huv hcont hmono (Set.left_mem_Icc.2 huv.le)] using
      hsm (Set.left_mem_Icc.2 hfu.le) (Set.Ioo_subset_Icc_self hy) hy.1
  · simpa [iccInv_apply huv hcont hmono (Set.right_mem_Icc.2 huv.le)] using
      hsm (Set.Ioo_subset_Icc_self hy) (Set.right_mem_Icc.2 hfu.le) hy.2

private def iccOpenPartialHomeomorph {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v)) :
    OpenPartialHomeomorph ℝ ℝ where
  toFun := f
  invFun := iccInv f u v
  source := Set.Ioo u v
  target := Set.Ioo (f u) (f v)
  map_source' _ hx :=
    ⟨hmono (Set.left_mem_Icc.2 huv.le) (Set.Ioo_subset_Icc_self hx) hx.1,
      hmono (Set.Ioo_subset_Icc_self hx) (Set.right_mem_Icc.2 huv.le) hx.2⟩
  map_target' _ hy := iccInv_mem_Ioo huv hcont hmono hy
  left_inv' _ hx := iccInv_apply huv hcont hmono (Set.Ioo_subset_Icc_self hx)
  right_inv' _ hy := apply_iccInv huv hcont hmono (Set.Ioo_subset_Icc_self hy)
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := hcont.mono Set.Ioo_subset_Icc_self
  continuousOn_invFun := (continuous_iccInv huv hcont hmono).continuousOn

theorem hasDerivAt_iccInv {f : ℝ → ℝ} {u v y f' : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v))
    (hy : y ∈ Set.Ioo (f u) (f v)) (hf' : HasDerivAt f f' (iccInv f u v y)) (hne : f' ≠ 0) :
    HasDerivAt (iccInv f u v) f'⁻¹ y :=
  (iccOpenPartialHomeomorph huv hcont hmono).hasDerivAt_symm hy hne hf'

theorem contDiffAt_iccInv {f : ℝ → ℝ} {u v y f' : ℝ} {r : WithTop ℕ∞} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hmono : StrictMonoOn f (Set.Icc u v))
    (hy : y ∈ Set.Ioo (f u) (f v)) (hf' : HasDerivAt f f' (iccInv f u v y)) (hne : f' ≠ 0)
    (hcr : ContDiffAt ℝ r f (iccInv f u v y)) :
    ContDiffAt ℝ r (iccInv f u v) y :=
  (iccOpenPartialHomeomorph huv hcont hmono).contDiffAt_symm_deriv hne hy hf' hcr

private theorem eq_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {d s : ℝ}
    (hd : ∀ τ ∈ Set.Ioo (-d) d, HasDerivAt g 0 τ) (hs : s ∈ Set.Ioo (-d) d) :
    g s = g 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-d) d := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-d) d)
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioo hτ, (hd τ hτ).hasFDerivAt.fderiv]
      ext; simp)
    hs h0

/-! ### Elementary calculus helpers and the exact first integral -/

theorem rpow_three_halves_eq (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private theorem one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

private theorem sqrt_one_add_sq_pos (s : ℝ) : 0 < √(1 + s ^ 2) :=
  Real.sqrt_pos.2 (one_add_sq_pos s)

private theorem one_le_sqrt_one_add_sq (s : ℝ) : 1 ≤ √(1 + s ^ 2) := by
  have hs : 0 ≤ s ^ 2 := sq_nonneg s
  simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + s ^ 2)

private theorem hasDerivAt_sqrt_one_add_sq (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ √(1 + τ ^ 2)) (s / √(1 + s ^ 2)) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + τ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  convert h1.sqrt (one_add_sq_pos s).ne' using 1
  have hsq0 : √(1 + s ^ 2) ≠ 0 := (sqrt_one_add_sq_pos s).ne'
  field_simp

private theorem contDiff_sqrt_one_add_sq : ContDiff ℝ ∞ (fun s : ℝ ↦ √(1 + s ^ 2)) :=
  contDiff_iff_contDiffAt.2 fun s ↦
    (contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt (one_add_sq_pos s).ne'

private theorem hasDerivAt_pow_sqrt_one_add_sq (n : ℕ) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (√(1 + τ ^ 2)) ^ n)
      ((n : ℝ) * s / (1 + s ^ 2) * (√(1 + s ^ 2)) ^ n) s := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hasDerivAt_const]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    convert (hasDerivAt_sqrt_one_add_sq s).pow (k + 1) using 1
    have hsq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (one_add_sq_pos s).le
    have hpos := (one_add_sq_pos s).ne'; have hsqrt := (sqrt_one_add_sq_pos s).ne'
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    calc
      s * (√(1 + s ^ 2) ^ k * √(1 + s ^ 2)) * √(1 + s ^ 2)
        = s * √(1 + s ^ 2) ^ 2 * √(1 + s ^ 2) ^ k := by ring
      _ = s * (1 + s ^ 2) * √(1 + s ^ 2) ^ k := by rw [hsq]

private theorem pow_le_one_add_two_mul {u : ℝ} (hu : 0 ≤ u) :
    ∀ k : ℕ, 2 * (k : ℝ) * u ≤ 1 → (1 + u) ^ k ≤ 1 + 2 * (k : ℝ) * u
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : 2 * (k : ℝ) * u ≤ 1 := by push_cast at hk; linarith
    have ih := pow_le_one_add_two_mul hu k hk'
    calc
      (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ _
      _ ≤ (1 + 2 * (k : ℝ) * u) * (1 + u) := by gcongr
      _ = 1 + (2 * (k : ℝ) + 1) * u + (2 * (k : ℝ) * u) * u := by ring
      _ ≤ 1 + (2 * (k : ℝ) + 1) * u + 1 * u := by gcongr
      _ = 1 + 2 * ((k + 1 : ℕ) : ℝ) * u := by push_cast; ring

/-- Conserved first-integral profile $F_{n,\lambda}(x) = (\lambda - x^n) / (1 - x)^n$ along
trajectories of the slope-parametrized autonomous ODE system. -/
def firstIntegralFn (n : ℕ) (lam x : ℝ) : ℝ :=
  (lam - x ^ n) / (1 - x) ^ n

theorem firstIntegralFn_def (n : ℕ) (lam x : ℝ) :
    firstIntegralFn n lam x = (lam - x ^ n) / (1 - x) ^ n := by rfl

/-- Safe symmetric radius $b = \min(1 / (6(n - 1)), \lambda / 2)$ on which `firstIntegralFn n lam`
is strictly increasing and smooth. -/
def firstIntegralBound (n : ℕ) (lam : ℝ) : ℝ :=
  min (1 / (6 * ((n - 1 : ℕ) : ℝ))) (lam / 2)

theorem firstIntegralBound_def (n : ℕ) (lam : ℝ) :
    firstIntegralBound n lam = min (1 / (6 * ((n - 1 : ℕ) : ℝ))) (lam / 2) := by rfl

theorem firstIntegralBound_pos {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam) :
    0 < firstIntegralBound n lam := by
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  exact lt_min (by positivity) (by positivity)

theorem firstIntegralBound_le_sixth {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    firstIntegralBound n lam ≤ 1 / 6 := by
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  exact (min_le_left _ _).trans ((by gcongr : 1 / (6 * ((n - 1 : ℕ) : ℝ)) ≤ 1 / (6 * 1)).trans
    (by norm_num))

private theorem firstIntegralBound_mul_succ_le_half {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    ((n : ℝ) + 1) * firstIntegralBound n lam ≤ 1 / 2 := by
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hle : (n : ℝ) + 1 ≤ 3 * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ 3 * (n - 1))
  have hb : firstIntegralBound n lam ≤ 1 / (6 * ((n - 1 : ℕ) : ℝ)) := min_le_left _ _
  calc
    ((n : ℝ) + 1) * firstIntegralBound n lam
      ≤ ((n : ℝ) + 1) * (1 / (6 * ((n - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (3 * ((n - 1 : ℕ) : ℝ)) * (1 / (6 * ((n - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 / 2 := by field_simp; ring

private theorem hasDerivAt_firstIntegralFn {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (firstIntegralFn n lam)
      ((n : ℝ) * (lam - x ^ (n - 1)) / (1 - x) ^ (n + 1)) x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hsub : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
  have hu : HasDerivAt (fun z : ℝ ↦ lam - z ^ (k + 1)) (-(((k + 1 : ℕ) : ℝ) * x ^ k)) x := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) x).const_sub lam
  have hv1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hv0 := hv1.pow (k + 1)
  have hv_fn : ((fun z : ℝ ↦ 1 - z) ^ (k + 1)) = fun z : ℝ ↦ (1 - z) ^ (k + 1) := rfl
  have hv : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (k + 1))
      (-(((k + 1 : ℕ) : ℝ) * (1 - x) ^ k)) x := by
    have hv_step : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (k + 1)) _ x := hv_fn ▸ hv0
    convert hv_step using 1
    rw [Nat.add_sub_cancel]; ring
  have hdiv0 := hu.div hv (pow_ne_zero (k + 1) hsub)
  have hdiv_fn : ((fun z : ℝ ↦ lam - z ^ (k + 1)) / fun z : ℝ ↦ (1 - z) ^ (k + 1)) =
      firstIntegralFn (k + 1) lam := rfl
  have hdiv : HasDerivAt (firstIntegralFn (k + 1) lam) _ x := hdiv_fn ▸ hdiv0
  convert hdiv using 1
  simp only [Nat.add_sub_cancel]; field_simp; ring

private theorem contDiffAt_firstIntegralFn (n : ℕ) (lam : ℝ) {x : ℝ} (hx : x ≠ 1) :
    ContDiffAt ℝ ∞ (firstIntegralFn n lam) x :=
  (contDiffAt_const.sub (contDiffAt_id.pow n)).div
    ((contDiffAt_const.sub contDiffAt_id).pow n) (pow_ne_zero n (sub_ne_zero.2 hx.symm))

theorem firstIntegralFn_deriv_pos_on_Icc {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (-firstIntegralBound n lam) (firstIntegralBound n lam)) :
    0 < lam - x ^ (n - 1) ∧ 0 < 1 - x := by
  have hb6 := firstIntegralBound_le_sixth hn lam
  have habs : |x| ≤ firstIntegralBound n lam := abs_le.2 hx
  have hpow : x ^ (n - 1) ≤ lam / 2 :=
    (le_abs_self _).trans <| (abs_pow x (n - 1)).le.trans <|
      (pow_le_of_le_one (abs_nonneg x) (habs.trans (hb6.trans (by norm_num))) (by omega)).trans
        (habs.trans (min_le_right _ _))
  exact ⟨by linarith, by linarith [hx.2, hb6]⟩

theorem continuousOn_firstIntegralFn {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam) :
    ContinuousOn (firstIntegralFn n lam)
      (Set.Icc (-firstIntegralBound n lam) (firstIntegralBound n lam)) := fun x hx ↦
  (contDiffAt_firstIntegralFn n lam
    (by linarith [(firstIntegralFn_deriv_pos_on_Icc hn hlam hx).2])).continuousAt.continuousWithinAt

theorem strictMonoOn_firstIntegralFn {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam) :
    StrictMonoOn (firstIntegralFn n lam)
      (Set.Icc (-firstIntegralBound n lam) (firstIntegralBound n lam)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_firstIntegralFn hn hlam)
  intro x hx
  obtain ⟨hnum, hden⟩ := firstIntegralFn_deriv_pos_on_Icc hn hlam
    (Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hx))
  rw [(hasDerivAt_firstIntegralFn hn lam (by linarith)).deriv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

private def firstIntegralInv (n : ℕ) (lam : ℝ) : ℝ → ℝ :=
  iccInv (firstIntegralFn n lam) (-firstIntegralBound n lam) (firstIntegralBound n lam)

theorem firstIntegralFn_zero {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    firstIntegralFn n lam 0 = lam := by
  simp [firstIntegralFn, zero_pow (by omega : n ≠ 0)]

theorem firstIntegralFn_mvt_bounds {n : ℕ} {lam x y : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyb : y ≤ firstIntegralBound n lam) :
    (n : ℝ) * lam / 2 * (y - x) ≤ firstIntegralFn n lam y - firstIntegralFn n lam x ∧
      firstIntegralFn n lam y - firstIntegralFn n lam x ≤ 2 * (n : ℝ) * lam * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hb_pos := firstIntegralBound_pos hn hlam
    have hsub : Set.Icc x y ⊆ Set.Icc (-firstIntegralBound n lam) (firstIntegralBound n lam) :=
      fun z hz ↦ ⟨by linarith [hz.1], hz.2.trans hyb⟩
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope (firstIntegralFn n lam) hlt
      ((continuousOn_firstIntegralFn hn hlam).mono hsub) fun z hz ↦
        (hasDerivAt_firstIntegralFn hn lam
          (by linarith [(firstIntegralFn_deriv_pos_on_Icc hn hlam
            (hsub (Set.Ioo_subset_Icc_self hz))).2])).differentiableAt.differentiableWithinAt
    obtain ⟨hnum, hden⟩ := firstIntegralFn_deriv_pos_on_Icc hn hlam
      (hsub (Set.Ioo_subset_Icc_self hc))
    have hc0 : 0 ≤ c := hx0.trans hc.1.le
    have hcb : c ≤ firstIntegralBound n lam := hc.2.le.trans hyb
    have hd := (hasDerivAt_firstIntegralFn hn lam (by linarith)).deriv
    have hpow_le_one : (1 - c) ^ (n + 1) ≤ 1 := pow_le_one₀ hden.le (by linarith)
    have hpow_ge_half : (1 : ℝ) / 2 ≤ (1 - c) ^ (n + 1) := by
      have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (-c) ≤ (1 + (-c)) ^ (n + 1) :=
        one_add_mul_le_pow (by linarith [firstIntegralBound_le_sixth hn lam]) (n + 1)
      have hmul : ((n : ℝ) + 1) * c ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hcb (by positivity)).trans
          (firstIntegralBound_mul_succ_le_half hn lam)
      push_cast at hbern
      have hrew : (1 + -c) ^ (n + 1) = (1 - c) ^ (n + 1) := by ring
      linarith
    have hnum_ge : lam / 2 ≤ lam - c ^ (n - 1) := by
      have habs1 : c ≤ 1 := hcb.trans ((firstIntegralBound_le_sixth hn lam).trans (by norm_num))
      have hn1_ne : n - 1 ≠ 0 := by omega
      linarith [(pow_le_of_le_one hc0 habs1 hn1_ne).trans (hcb.trans (min_le_right _ _))]
    have hc_pow_nonneg : 0 ≤ c ^ (n - 1) := pow_nonneg hc0 _
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hd_lo : (n : ℝ) * lam / 2 ≤ deriv (firstIntegralFn n lam) c := by
      rw [hd]
      calc
        (n : ℝ) * lam / 2 ≤ (n : ℝ) * (lam - c ^ (n - 1)) / 1 := by nlinarith
        _ ≤ (n : ℝ) * (lam - c ^ (n - 1)) / (1 - c) ^ (n + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le_one
    have hd_hi : deriv (firstIntegralFn n lam) c ≤ 2 * (n : ℝ) * lam := by
      rw [hd]
      calc
        (n : ℝ) * (lam - c ^ (n - 1)) / (1 - c) ^ (n + 1)
          ≤ (n : ℝ) * lam / (1 - c) ^ (n + 1) := by gcongr; linarith
        _ ≤ (n : ℝ) * lam / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow_ge_half
        _ = 2 * (n : ℝ) * lam := by ring
    have hdiff_val : firstIntegralFn n lam y - firstIntegralFn n lam x =
        deriv (firstIntegralFn n lam) c * (y - x) :=
      ((eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hEq).symm
    rw [hdiff_val]
    exact ⟨mul_le_mul_of_nonneg_right hd_lo (sub_nonneg.2 hlt.le),
      mul_le_mul_of_nonneg_right hd_hi (sub_nonneg.2 hlt.le)⟩

/-! ### Unperturbed and general ODE solution constructor -/

/-- Radius `δ > 0` of the slope interval `(-δ, δ)` on which the unperturbed autonomous ODE system
admits a smooth solution with strictly increasing time map. -/
def odeDelta (n : ℕ) (a lam : ℝ) : ℝ :=
  min (firstIntegralBound n lam / 16) (a / (4 * (a + 1)))

/-- Positivity of `odeDelta` for `2 ≤ n`, `0 < a`, and `0 < lam`. -/
theorem odeDelta_pos {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    0 < odeDelta n a lam := by
  have hb := firstIntegralBound_pos hn hlam
  exact lt_min (by positivity) (by positivity)

theorem odeDelta_le_div_sixteen (n : ℕ) (a lam : ℝ) :
    odeDelta n a lam ≤ firstIntegralBound n lam / 16 :=
  min_le_left _ _

theorem odeDelta_lt_quarter {n : ℕ} {a lam : ℝ} (ha : 0 < a) :
    odeDelta n a lam < 1 / 4 := by
  calc
    odeDelta n a lam ≤ a / (4 * (a + 1)) := min_le_right _ _
    _ < (a + 1) / (4 * (a + 1)) := by gcongr; linarith
    _ = 1 / 4 := by field_simp

/-- Radial contraction factor $\mathcal{A}(s)$ along the trajectory with initial value
$\mathcal{A}(0) = A_0$, inverted via the conserved first integral. -/
def genScriptA (n : ℕ) (lam A₀ s : ℝ) : ℝ :=
  firstIntegralInv n lam (firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n)

/-- Slope-parametrized radius trajectory $R(s) = a / ((1 - \mathcal{A}(s))\sqrt{1 + s^2})$ with
initial contraction factor $A_0$. -/
def genRadius (n : ℕ) (a lam A₀ s : ℝ) : ℝ :=
  a / ((1 - genScriptA n lam A₀ s) * √(1 + s ^ 2))

/-- Slope-parametrized time trajectory $t(s) = \int_0^s \mathrm{odeTimeRHS}(n, a, \lambda, \tau,
R(\tau))\,d\tau$ with initial contraction factor $A_0$. -/
def genTime (n : ℕ) (a lam A₀ s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, odeTimeRHS n a lam τ (genRadius n a lam A₀ τ)

theorem genScriptA_deriv_pos {n : ℕ} {lam A₀ s : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam) :
    0 < lam - genScriptA n lam A₀ s ^ (n - 1) ∧ 0 < 1 - genScriptA n lam A₀ s :=
  firstIntegralFn_deriv_pos_on_Icc hn hlam
    (iccInv_mem_Icc (by linarith [firstIntegralBound_pos hn hlam])
      (continuousOn_firstIntegralFn hn hlam) (strictMonoOn_firstIntegralFn hn hlam)
      (firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n))

theorem uIcc_subset_Ioo {u v x y : ℝ} (hx : x ∈ Set.Ioo u v) (hy : y ∈ Set.Ioo u v) :
    Set.uIcc x y ⊆ Set.Ioo u v := fun _ hz ↦ by
  rcases Set.mem_uIcc.1 hz with h | h
  · exact ⟨hx.1.trans_le h.1, h.2.trans_lt hy.2⟩
  · exact ⟨hy.1.trans_le h.1, h.2.trans_lt hx.2⟩

private theorem gen_target_bounds {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    firstIntegralFn n lam A₀ ≤ firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n ∧
      firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n ≤
        firstIntegralFn n lam (firstIntegralBound n lam / 2) := by
  set b := firstIntegralBound n lam
  have hb_pos : 0 < b := firstIntegralBound_pos hn hlam
  have hb6 : b ≤ 1 / 6 := firstIntegralBound_le_sixth hn lam
  have hnb : (n : ℝ) * b ≤ 1 / 2 := by linarith [firstIntegralBound_mul_succ_le_half hn lam]
  have hF0 : firstIntegralFn n lam 0 = lam := firstIntegralFn_zero hn lam
  have hFA0_ge : lam ≤ firstIntegralFn n lam A₀ :=
    hF0.symm.trans_le ((strictMonoOn_firstIntegralFn hn hlam).monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hA₀_lo)
  have hFA0_le : firstIntegralFn n lam A₀ ≤ 2 * lam := by
    have hmvt := (firstIntegralFn_mvt_bounds hn hlam le_rfl hA₀_lo (by linarith)).2
    have hA0_n : 2 * (n : ℝ) * A₀ ≤ 1 / 4 := by
      calc
        2 * (n : ℝ) * A₀ ≤ 2 * (n : ℝ) * (b / 4) := by gcongr
        _ = ((n : ℝ) * b) / 2 := by ring
        _ ≤ 1 / 4 := by linarith
    nlinarith
  have hW_ge : 1 ≤ (√(1 + s ^ 2)) ^ n := one_le_pow₀ (one_le_sqrt_one_add_sq s)
  have hs_le : |s| ≤ b / 8 := by linarith [odeDelta_le_div_sixteen n a lam]
  have hs2 : s ^ 2 ≤ b ^ 2 / 64 := by
    have h1 : |s| ^ 2 ≤ (b / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_le 2
    nlinarith [sq_abs s]
  have h2ns2_le_one : 2 * (n : ℝ) * s ^ 2 ≤ 1 := by
    calc
      2 * (n : ℝ) * s ^ 2 ≤ 2 * (n : ℝ) * (b ^ 2 / 64) := by gcongr
      _ = ((n : ℝ) * b) * (b / 32) := by ring
      _ ≤ (1 / 2) * (1 / 6 / 32) := mul_le_mul hnb (by linarith) (by positivity) (by positivity)
      _ ≤ 1 := by norm_num
  have h2ns2_le : 2 * (n : ℝ) * s ^ 2 ≤ (n : ℝ) * b / 16 := by
    calc
      2 * (n : ℝ) * s ^ 2 ≤ 2 * (n : ℝ) * (b ^ 2 / 64) := by gcongr
      _ = (n : ℝ) * b * (b / 32) := by ring
      _ ≤ (n : ℝ) * b * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (n : ℝ) * b / 16 := by ring
  have hW_le : (√(1 + s ^ 2)) ^ n ≤ 1 + (n : ℝ) * b / 16 := by
    have hsqrt_le : √(1 + s ^ 2) ≤ 1 + s ^ 2 :=
      (Real.sqrt_le_sqrt (by nlinarith : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 2)).trans
        (by rw [Real.sqrt_sq (by positivity)])
    exact (pow_le_pow_left₀ (by positivity) hsqrt_le n).trans
      ((pow_le_one_add_two_mul (sq_nonneg s) n h2ns2_le_one).trans (by linarith))
  have hgap : (n : ℝ) * lam * b / 8 ≤
      firstIntegralFn n lam (b / 2) - firstIntegralFn n lam (b / 4) := by
    have hmvt := (@firstIntegralFn_mvt_bounds n lam (b / 4) (b / 2) hn hlam
      (by positivity) (by linarith) (by linarith)).1
    linarith
  have hFA0_le_b4 : firstIntegralFn n lam A₀ ≤ firstIntegralFn n lam (b / 4) :=
    (strictMonoOn_firstIntegralFn hn hlam).monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hA₀_hi
  refine ⟨le_mul_of_one_le_right (by linarith) hW_ge, ?_⟩
  calc
    firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n
      ≤ firstIntegralFn n lam A₀ * (1 + (n : ℝ) * b / 16) :=
        mul_le_mul_of_nonneg_left hW_le (by linarith)
    _ = firstIntegralFn n lam A₀ + firstIntegralFn n lam A₀ * ((n : ℝ) * b / 16) := by ring
    _ ≤ firstIntegralFn n lam (b / 4) + (2 * lam) * ((n : ℝ) * b / 16) := by gcongr
    _ = firstIntegralFn n lam (b / 4) + (n : ℝ) * lam * b / 8 := by ring
    _ ≤ firstIntegralFn n lam (b / 2) := by linarith

private theorem gen_target_mem_Ioo {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n ∈
      Set.Ioo (firstIntegralFn n lam (-firstIntegralBound n lam))
        (firstIntegralFn n lam (firstIntegralBound n lam)) := by
  set b := firstIntegralBound n lam
  have hb_pos : 0 < b := firstIntegralBound_pos hn hlam
  have hmono := strictMonoOn_firstIntegralFn hn hlam
  obtain ⟨ht_lo, ht_hi⟩ := gen_target_bounds hn hlam hA₀_lo hA₀_hi hs
  exact ⟨(hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).trans_le ht_lo,
    ht_hi.trans_lt (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))⟩

theorem genScriptA_bounds {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    A₀ ≤ genScriptA n lam A₀ s ∧ genScriptA n lam A₀ s ≤ firstIntegralBound n lam / 2 := by
  set b := firstIntegralBound n lam
  have hb_pos : 0 < b := firstIntegralBound_pos hn hlam
  have huv : -b < b := by linarith
  have hcont := continuousOn_firstIntegralFn hn hlam
  have hmono := strictMonoOn_firstIntegralFn hn hlam
  obtain ⟨ht_lo, ht_hi⟩ := gen_target_bounds hn hlam hA₀_lo hA₀_hi hs
  have hy := Set.Ioo_subset_Icc_self (gen_target_mem_Ioo hn hlam hA₀_lo hA₀_hi hs)
  have hFb_lo : firstIntegralFn n lam (-b) ≤ firstIntegralFn n lam A₀ :=
    hmono.monotoneOn ⟨le_rfl, huv.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hFb_hi : firstIntegralFn n lam (b / 2) ≤ firstIntegralFn n lam b :=
    hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨huv.le, le_rfl⟩ (by linarith)
  have hinv_mono := (strictMonoOn_iccInv_Icc huv hcont hmono).monotoneOn
  have hA0_mem : firstIntegralFn n lam A₀ ∈
      Set.Icc (firstIntegralFn n lam (-b)) (firstIntegralFn n lam b) :=
    ⟨hFb_lo, ht_lo.trans hy.2⟩
  have hb2_mem : firstIntegralFn n lam (b / 2) ∈
      Set.Icc (firstIntegralFn n lam (-b)) (firstIntegralFn n lam b) :=
    ⟨hy.1.trans ht_hi, hFb_hi⟩
  have hinv_A0 : iccInv (firstIntegralFn n lam) (-b) b (firstIntegralFn n lam A₀) = A₀ :=
    iccInv_apply huv hcont hmono ⟨by linarith, by linarith⟩
  have hinv_b2 : iccInv (firstIntegralFn n lam) (-b) b (firstIntegralFn n lam (b / 2)) = b / 2 :=
    iccInv_apply huv hcont hmono ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · calc
      A₀ = iccInv (firstIntegralFn n lam) (-b) b (firstIntegralFn n lam A₀) := hinv_A0.symm
      _ ≤ genScriptA n lam A₀ s := hinv_mono hA0_mem hy ht_lo
  · calc
      genScriptA n lam A₀ s
        ≤ iccInv (firstIntegralFn n lam) (-b) b (firstIntegralFn n lam (b / 2)) :=
          hinv_mono hy hb2_mem ht_hi
      _ = b / 2 := hinv_b2

theorem firstIntegralFn_genScriptA {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    firstIntegralFn n lam (genScriptA n lam A₀ s) =
      firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n :=
  apply_iccInv (by linarith [firstIntegralBound_pos hn hlam])
    (continuousOn_firstIntegralFn hn hlam) (strictMonoOn_firstIntegralFn hn hlam)
    (Set.Ioo_subset_Icc_self (gen_target_mem_Ioo hn hlam hA₀_lo hA₀_hi hs))

theorem radialFactor_genRadius {n : ℕ} {a lam A₀ s : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    radialFactorOfRadius a s (genRadius n a lam A₀ s) = genScriptA n lam A₀ s := by
  have h1A := (genScriptA_deriv_pos (A₀ := A₀) (s := s) hn hlam).2.ne'
  have hsq := (sqrt_one_add_sq_pos s).ne'; have ha' := ha.ne'
  simp only [radialFactorOfRadius, genRadius]; field_simp; ring

theorem contDiffOn_genScriptA {n : ℕ} {a lam A₀ : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4) :
    ContDiffOn ℝ ∞ (genScriptA n lam A₀)
      (Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam)) := by
  set b := firstIntegralBound n lam
  have huv : -b < b := by linarith [firstIntegralBound_pos hn hlam]
  intro s hs
  have hs_abs : |s| ≤ 2 * odeDelta n a lam := abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩
  have hy := gen_target_mem_Ioo hn hlam hA₀_lo hA₀_hi hs_abs
  set A := genScriptA n lam A₀ s
  obtain ⟨hnum, hden⟩ : 0 < lam - A ^ (n - 1) ∧ 0 < 1 - A :=
    genScriptA_deriv_pos (A₀ := A₀) (s := s) hn hlam
  have hne1 : A ≠ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < (n : ℝ) * (lam - A ^ (n - 1)) / (1 - A) ^ (n + 1) := by positivity
  have hinv_cd : ContDiffAt ℝ ∞ (firstIntegralInv n lam)
      (firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n) :=
    contDiffAt_iccInv huv (continuousOn_firstIntegralFn hn hlam)
      (strictMonoOn_firstIntegralFn hn hlam) hy
      (hasDerivAt_firstIntegralFn hn lam hne1) hf'_pos.ne'
      (contDiffAt_firstIntegralFn n lam hne1)
  exact (hinv_cd.comp s
    (contDiffAt_const.mul ((contDiff_sqrt_one_add_sq.pow n).contDiffAt))).contDiffWithinAt

private theorem hasDerivAt_genScriptA {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    HasDerivAt (genScriptA n lam A₀)
      (s * (1 - genScriptA n lam A₀ s) * (lam - genScriptA n lam A₀ s ^ n) /
        ((1 + s ^ 2) * (lam - genScriptA n lam A₀ s ^ (n - 1)))) s := by
  set b := firstIntegralBound n lam
  have huv : -b < b := by linarith [firstIntegralBound_pos hn hlam]
  have hy := gen_target_mem_Ioo hn hlam hA₀_lo hA₀_hi hs
  set A := genScriptA n lam A₀ s
  obtain ⟨hnum, hden⟩ : 0 < lam - A ^ (n - 1) ∧ 0 < 1 - A :=
    genScriptA_deriv_pos (A₀ := A₀) (s := s) hn hlam
  have hne1 : A ≠ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < (n : ℝ) * (lam - A ^ (n - 1)) / (1 - A) ^ (n + 1) := by positivity
  have hinv_d : HasDerivAt (firstIntegralInv n lam)
      (((n : ℝ) * (lam - A ^ (n - 1)) / (1 - A) ^ (n + 1))⁻¹)
      (firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n) :=
    hasDerivAt_iccInv huv (continuousOn_firstIntegralFn hn hlam)
      (strictMonoOn_firstIntegralFn hn hlam) hy (hasDerivAt_firstIntegralFn hn lam hne1)
       hf'_pos.ne'
  have hW_d := (hasDerivAt_pow_sqrt_one_add_sq n s).const_mul (firstIntegralFn n lam A₀)
  have hFA := firstIntegralFn_genScriptA hn hlam hA₀_lo hA₀_hi hs
  have hcomp : HasDerivAt (genScriptA n lam A₀) _ s := hinv_d.comp s hW_d
  convert hcomp using 1
  have hy_eq : firstIntegralFn n lam A₀ * ((n : ℝ) * s / (1 + s ^ 2) * (√(1 + s ^ 2)) ^ n) =
      (n : ℝ) * s / (1 + s ^ 2) * ((lam - A ^ n) / (1 - A) ^ n) := by
    calc
      firstIntegralFn n lam A₀ * ((n : ℝ) * s / (1 + s ^ 2) * (√(1 + s ^ 2)) ^ n)
        = (n : ℝ) * s / (1 + s ^ 2) * (firstIntegralFn n lam A₀ * (√(1 + s ^ 2)) ^ n) := by ring
      _ = (n : ℝ) * s / (1 + s ^ 2) * ((lam - A ^ n) / (1 - A) ^ n) := by
        rw [← hFA, firstIntegralFn]
  rw [hy_eq, pow_succ]
  have h1A : 1 - A ≠ 0 := hden.ne'
  have hlamA : lam - A ^ (n - 1) ≠ 0 := hnum.ne'
  have hs2 := (one_add_sq_pos s).ne'; have hn_ne := hn_pos.ne'
  field_simp; ring

theorem hasDerivAt_genRadius {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    HasDerivAt (genRadius n a lam A₀) (s * odeTimeRHS n a lam s (genRadius n a lam A₀ s)) s := by
  obtain ⟨hnum, hden⟩ := genScriptA_deriv_pos (A₀ := A₀) (s := s) hn hlam
  have h1Ad := (hasDerivAt_genScriptA hn hlam hA₀_lo hA₀_hi hs).const_sub 1
  have hden_d := h1Ad.mul (hasDerivAt_sqrt_one_add_sq s)
  have hden_ne : (1 - genScriptA n lam A₀ s) * √(1 + s ^ 2) ≠ 0 :=
    mul_ne_zero hden.ne' (sqrt_one_add_sq_pos s).ne'
  have hR_raw := (hden_d.inv hden_ne).const_mul a
  have hR_fn : (fun x ↦ a * (((1 - genScriptA n lam A₀ x) * √(1 + x ^ 2))⁻¹)) =
      genRadius n a lam A₀ := by
    ext x; simp [genRadius, div_eq_mul_inv]
  have hR_d : HasDerivAt (genRadius n a lam A₀) _ s := hR_fn ▸ hR_raw
  convert hR_d using 1
  rw [odeTimeRHS_def, radialFactor_genRadius hn ha hlam,
    rpow_three_halves_eq (1 + s ^ 2) (one_add_sq_pos s).le]
  dsimp only [Pi.mul_apply]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set A := genScriptA (k + 1) lam A₀ s
  have hsq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (one_add_sq_pos s).le
  have h1A : 1 - A ≠ 0 := hden.ne'
  have hlamA : lam - A ^ k ≠ 0 := by simpa using hnum.ne'
  have hs2 := (one_add_sq_pos s).ne'; have hsqrt := (sqrt_one_add_sq_pos s).ne'
  rw [pow_succ]; field_simp; rw [hsq]; ring

theorem contDiffOn_genRadius {n : ℕ} {a lam A₀ : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4) :
    ContDiffOn ℝ ∞ (genRadius n a lam A₀)
      (Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam)) := by
  have hA := contDiffOn_genScriptA (a := a) hn hlam hA₀_lo hA₀_hi
  refine contDiffOn_const.div ((contDiffOn_const.sub hA).mul contDiff_sqrt_one_add_sq.contDiffOn)
    fun s _ ↦ mul_ne_zero (genScriptA_deriv_pos hn hlam).2.ne' (sqrt_one_add_sq_pos s).ne'

theorem contDiffOn_genRHS {n : ℕ} {a lam A₀ : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4) :
    ContDiffOn ℝ ∞ (fun s ↦ odeTimeRHS n a lam s (genRadius n a lam A₀ s))
      (Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam)) := by
  set U := Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam)
  have hA := contDiffOn_genScriptA (a := a) hn hlam hA₀_lo hA₀_hi
  have hrpow : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (1 + s ^ 2) ^ ((3 : ℝ) / 2)) U :=
    ((contDiffOn_const.add (contDiffOn_id.pow 2)).mul contDiff_sqrt_one_add_sq.contDiffOn).congr
      fun s _ ↦ rpow_three_halves_eq (1 + s ^ 2) (one_add_sq_pos s).le
  have hmain : ContDiffOn ℝ ∞
      (fun s ↦ a * genScriptA n lam A₀ s ^ (n - 1) /
        ((lam - genScriptA n lam A₀ s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))) U :=
    (contDiffOn_const.mul (hA.pow (n - 1))).div
      ((contDiffOn_const.sub (hA.pow (n - 1))).mul hrpow) fun s _ ↦
        mul_ne_zero (genScriptA_deriv_pos hn hlam).1.ne'
          (Real.rpow_pos_of_pos (one_add_sq_pos s) _).ne'
  exact hmain.congr fun s _ ↦ by rw [odeTimeRHS_def, radialFactor_genRadius hn ha hlam]

theorem hasDerivAt_genTime {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : s ∈ Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam)) :
    HasDerivAt (genTime n a lam A₀) (odeTimeRHS n a lam s (genRadius n a lam A₀ s)) s := by
  set U := Set.Ioo (-2 * odeDelta n a lam) (2 * odeDelta n a lam)
  have hδ := odeDelta_pos hn ha hlam
  have h0 : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  have hcont := (contDiffOn_genRHS hn ha hlam hA₀_lo hA₀_hi).continuousOn
  have hint : IntervalIntegrable (fun τ ↦ odeTimeRHS n a lam τ (genRadius n a lam A₀ τ))
      MeasureTheory.volume 0 s :=
    (hcont.mono (uIcc_subset_Ioo h0 hs)).intervalIntegrable
  have hnhds : U ∈ nhds s := isOpen_Ioo.mem_nhds hs
  exact intervalIntegral.integral_hasDerivAt_right hint
    ⟨U, hnhds, hcont.aestronglyMeasurable measurableSet_Ioo⟩ (hcont.continuousAt hnhds)

theorem isODESystemSolution_gen {n : ℕ} {a lam A₀ : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4) :
    IsODESystemSolution n a lam (a / (1 - A₀)) (odeDelta n a lam)
      (genTime n a lam A₀) (genRadius n a lam A₀) := by
  set δ := odeDelta n a lam
  have hδ := odeDelta_pos hn ha hlam
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-2 * δ) (2 * δ) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderiv_t : ∀ s ∈ Set.Ioo (-2 * δ) (2 * δ),
      HasDerivAt (genTime n a lam A₀) (odeTimeRHS n a lam s (genRadius n a lam A₀ s)) s :=
    fun s hs ↦ hasDerivAt_genTime hn ha hlam hA₀_lo hA₀_hi hs
  have hcd_t : ContDiffOn ℝ ∞ (genTime n a lam A₀) (Set.Ioo (-2 * δ) (2 * δ)) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun s hs ↦ (hderiv_t s hs).differentiableAt.differentiableWithinAt,
      (contDiffOn_genRHS hn ha hlam hA₀_lo hA₀_hi).congr fun s hs ↦ (hderiv_t s hs).deriv⟩
  refine
    { contDiffOn_t := hcd_t.mono hsub
      contDiffOn_R := (contDiffOn_genRadius hn hlam hA₀_lo hA₀_hi).mono hsub
      R_pos := fun s _ ↦
        div_pos ha (mul_pos (genScriptA_deriv_pos hn hlam).2 (sqrt_one_add_sq_pos s))
      denom_ne_zero := fun s _ ↦ by
        rw [radialFactor_genRadius hn ha hlam]
        exact (by linarith [(genScriptA_deriv_pos (A₀ := A₀) (s := s) hn hlam).1] : _ < lam).ne
      t_zero := by simp [genTime]
      R_zero := ?_
      hasDerivAt_t := fun s hs ↦ hderiv_t s (hsub hs)
      hasDerivAt_R := fun s hs ↦ hasDerivAt_genRadius hn ha hlam hA₀_lo hA₀_hi
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) }
  set b := firstIntegralBound n lam
  have hb_pos : 0 < b := firstIntegralBound_pos hn hlam
  have hA0_mem : A₀ ∈ Set.Icc (-b) b := ⟨by linarith, by linarith⟩
  have hA0_eq : genScriptA n lam A₀ 0 = A₀ := by
    simpa [genScriptA, firstIntegralInv] using
      iccInv_apply (by linarith : -b < b) (continuousOn_firstIntegralFn hn hlam)
        (strictMonoOn_firstIntegralFn hn hlam) hA0_mem
  simp [genRadius, hA0_eq]

private theorem firstIntegralFn_inj_on_domain {n : ℕ} {lam u v : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam)
    (hu1 : u < 1) (hv1 : v < 1) (hul : u ^ (n - 1) < lam) (hvl : v ^ (n - 1) < lam)
    (heq : firstIntegralFn n lam u = firstIntegralFn n lam v) : u = v := by
  suffices ∀ x y, x ≤ y → x < 1 → y < 1 → x ^ (n - 1) < lam → y ^ (n - 1) < lam →
      firstIntegralFn n lam x = firstIntegralFn n lam y → x = y by
    rcases le_total u v with huv | hvu
    · exact this u v huv hu1 hv1 hul hvl heq
    · exact (this v u hvu hv1 hu1 hvl hul heq.symm).symm
  intro x y hxy hx1 hy1 hxl hyl hFxy
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hxy hne
  have hdom : ∀ z ∈ Set.Icc x y, z < 1 ∧ z ^ (n - 1) < lam := by
    intro z hz
    refine ⟨hz.2.trans_lt hy1, ?_⟩
    rcases le_or_gt 0 z with hz0 | hz0
    · exact (pow_le_pow_left₀ hz0 hz.2 (n - 1)).trans_lt hyl
    · rcases Nat.even_or_odd (n - 1) with heven | hodd
      · calc
          z ^ (n - 1) = (-z) ^ (n - 1) := (heven.neg_pow z).symm
          _ ≤ (-x) ^ (n - 1) := pow_le_pow_left₀ (by linarith) (by linarith [hz.1]) (n - 1)
          _ = x ^ (n - 1) := heven.neg_pow x
          _ < lam := hxl
      · exact (Odd.pow_neg hodd hz0).trans hlam
  have hcont : ContinuousOn (firstIntegralFn n lam) (Set.Icc x y) := fun z hz ↦
    (contDiffAt_firstIntegralFn n lam (hdom z hz).1.ne).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (firstIntegralFn n lam) (Set.Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y) hcont
    intro z hz
    have hz' := hdom z (Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hz))
    rw [(hasDerivAt_firstIntegralFn hn lam hz'.1.ne).deriv]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1z := sub_pos.2 hz'.1; have hlz := sub_pos.2 hz'.2
    positivity
  exact (hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).ne hFxy

theorem eqOn_gen_of_isODESystemSolution {n : ℕ} {a lam A₀ δ' : ℝ} {t₁ R₁ : ℝ → ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀)
    (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4) (hδ' : 0 < δ')
    (hsol : IsODESystemSolution n a lam (a / (1 - A₀)) δ' t₁ R₁) :
    Set.EqOn t₁ (genTime n a lam A₀) (Set.Ioo (-min δ' (odeDelta n a lam))
        (min δ' (odeDelta n a lam))) ∧
      Set.EqOn R₁ (genRadius n a lam A₀) (Set.Ioo (-min δ' (odeDelta n a lam))
        (min δ' (odeDelta n a lam))) := by
  set δm := min δ' (odeDelta n a lam)
  have hδ := odeDelta_pos hn ha hlam
  have hδm : 0 < δm := lt_min hδ' hδ
  set I := Set.Ioo (-δm) δm
  have hI_sub1 : I ⊆ Set.Ioo (-δ') δ' :=
    fun s hs ↦ ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hI_sub2 : I ⊆ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam) :=
    fun s hs ↦ ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  set A₁ : ℝ → ℝ := fun s ↦ radialFactorOfRadius a s (R₁ s)
  have hA₁_lt_one : ∀ s ∈ I, A₁ s < 1 := fun s hs ↦ by
    have hpos := div_pos ha (mul_pos (hsol.R_pos s (hI_sub1 hs)) (sqrt_one_add_sq_pos s))
    simp only [A₁, radialFactorOfRadius]; linarith
  have hA₁_zero : A₁ 0 = A₀ := by
    have hb6 := firstIntegralBound_le_sixth hn lam
    have h1A0 : 1 - A₀ ≠ 0 := by linarith
    have ha_ne : a ≠ 0 := ha.ne'
    simp only [A₁, radialFactorOfRadius, hsol.R_zero, sq, mul_zero, add_zero, Real.sqrt_one,
      mul_one]
    field_simp; ring
  have hA₁_cont : ContinuousOn A₁ I := fun s hs ↦
    continuousWithinAt_const.sub (continuousWithinAt_const.div
      (((hsol.hasDerivAt_R s (hI_sub1 hs)).continuousAt.continuousWithinAt).mul
        contDiff_sqrt_one_add_sq.continuous.continuousAt.continuousWithinAt)
      (mul_ne_zero (hsol.R_pos s (hI_sub1 hs)).ne' (sqrt_one_add_sq_pos s).ne'))
  have hA₁_pow_lt : ∀ s ∈ I, A₁ s ^ (n - 1) < lam := by
    intro s hs
    by_contra hge
    push Not at hge
    have hb_pos := firstIntegralBound_pos hn hlam
    have h0_lt : A₁ 0 ^ (n - 1) < lam := by
      rw [hA₁_zero]
      have hmem : A₀ ∈ Set.Icc (-firstIntegralBound n lam) (firstIntegralBound n lam) :=
        ⟨by linarith, by linarith⟩
      linarith [(firstIntegralFn_deriv_pos_on_Icc hn hlam hmem).1]
    have huIcc := uIcc_subset_Ioo h0I hs
    obtain ⟨c, hc, hceq⟩ := intermediate_value_uIcc
      ((hA₁_cont.pow (n - 1)).mono huIcc) (Set.mem_uIcc.2 (Or.inl ⟨h0_lt.le, hge⟩))
    exact hsol.denom_ne_zero c (hI_sub1 (huIcc hc)) hceq
  have hQ_deriv : ∀ s ∈ I,
      HasDerivAt (fun τ ↦ firstIntegralFn n lam (A₁ τ) / (√(1 + τ ^ 2)) ^ n) 0 s := by
    intro s hs
    have hR := hsol.R_pos s (hI_sub1 hs)
    have hden_d := (hsol.hasDerivAt_R s (hI_sub1 hs)).mul (hasDerivAt_sqrt_one_add_sq s)
    have hden_ne : R₁ s * √(1 + s ^ 2) ≠ 0 := mul_ne_zero hR.ne' (sqrt_one_add_sq_pos s).ne'
    have hA₁_d : HasDerivAt A₁
        (s * (1 - A₁ s) * (lam - A₁ s ^ n) / ((1 + s ^ 2) * (lam - A₁ s ^ (n - 1)))) s := by
      have hd_raw := ((hden_d.inv hden_ne).const_mul a).const_sub 1
      have hd_fn : (fun x ↦ 1 - a * ((R₁ x * √(1 + x ^ 2))⁻¹)) = A₁ := by
        ext x; simp [A₁, radialFactorOfRadius, div_eq_mul_inv]
      have hd1 : HasDerivAt A₁ _ s := hd_fn ▸ hd_raw
      convert hd1 using 1
      have h1A_eq : a / (R₁ s * √(1 + s ^ 2)) = 1 - A₁ s := by simp [A₁, radialFactorOfRadius]
      have h1A : 1 - A₁ s ≠ 0 := sub_ne_zero.2 (hA₁_lt_one s hs).ne'
      have hsqrt := (sqrt_one_add_sq_pos s).ne'; have hRne := hR.ne'; have ha_ne := ha.ne'
      have hR_eq : R₁ s = a / ((1 - A₁ s) * √(1 + s ^ 2)) := by rw [← h1A_eq]; field_simp
      rw [odeTimeRHS_def, show radialFactorOfRadius a s (R₁ s) = A₁ s from rfl,
        rpow_three_halves_eq (1 + s ^ 2) (one_add_sq_pos s).le]
      dsimp only [Pi.mul_apply]
      rw [hR_eq]
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk' : n - 1 = k := by omega
      rw [hk', hk, pow_succ]
      have hsq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (one_add_sq_pos s).le
      have hlamA : lam - A₁ s ^ k ≠ 0 := sub_ne_zero.2 (by simpa [hk'] using (hA₁_pow_lt s hs).ne')
      have hs2 := (one_add_sq_pos s).ne'
      field_simp; rw [hsq]; ring
    have hFA₁_d := (hasDerivAt_firstIntegralFn hn lam (hA₁_lt_one s hs).ne).comp s hA₁_d
    have hW_d := hasDerivAt_pow_sqrt_one_add_sq n s
    have hW_ne : (√(1 + s ^ 2)) ^ n ≠ 0 := pow_ne_zero n (sqrt_one_add_sq_pos s).ne'
    have hQ_raw := hFA₁_d.div hW_d hW_ne
    have hQ_fn : ((firstIntegralFn n lam ∘ A₁) / fun τ ↦ (√(1 + τ ^ 2)) ^ n) =
        fun τ ↦ firstIntegralFn n lam (A₁ τ) / (√(1 + τ ^ 2)) ^ n := rfl
    have hQ_step : HasDerivAt (fun τ ↦ firstIntegralFn n lam (A₁ τ) / (√(1 + τ ^ 2)) ^ n) _ s :=
      hQ_fn ▸ hQ_raw
    convert hQ_step using 1
    dsimp only [Function.comp_apply, firstIntegralFn]
    have h1A : 1 - A₁ s ≠ 0 := sub_ne_zero.2 (hA₁_lt_one s hs).ne'
    have hlamA : lam - A₁ s ^ (n - 1) ≠ 0 := sub_ne_zero.2 (hA₁_pow_lt s hs).ne'
    have hs2 := (one_add_sq_pos s).ne'
    rw [pow_succ]; field_simp; ring
  have hR_eq : Set.EqOn R₁ (genRadius n a lam A₀) I := by
    intro s hs
    have hs2 := hI_sub2 hs
    have hs_abs : |s| ≤ 2 * odeDelta n a lam := abs_le.2 ⟨by linarith [hs2.1], by linarith [hs2.2]⟩
    have hW_ne : (√(1 + s ^ 2)) ^ n ≠ 0 := pow_ne_zero n (sqrt_one_add_sq_pos s).ne'
    have hQ_eq := eq_of_hasDerivAt_zero_Ioo hQ_deriv hs
    have hQ0 : firstIntegralFn n lam (A₁ 0) / (√(1 + (0 : ℝ) ^ 2)) ^ n =
        firstIntegralFn n lam A₀ := by simp [hA₁_zero]
    rw [hQ0] at hQ_eq
    have hF_eq : firstIntegralFn n lam (A₁ s) = firstIntegralFn n lam (genScriptA n lam A₀ s) := by
      rw [firstIntegralFn_genScriptA hn hlam hA₀_lo hA₀_hi hs_abs, ← hQ_eq,
        div_mul_cancel₀ _ hW_ne]
    obtain ⟨hnum, hden⟩ := genScriptA_deriv_pos (A₀ := A₀) (s := s) hn hlam
    have hA_eq : A₁ s = genScriptA n lam A₀ s :=
      firstIntegralFn_inj_on_domain hn hlam (hA₁_lt_one s hs) (by linarith)
        (hA₁_pow_lt s hs) (by linarith) hF_eq
    have h1A_eq : 1 - A₁ s = a / (R₁ s * √(1 + s ^ 2)) := by simp [A₁, radialFactorOfRadius]
    have hsq := (sqrt_one_add_sq_pos s).ne'; have h1A_ne := hden.ne'
    have hR_ne := (hsol.R_pos s (hI_sub1 hs)).ne'
    rw [hA_eq] at h1A_eq
    simp only [genRadius]; field_simp at h1A_eq ⊢; linarith
  have ht_eq : Set.EqOn t₁ (genTime n a lam A₀) I := by
    intro s hs
    have hdiff_d : ∀ τ ∈ I, HasDerivAt (t₁ - genTime n a lam A₀) 0 τ := by
      intro τ hτ
      have hτ2 := hI_sub2 hτ
      have hd1 := hsol.hasDerivAt_t τ (hI_sub1 hτ)
      rw [hR_eq hτ] at hd1
      have hd2 := hasDerivAt_genTime (s := τ) hn ha hlam hA₀_lo hA₀_hi
        ⟨by linarith [hτ2.1], by linarith [hτ2.2]⟩
      simpa using hd1.sub hd2
    have heq := eq_of_hasDerivAt_zero_Ioo hdiff_d hs
    have h0_eq : (t₁ - genTime n a lam A₀) 0 = 0 := by simp [hsol.t_zero, genTime]
    rw [h0_eq, Pi.sub_apply, sub_eq_zero] at heq
    exact heq
  exact ⟨ht_eq, hR_eq⟩

/-! ### Unperturbed singular ODE system (`r₀ = a`) and asymptotics -/

/-- Canonical time solution `t(s)` of the unperturbed autonomous ODE system with `t(0) = 0` and
`R(0) = a`. -/
def odeTime (n : ℕ) (a lam : ℝ) : ℝ → ℝ :=
  genTime n a lam 0

theorem odeTime_def (n : ℕ) (a lam : ℝ) : odeTime n a lam = genTime n a lam 0 := by rfl

/-- Canonical radius solution `R(s)` of the unperturbed autonomous ODE system with `t(0) = 0` and
`R(0) = a`. -/
def odeRadius (n : ℕ) (a lam : ℝ) : ℝ → ℝ :=
  genRadius n a lam 0

theorem odeRadius_def (n : ℕ) (a lam : ℝ) : odeRadius n a lam = genRadius n a lam 0 := by rfl

/-- Radial contraction factor `𝒜(s) = 1 - a / (R(s) * √(1 + s^2))` along the canonical unperturbed
ODE solution. -/
def odeScriptA (n : ℕ) (a lam : ℝ) (s : ℝ) : ℝ :=
  radialFactorOfRadius a s (odeRadius n a lam s)

theorem odeScriptA_def (n : ℕ) (a lam s : ℝ) :
    odeScriptA n a lam s = radialFactorOfRadius a s (odeRadius n a lam s) := by rfl

theorem genRadius_def (n : ℕ) (a lam A₀ s : ℝ) :
    genRadius n a lam A₀ s = a / ((1 - genScriptA n lam A₀ s) * √(1 + s ^ 2)) := by rfl

theorem genTime_zero (n : ℕ) (a lam A₀ : ℝ) : genTime n a lam A₀ 0 = 0 := by simp [genTime]

/-- The canonical pair `(odeTime n a lam, odeRadius n a lam)` solves the unperturbed autonomous ODE
system on `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem isODESystemSolution_odeTime_odeRadius {n : ℕ} {a lam : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    IsODESystemSolution n a lam a (odeDelta n a lam) (odeTime n a lam) (odeRadius n a lam) := by
  have hb := firstIntegralBound_pos hn hlam
  simpa [odeTime, odeRadius] using isODESystemSolution_gen hn ha hlam le_rfl (by positivity)

/-- Uniqueness of solutions to the unperturbed autonomous ODE system on the common interval of
definition. -/
theorem eqOn_of_isODESystemSolution {n : ℕ} {a lam δ' : ℝ} {t₁ R₁ : ℝ → ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) (hδ' : 0 < δ')
    (hsol : IsODESystemSolution n a lam a δ' t₁ R₁) :
    Set.EqOn t₁ (odeTime n a lam)
        (Set.Ioo (-min δ' (odeDelta n a lam)) (min δ' (odeDelta n a lam))) ∧
      Set.EqOn R₁ (odeRadius n a lam)
        (Set.Ioo (-min δ' (odeDelta n a lam)) (min δ' (odeDelta n a lam))) := by
  have hb := firstIntegralBound_pos hn hlam
  simpa [odeTime, odeRadius] using
    eqOn_gen_of_isODESystemSolution hn ha hlam le_rfl (by positivity) hδ' (by simpa using hsol)

/-- Existence and uniqueness for the unperturbed autonomous ODE system with `t(0) = 0` and
`R(0) = a`. -/
theorem exists_unique_isODESystemSolution {n : ℕ} {a lam : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    IsODESystemSolution n a lam a (odeDelta n a lam) (odeTime n a lam) (odeRadius n a lam) ∧
      ∀ ⦃δ' : ℝ⦄, 0 < δ' → ∀ ⦃t₁ R₁ : ℝ → ℝ⦄,
        IsODESystemSolution n a lam a δ' t₁ R₁ →
        Set.EqOn t₁ (odeTime n a lam)
            (Set.Ioo (-min δ' (odeDelta n a lam)) (min δ' (odeDelta n a lam))) ∧
          Set.EqOn R₁ (odeRadius n a lam)
            (Set.Ioo (-min δ' (odeDelta n a lam)) (min δ' (odeDelta n a lam))) :=
  ⟨isODESystemSolution_odeTime_odeRadius hn ha hlam,
    fun _ hδ' _ _ hsol ↦ eqOn_of_isODESystemSolution hn ha hlam hδ' hsol⟩

theorem odeScriptA_eq_genScriptA {n : ℕ} {a lam s : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    odeScriptA n a lam s = genScriptA n lam 0 s :=
  radialFactor_genRadius hn ha hlam

/-- At the origin `s = 0`, the unperturbed radial contraction factor vanishes. -/
theorem odeScriptA_zero {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    odeScriptA n a lam 0 = 0 := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  simp [odeScriptA, radialFactorOfRadius, hsol.R_zero, ha.ne']

/-- Nonnegativity of `odeScriptA` across `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem odeScriptA_nonneg {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) :
    0 ≤ odeScriptA n a lam s := by
  have hδ := odeDelta_pos hn ha hlam
  have hb := firstIntegralBound_pos hn hlam
  have hs_abs : |s| ≤ 2 * odeDelta n a lam := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [odeScriptA_eq_genScriptA hn ha hlam]
  exact (genScriptA_bounds (a := a) hn hlam le_rfl (by positivity) hs_abs).1

/-- Strict positivity of `odeScriptA` at every nonzero slope in
`(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem odeScriptA_pos_of_ne_zero {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) (hne : s ≠ 0) :
    0 < odeScriptA n a lam s := by
  set b := firstIntegralBound n lam
  have hb_pos : 0 < b := firstIntegralBound_pos hn hlam
  have hδ := odeDelta_pos hn ha hlam
  have huv : -b < b := by linarith
  have hcont := continuousOn_firstIntegralFn hn hlam
  have hmono := strictMonoOn_firstIntegralFn hn hlam
  have hs_abs : |s| ≤ 2 * odeDelta n a lam := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [odeScriptA_eq_genScriptA hn ha hlam, genScriptA]
  have hy := Set.Ioo_subset_Icc_self (gen_target_mem_Ioo hn hlam le_rfl (by positivity) hs_abs)
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hne
  have hW_gt : 1 < (√(1 + s ^ 2)) ^ n := by
    have h1lt : 1 < √(1 + s ^ 2) := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 < 1 + s ^ 2)
    exact one_lt_pow₀ h1lt (by omega)
  have hy_gt : firstIntegralFn n lam 0 < firstIntegralFn n lam 0 * (√(1 + s ^ 2)) ^ n := by
    rw [firstIntegralFn_zero hn lam]; exact lt_mul_of_one_lt_right hlam hW_gt
  have hF0_mem : firstIntegralFn n lam 0 ∈
      Set.Icc (firstIntegralFn n lam (-b)) (firstIntegralFn n lam b) :=
    ⟨hmono.monotoneOn ⟨le_rfl, huv.le⟩ ⟨by linarith, by linarith⟩ (by linarith),
      hy_gt.le.trans hy.2⟩
  have h0_eq : firstIntegralInv n lam (firstIntegralFn n lam 0) = 0 :=
    iccInv_apply huv hcont hmono ⟨by linarith, by linarith⟩
  calc
    0 = firstIntegralInv n lam (firstIntegralFn n lam 0) := h0_eq.symm
    _ < firstIntegralInv n lam (firstIntegralFn n lam 0 * (√(1 + s ^ 2)) ^ n) :=
      strictMonoOn_iccInv_Icc huv hcont hmono hF0_mem hy hy_gt

/-- Upper bound `odeScriptA n a lam s < 1` on `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem odeScriptA_lt_one {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) :
    odeScriptA n a lam s < 1 := by
  have hδ := odeDelta_pos hn ha hlam
  have hb := firstIntegralBound_pos hn hlam
  have hs_abs : |s| ≤ 2 * odeDelta n a lam := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [odeScriptA_eq_genScriptA hn ha hlam]
  have hhi := (genScriptA_bounds (a := a) hn hlam le_rfl (by positivity) hs_abs).2
  linarith [firstIntegralBound_le_sixth hn lam]

/-- Quadratic Taylor asymptotic `𝒜(s) = s^2 / 2 + o(s^2)` as `s → 0`. -/
theorem odeScriptA_isLittleO_sq {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    (fun s ↦ odeScriptA n a lam s - s ^ 2 / 2) =o[nhds 0] (fun s ↦ s ^ 2) := by
  set b := firstIntegralBound n lam
  have hb_pos : 0 < b := firstIntegralBound_pos hn hlam
  have huv : -b < b := by linarith
  have hcont := continuousOn_firstIntegralFn hn hlam
  have hmono := strictMonoOn_firstIntegralFn hn hlam
  set φ : ℝ → ℝ := fun u ↦ firstIntegralInv n lam (lam * (√(1 + u)) ^ n)
  have hF0 : firstIntegralFn n lam 0 = lam := firstIntegralFn_zero hn lam
  have hy0 : lam ∈ Set.Ioo (firstIntegralFn n lam (-b)) (firstIntegralFn n lam b) :=
    ⟨(hmono ⟨le_rfl, huv.le⟩ ⟨by linarith, by linarith⟩ (by linarith)).trans_eq hF0,
      hF0.symm.trans_lt (hmono ⟨by linarith, by linarith⟩ ⟨huv.le, le_rfl⟩ (by linarith))⟩
  have h0_inv : iccInv (firstIntegralFn n lam) (-b) b lam = 0 := by
    have := iccInv_apply huv hcont hmono (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (-b) b)
    rwa [hF0] at this
  have hφ0 : φ 0 = 0 := by simpa [φ, firstIntegralInv] using h0_inv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hF'_0 : HasDerivAt (firstIntegralFn n lam) ((n : ℝ) * lam) 0 := by
    convert hasDerivAt_firstIntegralFn hn lam (by norm_num : (0 : ℝ) ≠ 1) using 1
    simp [zero_pow (by omega : n - 1 ≠ 0)]
  have hinv_d : HasDerivAt (firstIntegralInv n lam) (((n : ℝ) * lam)⁻¹)
      (lam * (√(1 + (0 : ℝ))) ^ n) := by
    have hval : lam * (√(1 + (0 : ℝ))) ^ n = lam := by simp
    rw [hval]
    refine hasDerivAt_iccInv huv hcont hmono hy0 ?_ (by positivity)
    rwa [h0_inv]
  have hinner_d : HasDerivAt (fun u : ℝ ↦ lam * (√(1 + u)) ^ n) (lam * ((n : ℝ) / 2)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ √(1 + u)) (1 / 2) 0 := by
      convert h1.sqrt (by norm_num) using 1; norm_num
    have h3 : HasDerivAt (fun u : ℝ ↦ (√(1 + u)) ^ n) ((n : ℝ) / 2) 0 := by
      convert h2.pow n using 1; simp; ring
    exact h3.const_mul lam
  have hφ_d : HasDerivAt φ (1 / 2) 0 := by
    have hcomp : HasDerivAt φ _ 0 := hinv_d.comp (0 : ℝ) hinner_d
    convert hcomp using 1
    have hn_ne := hn_pos.ne'; have hlam_ne := hlam.ne'
    field_simp
  have ho_u : (fun u ↦ φ u - u / 2) =o[nhds 0] (fun u ↦ u) := by
    simpa [hφ0, div_eq_inv_mul, mul_comm] using hφ_d.isLittleO
  have ho_s : (fun s ↦ φ (s ^ 2) - s ^ 2 / 2) =o[nhds 0] (fun s ↦ s ^ 2) :=
    ho_u.comp_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
  refine ho_s.congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun s ↦ by
    dsimp only
    rw [odeScriptA_eq_genScriptA hn ha hlam, genScriptA, hF0]

/-- `radialFactorOfRadius a s r = 0` iff `r * √(1 + s^2) = a` (when `r ≠ 0`). -/
theorem radialFactorOfRadius_eq_zero_iff {a s r : ℝ} (hr : r ≠ 0) :
    radialFactorOfRadius a s r = 0 ↔ r * √(1 + s ^ 2) = a := by
  have hsq : √(1 + s ^ 2) ≠ 0 := (sqrt_one_add_sq_pos s).ne'
  rw [radialFactorOfRadius_def, sub_eq_zero, eq_comm, div_eq_iff (mul_ne_zero hr hsq), one_mul,
    eq_comm]

/-- Value of `genScriptA n lam A₀ 0` when `0 ≤ A₀ ≤ firstIntegralBound n lam / 4`. -/
theorem genScriptA_zero {n : ℕ} {lam A₀ : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam)
    (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4) :
    genScriptA n lam A₀ 0 = A₀ := by
  have hb := firstIntegralBound_pos hn hlam
  have hmem : A₀ ∈ Set.Icc (-firstIntegralBound n lam) (firstIntegralBound n lam) :=
    ⟨by linarith, by linarith⟩
  simpa [genScriptA, firstIntegralInv] using
    iccInv_apply (by linarith : -firstIntegralBound n lam < _)
      (continuousOn_firstIntegralFn hn hlam) (strictMonoOn_firstIntegralFn hn hlam) hmem

/-- Derivative formula for `genScriptA` when `|s| ≤ 2 * odeDelta n a lam`. -/
theorem hasDerivAt_genScriptA_public {n : ℕ} {a lam A₀ s : ℝ} (hn : 2 ≤ n)
    (hlam : 0 < lam) (hA₀_lo : 0 ≤ A₀) (hA₀_hi : A₀ ≤ firstIntegralBound n lam / 4)
    (hs : |s| ≤ 2 * odeDelta n a lam) :
    HasDerivAt (genScriptA n lam A₀)
      (s * (1 - genScriptA n lam A₀ s) * (lam - genScriptA n lam A₀ s ^ n) /
        ((1 + s ^ 2) * (lam - genScriptA n lam A₀ s ^ (n - 1)))) s :=
  hasDerivAt_genScriptA hn hlam hA₀_lo hA₀_hi hs

/-- Nonnegativity of `odeTime`'s derivative across `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem odeTime_deriv_nonneg {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) :
    0 ≤ deriv (odeTime n a lam) s := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  rw [(hsol.hasDerivAt_t s hs).deriv, odeTimeRHS_def]
  change 0 ≤ a * odeScriptA n a lam s ^ (n - 1) /
    ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))
  have hA0 := odeScriptA_nonneg hn ha hlam hs
  have hA_den : 0 < lam - odeScriptA n a lam s ^ (n - 1) := by
    rw [odeScriptA_eq_genScriptA hn ha hlam]
    exact (genScriptA_deriv_pos hn hlam).1
  have hsq : 0 < (1 + s ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (one_add_sq_pos s) _
  positivity

/-- Strict positivity of `odeTime`'s derivative at nonzero slopes in
`(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem odeTime_deriv_pos_of_ne_zero {n : ℕ} {a lam s : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hs : s ∈ Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) (hne : s ≠ 0) :
    0 < deriv (odeTime n a lam) s := by
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  rw [(hsol.hasDerivAt_t s hs).deriv, odeTimeRHS_def]
  change 0 < a * odeScriptA n a lam s ^ (n - 1) /
    ((lam - odeScriptA n a lam s ^ (n - 1)) * (1 + s ^ 2) ^ ((3 : ℝ) / 2))
  have hA_pos := odeScriptA_pos_of_ne_zero hn ha hlam hs hne
  have hA_den : 0 < lam - odeScriptA n a lam s ^ (n - 1) := by
    rw [odeScriptA_eq_genScriptA hn ha hlam]
    exact (genScriptA_deriv_pos hn hlam).1
  have hsq : 0 < (1 + s ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (one_add_sq_pos s) _
  positivity

/-- Strict monotonicity of `odeTime` on `(-odeDelta n a lam, odeDelta n a lam)`. -/
theorem strictMonoOn_odeTime {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    StrictMonoOn (odeTime n a lam) (Set.Ioo (-odeDelta n a lam) (odeDelta n a lam)) := by
  set δ := odeDelta n a lam
  have hδ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hpos_left : StrictMonoOn (odeTime n a lam) (Set.Ioc (-δ) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc (-δ) 0)
    · exact hsol.contDiffOn_t.continuousOn.mono fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    · intro s hs
      rw [interior_Ioc] at hs
      exact odeTime_deriv_pos_of_ne_zero hn ha hlam ⟨hs.1, hs.2.trans hδ⟩ hs.2.ne
  have hpos_right : StrictMonoOn (odeTime n a lam) (Set.Ico 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 δ)
    · exact hsol.contDiffOn_t.continuousOn.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    · intro s hs
      rw [interior_Ico] at hs
      exact odeTime_deriv_pos_of_ne_zero hn ha hlam ⟨(neg_lt_zero.2 hδ).trans hs.1, hs.2⟩ hs.1.ne'
  intro x hx y hy hxy
  rcases le_or_gt x 0 with hx0 | hx0 <;> rcases le_or_gt y 0 with hy0 | hy0
  · exact hpos_left ⟨hx.1, hx0⟩ ⟨hy.1, hy0⟩ hxy
  · have h1 : odeTime n a lam x ≤ odeTime n a lam 0 :=
      hpos_left.monotoneOn ⟨hx.1, hx0⟩ ⟨neg_lt_zero.2 hδ, le_rfl⟩ hx0
    have h2 : odeTime n a lam 0 < odeTime n a lam y :=
      hpos_right ⟨le_rfl, hδ⟩ ⟨hy0.le, hy.2⟩ hy0
    exact h1.trans_lt h2
  · linarith
  · exact hpos_right ⟨hx0.le, hx.2⟩ ⟨hy0.le, hy.2⟩ hxy

end Papers.arxiv_2607_26970
