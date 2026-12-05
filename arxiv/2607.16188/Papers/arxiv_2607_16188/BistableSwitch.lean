module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Numerical Methods and the 2D Bistable Biochemical Switch Validation Model

Formalization of Appendix B (implicit Euler fixed-point contraction and discretized Bolza
objective) and Appendix C (2D mutual-inhibition bistable switch and joint verification of
Assumptions 1–4) of Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near
criticality"* (`arXiv:2607.16188`), under standard Lean axioms.

## Source correspondence

- `appendix.tex` Appendix B (lines 170–201): Eqs. (178)–(182) (`implicitEulerStepMap`,
  `contractingWith_implicitEulerStepMap`, `implicitEulerFixedPoint`,
  `implicitEulerIterate_norm_sub_le`, `implicitEulerIterate_five_norm_sub_le`), Eq. (187)
  (`discreteBolzaObjective`, `discreteBolzaObjective_nonneg`, `discreteBolzaObjective_eq_zero_iff`),
  and regime penalty scalings (`discreteBolzaObjective_regime_scalings`).
- `appendix.tex` Appendix C (lines 204–220): Eqs. (209)–(216) (`bistableSwitchPhys`, `switchXc`,
  `switchIc`, `bistableSwitchVecField`, `switchSymBranch`, `switchVc`, `switchVs`, `switchSwap`,
  `isCriticalJacobian_bistableSwitchVecField`, `criticalControlCoupling_bistableSwitchVecField`,
  `centerManifoldMu_bistableSwitchVecField`, `centerManifoldNu_bistableSwitchVecField`,
  `isPitchforkDegeneracy_bistableSwitchVecField`, `bistableSwitch_assumptions_joint`).

## Formalization notes

None.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

public section

/-! ### Part 1: Appendix B — Implicit Euler Contraction and Discretized Bolza Cost -/

section ImplicitEuler
variable {n m : ℕ}

section StepMap
variable (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (eps dt : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) (u_k : EuclideanSpace ℝ (Fin m))
/-- Fixed-point iteration map `y ↦ x_k + dt • r y u_k eps` for the implicit Euler step. -/
noncomputable def implicitEulerStepMap (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x_k + dt • r y u_k eps
lemma implicitEulerStepMap_def :
    implicitEulerStepMap r eps dt x_k u_k = fun y ↦ x_k + dt • r y u_k eps := by rfl
@[simp, grind =] lemma implicitEulerStepMap_apply (y : EuclideanSpace ℝ (Fin n)) :
    implicitEulerStepMap r eps dt x_k u_k y = x_k + dt • r y u_k eps := by rfl
end StepMap

section Contraction
variable {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
variable {eps dt : ℝ} {L : NNReal}

/-- If `0 ≤ dt` and `r (·) u_k eps` is `L`-Lipschitz, `implicitEulerStepMap` is
`dt * L`-Lipschitz. -/
theorem lipschitzWith_implicitEulerStepMap (hdt : 0 ≤ dt) (u_k : EuclideanSpace ℝ (Fin m))
    (hr : LipschitzWith L (fun y ↦ r y u_k eps)) (x_k : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ⟨dt * L, mul_nonneg hdt L.coe_nonneg⟩
      (implicitEulerStepMap r eps dt x_k u_k) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [implicitEulerStepMap_apply, implicitEulerStepMap_apply, dist_eq_norm,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hdt]
  exact (mul_assoc dt (L : ℝ) _).symm ▸ mul_le_mul_of_nonneg_left
    ((dist_eq_norm y₁ y₂).symm ▸ hr.dist_le_mul y₁ y₂) hdt

section FixedPoint
variable (hdt : 0 ≤ dt) (u_k : EuclideanSpace ℝ (Fin m))
  (hr : LipschitzWith L (fun y ↦ r y u_k eps)) (hcontr : dt * L < 1)
  (x_k : EuclideanSpace ℝ (Fin n))
include hdt u_k hr hcontr x_k

/-- For `0 ≤ dt` and `dt * L < 1`, `implicitEulerStepMap` is a contraction. -/
theorem contractingWith_implicitEulerStepMap : ContractingWith
    ⟨dt * L, mul_nonneg hdt L.coe_nonneg⟩ (implicitEulerStepMap r eps dt x_k u_k) :=
  ⟨NNReal.coe_lt_one.mp hcontr, lipschitzWith_implicitEulerStepMap hdt u_k hr x_k⟩

/-- Unique implicit Euler next state solving `x_{k+1} = x_k + dt • r x_{k+1} u_k eps`. -/
noncomputable def implicitEulerFixedPoint : EuclideanSpace ℝ (Fin n) :=
  (contractingWith_implicitEulerStepMap hdt u_k hr hcontr x_k).fixedPoint
    (implicitEulerStepMap r eps dt x_k u_k)
lemma implicitEulerFixedPoint_def : implicitEulerFixedPoint hdt u_k hr hcontr x_k =
    (contractingWith_implicitEulerStepMap hdt u_k hr hcontr x_k).fixedPoint
      (implicitEulerStepMap r eps dt x_k u_k) := by rfl
/-- `implicitEulerFixedPoint` satisfies `x_{k+1} = x_k + dt • r x_{k+1} u_k eps`. -/
theorem implicitEulerFixedPoint_eq : implicitEulerFixedPoint hdt u_k hr hcontr x_k =
    x_k + dt • r (implicitEulerFixedPoint hdt u_k hr hcontr x_k) u_k eps :=
  (contractingWith_implicitEulerStepMap hdt u_k hr hcontr x_k).fixedPoint_isFixedPt.eq.symm
/-- Uniqueness of the implicit Euler solution under `dt * L < 1`. -/
theorem implicitEulerFixedPoint_unique (y : EuclideanSpace ℝ (Fin n))
    (hy : y = x_k + dt • r y u_k eps) : y = implicitEulerFixedPoint hdt u_k hr hcontr x_k :=
  (contractingWith_implicitEulerStepMap hdt u_k hr hcontr x_k).fixedPoint_unique hy.symm
/-- Existence and uniqueness of the implicit Euler step equation solution. -/
theorem existsUnique_implicitEulerStep :
    ∃! y : EuclideanSpace ℝ (Fin n), y = x_k + dt • r y u_k eps :=
  ⟨_, implicitEulerFixedPoint_eq hdt u_k hr hcontr x_k,
    fun y hy ↦ implicitEulerFixedPoint_unique hdt u_k hr hcontr x_k y hy⟩
/-- A priori `iter`-step geometric contraction error bound initialized at `x_k`. -/
theorem implicitEulerIterate_norm_sub_le (iter : ℕ) :
    ‖Nat.iterate (implicitEulerStepMap r eps dt x_k u_k) iter x_k -
        implicitEulerFixedPoint hdt u_k hr hcontr x_k‖ ≤
      (dt * L) ^ iter / (1 - dt * L) * ‖implicitEulerStepMap r eps dt x_k u_k x_k - x_k‖ := by
  have hle := (contractingWith_implicitEulerStepMap hdt u_k hr hcontr
    x_k).apriori_dist_iterate_fixedPoint_le x_k iter
  rwa [dist_eq_norm, dist_comm x_k, dist_eq_norm, mul_comm ‖_‖, mul_div_right_comm] at hle
/-- Five-step fixed-point error bound matching the five-iteration implicit Euler solve. -/
theorem implicitEulerIterate_five_norm_sub_le :
    ‖Nat.iterate (implicitEulerStepMap r eps dt x_k u_k) 5 x_k -
        implicitEulerFixedPoint hdt u_k hr hcontr x_k‖ ≤
      (dt * L) ^ 5 / (1 - dt * L) * ‖implicitEulerStepMap r eps dt x_k u_k x_k - x_k‖ :=
  implicitEulerIterate_norm_sub_le hdt u_k hr hcontr x_k 5
/-- Convergence of the implicit Euler fixed-point iterates initialized at `x_k`. -/
theorem tendsto_implicitEulerIterate :
    Tendsto (fun iter ↦ Nat.iterate (implicitEulerStepMap r eps dt x_k u_k) iter x_k) atTop
      (𝓝 (implicitEulerFixedPoint hdt u_k hr hcontr x_k)) :=
  (contractingWith_implicitEulerStepMap hdt u_k hr hcontr x_k).tendsto_iterate_fixedPoint x_k

end FixedPoint
end Contraction
end ImplicitEuler

section DiscreteBolza
variable {n m Nt : ℕ}

section BolzaDef
variable (x_star : Fin Nt → EuclideanSpace ℝ (Fin n)) (x_star_T : EuclideanSpace ℝ (Fin n))
  (eps dt delta alpha : ℝ)
/-- Discretized tracking Bolza objective functional normalized by `eps⁻¹`. -/
noncomputable def discreteBolzaObjective (x : Fin Nt → EuclideanSpace ℝ (Fin n))
    (x_T : EuclideanSpace ℝ (Fin n)) (u : Fin Nt → EuclideanSpace ℝ (Fin m)) : ℝ :=
  eps⁻¹ * ((dt / 2) * ∑ k : Fin Nt, (delta * ‖x k - x_star k‖ ^ 2 + ‖u k‖ ^ 2) +
    (alpha / 2) * ‖x_T - x_star_T‖ ^ 2)
lemma discreteBolzaObjective_def :
    discreteBolzaObjective (m := m) x_star x_star_T eps dt delta alpha = fun x x_T u ↦
      eps⁻¹ * ((dt / 2) * ∑ k : Fin Nt, (delta * ‖x k - x_star k‖ ^ 2 + ‖u k‖ ^ 2) +
        (alpha / 2) * ‖x_T - x_star_T‖ ^ 2) := by rfl
@[simp, grind =] lemma discreteBolzaObjective_apply (x : Fin Nt → EuclideanSpace ℝ (Fin n))
    (x_T : EuclideanSpace ℝ (Fin n)) (u : Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteBolzaObjective x_star x_star_T eps dt delta alpha x x_T u =
      eps⁻¹ * ((dt / 2) * ∑ k : Fin Nt, (delta * ‖x k - x_star k‖ ^ 2 + ‖u k‖ ^ 2) +
        (alpha / 2) * ‖x_T - x_star_T‖ ^ 2) := by rfl
end BolzaDef

/-- Nonnegativity of `discreteBolzaObjective` for nonnegative `eps, dt, delta, alpha`. -/
theorem discreteBolzaObjective_nonneg
    {x_star : Fin Nt → EuclideanSpace ℝ (Fin n)} {x_star_T : EuclideanSpace ℝ (Fin n)}
    {eps dt delta alpha : ℝ} (heps : 0 ≤ eps) (hdt : 0 ≤ dt) (hdelta : 0 ≤ delta)
    (halpha : 0 ≤ alpha) (x : Fin Nt → EuclideanSpace ℝ (Fin n))
    (x_T : EuclideanSpace ℝ (Fin n)) (u : Fin Nt → EuclideanSpace ℝ (Fin m)) :
    0 ≤ discreteBolzaObjective x_star x_star_T eps dt delta alpha x x_T u := by
  rw [discreteBolzaObjective_apply]
  exact mul_nonneg (inv_nonneg.mpr heps) (add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity))

/-- For positive `eps, dt, delta, alpha`, `discreteBolzaObjective` vanishes iff
`x = x_star`, `x_T = x_star_T`, and `u = 0`. -/
theorem discreteBolzaObjective_eq_zero_iff
    {x_star : Fin Nt → EuclideanSpace ℝ (Fin n)} {x_star_T : EuclideanSpace ℝ (Fin n)}
    {eps dt delta alpha : ℝ} (heps : 0 < eps) (hdt : 0 < dt) (hdelta : 0 < delta)
    (halpha : 0 < alpha) (x : Fin Nt → EuclideanSpace ℝ (Fin n))
    (x_T : EuclideanSpace ℝ (Fin n)) (u : Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteBolzaObjective x_star x_star_T eps dt delta alpha x x_T u = 0 ↔
      x = x_star ∧ x_T = x_star_T ∧ u = 0 := by
  refine ⟨fun hJ ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  rw [discreteBolzaObjective_apply, mul_eq_zero] at hJ
  have h0 := (add_eq_zero_iff_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)).mp
    (hJ.resolve_left (inv_ne_zero heps.ne'))
  have hterm (k : Fin Nt) := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
      ((mul_eq_zero.mp h0.1).resolve_left (by positivity)) k (Finset.mem_univ k))
  exact ⟨funext fun k ↦ by simpa [hdelta.ne', sub_eq_zero] using (hterm k).1,
    by simpa [halpha.ne', sub_eq_zero] using h0.2,
    funext fun k ↦ by simpa using (hterm k).2⟩

/-- For `eps > 0`, ordering under `discreteBolzaObjective` matches
`eps * discreteBolzaObjective`. -/
theorem discreteBolzaObjective_le_iff
    {x_star : Fin Nt → EuclideanSpace ℝ (Fin n)} {x_star_T : EuclideanSpace ℝ (Fin n)}
    {eps dt delta alpha : ℝ} (heps : 0 < eps) (x x' : Fin Nt → EuclideanSpace ℝ (Fin n))
    (x_T x_T' : EuclideanSpace ℝ (Fin n)) (u u' : Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteBolzaObjective x_star x_star_T eps dt delta alpha x x_T u ≤
        discreteBolzaObjective x_star x_star_T eps dt delta alpha x' x_T' u' ↔
      eps * discreteBolzaObjective x_star x_star_T eps dt delta alpha x x_T u ≤
        eps * discreteBolzaObjective x_star x_star_T eps dt delta alpha x' x_T' u' :=
  (mul_le_mul_iff_right₀ heps).symm

/-- Exact correspondence between `eps * discreteBolzaObjective` (`dt = T / Nt`) and
`bolzaObjective` on piecewise-constant functions matching `(x, x_star, u_d)`. -/
theorem discreteBolzaObjective_eq_bolzaObjective_step (hNt : 0 < Nt)
    {T eps zeta alpha : ℝ} (hT : 0 < T) (heps : eps ≠ 0)
    {x_star x : Fin Nt → EuclideanSpace ℝ (Fin n)} {x_star_T x_T : EuclideanSpace ℝ (Fin n)}
    {u_d : Fin Nt → EuclideanSpace ℝ (Fin m)}
    {c_star c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc_step : ∀ k : Fin Nt, ∀ t ∈ Ioo ((k : ℝ) * (T / Nt)) (((k : ℕ) + 1 : ℝ) * (T / Nt)),
      c t = x k ∧ c_star t = x_star k ∧ u t = u_d k)
    (hc_T : c T = x_T) (hcs_T : c_star T = x_star_T) :
    eps * discreteBolzaObjective x_star x_star_T eps (T / Nt) zeta alpha x x_T u_d =
      bolzaObjective c_star alpha zeta T c u := by
  let dt : ℝ := T / Nt
  let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c t - c_star t‖ ^ 2 + ‖u t‖ ^ 2)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * dt
  let g : Fin Nt → ℝ := fun k ↦ (1 / 2 : ℝ) * (zeta * ‖x k - x_star k‖ ^ 2 + ‖u_d k‖ ^ 2)
  have hcongr (k : ℕ) (hk : k < Nt) :
      ∀ᵐ t ∂volume, t ∈ Ι (a k) (a (k + 1)) → f t = g ⟨k, hk⟩ := by
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ a (k + 1) by rw [ae_iff]; simp] with t ht hm
    rw [uIoc_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.le_succ) (by positivity) :
      a k ≤ a (k + 1))] at hm
    obtain ⟨h1, h2, h3⟩ := hc_step ⟨k, hk⟩ t
      ⟨hm.1, lt_of_le_of_ne (by simpa [a, dt] using hm.2) (by simpa [a, dt] using ht)⟩
    simp only [f, g, h1, h2, h3]
  have hint : ∀ k < Nt, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk ↦
    (intervalIntegrable_const (c := g ⟨k, hk⟩)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ((hcongr k hk).mono fun _ h hm ↦ (h hm).symm))
  rw [discreteBolzaObjective_apply, bolzaObjective_apply, ← mul_assoc, mul_inv_cancel₀ heps,
    one_mul, hc_T, hcs_T]; congr 1
  rw [show (dt / 2) * ∑ k : Fin Nt, (zeta * ‖x k - x_star k‖ ^ 2 + ‖u_d k‖ ^ 2) =
    ∑ k : Fin Nt, dt * g k by simp only [g, ← Finset.mul_sum]; ring]
  conv_rhs =>
    rw [← show a 0 = 0 by simp [a],
      ← show a Nt = T from mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hNt.ne'),
      ← intervalIntegral.sum_integral_adjacent_intervals hint,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), f t) Nt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_congr_ae (hcongr k k.isLt), intervalIntegral.integral_const,
    show a (k + 1) - a k = dt by dsimp [a]; push_cast; ring, smul_eq_mul]

/-- Regime-scaling correspondence matching `bolzaObjective` across Strong (`ζ = δ`),
Intermediate (`ζ = δ ε`), and Weak (`ζ = δ ε²`) penalty scalings. -/
theorem discreteBolzaObjective_regime_scalings (hNt : 0 < Nt)
    {T eps delta alpha chiTilde : ℝ} (hT : 0 < T) (heps : eps ≠ 0)
    {x_star x : Fin Nt → EuclideanSpace ℝ (Fin n)} {x_star_T x_T : EuclideanSpace ℝ (Fin n)}
    {u_d : Fin Nt → EuclideanSpace ℝ (Fin m)} {c_star c : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc_step : ∀ k : Fin Nt, ∀ t ∈ Ioo ((k : ℝ) * (T / Nt)) (((k : ℕ) + 1 : ℝ) * (T / Nt)),
      c t = x k ∧ c_star t = x_star k ∧ u t = u_d k)
    (hc_T : c T = x_T) (hcs_T : c_star T = x_star_T) :
    (eps * discreteBolzaObjective x_star x_star_T eps (T / Nt) delta alpha x x_T u_d =
        bolzaObjective c_star alpha delta T c u) ∧
      (eps * discreteBolzaObjective x_star x_star_T eps (T / Nt) (delta * eps) alpha x x_T u_d =
        bolzaObjective c_star alpha (delta * eps) T c u) ∧
      (eps * discreteBolzaObjective x_star x_star_T eps (T / Nt) (delta * eps)
          (Real.sqrt eps * chiTilde) x x_T u_d =
        bolzaObjective c_star (Real.sqrt eps * chiTilde) (delta * eps) T c u) ∧
      (eps * discreteBolzaObjective x_star x_star_T eps (T / Nt) (delta * eps ^ 2) alpha x x_T u_d =
        bolzaObjective c_star alpha (delta * eps ^ 2) T c u) ∧
      (eps * discreteBolzaObjective x_star x_star_T eps (T / Nt) (delta * eps ^ 2)
          (eps * chiTilde) x x_T u_d =
        bolzaObjective c_star (eps * chiTilde) (delta * eps ^ 2) T c u) :=
  have h {zeta alpha' : ℝ} := discreteBolzaObjective_eq_bolzaObjective_step hNt hT heps
    (zeta := zeta) (alpha := alpha') hc_step hc_T hcs_T
  ⟨h, h, h, h, h⟩

end DiscreteBolza

/-! ### Part 2: Appendix C — 2D Bistable Switch Vector Field, Constants, and Symmetries -/

section BistableSwitchDef

/-- Physical mutual-inhibition bistable switch vector field (`n = 4, k = 2, d = 2`). -/
noncomputable def bistableSwitchPhys (x U : EuclideanSpace ℝ (Fin 2)) (I : ℝ) :
    EuclideanSpace ℝ (Fin 2) := !₂[2 / (1 + (I * x 1) ^ 4) - 2 * (1 + U 0) * x 0,
  2 / (1 + (I * x 0) ^ 4) - 2 * (1 + U 1) * x 1]
lemma bistableSwitchPhys_def : bistableSwitchPhys = fun x U I ↦
    !₂[2 / (1 + (I * x 1) ^ 4) - 2 * (1 + U 0) * x 0,
       2 / (1 + (I * x 0) ^ 4) - 2 * (1 + U 1) * x 1] := by rfl
@[simp, grind =] lemma bistableSwitchPhys_apply (x U : EuclideanSpace ℝ (Fin 2)) (I : ℝ) :
    bistableSwitchPhys x U I = !₂[2 / (1 + (I * x 1) ^ 4) - 2 * (1 + U 0) * x 0,
      2 / (1 + (I * x 0) ^ 4) - 2 * (1 + U 1) * x 1] := by rfl

/-- Critical symmetric steady-state coordinate `x_c = 3 / 4`. -/
noncomputable def switchXc : ℝ := 3 / 4
lemma switchXc_def : switchXc = (3 / 4 : ℝ) := by rfl
private lemma switchXc_ne_zero : switchXc ≠ 0 := by norm_num [switchXc_def]

/-- Critical bifurcation parameter `I_c = 4 / (3 * 3^(1/4))`. -/
noncomputable def switchIc : ℝ := 4 / (3 * (3 : ℝ) ^ (1 / 4 : ℝ))
lemma switchIc_def : switchIc = 4 / (3 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by rfl
lemma switchIc_pos : 0 < switchIc := by rw [switchIc_def]; positivity
lemma switchIc_ne_zero : switchIc ≠ 0 := switchIc_pos.ne'
private lemma rpow_quarter_pow_four : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
private lemma rpow_quarter_ne_zero : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 :=
  (Real.rpow_pos_of_pos (by norm_num) _).ne'
private lemma rpow_quarter_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 4 < 3) (hhi : 3 < b ^ 4) :
    a < (3 : ℝ) ^ (1 / 4 : ℝ) ∧ (3 : ℝ) ^ (1 / 4 : ℝ) < b := by
  have hp : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [← rpow_quarter_pow_four] at hlo hhi
  exact ⟨(pow_lt_pow_iff_left₀ (n := 4) ha hp.le (by norm_num)).mp hlo,
    (pow_lt_pow_iff_left₀ (n := 4) hp.le hb (by norm_num)).mp hhi⟩
lemma switchIc_mul_switchXc : switchIc * switchXc = (3 : ℝ) ^ (-1 / 4 : ℝ) := by
  rw [switchIc_def, switchXc_def, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring,
    Real.rpow_neg (by norm_num)]; field_simp [rpow_quarter_ne_zero]
lemma switchIc_mul_switchXc_pow_four : (switchIc * switchXc) ^ 4 = 1 / 3 := by
  rw [switchIc_mul_switchXc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- Numerical enclosure `1.0131 < switchIc < 1.0132` matching `I_c ≈ 1.01311`. -/
theorem switchIc_bounds : 1.0131 < switchIc ∧ switchIc < 1.0132 := by
  rw [switchIc_def]
  have hp : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hhi, hlo⟩ := rpow_quarter_bounds (by norm_num) (by norm_num)
    (by norm_num : (4 / (3 * 1.0132) : ℝ) ^ 4 < 3) (by norm_num : 3 < (4 / (3 * 1.0131) : ℝ) ^ 4)
  exact ⟨(lt_div_iff₀ (mul_pos (by norm_num) hp)).mpr (by nlinarith),
    (div_lt_iff₀ (mul_pos (by norm_num) hp)).mpr (by nlinarith)⟩

/-- Shifted bistable switch vector field centered at `(x_c, 0, I_c)`. -/
noncomputable def bistableSwitchVecField (c U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  bistableSwitchPhys (!₂[switchXc, switchXc] + c) U (switchIc + eps)
lemma bistableSwitchVecField_def : bistableSwitchVecField = fun c U eps ↦
    bistableSwitchPhys (!₂[switchXc, switchXc] + c) U (switchIc + eps) := by rfl
@[simp, grind =] lemma bistableSwitchVecField_apply (c U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ) :
    bistableSwitchVecField c U eps =
      !₂[2 / (1 + ((switchIc + eps) * (switchXc + c 1)) ^ 4) - 2 * (1 + U 0) * (switchXc + c 0),
         2 / (1 + ((switchIc + eps) * (switchXc + c 0)) ^ 4) -
           2 * (1 + U 1) * (switchXc + c 1)] := by rfl

/-- The origin `(0, 0, 0)` is an equilibrium of `bistableSwitchVecField`. -/
theorem bistableSwitchVecField_zero : bistableSwitchVecField 0 0 0 = 0 := by
  ext i; fin_cases i <;> (simp only [bistableSwitchVecField_apply, PiLp.zero_apply, add_zero,
    switchIc_mul_switchXc_pow_four]; rw [switchXc_def]; norm_num)

private noncomputable def hillFn (y : ℝ) : ℝ := 2 / (1 + y ^ 4)
private noncomputable def hillFn1 (y : ℝ) : ℝ := -8 * y ^ 3 / (1 + y ^ 4) ^ 2
private noncomputable def hillFn2 (y : ℝ) : ℝ := 8 * y ^ 2 * (5 * y ^ 4 - 3) / (1 + y ^ 4) ^ 3
private noncomputable def hillFn3 (y : ℝ) : ℝ :=
  -48 * y * (5 * y ^ 8 - 10 * y ^ 4 + 1) / (1 + y ^ 4) ^ 4
private lemma hillFn_pos_denom (y : ℝ) : (1 : ℝ) + y ^ 4 ≠ 0 := by positivity
private lemma hillFn_contDiff : ContDiff ℝ ∞ hillFn :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 4)) hillFn_pos_denom
private lemma hasDerivAt_hillDenom (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) (4 * y ^ 3) y :=
  ((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 4 y)).congr_deriv (by simp)
private lemma hasDerivAt_hillFn (y : ℝ) : HasDerivAt hillFn (hillFn1 y) y :=
  ((hasDerivAt_const y (2 : ℝ)).fun_div (hasDerivAt_hillDenom y)
    (hillFn_pos_denom y)).congr_deriv (by rw [hillFn1]; field_simp [hillFn_pos_denom y]; ring)
private lemma hasDerivAt_hillFn1 (y : ℝ) : HasDerivAt hillFn1 (hillFn2 y) y :=
  (((hasDerivAt_pow 3 y).const_mul (-8 : ℝ)).fun_div ((hasDerivAt_hillDenom y).fun_pow 2)
    (pow_ne_zero 2 (hillFn_pos_denom y))).congr_deriv
    (by rw [hillFn2]; norm_num; field_simp [hillFn_pos_denom y]; ring)
private lemma hasDerivAt_hillFn2 (y : ℝ) : HasDerivAt hillFn2 (hillFn3 y) y :=
  ((((hasDerivAt_pow 2 y).const_mul (8 : ℝ)).fun_mul (((hasDerivAt_pow 4 y).const_mul
    (5 : ℝ)).sub_const 3)).fun_div ((hasDerivAt_hillDenom y).fun_pow 3)
    (pow_ne_zero 3 (hillFn_pos_denom y))).congr_deriv
    (by rw [hillFn3]; norm_num; field_simp [hillFn_pos_denom y]; ring)
private noncomputable def e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
private noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
private noncomputable def p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
private noncomputable def p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
private lemma bistableSwitchVecField_decomp (c U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ) :
    bistableSwitchVecField c U eps =
      (hillFn ((switchIc + eps) * (switchXc + p₁ c)) - 2 * (1 + p₀ U) * (switchXc + p₀ c)) • e₀ +
      (hillFn ((switchIc + eps) * (switchXc + p₀ c)) - 2 * (1 + p₁ U) * (switchXc + p₁ c)) •
        e₁ := by ext i; fin_cases i <;> simp [bistableSwitchVecField_apply, hillFn, e₀, e₁, p₀, p₁]

/-- `bistableSwitchVecField` is `C^∞` globally on `ℝ² × ℝ² × ℝ`. -/
theorem contDiff_bistableSwitchVecField :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ ↦
      bistableSwitchVecField p.1 p.2.1 p.2.2) := by
  let P := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ
  have hx (q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun p : P ↦ switchXc + q p.1) :=
    contDiff_const.add (q.contDiff.comp contDiff_fst)
  have hterm (q₁ q₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun p : P ↦
      hillFn ((switchIc + p.2.2) * (switchXc + q₁ p.1)) -
        2 * (1 + q₂ p.2.1) * (switchXc + q₂ p.1)) :=
    (hillFn_contDiff.comp ((contDiff_const.add (contDiff_snd.comp contDiff_snd)).mul
      (hx q₁))).sub ((contDiff_const.mul (contDiff_const.add (q₂.contDiff.comp
        (contDiff_fst.comp contDiff_snd)))).mul (hx q₂))
  convert ((hterm p₁ p₀).smul (contDiff_const (c := e₀))).add
    ((hterm p₀ p₁).smul (contDiff_const (c := e₁))) using 1
  exact funext fun p ↦ bistableSwitchVecField_decomp p.1 p.2.1 p.2.2
/-- `bistableSwitchVecField` is `C⁴` at `(0, 0, 0)`. -/
theorem contDiffAt_four_bistableSwitchVecField :
    ContDiffAt ℝ 4 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ ↦
      bistableSwitchVecField p.1 p.2.1 p.2.2) (0, 0, 0) :=
  contDiff_bistableSwitchVecField.contDiffAt.of_le (by simp)
/-- Uncontrolled `bistableSwitchVecField (·, 0, ·)` is `C⁴` at `(0, 0)`. -/
theorem contDiffAt_four_bistableSwitchVecField_state_param : ContDiffAt ℝ 4
    (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ bistableSwitchVecField p.1 0 p.2) (0, 0) :=
  (contDiff_bistableSwitchVecField.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).contDiffAt.of_le (by simp)
/-- Critical-parameter state flow `c ↦ bistableSwitchVecField c 0 0` is `C⁴` at `0`. -/
theorem contDiffAt_four_bistableSwitchVecField_state :
    ContDiffAt ℝ 4 (fun c ↦ bistableSwitchVecField c 0 0) 0 :=
  (contDiff_bistableSwitchVecField.comp
    (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).contDiffAt.of_le (by simp)

/-- Critical eigenvector `v_c = (1/√2, -1/√2)`. -/
noncomputable def switchVc : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
lemma switchVc_def : switchVc = !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by rfl
@[simp, grind =] lemma switchVc_apply (i : Fin 2) :
    switchVc i = ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] i := by rfl
/-- Stable eigenvector `v_s = (1/√2, 1/√2)`. -/
noncomputable def switchVs : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
lemma switchVs_def : switchVs = !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] := by rfl
@[simp, grind =] lemma switchVs_apply (i : Fin 2) :
    switchVs i = ![1 / Real.sqrt 2, 1 / Real.sqrt 2] i := by rfl

private lemma inv_sqrt_two_mul_self' : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

@[simp] theorem norm_switchVc : ‖switchVc‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
@[simp] theorem norm_switchVs : ‖switchVs‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
theorem inner_switchVc_switchVc : inner ℝ switchVc switchVc = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_switchVc, one_pow]
theorem inner_switchVs_switchVs : inner ℝ switchVs switchVs = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_switchVs, one_pow]
@[simp] theorem inner_switchVc_switchVs : inner ℝ switchVc switchVs = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, inv_sqrt_two_mul_self']

/-- Exact `ℤ₂` coordinate-swap involution `S(x₀, x₁) = (x₁, x₀)`. -/
noncomputable def switchSwap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  p₀.smulRight e₁ + p₁.smulRight e₀
@[simp, grind =] lemma switchSwap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    switchSwap x = !₂[x 1, x 0] := by ext i; fin_cases i <;> simp [switchSwap, p₀, p₁, e₀, e₁]
theorem switchSwap_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    switchSwap (switchSwap x) = x := by ext i; fin_cases i <;> simp
theorem switchSwap_switchVc : switchSwap switchVc = -switchVc := by ext i; fin_cases i <;> simp
theorem switchSwap_switchVs : switchSwap switchVs = switchVs := by ext i; fin_cases i <;> simp
/-- Exact `ℤ₂`-equivariance of `bistableSwitchVecField` under `switchSwap`. -/
theorem bistableSwitchVecField_equivariant (c U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ) :
    bistableSwitchVecField (switchSwap c) (switchSwap U) eps =
      switchSwap (bistableSwitchVecField c U eps) := by ext i; fin_cases i <;> simp

end BistableSwitchDef

/-! ### Part 3: Appendix C — Symmetric Steady-State Branch via Inverse Function Theorem -/

section SymmetricBranch

private noncomputable def switchBranchMap (x : ℝ) : ℝ :=
  ((1 / x - 1) ^ (1 / 4 : ℝ)) / x - switchIc
private lemma one_div_xc_sub_one_rpow :
    (1 / switchXc - 1) ^ (1 / 4 : ℝ) = ((3 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
  rw [show (1 / switchXc - 1 : ℝ) = (3 : ℝ)⁻¹ by rw [switchXc_def]; norm_num,
    Real.inv_rpow (by norm_num)]
private lemma switchBranchMap_at_xc : switchBranchMap switchXc = 0 := by
  rw [switchBranchMap, one_div_xc_sub_one_rpow, switchXc_def, switchIc_def]
  field_simp [rpow_quarter_ne_zero]; ring
private noncomputable def switchBranchSlope : ℝ := -(8 / 3 : ℝ) * switchIc
private lemma switchBranchSlope_ne_zero : switchBranchSlope ≠ 0 :=
  mul_ne_zero (by norm_num) switchIc_ne_zero
private lemma switchBranchSlope_inv : switchBranchSlope⁻¹ = -3 / (8 * switchIc) := by
  rw [switchBranchSlope]; field_simp [switchIc_ne_zero]
private lemma hasStrictDerivAt_switchBranchMap :
    HasStrictDerivAt switchBranchMap switchBranchSlope switchXc := by
  have hq : HasStrictDerivAt (fun x : ℝ ↦ 1 / x - 1) (-(16 / 9 : ℝ)) switchXc := by
    simpa only [one_div] using ((hasStrictDerivAt_inv switchXc_ne_zero).fun_sub
      (hasStrictDerivAt_const switchXc (1 : ℝ))).congr_deriv (by norm_num [switchXc_def])
  have hpow : HasStrictDerivAt (fun x : ℝ ↦ (1 / x - 1) ^ (1 / 4 : ℝ)) (-switchIc) switchXc := by
    refine ((Real.hasStrictDerivAt_rpow_const (x := 1 / switchXc - 1) (p := (1 / 4 : ℝ))
      (Or.inl (by norm_num [switchXc_def]))).comp switchXc hq).congr_deriv ?_
    rw [show (1 / switchXc - 1 : ℝ) = (3 : ℝ)⁻¹ by rw [switchXc_def]; norm_num, Real.inv_rpow
        (by norm_num), show (1 / 4 : ℝ) - 1 = -(1 - 1 / 4) by norm_num, Real.rpow_neg (by norm_num),
      inv_inv, Real.rpow_sub (by norm_num), Real.rpow_one, switchIc_def]; ring
  refine ((hpow.fun_div (hasStrictDerivAt_id switchXc) switchXc_ne_zero).fun_sub
    (hasStrictDerivAt_const switchXc switchIc)).congr_deriv ?_
  rw [one_div_xc_sub_one_rpow, switchBranchSlope, switchIc_def, switchXc_def]
  simp only [id_eq]; field_simp [rpow_quarter_ne_zero]; ring

/-- Scalar symmetric steady-state coordinate `x_ss(ε)` near `ε = 0`. -/
noncomputable def switchSymCoord : ℝ → ℝ := hasStrictDerivAt_switchBranchMap.localInverse
  switchBranchMap switchBranchSlope switchXc switchBranchSlope_ne_zero
/-- Shifted symmetric steady-state branch `c_ss(ε) = (x_ss(ε) - 3/4, x_ss(ε) - 3/4)`. -/
noncomputable def switchSymBranch (eps : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[switchSymCoord eps - switchXc, switchSymCoord eps - switchXc]
lemma switchSymBranch_def : switchSymBranch = fun eps ↦
    !₂[switchSymCoord eps - switchXc, switchSymCoord eps - switchXc] := by rfl
@[simp, grind =] lemma switchSymBranch_apply (eps : ℝ) : switchSymBranch eps =
    !₂[switchSymCoord eps - switchXc, switchSymCoord eps - switchXc] := by rfl

@[simp] theorem switchSymCoord_zero : switchSymCoord 0 = switchXc := by
  have h := (hasStrictDerivAt_switchBranchMap.hasStrictFDerivAt_equiv
    switchBranchSlope_ne_zero).localInverse_apply_image
  rwa [switchBranchMap_at_xc] at h
theorem switchSymBranch_zero : switchSymBranch 0 = 0 := by ext i; fin_cases i <;> simp
theorem hasStrictDerivAt_switchSymCoord :
    HasStrictDerivAt switchSymCoord (-3 / (8 * switchIc)) 0 := by
  have h := hasStrictDerivAt_switchBranchMap.to_localInverse (hf' := switchBranchSlope_ne_zero)
  rwa [switchBranchMap_at_xc, switchBranchSlope_inv] at h
theorem hasDerivAt_switchSymCoord : HasDerivAt switchSymCoord (-3 / (8 * switchIc)) 0 :=
  hasStrictDerivAt_switchSymCoord.hasDerivAt
theorem hasDerivAt_switchSymBranch :
    HasDerivAt switchSymBranch (!₂[-3 / (8 * switchIc), -3 / (8 * switchIc)]) 0 := by
  rw [show switchSymBranch = fun eps ↦ (switchSymCoord eps - switchXc) • (e₀ + e₁) from
    funext fun eps ↦ by ext i; fin_cases i <;> simp [e₀, e₁] ]
  exact ((hasDerivAt_switchSymCoord.sub_const switchXc).smul_const (e₀ + e₁)).congr_deriv
    (by ext i; fin_cases i <;> simp [e₀, e₁])
theorem differentiableAt_switchSymBranch : DifferentiableAt ℝ switchSymBranch 0 :=
  hasDerivAt_switchSymBranch.differentiableAt

private lemma eventually_switchSymCoord_mem_Ioo :
    ∀ᶠ eps in 𝓝 (0 : ℝ), switchSymCoord eps ∈ Ioo (0 : ℝ) 1 :=
  hasDerivAt_switchSymCoord.continuousAt.eventually
    (isOpen_Ioo.mem_nhds (by rw [switchSymCoord_zero, switchXc_def]; norm_num))
private lemma eventually_switchSymCoord_pow_four : ∀ᶠ eps in 𝓝 (0 : ℝ),
    ((switchIc + eps) * switchSymCoord eps) ^ 4 = 1 / switchSymCoord eps - 1 := by
  have hinv := hasStrictDerivAt_switchBranchMap.eventually_right_inverse
    (hf' := switchBranchSlope_ne_zero)
  rw [switchBranchMap_at_xc] at hinv
  filter_upwards [hinv, eventually_switchSymCoord_mem_Ioo] with eps heps hx
  have hmul := congrArg (· * switchSymCoord eps) (eq_add_of_sub_eq
    (show ((1 / switchSymCoord eps - 1) ^ (1 / 4 : ℝ)) / switchSymCoord eps - switchIc = eps
      from heps))
  rw [div_mul_cancel₀ _ hx.1.ne', add_comm] at hmul
  rw [← hmul, ← Real.rpow_natCast,
    ← Real.rpow_mul (sub_nonneg.mpr ((one_le_div hx.1).mpr hx.2.le))]; norm_num

/-- `switchSymBranch` is a steady-state branch of `bistableSwitchVecField` near `ε = 0`. -/
theorem eventually_bistableSwitchVecField_switchSymBranch :
    ∀ᶠ eps in 𝓝 (0 : ℝ), bistableSwitchVecField (switchSymBranch eps) 0 eps = 0 := by
  filter_upwards [eventually_switchSymCoord_mem_Ioo, eventually_switchSymCoord_pow_four] with
    eps hx hpow
  ext i; fin_cases i <;>
    (simp only [bistableSwitchVecField_apply, switchSymBranch_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel, PiLp.zero_apply]
     rw [hpow]; field_simp [hx.1.ne']; ring_nf; simp)

end SymmetricBranch

/-! ### Part 4: Appendix C — Explicit Derivatives, Jacobians, and Normal-Form Coefficients -/

section DerivativesAndNormalForm

private lemma hasFDerivAt_hillCompose (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    {g g' : ℝ → ℝ} (k I0 : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (hg : ∀ y, HasDerivAt g (g' y) y) :
    HasFDerivAt (fun c' ↦ k * g (I0 * (switchXc + p c')))
      ((k * I0 * g' (I0 * (switchXc + p c))) • p) c :=
  (((hg _).comp_hasFDerivAt c (((p.hasFDerivAt (x := c)).const_add switchXc).const_mul
    I0)).const_mul k).congr_fderiv (by ext v; simp; ring)
private noncomputable def switchStateDF (U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-2 * (1 + U 0)) • (p₀.smulRight e₀) +
    ((switchIc + eps) * hillFn1 ((switchIc + eps) * (switchXc + c 1))) • (p₁.smulRight e₀) +
    ((switchIc + eps) * hillFn1 ((switchIc + eps) * (switchXc + c 0))) • (p₀.smulRight e₁) +
    (-2 * (1 + U 1)) • (p₁.smulRight e₁)
private lemma switchStateDF_apply (U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ)
    (c h : EuclideanSpace ℝ (Fin 2)) : switchStateDF U eps c h =
      !₂[-2 * (1 + U 0) * h 0 +
          (switchIc + eps) * hillFn1 ((switchIc + eps) * (switchXc + c 1)) * h 1,
         (switchIc + eps) * hillFn1 ((switchIc + eps) * (switchXc + c 0)) * h 0 -
          2 * (1 + U 1) * h 1] := by
  ext i; fin_cases i <;> simp [switchStateDF, p₀, p₁, e₀, e₁, sub_eq_add_neg, mul_comm, mul_assoc]
private lemma hasFDerivAt_bistableSwitchVecField_state (c U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ) :
    HasFDerivAt (fun c' ↦ bistableSwitchVecField c' U eps) (switchStateDF U eps c) c := by
  have h1 := hasFDerivAt_hillCompose p₁ 1 (switchIc + eps) c hasDerivAt_hillFn
  have h0 := hasFDerivAt_hillCompose p₀ 1 (switchIc + eps) c hasDerivAt_hillFn
  simp only [one_mul] at h1 h0
  refine ((((h1.fun_sub (((p₀.hasFDerivAt (x := c)).const_add switchXc).const_mul
    (2 * (1 + p₀ U)))).smul_const e₀).fun_add ((h0.fun_sub
    (((p₁.hasFDerivAt (x := c)).const_add switchXc).const_mul (2 * (1 + p₁ U)))).smul_const
    e₁)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      bistableSwitchVecField_decomp _ _ _)).congr_fderiv ?_
  ext h i; fin_cases i <;> simp [switchStateDF_apply, p₀, p₁, e₀, e₁]; ring
private lemma fderiv_bistableSwitchVecField_state (c U : EuclideanSpace ℝ (Fin 2)) (eps : ℝ) :
    fderiv ℝ (fun c' ↦ bistableSwitchVecField c' U eps) c = switchStateDF U eps c :=
  (hasFDerivAt_bistableSwitchVecField_state c U eps).fderiv

private lemma switchIc_pow_four : switchIc ^ 4 = 256 / 243 := by
  rw [switchIc_def, div_pow, mul_pow, rpow_quarter_pow_four]; norm_num
private lemma switchIc_mul_hillFn1_crit : switchIc * hillFn1 (switchIc * switchXc) = -2 := by
  rw [hillFn1, switchIc_mul_switchXc_pow_four]; ring_nf; rw [switchIc_pow_four, switchXc_def]
  norm_num
private lemma switchIc_sq_mul_hillFn2_crit :
    switchIc ^ 2 * hillFn2 (switchIc * switchXc) = -8 / 3 := by
  rw [hillFn2, switchIc_mul_switchXc_pow_four]; ring_nf; rw [switchIc_pow_four, switchXc_def]
  norm_num
private lemma switchIc_cube_mul_hillFn3_crit :
    switchIc ^ 3 * hillFn3 (switchIc * switchXc) = 64 / 3 := by
  rw [hillFn3, show (switchIc * switchXc) ^ 8 = ((switchIc * switchXc) ^ 4) ^ 2 by ring,
    switchIc_mul_switchXc_pow_four]; ring_nf; rw [switchIc_pow_four, switchXc_def]; norm_num
private lemma hillFn1_crit_mul_xc :
    hillFn1 (switchIc * switchXc) * switchXc = -(9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 8) := by
  rw [hillFn1, switchIc_mul_switchXc_pow_four]; ring_nf; rw [switchXc_def, switchIc_def]
  field_simp [rpow_quarter_ne_zero]; rw [rpow_quarter_pow_four]; ring
private lemma hillFn1_add_yc_mul_hillFn2_crit :
    hillFn1 (switchIc * switchXc) + switchIc * switchXc * hillFn2 (switchIc * switchXc) =
      -(3 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [hillFn1, hillFn2, switchIc_mul_switchXc_pow_four]; ring_nf; rw [switchXc_def, switchIc_def]
  field_simp [rpow_quarter_ne_zero]; rw [rpow_quarter_pow_four]; ring
private lemma hasDerivAt_switchIc_add : HasDerivAt (fun eps : ℝ ↦ switchIc + eps) 1 0 :=
  ((hasDerivAt_const (0 : ℝ) switchIc).fun_add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
private lemma hasDerivAt_hill_eps {g g' : ℝ → ℝ}
    (hg : HasDerivAt g (g' (switchIc * switchXc)) (switchIc * switchXc)) :
    HasDerivAt (fun eps ↦ g ((switchIc + eps) * switchXc))
      (g' (switchIc * switchXc) * switchXc) 0 :=
  (((add_zero switchIc).symm ▸ hg).scomp 0 ((hasDerivAt_switchIc_add.fun_mul
    (hasDerivAt_const (0 : ℝ) switchXc)).congr_deriv (by ring))).congr_deriv
    (by rw [smul_eq_mul, mul_comm, add_zero])

/-- Critical spatial Jacobian at `(0, 0, 0)`: `A₀ = !![-2, -2; -2, -2]`. -/
@[simp] theorem jacobianAtOrigin_bistableSwitchVecField :
    jacobianAtOrigin bistableSwitchVecField = !![-2, -2; -2, -2] := by
  rw [jacobianAtOrigin_def, jacobianAt_def, fderiv_bistableSwitchVecField_state]
  apply Matrix.toEuclideanLin.injective; rw [Matrix.toEuclideanLin.apply_symm_apply]; ext h i
  change ((switchStateDF 0 0 0) h).ofLp i = (!![-2, -2; -2, -2] *ᵥ h.ofLp) i
  rw [switchStateDF_apply]; fin_cases i <;>
    simp [switchIc_mul_hillFn1_crit, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Critical control Jacobian at `(0, 0, 0)`: `B₀ = (-3 / 2) • id`. -/
theorem controlJacobianAtOrigin_bistableSwitchVecField :
    controlJacobianAtOrigin bistableSwitchVecField =
      (-3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have heq : (fun U ↦ bistableSwitchVecField 0 U 0) =
      fun U ↦ ((-3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) U := by
    ext U i; fin_cases i <;> (simp only [bistableSwitchVecField_apply, PiLp.zero_apply, add_zero,
      switchIc_mul_switchXc_pow_four]; simp [switchXc_def]; ring)
  rw [controlJacobianAtOrigin_def, heq, ContinuousLinearMap.fderiv]

/-- Critical parameter derivative `∂_ε r(0, 0, 0)`. -/
theorem paramDerivAtOrigin_bistableSwitchVecField : paramDerivAtOrigin bistableSwitchVecField =
      !₂[-(9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 8), -(9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 8)] := by
  have heq : (fun eps ↦ bistableSwitchVecField 0 0 eps) =
      fun eps ↦ (hillFn ((switchIc + eps) * switchXc) - 2 * switchXc) • (e₀ + e₁) := by
    ext eps i; fin_cases i <;> simp [bistableSwitchVecField_apply, hillFn, e₀, e₁]
  rw [paramDerivAtOrigin_def, heq,
    (((hasDerivAt_hill_eps (hasDerivAt_hillFn _)).sub_const (2 * switchXc)).smul_const
      (e₀ + e₁)).deriv, hillFn1_crit_mul_xc]
  ext i; fin_cases i <;> simp [e₀, e₁]

private lemma hasDerivAt_fderiv_switchSymBranch : HasDerivAt
      (fun eps ↦ fderiv ℝ (fun c ↦ bistableSwitchVecField c 0 eps) (switchSymBranch eps))
      ((-3 / switchIc) • (p₁.smulRight e₀ + p₀.smulRight e₁)) 0 := by
  have hev : ∀ᶠ eps in 𝓝 (0 : ℝ),
      fderiv ℝ (fun c ↦ bistableSwitchVecField c 0 eps) (switchSymBranch eps) =
        (-2 : ℝ) • (p₀.smulRight e₀ + p₁.smulRight e₁) +
          (-8 * (1 - switchSymCoord eps)) • (p₁.smulRight e₀ + p₀.smulRight e₁) := by
    filter_upwards [eventually_switchSymCoord_mem_Ioo, eventually_switchSymCoord_pow_four] with
      eps hx hpow
    have hc : (switchIc + eps) * hillFn1 ((switchIc + eps) * switchSymCoord eps) =
        -8 * (1 - switchSymCoord eps) := by
      rw [hillFn1, mul_div_assoc', mul_left_comm _ (-8 : ℝ), show (switchIc + eps) *
          ((switchIc + eps) * switchSymCoord eps) ^ 3 = ((switchIc + eps) * switchSymCoord eps) ^ 4
          / switchSymCoord eps by field_simp [hx.1.ne'], hpow,
        show 1 + (1 / switchSymCoord eps - 1) = 1 / switchSymCoord eps by ring]
      field_simp [hx.1.ne']
    ext h i; rw [fderiv_bistableSwitchVecField_state]
    fin_cases i <;> simp [switchStateDF_apply, hc, p₀, p₁, e₀, e₁]; ring
  have hs : HasDerivAt (fun eps ↦ -8 * (1 - switchSymCoord eps)) (-3 / switchIc) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hasDerivAt_switchSymCoord).const_mul
      (-8)).congr_deriv (by field_simp [switchIc_ne_zero]; ring)
  exact (((hasDerivAt_const (0 : ℝ) ((-2 : ℝ) • (p₀.smulRight e₀ + p₁.smulRight e₁))).fun_add
    (hs.smul_const _)).congr_deriv (zero_add _)).congr_of_eventuallyEq hev

/-- Crossing-speed derivative along `switchSymBranch` at `ε = 0`. -/
theorem crossingJacobianDeriv_bistableSwitchVecField_v_c :
    WithLp.ofLp switchVc ⬝ᵥ
        (crossingJacobianDeriv bistableSwitchVecField switchSymBranch *ᵥ WithLp.ofLp switchVc) =
      9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 4 := by
  rw [crossingJacobianDeriv_mulVec, hasDerivAt_fderiv_switchSymBranch.deriv, dotProduct,
    Fin.sum_univ_two]
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, p₀, p₁, e₀, e₁,
    PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.coe_proj, smul_eq_mul, switchVc_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (-3 / switchIc) = -(9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 4) by
    rw [switchIc_def]; field_simp [rpow_quarter_ne_zero]; ring]
  ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring

private noncomputable def switchStateD2F (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (switchIc ^ 2 * hillFn2 (switchIc * (switchXc + c 1))) • (p₁.smulRight (p₁.smulRight e₀)) +
    (switchIc ^ 2 * hillFn2 (switchIc * (switchXc + c 0))) • (p₀.smulRight (p₀.smulRight e₁))
private lemma hasFDerivAt_switchStateDF (c : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun c' ↦ switchStateDF 0 0 c') (switchStateD2F c) c := by
  have h1 := hasFDerivAt_hillCompose p₁ switchIc switchIc c hasDerivAt_hillFn1
  have h0 := hasFDerivAt_hillCompose p₀ switchIc switchIc c hasDerivAt_hillFn1
  refine (((((hasFDerivAt_const ((-2 : ℝ) • (p₀.smulRight e₀)) c).fun_add
    (h1.smul_const (p₁.smulRight e₀))).fun_add (h0.smul_const (p₀.smulRight e₁))).fun_add
    (hasFDerivAt_const ((-2 : ℝ) • (p₁.smulRight e₁)) c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      ext _ i; fin_cases i <;> simp [switchStateDF, p₀, p₁])).congr_fderiv
    (by ext v w i; simp [switchStateD2F, p₀, p₁, sq, mul_assoc])
private lemma fderiv_switchStateDF (c : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ
    (fun c' ↦ fderiv ℝ (fun c'' ↦ bistableSwitchVecField c'' 0 0) c') c = switchStateD2F c := by
  rw [show (fun c' ↦ fderiv ℝ (fun c'' ↦ bistableSwitchVecField c'' 0 0) c') = switchStateDF 0 0
    from funext fun c' ↦ fderiv_bistableSwitchVecField_state c' 0 0]
  exact (hasFDerivAt_switchStateDF c).fderiv

/-- Explicit formula for `secondStateDerivAtOrigin bistableSwitchVecField`. -/
theorem secondStateDerivAtOrigin_bistableSwitchVecField_apply (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    secondStateDerivAtOrigin bistableSwitchVecField v₁ v₂ =
      !₂[-(8 / 3 : ℝ) * (v₁ 1 * v₂ 1), -(8 / 3 : ℝ) * (v₁ 0 * v₂ 0)] := by
  rw [secondStateDerivAtOrigin_def, fderiv_switchStateDF]; ext i; fin_cases i <;>
    simp [switchStateD2F, p₀, p₁, e₀, e₁, switchIc_sq_mul_hillFn2_crit] <;> ring

private noncomputable def switchStateD3F (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (switchIc ^ 3 * hillFn3 (switchIc * (switchXc + c 1))) • (p₁.smulRight (p₁.smulRight
    (p₁.smulRight e₀))) + (switchIc ^ 3 * hillFn3 (switchIc * (switchXc + c 0))) •
    (p₀.smulRight (p₀.smulRight (p₀.smulRight e₁)))
private lemma hasFDerivAt_switchStateD2F (c : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt switchStateD2F (switchStateD3F c) c :=
  (((hasFDerivAt_hillCompose p₁ (switchIc ^ 2) switchIc c hasDerivAt_hillFn2).smul_const
    (p₁.smulRight (p₁.smulRight e₀))).fun_add ((hasFDerivAt_hillCompose p₀ (switchIc ^ 2) switchIc c
    hasDerivAt_hillFn2).smul_const (p₀.smulRight (p₀.smulRight e₁)))).congr_fderiv
    (by ext v w u i; simp [switchStateD3F, p₀, p₁, pow_succ, mul_assoc])

/-- Explicit formula for `thirdStateDerivAtOrigin bistableSwitchVecField`. -/
theorem thirdStateDerivAtOrigin_bistableSwitchVecField_apply
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    thirdStateDerivAtOrigin bistableSwitchVecField v₁ v₂ v₃ =
      !₂[(64 / 3 : ℝ) * (v₁ 1 * v₂ 1 * v₃ 1), (64 / 3 : ℝ) * (v₁ 0 * v₂ 0 * v₃ 0)] := by
  rw [thirdStateDerivAtOrigin_def, iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply,
    show (fderiv ℝ fun y ↦ fderiv ℝ (fun c ↦ bistableSwitchVecField c 0 0) y) = switchStateD2F from
      funext fderiv_switchStateDF, (hasFDerivAt_switchStateD2F 0).fderiv]
  change switchStateD3F 0 v₁ v₂ v₃ = _; ext i; fin_cases i <;>
    simp [switchStateD3F, p₀, p₁, e₀, e₁, switchIc_cube_mul_hillFn3_crit] <;> ring

/-- Mixed parameter-state derivative `∂_ε ∂_c r(0, 0, 0)` evaluated on `v`. -/
theorem paramStateDerivAtOrigin_bistableSwitchVecField_apply (v : EuclideanSpace ℝ (Fin 2)) :
    paramStateDerivAtOrigin bistableSwitchVecField v =
      !₂[-(3 * (3 : ℝ) ^ (1 / 4 : ℝ)) * v 1, -(3 * (3 : ℝ) ^ (1 / 4 : ℝ)) * v 0] := by
  have heq : (fun eps ↦ fderiv ℝ (fun c ↦ bistableSwitchVecField c 0 eps) 0) = fun eps ↦
      (-2 : ℝ) • (p₀.smulRight e₀ + p₁.smulRight e₁) + ((switchIc + eps) * hillFn1
        ((switchIc + eps) * switchXc)) • (p₁.smulRight e₀ + p₀.smulRight e₁) := by
    ext eps h i; rw [fderiv_bistableSwitchVecField_state]
    fin_cases i <;> simp [switchStateDF_apply, p₀, p₁, e₀, e₁]; ring
  rw [paramStateDerivAtOrigin_def, heq,
    ((hasDerivAt_const (0 : ℝ) ((-2 : ℝ) • (p₀.smulRight e₀ + p₁.smulRight e₁))).fun_add
      ((hasDerivAt_switchIc_add.fun_mul (hasDerivAt_hill_eps (hasDerivAt_hillFn1 _))).smul_const
        _)).deriv, zero_add, add_zero, one_mul, mul_comm (hillFn2 _), ← mul_assoc,
    hillFn1_add_yc_mul_hillFn2_crit]
  ext i; fin_cases i <;> simp [p₀, p₁, e₀, e₁]

end DerivativesAndNormalForm

/-! ### Part 5: Appendix C — Joint Verification of Assumptions 1–4 -/

section AssumptionsVerification

/-- Assumptions 1 & 2 (`IsCriticalJacobian`): simple zero mode `switchVc`, stable mode
`switchVs` (`λ₁ = -4`), biorthogonal eigenbasis, and nonzero crossing speed along
`switchSymBranch`. -/
theorem isCriticalJacobian_bistableSwitchVecField :
    IsCriticalJacobian bistableSwitchVecField switchSymBranch switchVc switchVc := by
  rw [isCriticalJacobian_def]
  refine ⟨switchSymBranch_zero, eventually_bistableSwitchVecField_switchSymBranch,
    differentiableAt_switchSymBranch,
    contDiffAt_four_bistableSwitchVecField_state.differentiableAt (by norm_num),
    hasDerivAt_fderiv_switchSymBranch.differentiableAt, norm_switchVc, inner_switchVc_switchVc,
    by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two],
    by rw [crossingJacobianDeriv_bistableSwitchVecField_v_c]; positivity, ?_⟩
  let lam : Fin 2 → ℂ := ![0, -4]
  let v : Fin 2 → Fin 2 → ℂ := ![fun i ↦ (switchVc i : ℂ), fun i ↦ (switchVs i : ℂ)]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
    rw [← two_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_sqrt_two_mul_self']; norm_num
  refine ⟨lam, v, v, rfl, rfl, rfl, isBiorthogonalEigenpairs_iff.mpr ⟨fun k ↦ by fin_cases k <;>
      (rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]; norm_num),
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [v, dotProduct, Fin.sum_univ_two, hsq],
    fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, v]; all_goals ring,
    fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, lam, v]; all_goals ring⟩,
    fun k hk ↦ by fin_cases k <;> simp [lam] at hk ⊢⟩

/-- Exact critical-mode control coupling `β_c = 9 / 4`. -/
@[simp] theorem criticalControlCoupling_bistableSwitchVecField :
    criticalControlCoupling bistableSwitchVecField switchVc = 9 / 4 := by
  rw [criticalControlCoupling_def, controlJacobianAtOrigin_bistableSwitchVecField,
    ContinuousLinearMap.adjoint.map_smulₛₗ, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, norm_switchVc, mul_one]; norm_num

/-- Assumption 4 (`IsCriticalControllable`): `bistableSwitchVecField` satisfies critical-mode
controllability since `β_c = 9 / 4 > 0`. -/
theorem isCriticalControllable_bistableSwitchVecField :
    IsCriticalControllable bistableSwitchVecField switchVc := by
  rw [isCriticalControllable_iff_criticalControlCoupling_pos,
    criticalControlCoupling_bistableSwitchVecField]; norm_num

/-- Exact reduced linear-growth coefficient `μ = 9 * 3^(1/4) / 4`. -/
theorem centerManifoldMu_bistableSwitchVecField :
    centerManifoldMu bistableSwitchVecField switchVc switchVc = 9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 4 := by
  let y_mu : EuclideanSpace ℝ (Fin 2) :=
    !₂[-(9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 32), -(9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 32)]
  have hy_orth : inner ℝ switchVc y_mu = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [y_mu]
  have hy_sol : WithLp.toLp 2 (jacobianAtOrigin bistableSwitchVecField *ᵥ WithLp.ofLp y_mu) =
      -paramDerivAtOrigin bistableSwitchVecField := by
    rw [paramDerivAtOrigin_bistableSwitchVecField, jacobianAtOrigin_bistableSwitchVecField]
    ext i; fin_cases i <;> (simp [y_mu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  rw [centerManifoldMu_def,
    (reducedJacobianSolve_unique isCriticalJacobian_bistableSwitchVecField hy_orth hy_sol).symm,
    paramStateDerivAtOrigin_bistableSwitchVecField_apply,
    secondStateDerivAtOrigin_bistableSwitchVecField_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, switchVc_apply, y_mu,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Numerical enclosure `2.961 < μ < 2.962` matching `μ ≈ 2.96117`. -/
theorem centerManifoldMu_bistableSwitchVecField_bounds :
    2.961 < centerManifoldMu bistableSwitchVecField switchVc switchVc ∧
      centerManifoldMu bistableSwitchVecField switchVc switchVc < 2.962 := by
  rw [centerManifoldMu_bistableSwitchVecField]
  obtain ⟨hlo, hhi⟩ := rpow_quarter_bounds (by norm_num) (by norm_num)
    (by norm_num : (4 * 2.961 / 9 : ℝ) ^ 4 < 3) (by norm_num : 3 < (4 * 2.962 / 9 : ℝ) ^ 4)
  exact ⟨by linarith, by linarith⟩

/-- Exact reduced cubic coefficient `ν = -20 / 9` matching `ν ≈ -2.22222`. -/
@[simp] theorem centerManifoldNu_bistableSwitchVecField :
    centerManifoldNu bistableSwitchVecField switchVc switchVc = -20 / 9 := by
  let y_nu : EuclideanSpace ℝ (Fin 2) := !₂[(-1 / 6 : ℝ), (-1 / 6 : ℝ)]
  have hy_orth : inner ℝ switchVc y_nu = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [y_nu]
  have hy_sol : WithLp.toLp 2 (jacobianAtOrigin bistableSwitchVecField *ᵥ WithLp.ofLp y_nu) =
      -(1 / 2 : ℝ) • secondStateDerivAtOrigin bistableSwitchVecField switchVc switchVc := by
    rw [secondStateDerivAtOrigin_bistableSwitchVecField_apply,
      jacobianAtOrigin_bistableSwitchVecField]
    ext i; fin_cases i <;>
      (simp [y_nu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_sqrt_two_mul_self']; norm_num)
  rw [centerManifoldNu_def,
    (reducedJacobianSolve_unique isCriticalJacobian_bistableSwitchVecField hy_orth hy_sol).symm,
    thirdStateDerivAtOrigin_bistableSwitchVecField_apply,
    secondStateDerivAtOrigin_bistableSwitchVecField_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, switchVc_apply, y_nu,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
  rw [show (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 by ring, inv_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

/-- Automatic pitchfork degeneracy via `pitchfork_degeneracy_of_exact_z2_equivariant`
under `switchSwap`. -/
theorem bistableSwitch_z2_degeneracy :
    inner ℝ switchVc (secondStateDerivAtOrigin bistableSwitchVecField switchVc switchVc) = 0 ∧
      inner ℝ switchVc (paramDerivAtOrigin bistableSwitchVecField) = 0 :=
  pitchfork_degeneracy_of_exact_z2_equivariant isCriticalJacobian_bistableSwitchVecField
    (contDiffAt_four_bistableSwitchVecField_state.of_le (by norm_num))
    ((contDiffAt_four_bistableSwitchVecField_state_param.differentiableAt (by norm_num)).comp 0
      ((differentiableAt_const (0 : EuclideanSpace ℝ (Fin 2))).prodMk differentiableAt_id))
    switchSwap switchSwap switchSwap_switchVc bistableSwitchVecField_equivariant

/-- Assumption 3 (`IsPitchforkDegeneracy`): `bistableSwitchVecField` undergoes a nondegenerate
supercritical pitchfork bifurcation (`μ > 0`, `ν < 0`, `μ * ν < 0`). -/
theorem isPitchforkDegeneracy_bistableSwitchVecField :
    IsPitchforkDegeneracy bistableSwitchVecField switchVc switchVc := by
  rw [isPitchforkDegeneracy_iff, centerManifoldMu_bistableSwitchVecField,
    centerManifoldNu_bistableSwitchVecField]
  exact ⟨bistableSwitch_z2_degeneracy.1, bistableSwitch_z2_degeneracy.2, by positivity,
    by norm_num, mul_neg_of_pos_of_neg (by positivity) (by norm_num)⟩

/-- Joint validation: equilibrium, `C⁴` smoothness, `ℤ₂` equivariance, Assumptions 1–4,
and exact normal-form parameters `μ = 9 * 3^(1/4) / 4`, `ν = -20 / 9`, and `β_c = 9 / 4`. -/
theorem bistableSwitch_assumptions_joint :
    bistableSwitchVecField 0 0 0 = 0 ∧ ContDiffAt ℝ 4
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ ↦
          bistableSwitchVecField p.1 p.2.1 p.2.2) (0, 0, 0) ∧
      IsCriticalJacobian bistableSwitchVecField switchSymBranch switchVc switchVc ∧
      IsPitchforkDegeneracy bistableSwitchVecField switchVc switchVc ∧
      IsCriticalControllable bistableSwitchVecField switchVc ∧
      criticalControlCoupling bistableSwitchVecField switchVc = 9 / 4 ∧
      centerManifoldMu bistableSwitchVecField switchVc switchVc = 9 * (3 : ℝ) ^ (1 / 4 : ℝ) / 4 ∧
      centerManifoldNu bistableSwitchVecField switchVc switchVc = -20 / 9 ∧
      (∀ c U eps, bistableSwitchVecField (switchSwap c) (switchSwap U) eps =
        switchSwap (bistableSwitchVecField c U eps)) :=
  ⟨bistableSwitchVecField_zero, contDiffAt_four_bistableSwitchVecField,
    isCriticalJacobian_bistableSwitchVecField, isPitchforkDegeneracy_bistableSwitchVecField,
    isCriticalControllable_bistableSwitchVecField, criticalControlCoupling_bistableSwitchVecField,
    centerManifoldMu_bistableSwitchVecField, centerManifoldNu_bistableSwitchVecField,
    bistableSwitchVecField_equivariant⟩

end AssumptionsVerification

end

end Papers.arxiv_2607_16188
