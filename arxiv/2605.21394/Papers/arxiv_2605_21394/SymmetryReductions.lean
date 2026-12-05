module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abbas Jaber Al Furaiji, Ghorbanali
   Haghighatdoost, Mustafa Bazghandi, "Similarity Solutions for the Flux limited Keller Segel
   System with Time Varying Chemical Decay Rate", arXiv:2605.21394 (arXiv:2605.21394v2),
   https://arxiv.org/abs/2605.21394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21394.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry Reductions and Exact Solutions of the FLKS System

Formalization of the symmetry reductions, invariant-surface conditions, closed-form homogeneous and
spatially affine exact solutions, pure gauge action, stationary and traveling-wave ODE reductions,
nonlocal reaction integral identity, and admissibility bounds of Section 6 of Al-Furaiji,
Haghighatdoost, and Bazghandi (`arXiv:2605.21394v2`) under standard Lean axioms.

## Source correspondence

`Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`):
Section 6.1.1 (`\eqref{eq:homogeneous-u}`, `\eqref{eq:homogeneous-v}`),
Section 6.1.2 (`\eqref{eq:mixed-solution}`),
Section 6.1.3 (pure gauge subalgebra),
Section 6.2.1 (`\eqref{eq:stationary-system}`),
Section 6.2.2 (`\eqref{eq:traveling-wave-system}`, integrated nonlocal reaction identity),
Section 6.3 (admissibility and positivity conditions).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology MeasureTheory
open scoped ContDiff
namespace Papers.arxiv_2605_21394
private lemma sp0 (w : ℝ → ℝ → ℝ) (a b : ℝ) :
    Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) ![a, b] =
      deriv (fun s ↦ w s b) a := by
  rw [Manifold.spatialPartial_def]
  let z₀ : Fin 2 → ℝ := ![a, b]; let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have heq : (fun τ : ℝ ↦ w ((z₀ + τ • e₀) 0) ((z₀ + τ • e₀) 1)) = fun τ ↦ w (a + τ) b := by
    funext s; simp [z₀, e₀]
  rw [show (fun τ : ℝ ↦ (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) (z₀ + τ • e₀)) =
    fun τ ↦ w (a + τ) b from heq, deriv_comp_const_add (fun s ↦ w s b) a 0, add_zero]
private lemma sp1 (w : ℝ → ℝ → ℝ) (a b : ℝ) :
    Manifold.spatialPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) ![a, b] =
      deriv (fun s ↦ w a s) b := by
  rw [Manifold.spatialPartial_def]
  let z₀ : Fin 2 → ℝ := ![a, b]; let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have heq : (fun τ : ℝ ↦ w ((z₀ + τ • e₁) 0) ((z₀ + τ • e₁) 1)) = fun τ ↦ w a (b + τ) := by
    funext s; simp [z₀, e₁]
  rw [show (fun τ : ℝ ↦ (fun z : Fin 2 → ℝ ↦ w (z 0) (z 1)) (z₀ + τ • e₁)) =
    fun τ ↦ w a (b + τ) from heq, deriv_comp_const_add (fun s ↦ w a s) b 0, add_zero]
private lemma spatialPartial_pairField_zero (u v : ℝ → ℝ → ℝ) (m : Fin 2) (x t : ℝ) :
    Manifold.spatialPartial m (fun y ↦ pairField u v y 0) ![x, t] =
      if m = 0 then deriv (fun s ↦ u s t) x else deriv (fun s ↦ u x s) t := by
  have heq : (fun y : Fin 2 → ℝ ↦ pairField u v y 0) = fun y ↦ u (y 0) (y 1) := by
    funext y; simp [pairField_zero_apply]
  rw [heq]; fin_cases m
  · simp [sp0]
  · simp [sp1]
private lemma spatialPartial_pairField_one (u v : ℝ → ℝ → ℝ) (m : Fin 2) (x t : ℝ) :
    Manifold.spatialPartial m (fun y ↦ pairField u v y 1) ![x, t] =
      if m = 0 then deriv (fun s ↦ v s t) x else deriv (fun s ↦ v x s) t := by
  have heq : (fun y : Fin 2 → ℝ ↦ pairField u v y 1) = fun y ↦ v (y 0) (y 1) := by
    funext y; simp [pairField_one_apply]
  rw [heq]; fin_cases m
  · simp [sp0]
  · simp [sp1]
private lemma isInvariantSurface_pairField_iff (X : Manifold.SystemPdeVectorField 2 2)
    (u v : ℝ → ℝ → ℝ) :
    X.IsInvariantSurface (pairField u v) ↔
      ∀ x t : ℝ,
        X.characteristic ![x, t] ![u x t, v x t]
          (fun β m ↦ if β = 0 then
              (if m = 0 then deriv (fun s ↦ u s t) x else deriv (fun s ↦ u x s) t)
            else
              (if m = 0 then deriv (fun s ↦ v s t) x else deriv (fun s ↦ v x s) t)) 0 = 0 ∧
        X.characteristic ![x, t] ![u x t, v x t]
          (fun β m ↦ if β = 0 then
              (if m = 0 then deriv (fun s ↦ u s t) x else deriv (fun s ↦ u x s) t)
            else
              (if m = 0 then deriv (fun s ↦ v s t) x else deriv (fun s ↦ v x s) t)) 1 = 0 := by
  rw [Manifold.SystemPdeVectorField.isInvariantSurface_iff]
  have hw_eq : ∀ x t : ℝ, pairField u v ![x, t] = ![u x t, v x t] := fun x t ↦ by
    ext α; fin_cases α <;> simp
  have hmat : ∀ x t : ℝ,
      (fun β (m : Fin 2) ↦ Manifold.spatialPartial m (fun y ↦ pairField u v y β) ![x, t]) =
        fun β m ↦ if β = 0 then
            (if m = 0 then deriv (fun s ↦ u s t) x else deriv (fun s ↦ u x s) t)
          else
            (if m = 0 then deriv (fun s ↦ v s t) x else deriv (fun s ↦ v x s) t) := fun x t ↦ by
    ext β m; fin_cases β
    · simpa using spatialPartial_pairField_zero u v m x t
    · simpa using spatialPartial_pairField_one u v m x t
  constructor
  · intro h x t
    have h0 := h ![x, t] 0; have h1 := h ![x, t] 1
    rw [hw_eq, hmat] at h0 h1; exact ⟨h0, h1⟩
  · intro h z α
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hz, hw_eq, hmat]
    fin_cases α
    · exact (h (z 0) (z 1)).1
    · exact (h (z 0) (z 1)).2
/-! ### 1. Spatial-translation reduction (Section 6.1.1) -/
/-- Characterization of the invariant-surface condition for `spaceTransGen = ∂_x` on
`pairField u v`: `u_x = 0` and `v_x = 0` everywhere. -/
theorem isInvariantSurface_spaceTransGen_iff (u v : ℝ → ℝ → ℝ) :
    spaceTransGen.toVectorField.IsInvariantSurface (pairField u v) ↔
      (∀ x t, deriv (fun s ↦ u s t) x = 0) ∧ (∀ x t, deriv (fun s ↦ v s t) x = 0) := by
  rw [isInvariantSurface_pairField_iff]
  simp only [Manifold.SystemPdeVectorField.characteristic_def, spaceTransGen_eta, spaceTransGen_xi,
    Pi.zero_apply, Fin.sum_univ_two, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    one_mul, zero_mul, add_zero, zero_sub, ↓reduceIte, one_ne_zero, neg_eq_zero]
  exact ⟨fun h ↦ ⟨fun x t ↦ (h x t).1, fun x t ↦ (h x t).2⟩, fun ⟨hu, hv⟩ x t ↦ ⟨hu x t, hv x t⟩⟩
/-- For spatially differentiable `(u, v)`, `spaceTransGen`-invariance holds if and only if
`u(x, t) = U(t)` and `v(x, t) = V(t)` depend only on `t`. -/
theorem isInvariantSurface_spaceTransGen_iff_exists {u v : ℝ → ℝ → ℝ}
    (hu : ∀ t, Differentiable ℝ (fun s ↦ u s t))
    (hv : ∀ t, Differentiable ℝ (fun s ↦ v s t)) :
    spaceTransGen.toVectorField.IsInvariantSurface (pairField u v) ↔
      ∃ U V : ℝ → ℝ, (∀ x t, u x t = U t) ∧ (∀ x t, v x t = V t) := by
  rw [isInvariantSurface_spaceTransGen_iff]
  constructor
  · rintro ⟨hux, hvx⟩
    refine ⟨fun t ↦ u 0 t, fun t ↦ v 0 t,
      fun x t ↦ is_const_of_deriv_eq_zero (hu t) (fun y ↦ hux y t) x 0,
      fun x t ↦ is_const_of_deriv_eq_zero (hv t) (fun y ↦ hvx y t) x 0⟩
  · rintro ⟨U, V, hu_eq, hv_eq⟩
    refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
    · rw [show (fun s ↦ u s t) = fun _ ↦ U t from funext fun s ↦ hu_eq s t, deriv_const]
    · rw [show (fun s ↦ v s t) = fun _ ↦ V t from funext fun s ↦ hv_eq s t, deriv_const]
/-- **Homogeneous PDE-to-ODE reduction**: `u(x, t) = U(t)` and `v(x, t) = V(t)` solve the FLKS
PDE if and only if `(U, V)` solves `U' = r U (1 - U / K)` and `τ V' + κ(t) V = U`. -/
theorem isClassicalFlksSolution_spatiallyHomogeneous_iff (D τ r K : ℝ) (κ U V : ℝ → ℝ) :
    IsClassicalFlksSolution D τ r K κ (fun _ t ↦ U t) (fun _ t ↦ V t) ↔
      (∀ t, deriv U t = r * U t * (1 - U t / K)) ∧ (∀ t, τ * deriv V t + κ t * V t = U t) := by
  rw [isClassicalFlksSolution_def]
  simp only [deriv_const, mul_zero, sub_zero, zero_add]
  constructor
  · rintro ⟨hu, hv⟩; refine ⟨fun t ↦ hu 0 t, fun t ↦ by have h := hv 0 t; linarith⟩
  · rintro ⟨hu, hv⟩; refine ⟨fun _ t ↦ hu t, fun _ t ↦ by have h := hv t; linarith⟩
/-- Explicit closed-form logistic cell density `U(t) = K u₀ / (u₀ + (K - u₀) exp(-r(t - t₀)))`. -/
noncomputable def homogeneousLogisticU (r K t₀ u₀ t : ℝ) : ℝ :=
  K * u₀ / (u₀ + (K - u₀) * Real.exp (-r * (t - t₀)))
/-- Definitional unfolding of `homogeneousLogisticU`. -/
lemma homogeneousLogisticU_def (r K t₀ u₀ t : ℝ) :
    homogeneousLogisticU r K t₀ u₀ t =
      K * u₀ / (u₀ + (K - u₀) * Real.exp (-r * (t - t₀))) := by rfl
/-- Algebraic equivalence between `homogeneousLogisticU` and the forward-exponential form
`K u₀ exp(r(t - t₀)) / (K + u₀ (exp(r(t - t₀)) - 1))` when the denominator does not vanish. -/
lemma homogeneousLogisticU_eq_exp_pos_form {r K t₀ u₀ t : ℝ}
    (hden : u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) ≠ 0) :
    homogeneousLogisticU r K t₀ u₀ t =
      K * u₀ * Real.exp (r * (t - t₀)) / (K + u₀ * (Real.exp (r * (t - t₀)) - 1)) := by
  have hmul : Real.exp (-r * (t - t₀)) * Real.exp (r * (t - t₀)) = 1 := by
    rw [← Real.exp_add]; simp
  have hden2 : K + u₀ * (Real.exp (r * (t - t₀)) - 1) ≠ 0 := by
    intro hzero; apply hden
    have heq : u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) =
        Real.exp (-r * (t - t₀)) * (K + u₀ * (Real.exp (r * (t - t₀)) - 1)) := by
      linear_combination -u₀ * hmul
    rw [heq, hzero, mul_zero]
  rw [homogeneousLogisticU_def, div_eq_div_iff hden hden2]
  calc K * u₀ * (K + u₀ * (Real.exp (r * (t - t₀)) - 1))
      = K * u₀ * (Real.exp (-r * (t - t₀)) * Real.exp (r * (t - t₀))) *
          (K + u₀ * (Real.exp (r * (t - t₀)) - 1)) := by rw [hmul, mul_one]
    _ = K * u₀ * Real.exp (r * (t - t₀)) *
          (Real.exp (-r * (t - t₀)) * (K + u₀ * (Real.exp (r * (t - t₀)) - 1))) := by ring
    _ = K * u₀ * Real.exp (r * (t - t₀)) * (u₀ + (K - u₀) * Real.exp (-r * (t - t₀))) := by
        congr 1; linear_combination u₀ * hmul
/-- Initial value `homogeneousLogisticU r K t₀ u₀ t₀ = u₀` whenever `K ≠ 0`. -/
@[simp] lemma homogeneousLogisticU_self {r K : ℝ} (hK : K ≠ 0) (t₀ u₀ : ℝ) :
    homogeneousLogisticU r K t₀ u₀ t₀ = u₀ := by
  rw [homogeneousLogisticU_def]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  field_simp [hK]; ring
/-- Global strict positivity of the logistic denominator for `0 < K`, `0 < u₀`, `u₀ ≤ K`. -/
lemma homogeneousLogisticU_denom_pos {K u₀ : ℝ} (hu₀ : 0 < u₀) (hle : u₀ ≤ K) (r t₀ t : ℝ) :
    0 < u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) := by
  have h1 : 0 ≤ (K - u₀) * Real.exp (-r * (t - t₀)) :=
    mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
  linarith
/-- Forward-time positivity of the logistic denominator for `0 < K`, `0 < u₀`, `0 ≤ r`, `t₀ ≤ t`. -/
lemma homogeneousLogisticU_denom_pos_forward {r K t₀ u₀ t : ℝ} (hK : 0 < K) (hu₀ : 0 < u₀)
    (hr : 0 ≤ r) (ht : t₀ ≤ t) :
    0 < u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) := by
  have hexp_pos : 0 < Real.exp (-r * (t - t₀)) := Real.exp_pos _
  have hle : Real.exp (-r * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
  nlinarith
/-- Pointwise derivative of `homogeneousLogisticU` when `K ≠ 0` and the denominator is nonzero. -/
theorem hasDerivAt_homogeneousLogisticU {r K t₀ u₀ t : ℝ} (hK : K ≠ 0)
    (hden : u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) ≠ 0) :
    HasDerivAt (homogeneousLogisticU r K t₀ u₀)
      (r * homogeneousLogisticU r K t₀ u₀ t * (1 - homogeneousLogisticU r K t₀ u₀ t / K)) t := by
  let d : ℝ → ℝ := fun s ↦ u₀ + (K - u₀) * Real.exp (-r * (s - t₀))
  have hd : HasDerivAt d (-(r * (K - u₀) * Real.exp (-r * (t - t₀)))) t := by
    have hlin : HasDerivAt (fun s ↦ -r * (s - t₀)) (-r) t := by
      simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul (-r)
    convert (hlin.exp.const_mul (K - u₀)).const_add u₀ using 1; ring
  have hquot := (hasDerivAt_const t (K * u₀)).div hd hden
  rw [show homogeneousLogisticU r K t₀ u₀ = fun s ↦ K * u₀ / d s from
    funext (homogeneousLogisticU_def r K t₀ u₀)]
  convert hquot using 1
  simp only [zero_mul, zero_sub, neg_mul]
  have hdne : d t ≠ 0 := hden
  have hr : r * (K - u₀) * Real.exp (-(r * (t - t₀))) = r * (d t - u₀) := by
    dsimp [d]; rw [← neg_mul]; ring
  rw [hr]; field_simp [hK, hdne]
/-- Logistic ODE satisfied by `homogeneousLogisticU` when `K ≠ 0` and the denominator is nonzero. -/
theorem homogeneousLogisticU_ode {r K t₀ u₀ t : ℝ} (hK : K ≠ 0)
    (hden : u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) ≠ 0) :
    deriv (homogeneousLogisticU r K t₀ u₀) t =
      r * homogeneousLogisticU r K t₀ u₀ t * (1 - homogeneousLogisticU r K t₀ u₀ t / K) :=
  (hasDerivAt_homogeneousLogisticU hK hden).deriv
/-- Explicit closed-form homogeneous chemoattractant profile
`V(t) = Θ_κ(t) * (v₀ + (1/τ) ∫_{t₀}^t U(s) / Θ_κ(s) ds)`. -/
noncomputable def homogeneousChemoV (τ : ℝ) (κ U : ℝ → ℝ) (t₀ v₀ t : ℝ) : ℝ :=
  decayFactor τ κ t₀ t * (v₀ + (1 / τ) * ∫ s in t₀..t, U s / decayFactor τ κ t₀ s)
/-- Definitional unfolding of `homogeneousChemoV`. -/
lemma homogeneousChemoV_def (τ : ℝ) (κ U : ℝ → ℝ) (t₀ v₀ t : ℝ) :
    homogeneousChemoV τ κ U t₀ v₀ t =
      decayFactor τ κ t₀ t * (v₀ + (1 / τ) * ∫ s in t₀..t, U s / decayFactor τ κ t₀ s) := by rfl
/-- Initial value `homogeneousChemoV τ κ U t₀ v₀ t₀ = v₀`. -/
@[simp] lemma homogeneousChemoV_self (τ : ℝ) (κ U : ℝ → ℝ) (t₀ v₀ : ℝ) :
    homogeneousChemoV τ κ U t₀ v₀ t₀ = v₀ := by
  simp [homogeneousChemoV_def, intervalIntegral.integral_same]
/-- Pointwise derivative of `homogeneousChemoV` for `τ ≠ 0` and continuous `κ, U`. -/
theorem hasDerivAt_homogeneousChemoV {τ : ℝ} (hτ : τ ≠ 0) {κ U : ℝ → ℝ}
    (hκ : Continuous κ) (hU : Continuous U) (t₀ v₀ t : ℝ) :
    HasDerivAt (homogeneousChemoV τ κ U t₀ v₀)
      ((U t - κ t * homogeneousChemoV τ κ U t₀ v₀ t) / τ) t := by
  let g : ℝ → ℝ := fun s ↦ U s / decayFactor τ κ t₀ s
  have hθ_cont : Continuous (decayFactor τ κ t₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_decayFactor τ hκ t₀ s).continuousAt
  have hg_cont : Continuous g := hU.div hθ_cont (decayFactor_ne_zero τ κ t₀)
  have hint : HasDerivAt (fun s ↦ ∫ r in t₀..s, g r) (g t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_cont.intervalIntegrable t₀ t) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cont.continuousAt).hasDerivAt
  have hbr : HasDerivAt (fun s ↦ v₀ + (1 / τ) * ∫ r in t₀..s, g r) ((1 / τ) * g t) t :=
    (hint.const_mul (1 / τ)).const_add v₀
  have hprod := (hasDerivAt_decayFactor τ hκ t₀ t).mul hbr
  rw [show homogeneousChemoV τ κ U t₀ v₀ =
    fun s ↦ decayFactor τ κ t₀ s * (v₀ + (1 / τ) * ∫ r in t₀..s, g r) from
    funext (homogeneousChemoV_def τ κ U t₀ v₀)]
  convert hprod using 1
  simp only [g]
  have hθ := decayFactor_ne_zero τ κ t₀ t
  field_simp [hτ, hθ]; ring
/-- Linear chemoattractant ODE `τ V'(t) + κ(t) V(t) = U(t)` for `homogeneousChemoV`. -/
theorem homogeneousChemoV_ode {τ : ℝ} (hτ : τ ≠ 0) {κ U : ℝ → ℝ}
    (hκ : Continuous κ) (hU : Continuous U) (t₀ v₀ t : ℝ) :
    τ * deriv (homogeneousChemoV τ κ U t₀ v₀) t + κ t * homogeneousChemoV τ κ U t₀ v₀ t = U t := by
  rw [(hasDerivAt_homogeneousChemoV hτ hκ hU t₀ v₀ t).deriv]; field_simp [hτ]; ring
/-- Continuity of `homogeneousLogisticU r K t₀ u₀` when its denominator never vanishes. -/
lemma continuous_homogeneousLogisticU {r K t₀ u₀ : ℝ}
    (hden : ∀ t, u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) ≠ 0) :
    Continuous (homogeneousLogisticU r K t₀ u₀) := by
  rw [show homogeneousLogisticU r K t₀ u₀ =
    fun t ↦ K * u₀ / (u₀ + (K - u₀) * Real.exp (-r * (t - t₀))) from
    funext (homogeneousLogisticU_def r K t₀ u₀)]
  exact continuous_const.div
    (continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))) hden
/-- **Spatially homogeneous exact solution**: for `τ ≠ 0`, `K ≠ 0`, continuous `κ`, and globally
nonvanishing logistic denominator, `(homogeneousLogisticU, homogeneousChemoV)` satisfies
`IsClassicalFlksSolution D τ r K κ`, `spaceTransGen`-invariance, and `(u₀, v₀)` at `t = t₀`. -/
theorem isClassicalFlksSolution_homogeneous {D τ r K : ℝ} (hτ : τ ≠ 0) (hK : K ≠ 0)
    {κ : ℝ → ℝ} (hκ : Continuous κ) {t₀ u₀ v₀ : ℝ}
    (hden : ∀ t, u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) ≠ 0) :
    let U := homogeneousLogisticU r K t₀ u₀
    let V := homogeneousChemoV τ κ U t₀ v₀
    IsClassicalFlksSolution D τ r K κ (fun _ t ↦ U t) (fun _ t ↦ V t) ∧
      spaceTransGen.toVectorField.IsInvariantSurface (pairField (fun _ t ↦ U t) (fun _ t ↦ V t)) ∧
      U t₀ = u₀ ∧ V t₀ = v₀ := by
  dsimp only
  refine ⟨(isClassicalFlksSolution_spatiallyHomogeneous_iff D τ r K κ _ _).mpr
    ⟨fun t ↦ homogeneousLogisticU_ode hK (hden t),
      fun t ↦ homogeneousChemoV_ode hτ hκ (continuous_homogeneousLogisticU hden) t₀ v₀ t⟩,
    (isInvariantSurface_spaceTransGen_iff _ _).mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    homogeneousLogisticU_self hK t₀ u₀, homogeneousChemoV_self τ κ _ t₀ v₀⟩
/-- Unconditional global corollary of `isClassicalFlksSolution_homogeneous` for `0 < K`, `0 < τ`,
and `0 < u₀ ≤ K` (requiring no separate denominator nonvanishing assumption). -/
theorem isClassicalFlksSolution_homogeneous_of_pos_le {D τ r K : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    {κ : ℝ → ℝ} (hκ : Continuous κ) {t₀ u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hle : u₀ ≤ K) :
    let U := homogeneousLogisticU r K t₀ u₀
    let V := homogeneousChemoV τ κ U t₀ v₀
    IsClassicalFlksSolution D τ r K κ (fun _ t ↦ U t) (fun _ t ↦ V t) ∧
      spaceTransGen.toVectorField.IsInvariantSurface (pairField (fun _ t ↦ U t) (fun _ t ↦ V t)) ∧
      U t₀ = u₀ ∧ V t₀ = v₀ :=
  isClassicalFlksSolution_homogeneous hτ.ne' hK.ne' hκ
    fun t ↦ (homogeneousLogisticU_denom_pos hu₀ hle r t₀ t).ne'
/-! ### 2. Mixed spatial--gauge invariance and spatially affine solutions (Section 6.1.2) -/
/-- Characterization of the invariant-surface condition for `spaceTransGen + σ • gaugeGen` on
`pairField u v`: `u_x = 0` and `v_x = σ * decayFactor τ κ t₀ t`. -/
theorem isInvariantSurface_mixedGaugeGen_iff (τ σ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) (u v : ℝ → ℝ → ℝ) :
    (spaceTransGen + σ • gaugeGen τ κ hκ t₀).toVectorField.IsInvariantSurface (pairField u v) ↔
      (∀ x t, deriv (fun s ↦ u s t) x = 0) ∧
      (∀ x t, deriv (fun s ↦ v s t) x = σ * decayFactor τ κ t₀ t) := by
  rw [isInvariantSurface_pairField_iff]
  have hchar : ∀ (w₁ : Fin 2 → Fin 2 → ℝ) (x t : ℝ) (α : Fin 2),
      (spaceTransGen + σ • gaugeGen τ κ hκ t₀).toVectorField.characteristic
        ![x, t] ![u x t, v x t] w₁ α =
        if α = 0 then -w₁ 0 0 else σ * decayFactor τ κ t₀ t - w₁ 1 0 := fun w₁ x t α ↦ by
    rw [Manifold.SystemPdeVectorField.characteristic_def]
    simp only [Manifold.SmoothSystemPdeVectorField.toVectorField_add,
      Manifold.SmoothSystemPdeVectorField.toVectorField_smul,
      Manifold.SystemPdeVectorField.add_xi, Manifold.SystemPdeVectorField.add_eta,
      Manifold.SystemPdeVectorField.smul_xi, Manifold.SystemPdeVectorField.smul_eta,
      spaceTransGen_xi, spaceTransGen_eta, gaugeGen_xi, gaugeGen_eta,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    fin_cases α <;> simp
  simp_rw [hchar]; simp only [↓reduceIte, one_ne_zero]
  exact ⟨fun h ↦ ⟨fun x t ↦ neg_eq_zero.mp (h x t).1, fun x t ↦ by linarith [(h x t).2]⟩,
    fun ⟨hu, hv⟩ x t ↦ ⟨by rw [hu x t, neg_zero], by rw [hv x t, sub_self]⟩⟩
/-- Under `x`-differentiability of `(u, v)`, invariance under `spaceTransGen + σ • gaugeGen` holds
if and only if `u(x, t) = U(t)` and `v(x, t) = σ * decayFactor τ κ t₀ t * x + ψ(t)`. -/
theorem isInvariantSurface_mixedGaugeGen_iff_exists (τ σ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) {u v : ℝ → ℝ → ℝ} (hu : ∀ t, Differentiable ℝ (fun s ↦ u s t))
    (hv : ∀ t, Differentiable ℝ (fun s ↦ v s t)) :
    (spaceTransGen + σ • gaugeGen τ κ hκ t₀).toVectorField.IsInvariantSurface (pairField u v) ↔
      ∃ U ψ : ℝ → ℝ, (∀ x t, u x t = U t) ∧
        (∀ x t, v x t = σ * decayFactor τ κ t₀ t * x + ψ t) := by
  rw [isInvariantSurface_mixedGaugeGen_iff]
  constructor
  · rintro ⟨hux, hvx⟩
    refine ⟨fun t ↦ u 0 t, fun t ↦ v 0 t,
      fun x t ↦ is_const_of_deriv_eq_zero (hu t) (fun y ↦ hux y t) x 0, fun x t ↦ ?_⟩
    let c := σ * decayFactor τ κ t₀ t
    let φ : ℝ → ℝ := fun y ↦ v y t - c * y
    have hφ_diff : Differentiable ℝ φ := (hv t).sub (differentiable_id.const_mul c)
    have hφ_deriv : ∀ y, deriv φ y = 0 := fun y ↦ by
      have hd := ((hv t y).hasDerivAt.sub ((hasDerivAt_id' y).const_mul c)).deriv
      change deriv φ y = _ at hd
      rw [hd, hvx y t, mul_one, sub_self]
    have hconst := is_const_of_deriv_eq_zero hφ_diff hφ_deriv x 0
    dsimp only [φ, c] at hconst; linarith
  · rintro ⟨U, ψ, hu_eq, hv_eq⟩
    refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
    · rw [show (fun s ↦ u s t) = fun _ ↦ U t from funext fun s ↦ hu_eq s t, deriv_const]
    · rw [show (fun s ↦ v s t) = fun s ↦ σ * decayFactor τ κ t₀ t * s + ψ t from
        funext fun s ↦ hv_eq s t]
      simp
/-- **Mixed spatial--gauge PDE-to-ODE reduction**: for `τ ≠ 0`, continuous `κ`, and differentiable
`ψ`, the spatially affine ansatz `u(x, t) = U(t)`, `v(x, t) = σ Θ_κ(t) x + ψ(t)` solves FLKS if and
only if `(U, ψ)` satisfies the homogeneous ODE system `U' = r U (1 - U / K)` and
`τ ψ' + κ(t) ψ = U`. -/
theorem isClassicalFlksSolution_mixedAnsatz_iff (D : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (r K σ t₀ : ℝ)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (U : ℝ → ℝ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) :
    IsClassicalFlksSolution D τ r K κ (fun _ t ↦ U t)
        (fun x t ↦ σ * decayFactor τ κ t₀ t * x + ψ t) ↔
      (∀ t, deriv U t = r * U t * (1 - U t / K)) ∧ (∀ t, τ * deriv ψ t + κ t * ψ t = U t) := by
  rw [isClassicalFlksSolution_def]
  have hux_zero : ∀ x t, deriv (fun y ↦ deriv (fun _ : ℝ ↦ U t) y) x = 0 := fun x t ↦ by simp
  have hvx_const : ∀ t y, deriv (fun s ↦ σ * decayFactor τ κ t₀ t * s + ψ t) y =
      σ * decayFactor τ κ t₀ t := fun t y ↦ by simp [deriv_add_const]
  have hvxx_zero : ∀ x t,
      deriv (fun y ↦ deriv (fun s ↦ σ * decayFactor τ κ t₀ t * s + ψ t) y) x = 0 := fun x t ↦ by
    rw [show (fun y ↦ deriv (fun s ↦ σ * decayFactor τ κ t₀ t * s + ψ t) y) =
      fun _ ↦ σ * decayFactor τ κ t₀ t from funext (hvx_const t), deriv_const]
  have hflux_zero : ∀ x t,
      deriv (fun y ↦ U t * fluxLimiter (deriv (fun s ↦ σ * decayFactor τ κ t₀ t * s + ψ t) y))
        x = 0 := fun x t ↦ by
    rw [show (fun y ↦ U t * fluxLimiter (deriv (fun s ↦ σ * decayFactor τ κ t₀ t * s + ψ t) y)) =
      fun _ ↦ U t * fluxLimiter (σ * decayFactor τ κ t₀ t) from
        funext fun y ↦ by rw [hvx_const t y], deriv_const]
  have hvt : ∀ x t,
      deriv (fun s ↦ σ * decayFactor τ κ t₀ s * x + ψ s) t =
        σ * x * deriv (decayFactor τ κ t₀) t + deriv ψ t := fun x t ↦ by
    have hd1 := ((hasDerivAt_decayFactor τ hκ t₀ t).const_mul σ).mul_const x
    have hd2 := (hψ t).hasDerivAt
    have hsum := hd1.add hd2
    rw [show (fun s ↦ σ * decayFactor τ κ t₀ s * x + ψ s) =
      (fun y ↦ σ * decayFactor τ κ t₀ y * x) + ψ from rfl, hsum.deriv,
      deriv_decayFactor τ hκ t₀ t]; ring
  have hcancel : ∀ x t,
      τ * (σ * x * deriv (decayFactor τ κ t₀) t + deriv ψ t) -
        (0 - κ t * (σ * decayFactor τ κ t₀ t * x + ψ t) + U t) =
      (τ * deriv ψ t + κ t * ψ t - U t) +
        σ * x * (τ * deriv (decayFactor τ κ t₀) t + κ t * decayFactor τ κ t₀ t) := fun _ _ ↦ by
    ring
  simp only [hux_zero, hvxx_zero, hflux_zero, hvt, mul_zero, sub_zero, zero_add]
  constructor
  · rintro ⟨hu, hv⟩
    refine ⟨fun t ↦ hu 0 t, fun t ↦ ?_⟩
    have h0 := hv 0 t; have hode := decayFactor_ode hτ hκ t₀ t; have hc := hcancel 0 t; linarith
  · rintro ⟨hu, hv⟩
    refine ⟨fun _ t ↦ hu t, fun x t ↦ ?_⟩
    have hode := decayFactor_ode hτ hκ t₀ t; have hc := hcancel x t
    have hvt_eq : τ * deriv ψ t + κ t * ψ t - U t = 0 := sub_eq_zero.mpr (hv t)
    rw [hvt_eq, hode, mul_zero, zero_add] at hc; linarith
/-- Explicit closed-form spatially affine chemoattractant profile
`v(x, t) = σ Θ_κ(t) x + homogeneousChemoV τ κ U t₀ v₀ t`. -/
noncomputable def mixedChemoV (τ σ : ℝ) (κ U : ℝ → ℝ) (t₀ v₀ x t : ℝ) : ℝ :=
  σ * decayFactor τ κ t₀ t * x + homogeneousChemoV τ κ U t₀ v₀ t
/-- Definitional unfolding of `mixedChemoV`. -/
lemma mixedChemoV_def (τ σ : ℝ) (κ U : ℝ → ℝ) (t₀ v₀ x t : ℝ) :
    mixedChemoV τ σ κ U t₀ v₀ x t =
      σ * decayFactor τ κ t₀ t * x + homogeneousChemoV τ κ U t₀ v₀ t := by rfl
/-- **Spatially inhomogeneous exact solution**: for `τ ≠ 0`, `K ≠ 0`, smooth `κ`, and
nonvanishing denominator, `(U(t), mixedChemoV ... x t)` solves FLKS, satisfies
`(spaceTransGen + σ • gaugeGen)`-invariance, and for `σ ≠ 0` has nonzero gradient `v_x` and
nonzero flux `F(v_x)` everywhere and is unbounded in `x` on `ℝ` at every fixed `t`. -/
theorem isClassicalFlksSolution_mixed {D τ r K : ℝ} (hτ : τ ≠ 0) (hK : K ≠ 0)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {t₀ u₀ v₀ : ℝ} (σ : ℝ)
    (hden : ∀ t, u₀ + (K - u₀) * Real.exp (-r * (t - t₀)) ≠ 0) :
    let U := homogeneousLogisticU r K t₀ u₀
    let v := mixedChemoV τ σ κ U t₀ v₀
    IsClassicalFlksSolution D τ r K κ (fun _ t ↦ U t) v ∧
      (spaceTransGen + σ • gaugeGen τ κ hκ t₀).toVectorField.IsInvariantSurface
        (pairField (fun _ t ↦ U t) v) ∧
      (σ ≠ 0 → ∀ x t, deriv (fun s ↦ v s t) x ≠ 0 ∧
        fluxLimiter (deriv (fun s ↦ v s t) x) ≠ 0) ∧
      (σ ≠ 0 → ∀ t M : ℝ, ∃ x : ℝ, M < |v x t|) := by
  dsimp only
  let U := homogeneousLogisticU r K t₀ u₀
  let ψ := homogeneousChemoV τ κ U t₀ v₀
  have hU_cont : Continuous U := continuous_homogeneousLogisticU hden
  have hψ_diff : Differentiable ℝ ψ := fun t ↦
    (hasDerivAt_homogeneousChemoV hτ hκ.continuous hU_cont t₀ v₀ t).differentiableAt
  have hv_fun : mixedChemoV τ σ κ U t₀ v₀ = fun x t ↦ σ * decayFactor τ κ t₀ t * x + ψ t :=
    funext fun x ↦ funext fun t ↦ mixedChemoV_def τ σ κ U t₀ v₀ x t
  have hsol : IsClassicalFlksSolution D τ r K κ (fun _ t ↦ U t) (mixedChemoV τ σ κ U t₀ v₀) := by
    rw [hv_fun]
    exact (isClassicalFlksSolution_mixedAnsatz_iff D hτ r K σ t₀ hκ.continuous U hψ_diff).mpr
      ⟨fun t ↦ homogeneousLogisticU_ode hK (hden t),
        fun t ↦ homogeneousChemoV_ode hτ hκ.continuous hU_cont t₀ v₀ t⟩
  have hinv : (spaceTransGen + σ • gaugeGen τ κ hκ t₀).toVectorField.IsInvariantSurface
      (pairField (fun _ t ↦ U t) (mixedChemoV τ σ κ U t₀ v₀)) := by
    rw [hv_fun]
    refine (isInvariantSurface_mixedGaugeGen_iff_exists τ σ κ hκ t₀
      (fun t ↦ differentiable_const (U t))
      (fun t ↦ (differentiable_id.const_mul (σ * decayFactor τ κ t₀ t)).add_const (ψ t))).mpr ?_
    exact ⟨U, ψ, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hvx_val : ∀ x t, deriv (fun s ↦ mixedChemoV τ σ κ U t₀ v₀ s t) x =
      σ * decayFactor τ κ t₀ t := fun x t ↦ by simp [mixedChemoV_def]
  refine ⟨hsol, hinv, fun hσ x t ↦ ?_, fun hσ t M ↦ ?_⟩
  · have hne : deriv (fun s ↦ mixedChemoV τ σ κ U t₀ v₀ s t) x ≠ 0 := by
      rw [hvx_val]; exact mul_ne_zero hσ (decayFactor_ne_zero τ κ t₀ t)
    refine ⟨hne, fun hF ↦ hne ?_⟩
    rw [fluxLimiter_def, div_eq_zero_iff] at hF
    exact hF.resolve_right (Real.sqrt_ne_zero'.mpr (by positivity))
  · let a := σ * decayFactor τ κ t₀ t
    have ha : a ≠ 0 := mul_ne_zero hσ (decayFactor_ne_zero τ κ t₀ t)
    refine ⟨(|M| + |ψ t| + 1) / a, ?_⟩
    have hval : mixedChemoV τ σ κ U t₀ v₀ ((|M| + |ψ t| + 1) / a) t = |M| + |ψ t| + 1 + ψ t := by
      rw [mixedChemoV_def]; change a * ((|M| + |ψ t| + 1) / a) + ψ t = _; field_simp [ha]
    rw [hval]
    have htri := abs_add_le (|M| + |ψ t| + 1 + ψ t) (-ψ t)
    have hsum : (|M| + |ψ t| + 1 + ψ t) + (-ψ t) = |M| + |ψ t| + 1 := by ring
    rw [hsum, abs_neg, abs_of_nonneg (by positivity)] at htri
    linarith [le_abs_self M]
/-! ### 3. Pure gauge subalgebra (Section 6.1.3) -/
/-- **Nonexistence of classical invariant graph solutions for `gaugeGen`**: since `decayFactor > 0`
never vanishes, no field `w` satisfies `(gaugeGen τ κ hκ t₀).toVectorField.IsInvariantSurface w`.
-/
theorem not_isInvariantSurface_gaugeGen (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ)
    (w : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    ¬ (gaugeGen τ κ hκ t₀).toVectorField.IsInvariantSurface w := by
  intro hinv
  have h1 := ((Manifold.SystemPdeVectorField.isInvariantSurface_iff
    (X := (gaugeGen τ κ hκ t₀).toVectorField)).mp hinv) ![0, t₀] 1
  rw [Manifold.SystemPdeVectorField.characteristic_def, gaugeGen_eta, gaugeGen_xi] at h1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Matrix.cons_val_one] at h1
  exact (decayFactor_ne_zero τ κ t₀ (![0, t₀] 1)) h1
/-- **One-parameter finite gauge action**: shifting `v` by `ε * decayFactor τ κ t₀ t` preserves
`IsClassicalFlksSolution D τ r K κ` whenever `τ ≠ 0`, `κ` is continuous, and `v` is
`t`-differentiable. -/
theorem isClassicalFlksSolution_add_gauge {D τ r K : ℝ} (hτ : τ ≠ 0) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {u v : ℝ → ℝ → ℝ} (hv_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ v x s) t)
    (t₀ ε : ℝ) (hsol : IsClassicalFlksSolution D τ r K κ u v) :
    IsClassicalFlksSolution D τ r K κ u (fun x t ↦ v x t + ε * decayFactor τ κ t₀ t) := by
  rw [isClassicalFlksSolution_def] at hsol ⊢; rcases hsol with ⟨hu_eq, hv_eq⟩
  have hvt : ∀ x t, deriv (fun s ↦ v x s + ε * decayFactor τ κ t₀ s) t =
      deriv (fun s ↦ v x s) t + ε * deriv (decayFactor τ κ t₀) t := fun x t ↦ by
    have hd := ((hv_t x t).hasDerivAt.add ((hasDerivAt_decayFactor τ hκ t₀ t).const_mul ε)).deriv
    rw [show (fun s ↦ v x s) + (fun y ↦ ε * decayFactor τ κ t₀ y) =
      fun s ↦ v x s + ε * decayFactor τ κ t₀ s from rfl] at hd
    rw [hd, deriv_decayFactor τ hκ t₀ t]
  have hv_sp : ∀ t, (fun y ↦ deriv (fun s ↦ v s t + ε * decayFactor τ κ t₀ t) y) =
      fun y ↦ deriv (fun s ↦ v s t) y := fun t ↦ funext fun y ↦ by
    rw [show (fun s ↦ v s t + ε * decayFactor τ κ t₀ t) =
      fun s ↦ (fun q ↦ v q t) s + ε * decayFactor τ κ t₀ t from rfl, deriv_add_const]
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
  · have hfl : (fun y ↦ u y t * fluxLimiter (deriv (fun s ↦ v s t + ε * decayFactor τ κ t₀ t) y)) =
        fun y ↦ u y t * fluxLimiter (deriv (fun s ↦ v s t) y) := funext fun y ↦ by
      rw [show deriv (fun s ↦ v s t + ε * decayFactor τ κ t₀ t) y = deriv (fun s ↦ v s t) y from
        congrFun (hv_sp t) y]
    rw [hfl]; exact hu_eq x t
  · rw [hvt x t, hv_sp t]
    have hode := decayFactor_ode hτ hκ t₀ t; have hbase := hv_eq x t
    linear_combination hbase + ε * hode
/-- Equivalence (`iff`) for the 1-parameter finite gauge action on `t`-differentiable fields. -/
theorem isClassicalFlksSolution_add_gauge_iff {D τ r K : ℝ} (hτ : τ ≠ 0) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {u v : ℝ → ℝ → ℝ} (hv_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ v x s) t)
    (t₀ ε : ℝ) :
    IsClassicalFlksSolution D τ r K κ u (fun x t ↦ v x t + ε * decayFactor τ κ t₀ t) ↔
      IsClassicalFlksSolution D τ r K κ u v := by
  constructor
  · intro h
    have hv'_t : ∀ x t, DifferentiableAt ℝ (fun s ↦ v x s + ε * decayFactor τ κ t₀ s) t :=
      fun x t ↦ (hv_t x t).add ((hasDerivAt_decayFactor τ hκ t₀ t).differentiableAt.const_mul ε)
    simpa [add_assoc] using isClassicalFlksSolution_add_gauge hτ hκ hv'_t t₀ (-ε) h
  · exact isClassicalFlksSolution_add_gauge hτ hκ hv_t t₀ ε
/-! ### 4. Stationary reduction for constant decay (Section 6.2.1) -/
/-- Characterization of the invariant-surface condition for `timeTransGen = ∂_t` on `pairField u v`:
`u_t = 0` and `v_t = 0` everywhere. -/
theorem isInvariantSurface_timeTransGen_iff (u v : ℝ → ℝ → ℝ) :
    timeTransGen.toVectorField.IsInvariantSurface (pairField u v) ↔
      (∀ x t, deriv (fun s ↦ u x s) t = 0) ∧ (∀ x t, deriv (fun s ↦ v x s) t = 0) := by
  rw [isInvariantSurface_pairField_iff]
  simp only [Manifold.SystemPdeVectorField.characteristic_def, timeTransGen_eta, timeTransGen_xi,
    Pi.zero_apply, Fin.sum_univ_two, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    one_mul, zero_mul, zero_add, zero_sub, ↓reduceIte, neg_eq_zero]
  exact ⟨fun h ↦ ⟨fun x t ↦ (h x t).1, fun x t ↦ (h x t).2⟩, fun ⟨hu, hv⟩ x t ↦ ⟨hu x t, hv x t⟩⟩
/-- Stationary ODE system for constant decay `κ ≡ κ₀`:
`D U''(x) - (U F(V'))'(x) + r U(x)(1 - U(x)/K) = 0` and `V''(x) - κ₀ V(x) + U(x) = 0`. -/
def IsStationaryFlksOdeSolution (D r K κ₀ : ℝ) (U V : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, D * deriv (deriv U) x - deriv (fun y ↦ U y * fluxLimiter (deriv V y)) x +
      r * U x * (1 - U x / K) = 0) ∧
  (∀ x : ℝ, deriv (deriv V) x - κ₀ * V x + U x = 0)
/-- Definitional unfolding of `IsStationaryFlksOdeSolution`. -/
lemma isStationaryFlksOdeSolution_def (D r K κ₀ : ℝ) (U V : ℝ → ℝ) :
    IsStationaryFlksOdeSolution D r K κ₀ U V ↔
      (∀ x : ℝ, D * deriv (deriv U) x - deriv (fun y ↦ U y * fluxLimiter (deriv V y)) x +
          r * U x * (1 - U x / K) = 0) ∧
      (∀ x : ℝ, deriv (deriv V) x - κ₀ * V x + U x = 0) := by rfl
/-- **Stationary PDE-to-ODE reduction**: `u(x, t) = U(x)` and `v(x, t) = V(x)` solve
`IsClassicalFlksSolution D τ r K (fun _ ↦ κ₀)` iff `(U, V)` solves `IsStationaryFlksOdeSolution`.
-/
theorem isClassicalFlksSolution_stationary_iff (D τ r K κ₀ : ℝ) (U V : ℝ → ℝ) :
    IsClassicalFlksSolution D τ r K (fun _ ↦ κ₀) (fun x _ ↦ U x) (fun x _ ↦ V x) ↔
      IsStationaryFlksOdeSolution D r K κ₀ U V := by
  rw [isClassicalFlksSolution_def, isStationaryFlksOdeSolution_def]
  simp only [deriv_const, mul_zero]
  exact ⟨fun ⟨hu, hv⟩ ↦ ⟨fun x ↦ by have h := hu x 0; linarith,
      fun x ↦ by have h := hv x 0; linarith⟩,
    fun ⟨hu, hv⟩ ↦ ⟨fun x _ ↦ by have h := hu x; linarith,
      fun x _ ↦ by have h := hv x; linarith⟩⟩
/-- Constant zero equilibrium `(0, 0)` satisfies `IsStationaryFlksOdeSolution` and FLKS. -/
theorem isStationaryFlksOdeSolution_zero (D τ r K κ₀ : ℝ) :
    IsStationaryFlksOdeSolution D r K κ₀ (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsClassicalFlksSolution D τ r K (fun _ ↦ κ₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hode : IsStationaryFlksOdeSolution D r K κ₀ (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun x ↦ by simp, fun x ↦ by simp⟩
  exact ⟨hode, (isClassicalFlksSolution_stationary_iff D τ r K κ₀ _ _).mpr hode⟩
/-- Positive carrying-capacity equilibrium `(K, K / κ₀)` satisfies `IsStationaryFlksOdeSolution` and
FLKS whenever `K ≠ 0` and `κ₀ ≠ 0`. -/
theorem isStationaryFlksOdeSolution_carryingCapacity (D τ r : ℝ) {K κ₀ : ℝ}
    (hK : K ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    IsStationaryFlksOdeSolution D r K κ₀ (fun _ ↦ K) (fun _ ↦ K / κ₀) ∧
      IsClassicalFlksSolution D τ r K (fun _ ↦ κ₀) (fun _ _ ↦ K) (fun _ _ ↦ K / κ₀) := by
  have hode : IsStationaryFlksOdeSolution D r K κ₀ (fun _ ↦ K) (fun _ ↦ K / κ₀) := by
    rw [isStationaryFlksOdeSolution_def]; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [show deriv (fun _ : ℝ ↦ K) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
        show deriv (fun _ : ℝ ↦ K / κ₀) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
      simp only [deriv_const, fluxLimiter_zero, mul_zero, sub_zero]; field_simp [hK]; ring
    · rw [show deriv (fun _ : ℝ ↦ K / κ₀) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
        deriv_const]; field_simp [hκ₀]; ring
  exact ⟨hode, (isClassicalFlksSolution_stationary_iff D τ r K κ₀ _ _).mpr hode⟩
/-! ### 5. Traveling-wave reduction, nonlocal reaction integral, and admissibility -/
/-- Characterization of the invariant-surface condition for `timeTransGen + c • spaceTransGen`
(`∂_t + c ∂_x`) on `pairField u v`: `u_t + c u_x = 0` and `v_t + c v_x = 0`. -/
theorem isInvariantSurface_travelingWaveGen_iff (c : ℝ) (u v : ℝ → ℝ → ℝ) :
    (timeTransGen + c • spaceTransGen).toVectorField.IsInvariantSurface (pairField u v) ↔
      (∀ x t, deriv (fun s ↦ u x s) t + c * deriv (fun s ↦ u s t) x = 0) ∧
      (∀ x t, deriv (fun s ↦ v x s) t + c * deriv (fun s ↦ v s t) x = 0) := by
  rw [isInvariantSurface_pairField_iff]
  have hchar : ∀ (w₁ : Fin 2 → Fin 2 → ℝ) (x t : ℝ) (α : Fin 2),
      (timeTransGen + c • spaceTransGen).toVectorField.characteristic
        ![x, t] ![u x t, v x t] w₁ α = -(c * w₁ α 0 + w₁ α 1) := fun w₁ x t α ↦ by
    rw [Manifold.SystemPdeVectorField.characteristic_def]
    simp only [Manifold.SmoothSystemPdeVectorField.toVectorField_add,
      Manifold.SmoothSystemPdeVectorField.toVectorField_smul,
      Manifold.SystemPdeVectorField.add_xi, Manifold.SystemPdeVectorField.add_eta,
      Manifold.SystemPdeVectorField.smul_xi, Manifold.SystemPdeVectorField.smul_eta,
      timeTransGen_xi, timeTransGen_eta, spaceTransGen_xi, spaceTransGen_eta,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [add_comm]
  simp_rw [hchar]; simp only [↓reduceIte, one_ne_zero]
  exact ⟨fun h ↦ ⟨fun x t ↦ by linarith [(h x t).1], fun x t ↦ by linarith [(h x t).2]⟩,
    fun ⟨hu, hv⟩ x t ↦ ⟨by linarith [hu x t], by linarith [hv x t]⟩⟩
/-- Any differentiable traveling-wave profile `(U(x - c t), V(x - c t))` satisfies the
invariant-surface condition for `timeTransGen + c • spaceTransGen`. -/
theorem isInvariantSurface_travelingWave_profile (c : ℝ) {U V : ℝ → ℝ}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V) :
    (timeTransGen + c • spaceTransGen).toVectorField.IsInvariantSurface
      (pairField (fun x t ↦ U (x - c * t)) (fun x t ↦ V (x - c * t))) := by
  rw [isInvariantSurface_travelingWaveGen_iff]
  have htx : ∀ (W : ℝ → ℝ) (hW : Differentiable ℝ W) (x t : ℝ),
      deriv (fun s ↦ W (x - c * s)) t + c * deriv (fun s ↦ W (s - c * t)) x = 0 := fun W hW x t ↦ by
    have hdt : HasDerivAt (fun s ↦ W (x - c * s)) (deriv W (x - c * t) * (-c)) t :=
      (hW _).hasDerivAt.comp t (by simpa using ((hasDerivAt_id' t).const_mul c).const_sub x)
    have hdx : HasDerivAt (fun s ↦ W (s - c * t)) (deriv W (x - c * t) * 1) x :=
      (hW _).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (c * t))
    rw [hdt.deriv, hdx.deriv]; ring
  exact ⟨htx U hU, htx V hV⟩
/-- Traveling-wave ODE system for constant decay `κ ≡ κ₀` and wave speed `c ∈ ℝ`:
`D U''(ξ) + c U'(ξ) - (U F(V'))'(ξ) + r U(ξ)(1 - U(ξ)/K) = 0` and
`V''(ξ) + c τ V'(ξ) - κ₀ V(ξ) + U(ξ) = 0`. -/
def IsTravelingWaveFlksOdeSolution (D τ r K κ₀ c : ℝ) (U V : ℝ → ℝ) : Prop :=
  (∀ ξ : ℝ, D * deriv (deriv U) ξ + c * deriv U ξ -
      deriv (fun ζ ↦ U ζ * fluxLimiter (deriv V ζ)) ξ + r * U ξ * (1 - U ξ / K) = 0) ∧
  (∀ ξ : ℝ, deriv (deriv V) ξ + c * τ * deriv V ξ - κ₀ * V ξ + U ξ = 0)
/-- Definitional unfolding of `IsTravelingWaveFlksOdeSolution`. -/
lemma isTravelingWaveFlksOdeSolution_def (D τ r K κ₀ c : ℝ) (U V : ℝ → ℝ) :
    IsTravelingWaveFlksOdeSolution D τ r K κ₀ c U V ↔
      (∀ ξ : ℝ, D * deriv (deriv U) ξ + c * deriv U ξ -
          deriv (fun ζ ↦ U ζ * fluxLimiter (deriv V ζ)) ξ + r * U ξ * (1 - U ξ / K) = 0) ∧
      (∀ ξ : ℝ, deriv (deriv V) ξ + c * τ * deriv V ξ - κ₀ * V ξ + U ξ = 0) := by rfl
/-- Zero speed `c = 0` in `IsTravelingWaveFlksOdeSolution` recovers `IsStationaryFlksOdeSolution`.
-/
@[simp] theorem isTravelingWaveFlksOdeSolution_zero_speed (D τ r K κ₀ : ℝ) (U V : ℝ → ℝ) :
    IsTravelingWaveFlksOdeSolution D τ r K κ₀ 0 U V ↔
      IsStationaryFlksOdeSolution D r K κ₀ U V := by
  simp [isTravelingWaveFlksOdeSolution_def, isStationaryFlksOdeSolution_def]
private lemma deriv_comp_sub_right (f : ℝ → ℝ) (a x : ℝ) :
    deriv (fun s ↦ f (s - a)) x = deriv f (x - a) := by
  by_cases hf : DifferentiableAt ℝ f (x - a)
  · have hd := (hf.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const a)).deriv
    change deriv (fun s ↦ f (s - a)) x = _ at hd; simpa using hd
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ f (s - a)) x := fun hg ↦ hf <| by
      have heq : ((fun s ↦ f (s - a)) ∘ fun z ↦ z + a) = f := funext fun z ↦ by simp
      exact heq ▸ (by simpa using hg : DifferentiableAt ℝ (fun s ↦ f (s - a)) ((x - a) + a)).comp
        (x - a) (differentiableAt_id.add_const a)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf]
/-- **Traveling-wave PDE-to-ODE reduction**: for `C²` profiles `U, V : ℝ → ℝ`,
`u(x, t) = U(x - c t)` and `v(x, t) = V(x - c t)` solve
`IsClassicalFlksSolution D τ r K (fun _ ↦ κ₀)` iff `(U, V)` solves
`IsTravelingWaveFlksOdeSolution D τ r K κ₀ c U V`. -/
theorem isClassicalFlksSolution_travelingWave_iff (D τ r K κ₀ c : ℝ) {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) :
    IsClassicalFlksSolution D τ r K (fun _ ↦ κ₀)
        (fun x t ↦ U (x - c * t)) (fun x t ↦ V (x - c * t)) ↔
      IsTravelingWaveFlksOdeSolution D τ r K κ₀ c U V := by
  have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hV_diff : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hderiv_t : ∀ (W : ℝ → ℝ) (hW : Differentiable ℝ W) (x t : ℝ),
      deriv (fun s ↦ W (x - c * s)) t = -c * deriv W (x - c * t) := fun W hW x t ↦ by
    have hd := ((hW (x - c * t)).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id' t).const_mul c).const_sub x)).deriv
    change deriv (fun s ↦ W (x - c * s)) t = _ at hd; rw [hd]; ring
  have hderiv_xx : ∀ (W : ℝ → ℝ) (x t : ℝ),
      deriv (fun y ↦ deriv (fun s ↦ W (s - c * t)) y) x = deriv (deriv W) (x - c * t) :=
    fun W x t ↦ by
      rw [show (fun y ↦ deriv (fun s ↦ W (s - c * t)) y) = fun y ↦ deriv W (y - c * t) from
        funext fun y ↦ deriv_comp_sub_right W (c * t) y, deriv_comp_sub_right]
  have hderiv_flux : ∀ x t : ℝ,
      deriv (fun y ↦ U (y - c * t) * fluxLimiter (deriv (fun s ↦ V (s - c * t)) y)) x =
        deriv (fun ζ ↦ U ζ * fluxLimiter (deriv V ζ)) (x - c * t) := fun x t ↦ by
    have hfn : (fun y ↦ U (y - c * t) * fluxLimiter (deriv (fun s ↦ V (s - c * t)) y)) =
        fun y ↦ (fun ζ ↦ U ζ * fluxLimiter (deriv V ζ)) (y - c * t) :=
      funext fun y ↦ by dsimp only; rw [deriv_comp_sub_right]
    rw [hfn]; exact deriv_comp_sub_right (fun ζ ↦ U ζ * fluxLimiter (deriv V ζ)) (c * t) x
  rw [isClassicalFlksSolution_def, isTravelingWaveFlksOdeSolution_def]
  constructor
  · rintro ⟨hu, hv⟩; refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
    · have h := hu ξ 0; rw [hderiv_t U hU_diff, hderiv_xx U, hderiv_flux] at h
      simp only [mul_zero, sub_zero] at h; linarith
    · have h := hv ξ 0; rw [hderiv_t V hV_diff, hderiv_xx V] at h
      simp only [mul_zero, sub_zero] at h; linarith
  · rintro ⟨hu, hv⟩; refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
    · have h := hu (x - c * t); rw [hderiv_t U hU_diff, hderiv_xx U, hderiv_flux]; linarith
    · have h := hv (x - c * t); rw [hderiv_t V hV_diff, hderiv_xx V]; linarith
/-- Integrated flux-plus-advection quantity `D U'(ξ) - U(ξ) F(V'(ξ)) + c U(ξ)` along a
traveling-wave profile. -/
noncomputable def travelingWaveFluxExpr (D c : ℝ) (U V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  D * deriv U ξ - U ξ * fluxLimiter (deriv V ξ) + c * U ξ
/-- Definitional unfolding of `travelingWaveFluxExpr`. -/
lemma travelingWaveFluxExpr_def (D c : ℝ) (U V : ℝ → ℝ) (ξ : ℝ) :
    travelingWaveFluxExpr D c U V ξ =
      D * deriv U ξ - U ξ * fluxLimiter (deriv V ξ) + c * U ξ := by rfl
/-- Exact derivative of `travelingWaveFluxExpr` along any `C²` traveling-wave solution:
`(D U' - U F(V') + c U)' = -r U (1 - U / K)`. -/
theorem hasDerivAt_travelingWaveFluxExpr {D τ r K κ₀ c : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : IsTravelingWaveFlksOdeSolution D τ r K κ₀ c U V) (ξ : ℝ) :
    HasDerivAt (travelingWaveFluxExpr D c U V) (-r * U ξ * (1 - U ξ / K)) ξ := by
  have hU1 : ContDiff ℝ 1 (deriv U) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) U from hU)).2.2
  have hV1 : ContDiff ℝ 1 (deriv V) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) V from hV)).2.2
  have hdU : HasDerivAt U (deriv U ξ) ξ := (hU.differentiable (by norm_num) ξ).hasDerivAt
  have hdUU : HasDerivAt (deriv U) (deriv (deriv U) ξ) ξ :=
    (hU1.differentiable (by norm_num) ξ).hasDerivAt
  have hflux_diff : DifferentiableAt ℝ (fun ζ ↦ U ζ * fluxLimiter (deriv V ζ)) ξ :=
    (hU.differentiable (by norm_num) ξ).mul
      ((contDiff_fluxLimiter.differentiable (by simp) _).comp ξ
        (hV1.differentiable (by norm_num) ξ))
  have hd_comb := ((hdUU.const_mul D).sub hflux_diff.hasDerivAt).add (hdU.const_mul c)
  rw [show travelingWaveFluxExpr D c U V =
    fun ζ ↦ D * deriv U ζ - U ζ * fluxLimiter (deriv V ζ) + c * U ζ from
    funext (travelingWaveFluxExpr_def D c U V)]
  convert hd_comb using 1
  have hode1 := ((isTravelingWaveFlksOdeSolution_def D τ r K κ₀ c U V).mp hode).1 ξ
  linarith
/-- **Nonlocal reaction integral identity** for traveling waves:
`(D U'(ξ) - U(ξ) F(V'(ξ)) + c U(ξ)) - (D U'(ξ₀) - U(ξ₀) F(V'(ξ₀)) + c U(ξ₀)) =
 - ∫ s in ξ₀..ξ, r * U s * (1 - U s / K)`. -/
theorem travelingWaveFluxExpr_sub_eq_neg_integral {D τ r K κ₀ c : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : IsTravelingWaveFlksOdeSolution D τ r K κ₀ c U V) (ξ₀ ξ : ℝ) :
    travelingWaveFluxExpr D c U V ξ - travelingWaveFluxExpr D c U V ξ₀ =
      - ∫ s in ξ₀..ξ, r * U s * (1 - U s / K) := by
  have hder : ∀ s ∈ Set.uIcc ξ₀ ξ,
      HasDerivAt (travelingWaveFluxExpr D c U V) (-r * U s * (1 - U s / K)) s :=
    fun s _ ↦ hasDerivAt_travelingWaveFluxExpr hU hV hode s
  have hint : IntervalIntegrable (fun s ↦ -r * U s * (1 - U s / K)) volume ξ₀ ξ :=
    ((continuous_const.mul hU.continuous).mul
      (continuous_const.sub (hU.continuous.div_const K))).intervalIntegrable ξ₀ ξ
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint,
    show (fun s ↦ -r * U s * (1 - U s / K)) = fun s ↦ -(r * U s * (1 - U s / K)) from
      funext fun s ↦ by ring, intervalIntegral.integral_neg]
/-- Strict non-constancy of `travelingWaveFluxExpr` for positive logistic growth (`r > 0`,
`0 < U < K` on `[ξ₀, ξ]`, `ξ₀ < ξ`): the reaction term prevents reduction to a pure conservation
first integral. -/
theorem travelingWaveFluxExpr_lt_of_logistic {D τ r K κ₀ c : ℝ} (hr : 0 < r) (hK : 0 < K)
    {U V : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : IsTravelingWaveFlksOdeSolution D τ r K κ₀ c U V) {ξ₀ ξ : ℝ} (hlt : ξ₀ < ξ)
    (hpos : ∀ s ∈ Set.Icc ξ₀ ξ, 0 < U s ∧ U s < K) :
    travelingWaveFluxExpr D c U V ξ < travelingWaveFluxExpr D c U V ξ₀ := by
  have hcont : ContinuousOn (fun s ↦ r * U s * (1 - U s / K)) (Set.Icc ξ₀ ξ) :=
    ((continuous_const.mul hU.continuous).mul
      (continuous_const.sub (hU.continuous.div_const K))).continuousOn
  have hnonneg : ∀ s ∈ Set.Ioc ξ₀ ξ, 0 ≤ r * U s * (1 - U s / K) := fun s hs ↦ by
    rcases hpos s ⟨hs.1.le, hs.2⟩ with ⟨hU0, hUK⟩
    exact mul_nonneg (mul_nonneg hr.le hU0.le) (sub_nonneg.mpr ((div_le_one hK).mpr hUK.le))
  have hpos_pt : ∃ s ∈ Set.Icc ξ₀ ξ, 0 < r * U s * (1 - U s / K) := by
    refine ⟨ξ, Set.right_mem_Icc.mpr hlt.le, ?_⟩
    rcases hpos ξ (Set.right_mem_Icc.mpr hlt.le) with ⟨hU0, hUK⟩
    exact mul_pos (mul_pos hr hU0) (sub_pos.mpr ((div_lt_one hK).mpr hUK))
  have hint_pos := intervalIntegral.integral_pos hlt hcont hnonneg hpos_pt
  have hid := travelingWaveFluxExpr_sub_eq_neg_integral hU hV hode ξ₀ ξ; linarith
/-- **Admissibility of `homogeneousLogisticU`**: for `0 < K` and `0 ≤ u₀ ≤ K`, `0 ≤ U(t) ≤ K`
for all `t ∈ ℝ`. -/
theorem homogeneousLogisticU_bounds {K u₀ : ℝ} (hK : 0 < K) (hu₀ : 0 ≤ u₀) (hle : u₀ ≤ K)
    (r t₀ t : ℝ) :
    0 ≤ homogeneousLogisticU r K t₀ u₀ t ∧ homogeneousLogisticU r K t₀ u₀ t ≤ K := by
  rw [homogeneousLogisticU_def]; by_cases h0 : u₀ = 0
  · subst h0; simp [hK.le]
  · have hden_pos := homogeneousLogisticU_denom_pos (lt_of_le_of_ne hu₀ (Ne.symm h0)) hle r t₀ t
    refine ⟨div_nonneg (mul_nonneg hK.le hu₀) hden_pos.le, (div_le_iff₀ hden_pos).mpr ?_⟩
    have h1 : 0 ≤ K * (K - u₀) * Real.exp (-r * (t - t₀)) :=
      mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hle)) (Real.exp_pos _).le
    linarith
/-- **Forward-time admissibility of `homogeneousLogisticU`**: when `0 < K`, `0 ≤ r`, `0 ≤ u₀`, and
`t₀ ≤ t`, `0 ≤ U(t)`. -/
theorem homogeneousLogisticU_nonneg_forward {r K t₀ u₀ t : ℝ} (hK : 0 < K) (hr : 0 ≤ r)
    (hu₀ : 0 ≤ u₀) (ht : t₀ ≤ t) : 0 ≤ homogeneousLogisticU r K t₀ u₀ t := by
  rw [homogeneousLogisticU_def]; by_cases h0 : u₀ = 0
  · subst h0; simp
  · exact div_nonneg (mul_nonneg hK.le hu₀)
      (homogeneousLogisticU_denom_pos_forward hK (lt_of_le_of_ne hu₀ (Ne.symm h0)) hr ht).le
/-- **Admissibility of `homogeneousChemoV`**: when `0 < τ`, `0 ≤ v₀`, `t₀ ≤ t`, and `0 ≤ U(s)` on
`[t₀, t]`, `homogeneousChemoV τ κ U t₀ v₀ t ≥ 0`. -/
theorem homogeneousChemoV_nonneg {τ : ℝ} (hτ : 0 < τ) (κ U : ℝ → ℝ) {t₀ v₀ t : ℝ}
    (hv₀ : 0 ≤ v₀) (ht : t₀ ≤ t) (hU_nonneg : ∀ s ∈ Set.Icc t₀ t, 0 ≤ U s) :
    0 ≤ homogeneousChemoV τ κ U t₀ v₀ t := by
  rw [homogeneousChemoV_def]
  have hint : 0 ≤ ∫ s in t₀..t, U s / decayFactor τ κ t₀ s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      div_nonneg (hU_nonneg s hs) (decayFactor_pos τ κ t₀ s).le
  exact mul_nonneg (decayFactor_pos τ κ t₀ t).le (add_nonneg hv₀ (mul_nonneg (by positivity) hint))
end Papers.arxiv_2605_21394
