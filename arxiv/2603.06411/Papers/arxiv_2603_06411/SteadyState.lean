module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.SteadyStateBounds

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence, Uniqueness, and Singular-Perturbation Estimates for Steady-State Profiles

This module proves Proposition 2.1 and Equations (6)–(8) of Hayat–Lichtlé
(`arXiv:2603.06411v1`): for sufficiently small viscosity
`μ ∈ (0, μ*)`, there exists a unique `C²` subcritical steady-state solution `(H*(μ), V*(μ))` on
`[0, L]` with `H*(μ, 0) = H₀`, `V*(μ, 0) = V₀`, `V*_x(μ, 0) = 0`, satisfying `V*_x ≥ 0`,
`H* V* = H₀ V₀`, `O(μ)` deviations from `(H₀, V₀)`, `O(1)` second derivatives, and the
boundary-layer asymptotic expansions Equations (7)–(8).

## Main declarations

* `exists_unique_steadyState`: Proposition 2.1 and Equations (6)–(8).

## Source correspondence

* Section 2, Proposition 2.1 and Equations (6)–(8).
* Appendix C.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_06411

/-! ## Proposition 2.1 and Equations (6)–(8) -/

private lemma steadyState_at_mu
    {L g κ H₀ V₀ C₁ C_Vx2 μ : ℝ} (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ)
    (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub₀ : V₀ ^ 2 < g * H₀)
    (hC1_pos : 0 < C₁)
    (hC1_ge : 3 * (g * (H₀ * V₀) / (V₀ / 4) ^ 2) ^ 3 / (4 * (H₀ * V₀) ^ 2) + 1 / (V₀ / 4) ≤ C₁)
    (hC_Vx2_pos : 0 < C_Vx2)
    (hμ_pos : 0 < μ) (hμ_lt_one : μ < 1)
    (hμ_V : μ ≤ V₀ / (2 * (4 * C₁ * L / ((g * H₀ - V₀ ^ 2) / (3 * V₀)) + 1)))
    (hμ_H : μ ≤ H₀ / (2 * (2 * H₀ / V₀ * (4 * C₁ * L / ((g * H₀ - V₀ ^ 2) / (3 * V₀)) + 1) + 1)))
    (hμ_dz : μ ≤ ((g * H₀ - V₀ ^ 2) / (3 * V₀)) / (8 * C₁))
    (hμ_Γ : μ ≤ ((g * H₀ - V₀ ^ 2) / (3 * V₀)) /
      (2 * (2 * g * (H₀ * V₀) * (3 * V₀) / (V₀ / 2) ^ 4 + 1) *
        (4 * C₁ * L / ((g * H₀ - V₀ ^ 2) / (3 * V₀)) + 1)))
    (h_outer : ∀ μ' ∈ Ioo (0 : ℝ) 1, ∀ y_f z_f : ℝ → ℝ,
      ContDiff ℝ 2 y_f → ContDiff ℝ 1 z_f → (∀ x, 0 < y_f x) → z_f 0 = 0 →
      (∀ x ∈ Icc (0 : ℝ) L, V₀ / 4 ≤ y_f x ∧ y_f x ≤ g * (H₀ * V₀) / (V₀ / 4) ^ 2 ∧
        (g * H₀ - V₀ ^ 2) / (3 * V₀) ≤ steadyStateDamping g (H₀ * V₀) (y_f x) ∧
        |z_f x| ≤ (4 * C₁ / ((g * H₀ - V₀ ^ 2) / (3 * V₀))) * μ') →
      (∀ x ∈ Icc (0 : ℝ) L, deriv y_f x = z_f x ∧
        μ' * deriv z_f x = z_f x * (y_f x - g * (H₀ * V₀) / y_f x ^ 2) / 4 +
          3 * μ' * reducedFriction κ μ' (H₀ * V₀) (y_f x) * y_f x / (4 * (H₀ * V₀)) +
          μ' * z_f x ^ 2 / y_f x) →
      ∀ x ∈ Icc (0 : ℝ) L,
        |z_f x - (outerSlope g κ (H₀ * V₀) μ' (y_f x) -
          outerSlope g κ (H₀ * V₀) μ' (y_f 0) *
            Real.exp (-(1 / (4 * μ')) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (y_f s)))| ≤ C_Vx2 * μ' ^ 2)
    (y z V_f : ℝ → ℝ)
    (hy_cd2 : ContDiff ℝ 2 y) (hz_cd1 : ContDiff ℝ 1 z)
    (hy0 : y 0 = V₀) (hz0 : z 0 = 0)
    (hyz_inv : ∀ x ∈ Icc (0 : ℝ) L,
      (y x, z x) ∈ invariantDomain g (H₀ * V₀) (V₀ / 4) 1 ((g * H₀ - V₀ ^ 2) / (3 * V₀)))
    (hyz_ode : ∀ x ∈ Icc (0 : ℝ) L, deriv y x = z x ∧
      μ * deriv z x = z x * (y x - g * (H₀ * V₀) / y x ^ 2) / 4 +
        3 * μ * reducedFriction κ μ (H₀ * V₀) (y x) * y x / (4 * (H₀ * V₀)) +
        μ * z x ^ 2 / y x)
    (hyz_uniq : ∀ y' z' : ℝ → ℝ, ContDiff ℝ 2 y' → ContDiff ℝ 1 z' →
      y' 0 = V₀ → z' 0 = 0 →
      (∀ x ∈ Icc (0 : ℝ) L,
        (y' x, z' x) ∈ invariantDomain g (H₀ * V₀) (V₀ / 4) 1 ((g * H₀ - V₀ ^ 2) / (3 * V₀))) →
      (∀ x ∈ Icc (0 : ℝ) L, deriv y' x = z' x ∧
        μ * deriv z' x = z' x * (y' x - g * (H₀ * V₀) / y' x ^ 2) / 4 +
          3 * μ * reducedFriction κ μ (H₀ * V₀) (y' x) * y' x / (4 * (H₀ * V₀)) +
          μ * z' x ^ 2 / y' x) →
      EqOn y' y (Icc (0 : ℝ) L) ∧ EqOn z' z (Icc (0 : ℝ) L))
    (hyz_ybd : ∀ x ∈ Icc (0 : ℝ) L, |y x - V₀| ≤
      4 * μ / ((g * H₀ - V₀ ^ 2) / (3 * V₀)) *
        (1 - Real.exp (-((g * H₀ - V₀ ^ 2) / (3 * V₀)) * x / (4 * μ))) * |(0 : ℝ)| +
      C₁ * (4 * μ / ((g * H₀ - V₀ ^ 2) / (3 * V₀))) *
        (x - (4 * μ / ((g * H₀ - V₀ ^ 2) / (3 * V₀))) *
          (1 - Real.exp (-((g * H₀ - V₀ ^ 2) / (3 * V₀)) * x / (4 * μ)))))
    (hyz_zbd : ∀ x ∈ Icc (0 : ℝ) L, |z x| ≤
      |(0 : ℝ)| * Real.exp (-((g * H₀ - V₀ ^ 2) / (3 * V₀)) * x / (4 * μ)) +
      C₁ * (4 * μ / ((g * H₀ - V₀ ^ 2) / (3 * V₀))) *
        (1 - Real.exp (-((g * H₀ - V₀ ^ 2) / (3 * V₀)) * x / (4 * μ))))
    (hyz_zpos : ∀ x ∈ Icc (0 : ℝ) L, z x = 0 → 0 < deriv z x)
    (hV_cd2 : ContDiff ℝ 2 V_f)
    (hV_eqOn_y : EqOn V_f y (Icc (0 : ℝ) L))
    (hV_pos_all : ∀ t : ℝ, 0 < V_f t) :
    let Q₀ := H₀ * V₀
    let c_y := V₀ / 4
    let ε := (g * H₀ - V₀ ^ 2) / (3 * V₀)
    let C_V := 4 * C₁ * L / ε + 1
    let C_H := 2 * H₀ / V₀ * C_V + 1
    let C_Vx1 := 4 * C₁ / ε + 1
    let C_Hx1 := 4 * Q₀ / V₀ ^ 2 * C_Vx1 + 1
    let y_hi := g * Q₀ / c_y ^ 2
    let C_Vxx0 := (C_Vx1 * y_hi / 4 + 3 * y_hi ^ 3 / (4 * Q₀ ^ 2) + C_Vx1 ^ 2 / c_y) + 1
    let C_Hxx0 := 2 * Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3 + 1
    let C_Γ_lo := ε
    let C_Γ_hi := y_hi
    let C_Vxx1 := (C_Γ_hi / 4) * C_Vx2 + C_Vx1 ^ 2 / c_y + 1
    let H_f : ℝ → ℝ := fun x ↦ Q₀ / V_f x
    IsSteadyState L g κ μ H_f V_f ∧
    (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (H_f x) (V_f x)) ∧
    H_f 0 = H₀ ∧ V_f 0 = V₀ ∧ deriv V_f 0 = 0 ∧
    (∀ H' V' : ℝ → ℝ,
      IsSteadyState L g κ μ H' V' →
      (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (H' x) (V' x)) →
      H' 0 = H₀ → V' 0 = V₀ → deriv V' 0 = 0 →
      EqOn H' H_f (Icc (0 : ℝ) L) ∧ EqOn V' V_f (Icc (0 : ℝ) L)) ∧
    (∀ x ∈ Icc (0 : ℝ) L,
      0 ≤ deriv V_f x ∧
      H_f x * V_f x = H₀ * V₀ ∧
      V₀ / 2 ≤ V_f x ∧ V_f x ≤ 2 * V₀ ∧
      H₀ / 2 ≤ H_f x ∧ H_f x ≤ 2 * H₀ ∧
      C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (V_f x) ∧
      steadyStateDamping g (H₀ * V₀) (V_f x) ≤ C_Γ_hi ∧
      |V_f x - V₀| ≤ C_V * μ ∧
      |H_f x - H₀| ≤ C_H * μ ∧
      |deriv V_f x| ≤ C_Vx1 * μ ∧
      |deriv H_f x| ≤ C_Hx1 * μ ∧
      |deriv (deriv V_f) x| ≤ C_Vxx0 ∧
      |deriv (deriv H_f) x| ≤ C_Hxx0 ∧
      |deriv V_f x -
        (V_f x * frictionTerm κ μ (H_f x) (V_f x) /
            (H_f x * (g * H_f x - V_f x ^ 2)) -
          steadyStateC0 g κ μ H₀ V₀ * μ *
            Real.exp (-(1 / (4 * μ)) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (V_f s)))| ≤
        C_Vx2 * μ ^ 2 ∧
      |deriv (deriv V_f) x -
        (steadyStateC0 g κ μ H₀ V₀ / (4 * V_f x) *
          (g * H_f x - V_f x ^ 2) *
          Real.exp (-(1 / (4 * μ)) *
            ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (V_f s)))| ≤
        C_Vxx1 * μ) := by
  dsimp only
  set Q₀ := H₀ * V₀
  set c_y := V₀ / 4
  set ε := (g * H₀ - V₀ ^ 2) / (3 * V₀)
  set C_V := 4 * C₁ * L / ε + 1
  set C_H := 2 * H₀ / V₀ * C_V + 1
  set C_Vx1 := 4 * C₁ / ε + 1
  set C_Hx1 := 4 * Q₀ / V₀ ^ 2 * C_Vx1 + 1
  set y_hi := g * Q₀ / c_y ^ 2
  set C_Vxx0 := (C_Vx1 * y_hi / 4 + 3 * y_hi ^ 3 / (4 * Q₀ ^ 2) + C_Vx1 ^ 2 / c_y) + 1
  set C_Hxx0 := 2 * Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3 + 1
  set C_Γ_lo := ε
  set C_Γ_hi := y_hi
  set C_Vxx1 := (C_Γ_hi / 4) * C_Vx2 + C_Vx1 ^ 2 / c_y + 1
  let H_f : ℝ → ℝ := fun x ↦ Q₀ / V_f x
  have hQ₀ : 0 < Q₀ := mul_pos hH₀ hV₀
  have hc_y : 0 < c_y := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hsub₀) (by positivity)
  have hH_cd2 : ContDiff ℝ 2 H_f :=
    contDiff_const.div hV_cd2 (fun t ↦ (hV_pos_all t).ne')
  have hV0 : V_f 0 = V₀ := by rw [hV_eqOn_y ⟨le_rfl, hL.le⟩, hy0]
  have hH0 : H_f 0 = H₀ := by dsimp [H_f, Q₀]; rw [hV0]; field_simp
  have hHV_prod : ∀ x ∈ Icc (0 : ℝ) L, H_f x * V_f x = H₀ * V₀ := by
    intro x _; dsimp [H_f, Q₀]; field_simp [(hV_pos_all x).ne']
  have hdV_eq_z : ∀ x ∈ Icc (0 : ℝ) L, deriv V_f x = z x := by
    intro x hx
    have hd1 : HasDerivWithinAt V_f (deriv V_f x) (Icc 0 L) x :=
      (hV_cd2.differentiable two_ne_zero x).hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt y (z x) (Icc 0 L) x := by
      rw [← (hyz_ode x hx).1]
      exact (hy_cd2.differentiable two_ne_zero x).hasDerivAt.hasDerivWithinAt
    have hd1' := hd2.congr hV_eqOn_y (hV_eqOn_y hx)
    rw [← hd1.derivWithin (uniqueDiffOn_Icc hL x hx),
      hd1'.derivWithin (uniqueDiffOn_Icc hL x hx)]
  have hddV_eq_dz : ∀ x ∈ Icc (0 : ℝ) L, deriv (deriv V_f) x = deriv z x := by
    intro x hx
    have hd1 : HasDerivWithinAt (deriv V_f) (deriv (deriv V_f) x) (Icc 0 L) x :=
      (((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2.differentiable
        one_ne_zero x).hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt z (deriv z x) (Icc 0 L) x :=
      (hz_cd1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
    have hd1' := hd2.congr hdV_eq_z (hdV_eq_z x hx)
    rw [← hd1.derivWithin (uniqueDiffOn_Icc hL x hx),
      hd1'.derivWithin (uniqueDiffOn_Icc hL x hx)]
  have hdV0 : deriv V_f 0 = 0 := by rw [hdV_eq_z 0 ⟨le_rfl, hL.le⟩, hz0]
  have hV_monotone : ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ deriv V_f x := fun x hx ↦ by
    rw [hdV_eq_z x hx]; exact nonneg_on_Icc_of_deriv_pos_at_zeros hL hz_cd1 hz0 hyz_zpos x hx
  have hV_inv : ∀ x ∈ Icc (0 : ℝ) L,
      (V_f x, deriv V_f x) ∈ invariantDomain g Q₀ c_y 1 ε :=
    fun x hx ↦ by rw [hV_eqOn_y hx, hdV_eq_z x hx]; exact hyz_inv x hx
  have hV_ode : ∀ x ∈ Icc (0 : ℝ) L,
      μ * deriv (deriv V_f) x =
        deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / 4 +
        3 * μ * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀) +
        μ * deriv V_f x ^ 2 / V_f x := fun x hx ↦ by
    rw [hddV_eq_dz x hx, hdV_eq_z x hx, hV_eqOn_y hx]; exact (hyz_ode x hx).2
  have hsub_all : ∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (H_f x) (V_f x) := by
    intro x hx; rw [isSubcritical_iff]
    have hΓ := (hV_inv x hx).2.1
    have hV_pos := hV_pos_all x
    have hΓ_eq :
        g * Q₀ / V_f x ^ 2 - V_f x = (g * H_f x - V_f x ^ 2) / V_f x := by
      dsimp [Q₀]; rw [← hHV_prod x hx]; field_simp [hV_pos.ne']
    rw [hΓ_eq] at hΓ
    have hmul := mul_pos (lt_trans hε hΓ) hV_pos
    rw [div_mul_cancel₀ _ hV_pos.ne'] at hmul; linarith
  have hdH_eq : ∀ x : ℝ, deriv H_f x = -Q₀ * deriv V_f x / V_f x ^ 2 := by
    intro x
    have hdv : HasDerivAt V_f (deriv V_f x) x :=
      (hV_cd2.differentiable two_ne_zero x).hasDerivAt
    have hd : HasDerivAt H_f (-Q₀ * deriv V_f x / V_f x ^ 2) x := by
      convert HasDerivAt.div (hasDerivAt_const x Q₀) hdv (hV_pos_all x).ne' using 1; ring
    exact hd.deriv
  have hddH_eq : ∀ x : ℝ,
      deriv (deriv H_f) x =
        -Q₀ * deriv (deriv V_f) x / V_f x ^ 2 +
          2 * Q₀ * deriv V_f x ^ 2 / V_f x ^ 3 := by
    intro x
    have hd1 : HasDerivAt (deriv V_f) (deriv (deriv V_f) x) x :=
      (((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2.differentiable one_ne_zero x).hasDerivAt
    have hd0 : HasDerivAt V_f (deriv V_f x) x :=
      (hV_cd2.differentiable two_ne_zero x).hasDerivAt
    have hd0_sq : HasDerivAt (fun t ↦ V_f t ^ 2) (2 * V_f x * deriv V_f x) x := by
      convert hd0.mul hd0 using 1
      · ext t; simp [sq]
      · ring
    have hq := HasDerivAt.div (hd1.const_mul (-Q₀)) hd0_sq
      (pow_ne_zero 2 (hV_pos_all x).ne')
    have heq : deriv H_f = fun t ↦ -Q₀ * deriv V_f t / V_f t ^ 2 := funext hdH_eq
    rw [heq]
    convert hq.deriv using 1
    field_simp [(hV_pos_all x).ne']; ring
  have hSteady : IsSteadyState L g κ μ H_f V_f := by
    refine ⟨hH_cd2, hV_cd2, fun x hx ↦ ⟨?_, hV_pos_all x⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp [H_f]; exact div_pos hQ₀ (hV_pos_all x)
    · have hprod_fun : (fun s ↦ H_f s * V_f s) = fun _ ↦ Q₀ := by
        ext s; dsimp [H_f]; field_simp [(hV_pos_all s).ne']
      rw [hprod_fun]; simp
    · have hHV_deriv :
          deriv (fun s ↦ H_f s * deriv V_f s) x =
            deriv H_f x * deriv V_f x + H_f x * deriv (deriv V_f) x :=
        (((hH_cd2.differentiable two_ne_zero x).hasDerivAt).mul
          ((((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2.differentiable
            one_ne_zero x).hasDerivAt)).deriv
      rw [hHV_deriv, hdH_eq x]
      have hf_rel : frictionTerm κ μ (H_f x) (V_f x) =
          3 * μ * reducedFriction κ μ Q₀ (V_f x) :=
        frictionTerm_div_eq_mul_reducedFriction hμ_pos.ne' (hV_pos_all x).ne'
      rw [hf_rel]
      have hH_eq : H_f x = Q₀ / V_f x := rfl
      rw [hH_eq]
      have hode_x := hV_ode x hx
      have hV_pos := hV_pos_all x
      have hmul :
          1 / 4 *
            (V_f x * deriv V_f x + g * (-Q₀ * deriv V_f x / V_f x ^ 2) +
              3 * μ * reducedFriction κ μ Q₀ (V_f x) / (Q₀ / V_f x) -
              4 * μ *
                (((-Q₀ * deriv V_f x / V_f x ^ 2) * deriv V_f x +
                  Q₀ / V_f x * deriv (deriv V_f) x) / (Q₀ / V_f x))) = 0 := by
        have h_alg :
            1 / 4 *
              (V_f x * deriv V_f x + g * (-Q₀ * deriv V_f x / V_f x ^ 2) +
                3 * μ * reducedFriction κ μ Q₀ (V_f x) / (Q₀ / V_f x) -
                4 * μ *
                  (((-Q₀ * deriv V_f x / V_f x ^ 2) * deriv V_f x +
                    Q₀ / V_f x * deriv (deriv V_f) x) / (Q₀ / V_f x))) =
            (deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / 4 +
              3 * μ * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀) +
              μ * deriv V_f x ^ 2 / V_f x) -
            μ * deriv (deriv V_f) x := by
          field_simp [hμ_pos.ne', hV_pos.ne', hQ₀.ne']; ring
        rw [h_alg, hode_x, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hV_diff_bound : ∀ x ∈ Icc (0 : ℝ) L, |V_f x - V₀| ≤ C_V * μ := by
    intro x hx; rw [hV_eqOn_y hx]
    have hyb := hyz_ybd x hx
    simp only [abs_zero] at hyb
    have hexp_nn : 0 ≤ (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
      have h1 : Real.exp (-ε * x / (4 * μ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hε, hx.1]) (by positivity))
      have h2 : 0 ≤ 1 - Real.exp (-ε * x / (4 * μ)) := by linarith only [h1]
      positivity
    have h1 : |y x - V₀| ≤ (4 * C₁ * L / ε) * μ := calc
      |y x - V₀| ≤ C₁ * (4 * μ / ε) * (x - (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) := by
          linarith only [hyb]
      _ ≤ C₁ * (4 * μ / ε) * L := by gcongr; linarith only [hx.2, hexp_nn]
      _ = (4 * C₁ * L / ε) * μ := by ring
    have hCV_def : C_V = 4 * C₁ * L / ε + 1 := rfl
    linarith only [h1, hCV_def, hμ_pos]
  have hdV_bound : ∀ x ∈ Icc (0 : ℝ) L, |deriv V_f x| ≤ C_Vx1 * μ := by
    intro x hx; rw [hdV_eq_z x hx]
    have hzb := hyz_zbd x hx
    simp only [abs_zero] at hzb
    have h1 : 1 - Real.exp (-ε * x / (4 * μ)) ≤ 1 := by
      linarith only [Real.exp_pos (-ε * x / (4 * μ))]
    have h2 : |z x| ≤ (4 * C₁ / ε) * μ := calc
      |z x| ≤ C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by linarith only [hzb]
      _ ≤ C₁ * (4 * μ / ε) * 1 := by gcongr
      _ = (4 * C₁ / ε) * μ := by ring
    have hCVx1_def : C_Vx1 = 4 * C₁ / ε + 1 := rfl
    linarith only [h2, hCVx1_def, hμ_pos]
  have hV_box : ∀ x ∈ Icc (0 : ℝ) L, V₀ / 2 ≤ V_f x ∧ V_f x ≤ 2 * V₀ := by
    intro x hx; have hdiff := abs_le.mp (hV_diff_bound x hx)
    have h1 : μ ≤ V₀ / (2 * C_V) := hμ_V
    rw [le_div_iff₀ (by positivity)] at h1
    exact ⟨by linarith only [hdiff.1, h1], by linarith only [hdiff.2, h1, hV₀]⟩
  have hH_diff_bound : ∀ x ∈ Icc (0 : ℝ) L, |H_f x - H₀| ≤ C_H * μ := by
    intro x hx; have hV_pos := hV_pos_all x
    have hdiff_eq : H_f x - H₀ = H₀ * (V₀ - V_f x) / V_f x := by
      dsimp [H_f, Q₀]; field_simp [hV_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hH₀, abs_of_pos hV_pos, abs_sub_comm]
    have h1 : H₀ * |V_f x - V₀| / V_f x ≤ (2 * H₀ / V₀ * C_V) * μ := calc
      H₀ * |V_f x - V₀| / V_f x ≤ H₀ * (C_V * μ) / (V₀ / 2) :=
        div_le_div₀ (by positivity) (by gcongr; exact hV_diff_bound x hx)
          (by positivity) (hV_box x hx).1
      _ = (2 * H₀ / V₀ * C_V) * μ := by ring
    have hCH_def : C_H = 2 * H₀ / V₀ * C_V + 1 := rfl
    linarith only [h1, hCH_def, hμ_pos]
  have hH_box : ∀ x ∈ Icc (0 : ℝ) L, H₀ / 2 ≤ H_f x ∧ H_f x ≤ 2 * H₀ := by
    intro x hx; have hdiff := abs_le.mp (hH_diff_bound x hx)
    have h1 : μ ≤ H₀ / (2 * C_H) := hμ_H
    rw [le_div_iff₀ (by positivity)] at h1
    exact ⟨by linarith only [hdiff.1, h1], by linarith only [hdiff.2, h1, hH₀]⟩
  have hΓ_box : ∀ x ∈ Icc (0 : ℝ) L,
      C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (V_f x) ∧
      steadyStateDamping g (H₀ * V₀) (V_f x) ≤ C_Γ_hi := by
    intro x hx; have hinv := hV_inv x hx; refine ⟨(hinv.2.1).le, ?_⟩
    rw [steadyStateDamping_def]
    have h1 : g * Q₀ / V_f x ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y)
        (by nlinarith only [hc_y, hinv.2.2.1])
    have hΓhi_def : C_Γ_hi = g * Q₀ / c_y ^ 2 := rfl
    linarith only [h1, hΓhi_def, hinv.1]
  have hdH_bound : ∀ x ∈ Icc (0 : ℝ) L, |deriv H_f x| ≤ C_Hx1 * μ := by
    intro x hx
    rw [hdH_eq x, abs_div, abs_mul, abs_neg, abs_of_pos hQ₀,
      abs_of_pos (sq_pos_of_pos (hV_pos_all x))]
    have hV_lo := (hV_box x hx).1
    have h1 : Q₀ * |deriv V_f x| / V_f x ^ 2 ≤ (4 * Q₀ / V₀ ^ 2 * C_Vx1) * μ := calc
      Q₀ * |deriv V_f x| / V_f x ^ 2 ≤ Q₀ * (C_Vx1 * μ) / (V₀ / 2) ^ 2 :=
        div_le_div₀ (by positivity) (by gcongr; exact hdV_bound x hx)
          (by positivity) (by nlinarith only [hV₀, hV_lo])
      _ = (4 * Q₀ / V₀ ^ 2 * C_Vx1) * μ := by ring
    have hCHx1_def : C_Hx1 = 4 * Q₀ / V₀ ^ 2 * C_Vx1 + 1 := rfl
    linarith only [h1, hCHx1_def, hμ_pos]
  have hddV_bound : ∀ x ∈ Icc (0 : ℝ) L, |deriv (deriv V_f) x| ≤ C_Vxx0 := by
    intro x hx; have hV_pos := hV_pos_all x; have hinv := hV_inv x hx
    have hmul : deriv (deriv V_f) x =
        deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / (4 * μ) +
        3 * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀) +
        deriv V_f x ^ 2 / V_f x := by
      have h1 : μ * deriv (deriv V_f) x =
          μ * (deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / (4 * μ) +
            3 * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀) +
            deriv V_f x ^ 2 / V_f x) := by
        rw [hV_ode x hx]; field_simp [hμ_pos.ne', hV_pos.ne', hQ₀.ne']
      exact mul_left_cancel₀ hμ_pos.ne' h1
    rw [hmul]
    have hy_le : V_f x ≤ y_hi := by
      have h1 : g * Q₀ / V_f x ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y)
          (by nlinarith only [hc_y, hinv.2.2.1])
      have hyhi_def : y_hi = g * Q₀ / c_y ^ 2 := rfl
      linarith only [h1, hyhi_def, hinv.2.1, hε]
    have ht1 : |deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / (4 * μ)| ≤
        C_Vx1 * y_hi / 4 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * μ)]
      have hΓ_abs : |V_f x - g * Q₀ / V_f x ^ 2| ≤ y_hi := by
        rw [abs_of_nonpos (by linarith only [hinv.2.1, hε])]
        have h1 : g * Q₀ / V_f x ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y)
            (by nlinarith only [hc_y, hinv.2.2.1])
        have hyhi_def : y_hi = g * Q₀ / c_y ^ 2 := rfl
        linarith only [h1, hyhi_def, hV_pos]
      calc
        |deriv V_f x| * |V_f x - g * Q₀ / V_f x ^ 2| / (4 * μ)
          ≤ (C_Vx1 * μ) * y_hi / (4 * μ) := by gcongr; exact hdV_bound x hx
        _ = C_Vx1 * y_hi / 4 := by field_simp [hμ_pos.ne']
    have ht2 : |3 * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀)| ≤
        3 * y_hi ^ 3 / (4 * Q₀ ^ 2) := by
      have hrf_nn : 0 ≤ reducedFriction κ μ Q₀ (V_f x) := by
        rw [reducedFriction_def]; positivity
      rw [abs_of_nonneg (by positivity)]
      have hrf_le : reducedFriction κ μ Q₀ (V_f x) ≤ V_f x ^ 2 / Q₀ := by
        rw [reducedFriction_def]
        have hden : κ * Q₀ ≤ 3 * μ * V_f x + κ * Q₀ := by
          have hpos3 : 0 < 3 * μ * V_f x := by positivity
          linarith only [hpos3]
        calc
          V_f x ^ 2 * κ / (3 * μ * V_f x + κ * Q₀) ≤ V_f x ^ 2 * κ / (κ * Q₀) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = V_f x ^ 2 / Q₀ := by field_simp [hκ.ne', hQ₀.ne']
      calc
        3 * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀)
          ≤ 3 * (V_f x ^ 2 / Q₀) * V_f x / (4 * Q₀) := by gcongr
        _ = 3 * V_f x ^ 3 / (4 * Q₀ ^ 2) := by ring
        _ ≤ 3 * y_hi ^ 3 / (4 * Q₀ ^ 2) := by gcongr
    have ht3 : |deriv V_f x ^ 2 / V_f x| ≤ C_Vx1 ^ 2 / c_y := by
      rw [abs_div, abs_of_pos hV_pos, abs_pow]
      have hsq : |deriv V_f x| ^ 2 ≤ C_Vx1 ^ 2 := by
        have hCVx1_pos : 0 < C_Vx1 := by positivity
        have hle1 : |deriv V_f x| ≤ C_Vx1 := by
          nlinarith only [hdV_bound x hx, hμ_lt_one, hCVx1_pos]
        nlinarith only [hle1, abs_nonneg (deriv V_f x)]
      exact div_le_div₀ (sq_nonneg _) hsq hc_y hinv.2.2.1
    have htri1 := abs_add_le
      (deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / (4 * μ) +
        3 * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀))
      (deriv V_f x ^ 2 / V_f x)
    have htri2 := abs_add_le
      (deriv V_f x * (V_f x - g * Q₀ / V_f x ^ 2) / (4 * μ))
      (3 * reducedFriction κ μ Q₀ (V_f x) * V_f x / (4 * Q₀))
    have hCVxx0_def :
        C_Vxx0 = (C_Vx1 * y_hi / 4 + 3 * y_hi ^ 3 / (4 * Q₀ ^ 2) + C_Vx1 ^ 2 / c_y) + 1 := rfl
    linarith only [htri1, htri2, ht1, ht2, ht3, hCVxx0_def]
  have hddH_bound : ∀ x ∈ Icc (0 : ℝ) L, |deriv (deriv H_f) x| ≤ C_Hxx0 := by
    intro x hx; rw [hddH_eq x]; have hV_lo := (hV_box x hx).1
    have h1 : |-Q₀ * deriv (deriv V_f) x / V_f x ^ 2| ≤ Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hQ₀,
        abs_of_pos (sq_pos_of_pos (hV_pos_all x))]
      exact div_le_div₀ (by positivity) (by gcongr; exact hddV_bound x hx)
        (by positivity) (by nlinarith only [hV₀, hV_lo])
    have h2 : |2 * Q₀ * deriv V_f x ^ 2 / V_f x ^ 3| ≤
        2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hQ₀,
        abs_of_pos (pow_pos (hV_pos_all x) 3), abs_pow]
      have hsq : |deriv V_f x| ^ 2 ≤ C_Vx1 ^ 2 := by
        have hCVx1_pos : 0 < C_Vx1 := by positivity
        have hle1 : |deriv V_f x| ≤ C_Vx1 := by
          nlinarith only [hdV_bound x hx, hμ_lt_one, hCVx1_pos]
        nlinarith only [hle1, abs_nonneg (deriv V_f x)]
      exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    have htri := abs_add_le (-Q₀ * deriv (deriv V_f) x / V_f x ^ 2)
      (2 * Q₀ * deriv V_f x ^ 2 / V_f x ^ 3)
    have hCHxx0_mul :
        C_Hxx0 = Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3 +
          (Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 + 1) := by dsimp [C_Hxx0]; ring
    have h1_nn : 0 ≤ Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 := by positivity
    linarith only [htri, h1, h2, h1_nn, hCHxx0_mul]
  have houter_apply : ∀ x ∈ Icc (0 : ℝ) L,
      |deriv V_f x -
        (V_f x * frictionTerm κ μ (H_f x) (V_f x) /
            (H_f x * (g * H_f x - V_f x ^ 2)) -
          steadyStateC0 g κ μ H₀ V₀ * μ *
            Real.exp (-(1 / (4 * μ)) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (V_f s)))| ≤
        C_Vx2 * μ ^ 2 := by
    intro x hx
    have hV_deriv_cd1 : ContDiff ℝ 1 (deriv V_f) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2
    have hbound_input : ∀ t ∈ Icc (0 : ℝ) L,
        c_y ≤ V_f t ∧ V_f t ≤ g * Q₀ / c_y ^ 2 ∧
        ε ≤ steadyStateDamping g Q₀ (V_f t) ∧
        |deriv V_f t| ≤ (4 * C₁ / ε) * μ := by
      intro t ht; have hinv := hV_inv t ht
      have hy_le : V_f t ≤ g * Q₀ / c_y ^ 2 := by
        have h1 : g * Q₀ / V_f t ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y)
            (by nlinarith only [hc_y, hinv.2.2.1])
        linarith only [h1, hinv.2.1, hε]
      have hzb := hyz_zbd t ht
      simp only [abs_zero] at hzb
      have h1 : 1 - Real.exp (-ε * t / (4 * μ)) ≤ 1 := by
        linarith only [Real.exp_pos (-ε * t / (4 * μ))]
      refine ⟨hinv.2.2.1, hy_le, (hinv.2.1).le, ?_⟩
      rw [hdV_eq_z t ht]
      calc |z t| ≤ C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * t / (4 * μ))) := by linarith only [hzb]
        _ ≤ C₁ * (4 * μ / ε) * 1 := by gcongr
        _ = (4 * C₁ / ε) * μ := by ring
    have hob := h_outer μ ⟨hμ_pos, hμ_lt_one⟩ V_f (deriv V_f)
      hV_cd2 hV_deriv_cd1 hV_pos_all hdV0 hbound_input (fun t ht ↦ ⟨rfl, hV_ode t ht⟩) x hx
    have hzhat_eq : ∀ t ∈ Icc (0 : ℝ) L,
        outerSlope g κ Q₀ μ (V_f t) =
          V_f t * frictionTerm κ μ (H_f t) (V_f t) /
            (H_f t * (g * H_f t - V_f t ^ 2)) := by
      intro t ht; have hV_pos := hV_pos_all t
      have hsub_pos : 0 < g * H_f t - V_f t ^ 2 := sub_pos.mpr (hsub_all t ht)
      have hf_rel := frictionTerm_div_eq_mul_reducedFriction (κ := κ) (Q₀ := Q₀) (y := V_f t)
        hμ_pos.ne' hV_pos.ne'
      have hH_eq : H_f t = Q₀ / V_f t := rfl
      rw [hH_eq, hf_rel]; simp only [outerSlope_def, steadyStateDamping_def]
      field_simp [hV_pos.ne', hQ₀.ne', hsub_pos.ne']
    have hzhat0_eq : outerSlope g κ Q₀ μ (V_f 0) = steadyStateC0 g κ μ H₀ V₀ * μ := by
      rw [hzhat_eq 0 ⟨le_rfl, hL.le⟩, hV0, hH0, steadyStateC0_def]
      field_simp [hμ_pos.ne', hH₀.ne', (sub_pos.mpr hsub₀).ne']
    rw [hzhat_eq x hx, hzhat0_eq] at hob; exact hob
  have h_eq8 : ∀ x ∈ Icc (0 : ℝ) L,
      |deriv (deriv V_f) x -
        (steadyStateC0 g κ μ H₀ V₀ / (4 * V_f x) *
          (g * H_f x - V_f x ^ 2) *
          Real.exp (-(1 / (4 * μ)) *
            ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (V_f s)))| ≤
        C_Vxx1 * μ := by
    intro x hx; have hV_pos := hV_pos_all x
    have hsub_pos : 0 < g * H_f x - V_f x ^ 2 := sub_pos.mpr (hsub_all x hx)
    have hf_rel : frictionTerm κ μ (H_f x) (V_f x) =
        3 * μ * reducedFriction κ μ Q₀ (V_f x) :=
      frictionTerm_div_eq_mul_reducedFriction hμ_pos.ne' hV_pos.ne'
    let zhat_x := V_f x * frictionTerm κ μ (H_f x) (V_f x) /
      (H_f x * (g * H_f x - V_f x ^ 2))
    let exp_x := Real.exp (-(1 / (4 * μ)) *
      ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (V_f s))
    have hddV_split :
        deriv (deriv V_f) x -
          (steadyStateC0 g κ μ H₀ V₀ / (4 * V_f x) *
            (g * H_f x - V_f x ^ 2) * exp_x) =
        -(steadyStateDamping g Q₀ (V_f x) / (4 * μ)) *
          (deriv V_f x - (zhat_x - steadyStateC0 g κ μ H₀ V₀ * μ * exp_x)) +
        deriv V_f x ^ 2 / V_f x := by
      have hode_x := hV_ode x hx
      have hmul : μ * (deriv (deriv V_f) x -
          (steadyStateC0 g κ μ H₀ V₀ / (4 * V_f x) *
            (g * H_f x - V_f x ^ 2) * exp_x)) =
        μ * (-(steadyStateDamping g Q₀ (V_f x) / (4 * μ)) *
          (deriv V_f x - (zhat_x - steadyStateC0 g κ μ H₀ V₀ * μ * exp_x)) +
          deriv V_f x ^ 2 / V_f x) := by
        have hH_eq : H_f x = Q₀ / V_f x := rfl
        have hsub_ne : Q₀ * g - V_f x ^ 3 ≠ 0 := by
          have h1 : g * (Q₀ / V_f x) - V_f x ^ 2 = (Q₀ * g - V_f x ^ 3) / V_f x := by
            field_simp [hV_pos.ne']
          rw [hH_eq, h1] at hsub_pos
          intro h0; rw [h0, zero_div] at hsub_pos; exact lt_irrefl 0 hsub_pos
        have hlin : μ * (deriv (deriv V_f) x -
            (steadyStateC0 g κ μ H₀ V₀ / (4 * V_f x) *
              (g * H_f x - V_f x ^ 2) * exp_x)) =
            μ * deriv (deriv V_f) x -
            μ * (steadyStateC0 g κ μ H₀ V₀ / (4 * V_f x) *
              (g * H_f x - V_f x ^ 2) * exp_x) := by ring
        rw [hlin, hode_x]; dsimp [zhat_x]; rw [steadyStateDamping_def, hf_rel, hH_eq]
        field_simp [hμ_pos.ne', hV_pos.ne', hQ₀.ne', hsub_pos.ne', hsub_ne]
        have hinv_eq : (Q₀ * g - V_f x ^ 3) * (Q₀ * g - V_f x ^ 3)⁻¹ = 1 :=
          mul_inv_cancel₀ hsub_ne
        linear_combination
          -(V_f x ^ 3 * μ * reducedFriction κ μ Q₀ (V_f x) * 3) * hinv_eq
      exact mul_left_cancel₀ hμ_pos.ne' hmul
    rw [hddV_split]; have hΓ_bounds := hΓ_box x hx
    have hΓ_pos : 0 < steadyStateDamping g Q₀ (V_f x) := lt_of_lt_of_le hε hΓ_bounds.1
    have ht1 :
        |-(steadyStateDamping g Q₀ (V_f x) / (4 * μ)) *
          (deriv V_f x - (zhat_x - steadyStateC0 g κ μ H₀ V₀ * μ * exp_x))| ≤
        (C_Γ_hi / 4) * C_Vx2 * μ := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hΓ_pos, abs_of_pos (by positivity : 0 < 4 * μ)]
      have ho := houter_apply x hx
      calc steadyStateDamping g Q₀ (V_f x) / (4 * μ) *
            |deriv V_f x - (zhat_x - steadyStateC0 g κ μ H₀ V₀ * μ * exp_x)|
          ≤ (C_Γ_hi / (4 * μ)) * (C_Vx2 * μ ^ 2) := by gcongr; exact hΓ_bounds.2
        _ = (C_Γ_hi / 4) * C_Vx2 * μ := by field_simp [hμ_pos.ne']
    have ht2 : |deriv V_f x ^ 2 / V_f x| ≤ (C_Vx1 ^ 2 / c_y) * μ := by
      rw [abs_div, abs_of_pos hV_pos, abs_pow]
      have hsq : |deriv V_f x| ^ 2 ≤ (C_Vx1 * μ) ^ 2 := by
        nlinarith only [hdV_bound x hx, abs_nonneg (deriv V_f x)]
      calc |deriv V_f x| ^ 2 / V_f x ≤ (C_Vx1 * μ) ^ 2 / c_y :=
          div_le_div₀ (sq_nonneg _) hsq hc_y (hV_inv x hx).2.2.1
        _ = (C_Vx1 ^ 2 / c_y) * μ * μ := by ring
        _ ≤ (C_Vx1 ^ 2 / c_y) * μ * 1 := by gcongr
        _ = (C_Vx1 ^ 2 / c_y) * μ := by ring
    have htri := abs_add_le
      (-(steadyStateDamping g Q₀ (V_f x) / (4 * μ)) *
        (deriv V_f x - (zhat_x - steadyStateC0 g κ μ H₀ V₀ * μ * exp_x)))
      (deriv V_f x ^ 2 / V_f x)
    have hCVxx1_mul : C_Vxx1 * μ = (C_Γ_hi / 4) * C_Vx2 * μ + C_Vx1 ^ 2 / c_y * μ + μ := by
      dsimp [C_Vxx1]; ring
    linarith only [htri, ht1, ht2, hCVxx1_mul, hμ_pos]
  refine ⟨hSteady, hsub_all, hH0, hV0, hdV0, ?_, fun x hx ↦
    ⟨hV_monotone x hx, hHV_prod x hx, (hV_box x hx).1, (hV_box x hx).2,
      (hH_box x hx).1, (hH_box x hx).2, (hΓ_box x hx).1, (hΓ_box x hx).2,
      hV_diff_bound x hx, hH_diff_bound x hx, hdV_bound x hx, hdH_bound x hx,
      hddV_bound x hx, hddH_bound x hx, houter_apply x hx, h_eq8 x hx⟩⟩
  intro H' V' hSteady' _ hH'0 hV'0 hdV'0
  have hsub_orig : IsSubcritical g H₀ V₀ := by rw [isSubcritical_iff]; exact hsub₀
  have hμV : (4 * C₁ * L / ε + 1) * μ ≤ V₀ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hμ_V; linarith only [hμ_V]
  have hμ_dz' : (4 * C₁ / ε) * μ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hμ_dz
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 2)]
    linarith only [hμ_dz]
  have hμ_Γ' : (2 * g * Q₀ * (3 * V₀) / (V₀ / 2) ^ 4 + 1) * ((4 * C₁ * L / ε + 1) * μ) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hμ_Γ
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith only [hμ_Γ]
  refine unique_steadyState_on_Icc hL hg hκ hH₀ hV₀ hsub_orig hμ_pos hC1_pos
    hC1_ge hμV hμ_dz' hμ_Γ'
    hSteady hH0 hV0 (fun x _ ↦ hV_pos_all x) (fun y' z' hy' hz' hy'0 hz'0 hinv' hode' ↦ ?_)
    hSteady' hH'0 hV'0 hdV'0
  obtain ⟨h1, h2⟩ := hyz_uniq y' z' hy' hz' hy'0 hz'0 hinv' hode'
  exact ⟨fun x hx ↦ (h1 hx).trans (hV_eqOn_y hx).symm,
    fun x hx ↦ (h2 hx).trans (hdV_eq_z x hx).symm⟩

/-- Existence, uniqueness, monotonicity, and singular-perturbation asymptotic estimates for
subcritical steady-state solutions `(H*, V*)` of the viscous Saint-Venant system on `[0, L]`
(Section 2, Proposition 2.1, and Equations (6)–(8)).

Given `L > 0`, `g > 0`, `κ > 0`, and subcritical inlet data `(H₀, V₀) ∈ (0, ∞)²` (`V₀² < g H₀`),
there exist `μ* > 0`, a family of steady-state profiles `(H*(μ), V*(μ))` for `μ ∈ (0, μ*)`, and
uniform constants independent of `μ` such that on `[0, L]`:
1. `(H*(μ), V*(μ))` is the unique `C²` steady-state solution with `H*(μ, 0) = H₀`, `V*(μ, 0) = V₀`,
   `V*_x(μ, 0) = 0`, and subcriticality `V*(μ, x)² < g H*(μ, x)`;
2. `V*_x(μ, x) ≥ 0` (`V*` is nondecreasing), `H*(μ, x) V*(μ, x) = H₀ V₀`, and `H*(μ, x)`,
   `V*(μ, x)`, and `Γ(V*(μ, x))` are bounded above and below by positive constants independent
   of `μ`;
3. `V* = V₀ + O(μ)`, `H* = H₀ + O(μ)`, `V*_x = O(μ)`, `H*_x = O(μ)`, `V*_{xx} = O(1)`,
   `H*_{xx} = O(1)`, and the boundary-layer expansions Equations (7)–(8) hold uniformly on
   `[0, L]` with `O(μ²)` and `O(μ)` remainders respectively. -/
theorem exists_unique_steadyState
    {L g κ H₀ V₀ : ℝ} (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ)
    (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub₀ : IsSubcritical g H₀ V₀) :
    ∃ μ_star > 0,
      ∃ Hstar Vstar : ℝ → ℝ → ℝ,
      ∃ C_V > 0, ∃ C_H > 0, ∃ C_Vx1 > 0, ∃ C_Hx1 > 0,
      ∃ C_Vxx0 > 0, ∃ C_Hxx0 > 0, ∃ C_Vx2 > 0, ∃ C_Vxx1 > 0,
      ∃ C_Γ_lo > 0, ∃ C_Γ_hi > 0,
      ∀ μ ∈ Ioo (0 : ℝ) μ_star,
        IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
        (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
        Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
        (∀ H' V' : ℝ → ℝ,
          IsSteadyState L g κ μ H' V' →
          (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (H' x) (V' x)) →
          H' 0 = H₀ → V' 0 = V₀ → deriv V' 0 = 0 →
          EqOn H' (Hstar μ) (Icc (0 : ℝ) L) ∧ EqOn V' (Vstar μ) (Icc (0 : ℝ) L)) ∧
        (∀ x ∈ Icc (0 : ℝ) L,
          0 ≤ deriv (Vstar μ) x ∧
          Hstar μ x * Vstar μ x = H₀ * V₀ ∧
          V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
          H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
          C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (Vstar μ x) ∧
          steadyStateDamping g (H₀ * V₀) (Vstar μ x) ≤ C_Γ_hi ∧
          |Vstar μ x - V₀| ≤ C_V * μ ∧
          |Hstar μ x - H₀| ≤ C_H * μ ∧
          |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
          |deriv (Hstar μ) x| ≤ C_Hx1 * μ ∧
          |deriv (deriv (Vstar μ)) x| ≤ C_Vxx0 ∧
          |deriv (deriv (Hstar μ)) x| ≤ C_Hxx0 ∧
          |deriv (Vstar μ) x -
            (Vstar μ x * frictionTerm κ μ (Hstar μ x) (Vstar μ x) /
                (Hstar μ x * (g * Hstar μ x - Vstar μ x ^ 2)) -
              steadyStateC0 g κ μ H₀ V₀ * μ *
                Real.exp (-(1 / (4 * μ)) *
                  ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
            C_Vx2 * μ ^ 2 ∧
          |deriv (deriv (Vstar μ)) x -
            (steadyStateC0 g κ μ H₀ V₀ / (4 * Vstar μ x) *
              (g * Hstar μ x - Vstar μ x ^ 2) *
              Real.exp (-(1 / (4 * μ)) *
                ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
            C_Vxx1 * μ) := by
  let Q₀ := H₀ * V₀
  have hQ₀ : 0 < Q₀ := mul_pos hH₀ hV₀
  let c_y := V₀ / 4
  let η := V₀ / 4
  let C_z : ℝ := 1
  let ε := (g * H₀ - V₀ ^ 2) / (3 * V₀)
  rw [isSubcritical_iff] at hsub₀
  have hc_y : 0 < c_y := by dsimp [c_y]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hC_z : 0 < C_z := zero_lt_one
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hsub₀) (by positivity)
  have hinit : (V₀, (0 : ℝ)) ∈ invariantDomain g Q₀ c_y C_z (2 * ε) := by
    rw [mem_invariantDomain_iff]
    refine ⟨hV₀, ?_, by dsimp [c_y]; linarith, by simp [C_z]⟩
    have h1 : g * Q₀ / V₀ ^ 2 - V₀ = (g * H₀ - V₀ ^ 2) / V₀ := by dsimp [Q₀]; field_simp
    rw [h1]; dsimp [ε]; rw [mul_div_assoc', gt_iff_lt, div_lt_div_iff₀ (by positivity) hV₀]
    nlinarith [sub_pos.mpr hsub₀]
  have hmargin : c_y + η ≤ V₀ := by dsimp [c_y, η]; linarith
  obtain ⟨μ_ode, hμ_ode_pos, C₁_raw, hC1_raw_pos, hode_sol_raw⟩ :=
    steadyStateODE_existence_and_bounds hL hg hκ hQ₀ hε hc_y hC_z hη
  let C₁ := max C₁_raw (3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) + 1 / c_y + 1)
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le hC1_raw_pos (le_max_left _ _)
  have hC1_ge :
      3 * (g * (H₀ * V₀) / (V₀ / 4) ^ 2) ^ 3 / (4 * (H₀ * V₀) ^ 2) + 1 / (V₀ / 4) ≤ C₁ := by
    have h1 : 3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) + 1 / c_y ≤
        3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) + 1 / c_y + 1 := by linarith
    exact le_trans h1 (le_max_right _ _)
  have hode_sol : ∀ μ ∈ Ioo 0 μ_ode, ∀ y₀ z₀ : ℝ,
      (y₀, z₀) ∈ invariantDomain g Q₀ c_y C_z (2 * ε) → c_y + η ≤ y₀ →
      ∃ y z : ℝ → ℝ, ContDiff ℝ 2 y ∧ ContDiff ℝ 1 z ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
        (∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain g Q₀ c_y C_z ε) ∧
        (∀ x ∈ Icc (0 : ℝ) L, deriv y x = z x ∧
          μ * deriv z x = z x * (y x - g * Q₀ / y x ^ 2) / 4 +
            3 * μ * reducedFriction κ μ Q₀ (y x) * y x / (4 * Q₀) + μ * z x ^ 2 / y x) ∧
        (∀ y' z' : ℝ → ℝ, ContDiff ℝ 2 y' → ContDiff ℝ 1 z' → y' 0 = y₀ → z' 0 = z₀ →
          (∀ x ∈ Icc (0 : ℝ) L, (y' x, z' x) ∈ invariantDomain g Q₀ c_y C_z ε) →
          (∀ x ∈ Icc (0 : ℝ) L, deriv y' x = z' x ∧
            μ * deriv z' x = z' x * (y' x - g * Q₀ / y' x ^ 2) / 4 +
              3 * μ * reducedFriction κ μ Q₀ (y' x) * y' x / (4 * Q₀) + μ * z' x ^ 2 / y' x) →
          EqOn y' y (Icc (0 : ℝ) L) ∧ EqOn z' z (Icc (0 : ℝ) L)) ∧
        (∀ x ∈ Icc (0 : ℝ) L, |y x - y₀| ≤
          4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))) * |z₀| +
            C₁ * (4 * μ / ε) * (x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))))) ∧
        (∀ x ∈ Icc (0 : ℝ) L, |z x| ≤
          |z₀| * Real.exp (-ε * x / (4 * μ)) +
            C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) ∧
        (∀ x₀ ∈ Icc (0 : ℝ) L, z x₀ = 0 → 0 < deriv z x₀) := by
    intro μ hμ y₀ z₀ hinv0 hm0
    obtain ⟨y, z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hode_sol_raw μ hμ y₀ z₀ hinv0 hm0
    refine ⟨y, z, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, h10⟩
    · intro x hx
      have hnonneg : 0 ≤ (4 * μ / ε) * (x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ)))) := by
        have hpos1 : 0 < 4 * μ / ε := div_pos (mul_pos (by norm_num) hμ.1) hε
        have hsub : 0 ≤ x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))) := by
          have hexp : 1 - ε * x / (4 * μ) ≤ Real.exp (-ε * x / (4 * μ)) := by
            have h1 := Real.add_one_le_exp (-ε * x / (4 * μ))
            have h2 : -ε * x / (4 * μ) = -(ε * x / (4 * μ)) := by ring
            linarith only [h1, h2]
          have hmul : 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))) ≤ x := by
            calc 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ)))
                ≤ 4 * μ / ε * (ε * x / (4 * μ)) := by gcongr; linarith only [hexp]
              _ = x := by field_simp [hμ.1.ne', hε.ne']
          linarith only [hmul]
        exact mul_nonneg hpos1.le hsub
      calc |y x - y₀|
          ≤ 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))) * |z₀| +
              C₁_raw * (4 * μ / ε) * (x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ)))) := h8 x hx
        _ ≤ 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))) * |z₀| +
              C₁ * (4 * μ / ε) * (x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ)))) := by
            have hle : C₁_raw ≤ C₁ := le_max_left _ _
            have hmul :
                C₁_raw * ((4 * μ / ε) * (x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))))) ≤
                  C₁ * ((4 * μ / ε) * (x - 4 * μ / ε * (1 - Real.exp (-ε * x / (4 * μ))))) :=
              mul_le_mul_of_nonneg_right hle hnonneg
            linarith only [hmul]
    · intro x hx
      have hnonneg : 0 ≤ (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
        have hpos1 : 0 < 4 * μ / ε := div_pos (mul_pos (by norm_num) hμ.1) hε
        have hexp : Real.exp (-ε * x / (4 * μ)) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hε, hx.1])
            (mul_nonneg (by norm_num) hμ.1.le))
        exact mul_nonneg hpos1.le (by linarith only [hexp])
      calc |z x|
          ≤ |z₀| * Real.exp (-ε * x / (4 * μ)) +
              C₁_raw * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := h9 x hx
        _ ≤ |z₀| * Real.exp (-ε * x / (4 * μ)) +
              C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
            have hle : C₁_raw ≤ C₁ := le_max_left _ _
            have hmul : C₁_raw * ((4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) ≤
                C₁ * ((4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) :=
              mul_le_mul_of_nonneg_right hle hnonneg
            linarith only [hmul]
  obtain ⟨C_Vx2, hC_Vx2_pos, h_outer⟩ :=
    outer_duhamel_bound (L := L) (C_z1 := 4 * C₁ / ε) hg hκ hQ₀ hc_y hε (by positivity)
  let C_V := 4 * C₁ * L / ε + 1
  let C_H := 2 * H₀ / V₀ * C_V + 1
  let C_Vx1 := 4 * C₁ / ε + 1
  let C_Hx1 := 4 * Q₀ / V₀ ^ 2 * C_Vx1 + 1
  let y_hi := g * Q₀ / c_y ^ 2
  let C_Vxx0 := (C_Vx1 * y_hi / 4 + 3 * y_hi ^ 3 / (4 * Q₀ ^ 2) + C_Vx1 ^ 2 / c_y) + 1
  let C_Hxx0 := 2 * Q₀ * C_Vxx0 / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3 + 1
  let C_Γ_lo := ε
  let C_Γ_hi := y_hi
  let C_Vxx1 := (C_Γ_hi / 4) * C_Vx2 + C_Vx1 ^ 2 / c_y + 1
  let L_Γ := 2 * g * Q₀ * (3 * V₀) / (V₀ / 2) ^ 4 + 1
  let μ_star := min μ_ode (min 1 (min (V₀ / (2 * C_V))
    (min (H₀ / (2 * C_H)) (min (ε / (8 * C₁)) (ε / (2 * L_Γ * C_V))))))
  have hμ_star_pos : 0 < μ_star := by
    dsimp [μ_star, L_Γ]
    refine lt_min hμ_ode_pos (lt_min zero_lt_one (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))) <;>
      positivity
  let rawSol : ℝ → (ℝ → ℝ) × (ℝ → ℝ) := fun μ ↦
    if hμ : μ ∈ Ioo (0 : ℝ) μ_star then
      let hμ' : μ ∈ Ioo 0 μ_ode := ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩
      let h_ex := hode_sol μ hμ' V₀ 0 hinit hmargin
      let y := Classical.choose h_ex
      let hy_ex := Classical.choose_spec h_ex
      let z := Classical.choose hy_ex
      let hz_spec := Classical.choose_spec hy_ex
      let hy_ext := Classical.choose
        (extend_positive_C2 hL hc_y (V₀ := V₀) hz_spec.1
          (fun x hx ↦ (hz_spec.2.2.2.2.1 x hx).2.2.1))
      (hy_ext, z)
    else (fun _ ↦ V₀, fun _ ↦ 0)
  let Vstar : ℝ → ℝ → ℝ := fun μ ↦ (rawSol μ).1
  let Hstar : ℝ → ℝ → ℝ := fun μ x ↦ Q₀ / Vstar μ x
  refine ⟨μ_star, hμ_star_pos, Hstar, Vstar,
    C_V, by dsimp [C_V]; positivity,
    C_H, by dsimp [C_H]; positivity,
    C_Vx1, by dsimp [C_Vx1]; positivity,
    C_Hx1, by dsimp [C_Hx1]; positivity,
    C_Vxx0, by dsimp [C_Vxx0, y_hi]; positivity,
    C_Hxx0, by dsimp [C_Hxx0]; positivity,
    C_Vx2, hC_Vx2_pos,
    C_Vxx1, by dsimp [C_Vxx1]; positivity,
    C_Γ_lo, hε,
    C_Γ_hi, by dsimp [C_Γ_hi, y_hi]; positivity,
    fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  have hμ_lt_one : μ < 1 := lt_of_lt_of_le hμ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hμ' : μ ∈ Ioo 0 μ_ode := ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩
  have hμ_V : μ ≤ V₀ / (2 * C_V) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hμ_H : μ ≤ H₀ / (2 * C_H) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hμ_dz : μ ≤ ε / (8 * C₁) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hμ_Γ : μ ≤ ε / (2 * L_Γ * C_V) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  set h_ex := hode_sol μ hμ' V₀ 0 hinit hmargin
  set y := Classical.choose h_ex
  set hy_ex := Classical.choose_spec h_ex
  set z := Classical.choose hy_ex
  set hz_spec := Classical.choose_spec hy_ex
  obtain ⟨hy_cd2, hz_cd1, hy0, hz0, hyz_inv, hyz_ode, hyz_uniq, hyz_ybd, hyz_zbd, hyz_zpos⟩ :=
    hz_spec
  set h_ext_ex := extend_positive_C2 hL hc_y (V₀ := V₀) hy_cd2 (fun x hx ↦ (hyz_inv x hx).2.2.1)
  set y_ext := Classical.choose h_ext_ex
  set hy_ext_spec := Classical.choose_spec h_ext_ex
  obtain ⟨hy_ext_cd2, hy_ext_eqOn, hy_ext_pos_all⟩ := hy_ext_spec
  have hV_eq_y_ext : Vstar μ = y_ext := by
    dsimp only [Vstar, rawSol]
    split_ifs
    rfl
  have hV_eqOn_y : EqOn (Vstar μ) y (Icc 0 L) := hV_eq_y_ext ▸ hy_ext_eqOn
  have hV_cd2 : ContDiff ℝ 2 (Vstar μ) := hV_eq_y_ext ▸ hy_ext_cd2
  have hV_pos_all : ∀ t : ℝ, 0 < Vstar μ t := fun t ↦
    lt_of_lt_of_le (lt_min hV₀ (half_pos hc_y)) (hV_eq_y_ext ▸ hy_ext_pos_all t)
  exact steadyState_at_mu hL hg hκ hH₀ hV₀ hsub₀ hC1_pos hC1_ge hC_Vx2_pos
    hμ_pos hμ_lt_one hμ_V hμ_H hμ_dz hμ_Γ h_outer y z (Vstar μ)
    hy_cd2 hz_cd1 hy0 hz0 hyz_inv hyz_ode hyz_uniq hyz_ybd hyz_zbd hyz_zpos
    hV_cd2 hV_eqOn_y hV_pos_all

end Papers.arxiv_2603_06411

end
