module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Joan
   Gimeno, Ernest Fontich, Santiago F. Elena, Josep Sardanyés, "Lag-Induced Critical Transitions
   to Extinction in Replicating Systems", arXiv:2603.02036 (v1),
   https://arxiv.org/abs/2603.02036v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02036.Models
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasispecies–RdRp Equilibria and Bifurcation Analysis

Equilibrium, non-vacuity, linearization, and errata proofs for the three-variable
quasispecies–RdRp delay differential equation (DDE) system analyzed in Turner, Crespo, Gimeno,
Fontich, Elena, and Sardanyés (`arXiv:2603.02036v1`).

## Main declarations

- `isQuasispeciesDDE_const_iff`: delay-independence of constant equilibrium trajectories.
- `isQuasispeciesEquilibrium_origin`, `eq_origin_of_x0_eq_zero`: full-extinction equilibrium
  `P₀ = (0, 0, 0)` and uniqueness on the invariant extinction plane `{x₀ = 0}`.
- `quasispeciesEquilibrium_reduced_relations`: exact algebraic reduction of nontrivial equilibria
  (`x₀ ≠ 0`) under the normalized parameterization `r₀ = 1`, `r₁ = r`, `ε₀ = ε₁ = εp = ε`.
- `isQuasispeciesEquilibrium_eqPlus`, `isQuasispeciesEquilibrium_eqMinus`: verification that the
  corrected quadratic roots `P₊` and `P₋` satisfy the equilibrium system.
- `quasispecies_benchmark_nonvacuity`: strict positivity of the discriminant and interior biological
  bounds `0 < x₀`, `0 < x₁`, `x₀ + x₁ < 1`, `0 < p < 1` at the benchmark parameters
  `(r, μ, γ, k, ε) = (1/2, 2/5, 9/10, 1, 1/20)`.
- `appendix2_formula_counterexample`: disproof of the unamended equilibrium formula printed in
  Appendix 2 at the same benchmark parameters.
- `quasispeciesJacOrigin`, `quasispeciesJacOrigin_det`, `quasispeciesJacOrigin_trace`,
  `quasispeciesJacOrigin_stable_signs`: instantaneous Jacobian at `P₀ = (0, 0, 0)`.

## Source correspondence

- `Sardanyes_et_al_PRE.tex`:
  - `\eqref{eq:DIviruses}` (lines 157–173) and *Lag-induced dynamical transition* (lines 176–178):
    `isQuasispeciesDDE_const_iff`, `isQuasispeciesEquilibrium_origin`, `eq_origin_of_x0_eq_zero`,
    `quasispeciesJacOrigin`.
  - Appendix 2 (lines 229–240): `quasispeciesEquilibrium_reduced_relations`,
    `isQuasispeciesEquilibrium_eqPlus`, `isQuasispeciesEquilibrium_eqMinus`,
    `quasispecies_benchmark_nonvacuity`, and `appendix2_formula_counterexample`.
-/

namespace Papers.arxiv_2603_02036

public section

open Set

/-! ### Delay-Independence of Constant Trajectories -/

/-- Constant trajectories `(x₀, x₁, p)` solve the quasispecies–RdRp DDE system for a given delay
`τ` if and only if `(x₀, x₁, p)` is a delay-independent equilibrium point. -/
theorem isQuasispeciesDDE_const_iff
    (r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p : ℝ) :
    IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ (fun _ ↦ x₀) (fun _ ↦ x₁) (fun _ ↦ p) ↔
      IsQuasispeciesEquilibrium r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p := by
  rw [isQuasispeciesDDE_iff, isQuasispeciesEquilibrium_iff, quasispeciesVecField_def]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h 0 (Set.mem_Ici.mpr le_rfl)
    exact ⟨h1.unique (hasDerivAt_const 0 x₀),
      h2.unique (hasDerivAt_const 0 x₁),
      h3.unique (hasDerivAt_const 0 p)⟩
  · rintro ⟨h1, h2, h3⟩ t _
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; exact hasDerivAt_const t x₀
    · rw [h2]; exact hasDerivAt_const t x₁
    · rw [h3]; exact hasDerivAt_const t p

/-! ### Extinction Equilibrium and Uniqueness on the Extinction Plane -/

/-- The origin `P₀ = (0, 0, 0)` is always an equilibrium of the quasispecies–RdRp system. -/
theorem isQuasispeciesEquilibrium_origin (r₀ r₁ μ γ k ε₀ ε₁ εp : ℝ) :
    IsQuasispeciesEquilibrium r₀ r₁ μ γ k ε₀ ε₁ εp 0 0 0 := by
  rw [isQuasispeciesEquilibrium_iff]
  norm_num

/-- `quasispeciesOrigin` satisfies `IsQuasispeciesEquilibrium` for all parameter values. -/
theorem isQuasispeciesEquilibrium_quasispeciesOrigin (r₀ r₁ μ γ k ε₀ ε₁ εp : ℝ) :
    IsQuasispeciesEquilibrium r₀ r₁ μ γ k ε₀ ε₁ εp
      quasispeciesOrigin.1 quasispeciesOrigin.2.1 quasispeciesOrigin.2.2 := by
  rw [quasispeciesOrigin_def]
  exact isQuasispeciesEquilibrium_origin r₀ r₁ μ γ k ε₀ ε₁ εp

/-- When mutant and polymerase decay rates are nonzero, `P₀ = (0, 0, 0)` is the unique
equilibrium of the quasispecies–RdRp system with `x₀ = 0`. -/
theorem eq_origin_of_x0_eq_zero
    {r₀ r₁ μ γ k ε₀ ε₁ εp x₁ p : ℝ}
    (hε₁ : ε₁ ≠ 0) (hεp : εp ≠ 0)
    (heq : IsQuasispeciesEquilibrium r₀ r₁ μ γ k ε₀ ε₁ εp 0 x₁ p) :
    x₁ = 0 ∧ p = 0 := by
  rw [isQuasispeciesEquilibrium_iff] at heq
  obtain ⟨_, h2, h3⟩ := heq
  have hp : p = 0 := by
    have : εp * p = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hεp
  have hx₁ : x₁ = 0 := by
    rw [hp] at h2
    have : ε₁ * x₁ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hε₁
  exact ⟨hx₁, hp⟩

/-! ### Nontrivial Equilibria in the Reduced Parameterization -/

/-- Under the normalized parameterization `r₀ = 1`, `r₁ = r`, `ε₀ = ε₁ = εp = ε`, any
non-extinction equilibrium (`x₀ ≠ 0`) determines `x₁` and `p` rationally in terms of `x₀` and
forces `x₀` to satisfy the reduced quadratic equation. -/
theorem quasispeciesEquilibrium_reduced_relations
    {r μ γ k ε x₀ x₁ p : ℝ}
    (hε : ε ≠ 0) (hx₀ : x₀ ≠ 0)
    (hβ : γ * (μ - 1) ≠ 0)
    (hαβ : r * (1 - γ) + γ * (μ - 1) ≠ 0)
    (hkx₀ : k * x₀ + ε ≠ 0)
    (heq : IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε x₀ x₁ p) :
    x₁ = -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀ ∧
    p = k * x₀ / (k * x₀ + ε) ∧
    (γ * (μ - 1)) * k * (r * (1 - γ) - γ) * x₀ ^ 2 -
      k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) * x₀ -
      ε ^ 2 * (r * (1 - γ) + γ * (μ - 1)) = 0 := by
  rw [isQuasispeciesEquilibrium_iff] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  have hp : p = k * x₀ / (k * x₀ + ε) := by
    rw [eq_div_iff hkx₀]
    linarith
  have hprod : p * (1 - x₀ - x₁) = -ε / (γ * (μ - 1)) := by
    rw [eq_div_iff hβ]
    have h1' : x₀ * ((1 - μ) * γ * p * (1 - x₀ - x₁) - ε) = 0 := by linarith
    have h1'' : (1 - μ) * γ * p * (1 - x₀ - x₁) - ε = 0 :=
      (mul_eq_zero.mp h1').resolve_left hx₀
    linarith
  have hx₁ : x₁ = -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀ := by
    have h2' : (p * (1 - x₀ - x₁)) * (μ * γ * x₀ + (1 - γ) * r * x₁) - ε * x₁ = 0 := by
      linarith
    rw [hprod] at h2'
    have h2'' : -ε * ((μ * γ * x₀ + (1 - γ) * r * x₁) + γ * (μ - 1) * x₁) = 0 := by
      have hmul :
          γ * (μ - 1) *
            ((-ε / (γ * (μ - 1))) * (μ * γ * x₀ + (1 - γ) * r * x₁) - ε * x₁) =
          -ε * ((μ * γ * x₀ + (1 - γ) * r * x₁) + γ * (μ - 1) * x₁) := by
        calc
          γ * (μ - 1) *
              ((-ε / (γ * (μ - 1))) * (μ * γ * x₀ + (1 - γ) * r * x₁) - ε * x₁)
              = (γ * (μ - 1) * (-ε / (γ * (μ - 1)))) *
                  (μ * γ * x₀ + (1 - γ) * r * x₁) -
                γ * (μ - 1) * (ε * x₁) := by ring
          _ = -ε * (μ * γ * x₀ + (1 - γ) * r * x₁) - γ * (μ - 1) * (ε * x₁) := by
                rw [mul_div_cancel₀ _ hβ]
          _ = -ε * ((μ * γ * x₀ + (1 - γ) * r * x₁) + γ * (μ - 1) * x₁) := by ring
      rw [← hmul, h2', mul_zero]
    have hlin : μ * γ * x₀ + (1 - γ) * r * x₁ + γ * (μ - 1) * x₁ = 0 :=
      (mul_eq_zero.mp h2'').resolve_left (neg_ne_zero.mpr hε)
    have hlin' : x₁ * (r * (1 - γ) + γ * (μ - 1)) = -(γ * μ * x₀) := by linarith
    calc
      x₁ = -(γ * μ * x₀) / (r * (1 - γ) + γ * (μ - 1)) := (eq_div_iff hαβ).mpr hlin'
      _ = -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀ := by ring
  refine ⟨hx₁, hp, ?_⟩
  have hsub := hprod
  rw [hp, hx₁] at hsub
  have hclear :
      (k * x₀ + ε) * ((r * (1 - γ) + γ * (μ - 1)) * ((γ * (μ - 1)) *
        ((k * x₀ / (k * x₀ + ε)) *
          (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) -
          -ε / (γ * (μ - 1))))) = 0 := by
    rw [sub_eq_zero.mpr hsub, mul_zero, mul_zero, mul_zero]
  have hpoly :
      (k * x₀ + ε) * ((r * (1 - γ) + γ * (μ - 1)) * ((γ * (μ - 1)) *
        ((k * x₀ / (k * x₀ + ε)) *
          (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) -
          -ε / (γ * (μ - 1))))) =
      -((γ * (μ - 1)) * k * (r * (1 - γ) - γ) * x₀ ^ 2 -
        k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) * x₀ -
        ε ^ 2 * (r * (1 - γ) + γ * (μ - 1))) := by
    have hstep1 :
        (γ * (μ - 1)) *
          ((k * x₀ / (k * x₀ + ε)) *
            (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) -
            -ε / (γ * (μ - 1))) =
        (γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
          (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) + ε := by
      calc
        (γ * (μ - 1)) *
            ((k * x₀ / (k * x₀ + ε)) *
              (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) -
              -ε / (γ * (μ - 1)))
            = (γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
                (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) -
              (γ * (μ - 1)) * (-ε / (γ * (μ - 1))) := by ring
        _ = (γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
              (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) + ε := by
              rw [mul_div_cancel₀ _ hβ]; ring
    rw [hstep1]
    have hstep2 :
        (r * (1 - γ) + γ * (μ - 1)) *
          ((γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
            (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) + ε) =
        (γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
          ((r * (1 - γ) + γ * (μ - 1)) * (1 - x₀) + γ * μ * x₀) +
          ε * (r * (1 - γ) + γ * (μ - 1)) := by
      calc
        (r * (1 - γ) + γ * (μ - 1)) *
            ((γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
              (1 - x₀ - -(γ * μ / (r * (1 - γ) + γ * (μ - 1))) * x₀) + ε)
            = (γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
                ((r * (1 - γ) + γ * (μ - 1)) * (1 - x₀) +
                  ((r * (1 - γ) + γ * (μ - 1)) *
                    (γ * μ / (r * (1 - γ) + γ * (μ - 1)))) * x₀) +
              ε * (r * (1 - γ) + γ * (μ - 1)) := by ring
        _ = (γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
              ((r * (1 - γ) + γ * (μ - 1)) * (1 - x₀) + γ * μ * x₀) +
              ε * (r * (1 - γ) + γ * (μ - 1)) := by
              rw [mul_div_cancel₀ _ hαβ]
    rw [hstep2]
    calc
      (k * x₀ + ε) *
          ((γ * (μ - 1)) * (k * x₀ / (k * x₀ + ε)) *
            ((r * (1 - γ) + γ * (μ - 1)) * (1 - x₀) + γ * μ * x₀) +
            ε * (r * (1 - γ) + γ * (μ - 1)))
          = (γ * (μ - 1)) * ((k * x₀ + ε) * (k * x₀ / (k * x₀ + ε))) *
              ((r * (1 - γ) + γ * (μ - 1)) * (1 - x₀) + γ * μ * x₀) +
            (k * x₀ + ε) * (ε * (r * (1 - γ) + γ * (μ - 1))) := by ring
      _ = (γ * (μ - 1)) * (k * x₀) *
            ((r * (1 - γ) + γ * (μ - 1)) * (1 - x₀) + γ * μ * x₀) +
          (k * x₀ + ε) * (ε * (r * (1 - γ) + γ * (μ - 1))) := by
            rw [mul_div_cancel₀ _ hkx₀]
      _ = -((γ * (μ - 1)) * k * (r * (1 - γ) - γ) * x₀ ^ 2 -
            k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) * x₀ -
            ε ^ 2 * (r * (1 - γ) + γ * (μ - 1))) := by ring
  linarith

/-- Shared algebraic verification for both nontrivial equilibrium branches `s = ±1`. -/
private lemma isQuasispeciesEquilibrium_branch
    {r μ γ k ε s : ℝ} (hs : s ^ 2 = 1)
    (hε : ε ≠ 0) (hΔ : 0 ≤ quasispeciesDiscriminant r μ γ k ε)
    (hdX : k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) -
      s * Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0)
    (hdP : k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) +
      s * Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0) :
    let α := r * (1 - γ)
    let β := γ * (μ - 1)
    let χ := Real.sqrt (quasispeciesDiscriminant r μ γ k ε)
    let dX := k * (α + β) * (ε + β) - s * χ
    let dP := k * (α + β) * (ε - β) + s * χ
    IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε
      (-2 * (α + β) * ε ^ 2 / dX) (2 * γ * μ * ε ^ 2 / dX) (2 * k * (α + β) * ε / dP) := by
  intro α β χ dX dP
  have hdX' : dX ≠ 0 := hdX
  have hdP' : dP ≠ 0 := hdP
  have hχsq : χ ^ 2 =
      k * (α + β) * (k * (α + β) * (ε + β) ^ 2 + 4 * β * (α - γ) * ε ^ 2) := by
    rw [Real.sq_sqrt hΔ, quasispeciesDiscriminant_def]
  have hcore : -β * (2 * k * (α + β) * ε / dP) *
      (1 - (-2 * (α + β) * ε ^ 2 / dX) - (2 * γ * μ * ε ^ 2 / dX)) - ε = 0 := by
    have hnum :
        -2 * β * k * (α + β) * ε * (dX + 2 * (α - γ) * ε ^ 2) - ε * dP * dX = 0 := by
      have hid :
          -2 * β * k * (α + β) * ε * (dX + 2 * (α - γ) * ε ^ 2) - ε * dP * dX =
            ε * (χ ^ 2 -
              k * (α + β) * (k * (α + β) * (ε + β) ^ 2 + 4 * β * (α - γ) * ε ^ 2)) +
              ε * (s ^ 2 - 1) * χ ^ 2 := by
        dsimp only [dX, dP, α, β]
        ring
      rw [hid, hχsq, hs]
      ring
    calc
      -β * (2 * k * (α + β) * ε / dP) *
          (1 - (-2 * (α + β) * ε ^ 2 / dX) - (2 * γ * μ * ε ^ 2 / dX)) - ε
          = (-2 * β * k * (α + β) * ε * (dX + 2 * (α - γ) * ε ^ 2) - ε * dP * dX) /
              (dP * dX) := by
            field_simp [hdP', hdX']
            dsimp only [α, β]
            ring
      _ = 0 := by rw [hnum, zero_div]
  rw [isQuasispeciesEquilibrium_iff]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (1 - μ) * γ * (-2 * (α + β) * ε ^ 2 / dX) * 1 * (2 * k * (α + β) * ε / dP) *
          (1 - (-2 * (α + β) * ε ^ 2 / dX) - (2 * γ * μ * ε ^ 2 / dX)) -
          ε * (-2 * (α + β) * ε ^ 2 / dX)
          = (-2 * (α + β) * ε ^ 2 / dX) *
              (-β * (2 * k * (α + β) * ε / dP) *
                (1 - (-2 * (α + β) * ε ^ 2 / dX) - (2 * γ * μ * ε ^ 2 / dX)) - ε) := by
            dsimp only [β]
            ring
      _ = 0 := by rw [hcore, mul_zero]
  · calc
      (2 * k * (α + β) * ε / dP) *
          (μ * γ * 1 * (-2 * (α + β) * ε ^ 2 / dX) + (1 - γ) * r * (2 * γ * μ * ε ^ 2 / dX)) *
          (1 - (-2 * (α + β) * ε ^ 2 / dX) - (2 * γ * μ * ε ^ 2 / dX)) -
          ε * (2 * γ * μ * ε ^ 2 / dX)
          = (2 * γ * μ * ε ^ 2 / dX) *
              (-β * (2 * k * (α + β) * ε / dP) *
                (1 - (-2 * (α + β) * ε ^ 2 / dX) - (2 * γ * μ * ε ^ 2 / dX)) - ε) := by
            dsimp only [α, β]
            ring
      _ = 0 := by rw [hcore, mul_zero]
  · have hkx : k * (-2 * (α + β) * ε ^ 2 / dX) + ε = -ε * dP / dX := by
      rw [← mul_div_assoc, div_add' _ _ _ hdX', div_eq_div_iff hdX' hdX']
      dsimp only [dX, dP]
      ring
    have hkx_ne : k * (-2 * (α + β) * ε ^ 2 / dX) + ε ≠ 0 := by
      rw [hkx]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε) hdP') hdX'
    have hp_rel :
        2 * k * (α + β) * ε / dP =
          k * (-2 * (α + β) * ε ^ 2 / dX) / (k * (-2 * (α + β) * ε ^ 2 / dX) + ε) := by
      rw [hkx, div_eq_div_iff hdP' (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε) hdP') hdX')]
      field_simp [hdP', hdX', hε]
    have hp_clear :
        (2 * k * (α + β) * ε / dP) * (k * (-2 * (α + β) * ε ^ 2 / dX) + ε) =
          k * (-2 * (α + β) * ε ^ 2 / dX) :=
      (eq_div_iff hkx_ne).mp hp_rel
    linarith

/-- The persistence branch `P₊ = quasispeciesEqPlus r μ γ k ε` is an equilibrium of the
reduced quasispecies–RdRp system whenever the discriminant is nonnegative and both denominators
are nonzero. -/
theorem isQuasispeciesEquilibrium_eqPlus
    {r μ γ k ε : ℝ}
    (hε : ε ≠ 0)
    (hΔ : 0 ≤ quasispeciesDiscriminant r μ γ k ε)
    (hdX : k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) -
      Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0)
    (hdP : k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) +
      Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0) :
    let eq := quasispeciesEqPlus r μ γ k ε
    IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε eq.1 eq.2.1 eq.2.2 := by
  have hdX' :
      k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) -
        1 * Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0 := by
    simpa using hdX
  have hdP' :
      k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) +
        1 * Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0 := by
    simpa using hdP
  have hbr := isQuasispeciesEquilibrium_branch (s := 1) (by norm_num) hε hΔ hdX' hdP'
  dsimp only [quasispeciesEqPlus_def]
  simpa using hbr

/-- The interior saddle branch `P₋ = quasispeciesEqMinus r μ γ k ε` is an equilibrium of the
reduced quasispecies–RdRp system whenever the discriminant is nonnegative and both denominators
are nonzero. -/
theorem isQuasispeciesEquilibrium_eqMinus
    {r μ γ k ε : ℝ}
    (hε : ε ≠ 0)
    (hΔ : 0 ≤ quasispeciesDiscriminant r μ γ k ε)
    (hdX : k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) +
      Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0)
    (hdP : k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) -
      Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0) :
    let eq := quasispeciesEqMinus r μ γ k ε
    IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε eq.1 eq.2.1 eq.2.2 := by
  have hdX' :
      k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) -
        (-1) * Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0 := by
    convert hdX using 1
    ring
  have hdP' :
      k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) +
        (-1) * Real.sqrt (quasispeciesDiscriminant r μ γ k ε) ≠ 0 := by
    convert hdP using 1
    ring
  have hbr := isQuasispeciesEquilibrium_branch (s := -1) (by norm_num) hε hΔ hdX' hdP'
  dsimp only [quasispeciesEqMinus_def]
  convert hbr using 2 <;> ring

/-! ### Benchmark Non-Vacuity and Appendix 2 Counterexample -/

/-- In the paper's benchmark regime `(r, μ, γ, k, ε) = (1/2, 2/5, 9/10, 1, 1/20)`, the
discriminant is strictly positive and both `P₊` and `P₋` are genuine interior equilibria
with `0 < x₀`, `0 < x₁`, `x₀ + x₁ < 1`, and `0 < p < 1`. -/
theorem quasispecies_benchmark_nonvacuity :
    let r : ℝ := 1 / 2
    let μ : ℝ := 2 / 5
    let γ : ℝ := 9 / 10
    let k : ℝ := 1
    let ε : ℝ := 1 / 20
    let eqP := quasispeciesEqPlus r μ γ k ε
    let eqM := quasispeciesEqMinus r μ γ k ε
    0 < quasispeciesDiscriminant r μ γ k ε ∧
    IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε eqP.1 eqP.2.1 eqP.2.2 ∧
    (0 < eqP.1 ∧ 0 < eqP.2.1 ∧ eqP.1 + eqP.2.1 < 1 ∧ 0 < eqP.2.2 ∧ eqP.2.2 < 1) ∧
    IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε eqM.1 eqM.2.1 eqM.2.2 ∧
    (0 < eqM.1 ∧ 0 < eqM.2.1 ∧ eqM.1 + eqM.2.1 < 1 ∧ 0 < eqM.2.2 ∧ eqM.2.2 < 1) := by
  intro r μ γ k ε eqP eqM
  have hΔval : quasispeciesDiscriminant r μ γ k ε = 5539891 / 100000000 := by
    rw [quasispeciesDiscriminant_def]
    dsimp only [r, μ, γ, k, ε]
    norm_num
  have hΔpos : 0 < quasispeciesDiscriminant r μ γ k ε := by
    rw [hΔval]; norm_num
  set χ : ℝ := Real.sqrt (quasispeciesDiscriminant r μ γ k ε)
  have hχ_lo : 2353 / 10000 < χ := by
    dsimp only [χ]
    rw [hΔval]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hχ_hi : χ < 2354 / 10000 := by
    dsimp only [χ]
    rw [hΔval]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hdXP_pos : 0 < k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) - χ := by
    dsimp only [r, μ, γ, k, ε]; linarith
  have hdPP_neg : k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) + χ < 0 := by
    dsimp only [r, μ, γ, k, ε]; linarith
  have hdXM_pos : 0 < k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) + χ := by
    dsimp only [r, μ, γ, k, ε]; linarith
  have hdPM_neg : k * (r * (1 - γ) + γ * (μ - 1)) * (ε - γ * (μ - 1)) - χ < 0 := by
    dsimp only [r, μ, γ, k, ε]; linarith
  have heqP : IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε eqP.1 eqP.2.1 eqP.2.2 :=
    isQuasispeciesEquilibrium_eqPlus (by dsimp only [ε]; norm_num) hΔpos.le
      hdXP_pos.ne' hdPP_neg.ne
  have heqM : IsQuasispeciesEquilibrium 1 r μ γ k ε ε ε eqM.1 eqM.2.1 eqM.2.2 :=
    isQuasispeciesEquilibrium_eqMinus (by dsimp only [ε]; norm_num) hΔpos.le
      hdXM_pos.ne' hdPM_neg.ne
  have hP_coords : 0 < eqP.1 ∧ 0 < eqP.2.1 ∧ eqP.1 + eqP.2.1 < 1 ∧ 0 < eqP.2.2 ∧ eqP.2.2 < 1 := by
    dsimp only [eqP]
    rw [quasispeciesEqPlus_def]
    dsimp only [r, μ, γ, k, ε]
    change 0 < -2 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) - χ) ∧
      0 < 2 * (9 / 10) * (2 / 5) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) - χ) ∧
      -2 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) - χ) +
        2 * (9 / 10) * (2 / 5) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) - χ) < 1 ∧
      0 < 2 * 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 - 9 / 10 * (2 / 5 - 1)) + χ) ∧
      2 * 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 - 9 / 10 * (2 / 5 - 1)) + χ) < 1
    set dX : ℝ := 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
      (1 / 20 + 9 / 10 * (2 / 5 - 1)) - χ
    set dP : ℝ := 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
      (1 / 20 - 9 / 10 * (2 / 5 - 1)) + χ
    have hdX_pos : 0 < dX := by dsimp only [dX]; linarith
    have hdP_neg : dP < 0 := by dsimp only [dP]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by norm_num) hdX_pos
    · exact div_pos (by norm_num) hdX_pos
    · rw [← add_div, div_lt_one hdX_pos]
      dsimp only [dX]; linarith
    · exact div_pos_of_neg_of_neg (by norm_num) hdP_neg
    · rw [div_lt_one_of_neg hdP_neg]
      dsimp only [dP]; linarith
  have hM_coords : 0 < eqM.1 ∧ 0 < eqM.2.1 ∧ eqM.1 + eqM.2.1 < 1 ∧ 0 < eqM.2.2 ∧ eqM.2.2 < 1 := by
    dsimp only [eqM]
    rw [quasispeciesEqMinus_def]
    dsimp only [r, μ, γ, k, ε]
    change 0 < -2 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) + χ) ∧
      0 < 2 * (9 / 10) * (2 / 5) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) + χ) ∧
      -2 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) + χ) +
        2 * (9 / 10) * (2 / 5) * (1 / 20) ^ 2 /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 + 9 / 10 * (2 / 5 - 1)) + χ) < 1 ∧
      0 < 2 * 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 - 9 / 10 * (2 / 5 - 1)) - χ) ∧
      2 * 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) /
          (1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
            (1 / 20 - 9 / 10 * (2 / 5 - 1)) - χ) < 1
    set dX : ℝ := 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
      (1 / 20 + 9 / 10 * (2 / 5 - 1)) + χ
    set dP : ℝ := 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
      (1 / 20 - 9 / 10 * (2 / 5 - 1)) - χ
    have hdX_pos : 0 < dX := by dsimp only [dX]; linarith
    have hdP_neg : dP < 0 := by dsimp only [dP]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by norm_num) hdX_pos
    · exact div_pos (by norm_num) hdX_pos
    · rw [← add_div, div_lt_one hdX_pos]
      dsimp only [dX]; linarith
    · exact div_pos_of_neg_of_neg (by norm_num) hdP_neg
    · rw [div_lt_one_of_neg hdP_neg]
      dsimp only [dP]; linarith
  exact ⟨hΔpos, heqP, hP_coords, heqM, hM_coords⟩

/-- Counterexample showing that the unamended equilibrium formula printed in the paper fails at
`(r, μ, γ, k, ε) = (1/2, 2/5, 9/10, 1, 1/20)`: `paperAppendix2EqPlus` produces a negative
master-genome density `eq.1 < 0` and does not satisfy the quasispecies–RdRp equilibrium
equations. -/
theorem appendix2_formula_counterexample :
    let eq := paperAppendix2EqPlus (1 / 2) (2 / 5) (9 / 10) 1 (1 / 20)
    eq.1 < 0 ∧
      ¬ IsQuasispeciesEquilibrium 1 (1 / 2) (2 / 5) (9 / 10) 1 (1 / 20) (1 / 20) (1 / 20)
        eq.1 eq.2.1 eq.2.2 := by
  intro eq
  have hΔval :
      paperAppendix2Discriminant (1 / 2) (2 / 5) (9 / 10) 1 (1 / 20) = 8106511 / 100000000 := by
    rw [paperAppendix2Discriminant_def]
    norm_num
  set χ₂ : ℝ := Real.sqrt (paperAppendix2Discriminant (1 / 2) (2 / 5) (9 / 10) 1 (1 / 20))
  have hχ₂_lo : 2847 / 10000 < χ₂ := by
    dsimp only [χ₂]
    rw [hΔval]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hχ₂_hi : χ₂ < 2848 / 10000 := by
    dsimp only [χ₂]
    rw [hΔval]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  set dX₂ : ℝ := 1 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) *
    (1 / 20 - 9 / 10 * (2 / 5 - 1)) + χ₂
  have hdX₂_neg : dX₂ < 0 := by dsimp only [dX₂]; linarith
  have hdX₂_lo : -44 / 10000 < dX₂ := by dsimp only [dX₂]; linarith
  have heq1_val :
      eq.1 = -2 * (1 / 2 * (1 - 9 / 10) + 9 / 10 * (2 / 5 - 1)) * (1 / 20) ^ 2 / dX₂ := by
    dsimp only [eq, dX₂, χ₂]
    rw [paperAppendix2EqPlus_def]
  have heq21_val :
      eq.2.1 = -2 * (9 / 10) * (2 / 5) * (1 / 20) ^ 2 / dX₂ := by
    dsimp only [eq, dX₂, χ₂]
    rw [paperAppendix2EqPlus_def]
  have hx₀_neg : eq.1 < 0 := by
    rw [heq1_val]
    exact div_neg_of_pos_of_neg (by norm_num) hdX₂_neg
  have hx₁_pos : 0 < eq.2.1 := by
    rw [heq21_val]
    exact div_pos_of_neg_of_neg (by norm_num) hdX₂_neg
  refine ⟨hx₀_neg, ?_⟩
  intro heq
  have hkx₀ : 1 * eq.1 + 1 / 20 ≠ 0 := by
    have hlt : eq.1 < -1 / 20 := by
      rw [heq1_val, div_lt_iff_of_neg hdX₂_neg]
      linarith
    linarith
  obtain ⟨hrel, _, _⟩ := quasispeciesEquilibrium_reduced_relations
    (by norm_num) hx₀_neg.ne (by norm_num) (by norm_num) hkx₀ heq
  have hx₁_neg : eq.2.1 < 0 := by
    rw [hrel]
    nlinarith
  linarith

/-! ### Instantaneous Jacobian at the Extinction Equilibrium -/

/-- Instantaneous (`τ = 0`) Jacobian matrix of the quasispecies–RdRp system evaluated at the
extinction equilibrium `P₀ = (0, 0, 0)`. -/
@[expose] noncomputable def quasispeciesJacOrigin (ε₀ ε₁ εp : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(-ε₀), (-ε₁), (-εp)]

theorem quasispeciesJacOrigin_def (ε₀ ε₁ εp : ℝ) :
    quasispeciesJacOrigin ε₀ ε₁ εp = Matrix.diagonal ![(-ε₀), (-ε₁), (-εp)] := rfl

/-- Determinant of the instantaneous Jacobian at `P₀ = (0, 0, 0)`. -/
theorem quasispeciesJacOrigin_det (ε₀ ε₁ εp : ℝ) :
    (quasispeciesJacOrigin ε₀ ε₁ εp).det = -ε₀ * ε₁ * εp := by
  rw [quasispeciesJacOrigin_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- Trace of the instantaneous Jacobian at `P₀ = (0, 0, 0)`. -/
theorem quasispeciesJacOrigin_trace (ε₀ ε₁ εp : ℝ) :
    (quasispeciesJacOrigin ε₀ ε₁ εp).trace = -(ε₀ + ε₁ + εp) := by
  rw [quasispeciesJacOrigin_def, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp
  ring

/-- For strictly positive decay rates `ε₀, ε₁, εp > 0`, all eigenvalues (diagonal entries) of
the instantaneous Jacobian at `P₀ = (0, 0, 0)` are negative, with negative determinant and
negative trace. -/
theorem quasispeciesJacOrigin_stable_signs
    {ε₀ ε₁ εp : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hεp : 0 < εp) :
    (∀ i : Fin 3, quasispeciesJacOrigin ε₀ ε₁ εp i i < 0) ∧
      (quasispeciesJacOrigin ε₀ ε₁ εp).det < 0 ∧
      (quasispeciesJacOrigin ε₀ ε₁ εp).trace < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [quasispeciesJacOrigin_def]
    fin_cases i <;> simp <;> linarith
  · rw [quasispeciesJacOrigin_det]
    have hprod : 0 < ε₀ * ε₁ * εp := mul_pos (mul_pos hε₀ hε₁) hεp
    linarith
  · rw [quasispeciesJacOrigin_trace]
    linarith

end

end Papers.arxiv_2603_02036
