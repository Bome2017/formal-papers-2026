module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2603_11092.NegativeRefraction.SnellLaw

/-!
# Fresnel Reflection and Transmission Coefficients for Negative Refraction

This module formalizes the algebraic definitions, tangential boundary system derivation,
Snell-law vector forms, wave-impedance equivalence, normal-only dependence (Remark 2.3), and
denominator positivity for the Fresnel reflection and transmission coefficients in negative
refractive index media.

## Main declarations

* `Papers.arxiv_2603_11092.fresnelTPar`, `Papers.arxiv_2603_11092.fresnelTPerp`,
  `Papers.arxiv_2603_11092.fresnelRPar`, `Papers.arxiv_2603_11092.fresnelRPerp`:
  transmitted and reflected parallel and perpendicular amplitude formulas, uniquely solving the
  tangential boundary system (`fresnelBoundary_iff`, `existsUnique_fresnelBoundary`,
  `fresnelBoundary_permittivity_iff`), together with their Snell-law vector forms
  (`fresnelTPar_snell`, `fresnelTPerp_snell`, `fresnelRPar_snell`, `fresnelRPerp_snell`,
  `fresnelRPar_snell_unit`, `fresnelRPerp_snell_unit`).
* `Papers.arxiv_2603_11092.fresnelP`, `Papers.arxiv_2603_11092.fresnelQ`,
  `Papers.arxiv_2603_11092.fresnelReflect`, `Papers.arxiv_2603_11092.fresnelTransmit`:
  dimensionless Fresnel factors and total reflection/transmission coefficients, with energy
  conservation (`fresnelReflect_add_fresnelTransmit`), impedance equivalence
  (`fresnelP_impedance`, `fresnelQ_impedance`, `fresnelReflect_eq_impedance`,
  `fresnelReflect_snell_eq`, `fresnelTransmit_snell_eq`), and normal-only dependence along
  Snell's law (`fresnelReflect_eq_of_snellRefracts`, `fresnelTransmit_eq_of_snellRefracts`,
  `fresnelReflect_eq_of_snellRefracts_same_normal`,
  `fresnelTransmit_eq_of_snellRefracts_same_normal`).
* Denominator positivity (`Papers.arxiv_2603_11092.fresnelPDen_pos_of_lt_neg_one`,
  `Papers.arxiv_2603_11092.fresnelQDen_pos_of_lt_neg_one`,
  `Papers.arxiv_2603_11092.fresnelPDen_pos_of_neg_one_lt`,
  `Papers.arxiv_2603_11092.fresnelQDen_pos_of_neg_one_lt`).

## Source correspondence

Formalizes `arXiv:2603.11092v1`, Section 2.2 (`(2.13)`–`(2.17)`), together with the denominator
positivity bounds used in Section 3.2
(`(3.5)`) and Section 4.2 (`(4.3)`).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_11092

open scoped RealInnerProductSpace

/-! ### Fresnel Coefficients and Boundary System Derivation -/

/-- Parallel component Fresnel factor `p(t) = (σ + κ - (1 + κ σ) t) / (σ - κ + (1 - κ σ) t)`. -/
noncomputable def fresnelP (κ σ t : ℝ) : ℝ :=
  (σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t)

/-- Definitional unfolding of `fresnelP`. -/
theorem fresnelP_def (κ σ t : ℝ) :
    fresnelP κ σ t = (σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t) :=
  rfl

/-- Perpendicular component Fresnel factor
`q(t) = (1 + κ σ - (σ + κ) t) / (1 - κ σ + (σ - κ) t)`. -/
noncomputable def fresnelQ (κ σ t : ℝ) : ℝ :=
  (1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t)

/-- Definitional unfolding of `fresnelQ`. -/
theorem fresnelQ_def (κ σ t : ℝ) :
    fresnelQ κ σ t = (1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t) :=
  rfl

/-- Fresnel reflection coefficient `r(t) = α p(t)^2 + β q(t)^2`. -/
noncomputable def fresnelReflect (κ σ α β t : ℝ) : ℝ :=
  α * (fresnelP κ σ t) ^ 2 + β * (fresnelQ κ σ t) ^ 2

/-- Definitional unfolding of `fresnelReflect`. -/
theorem fresnelReflect_def (κ σ α β t : ℝ) :
    fresnelReflect κ σ α β t = α * (fresnelP κ σ t) ^ 2 + β * (fresnelQ κ σ t) ^ 2 :=
  rfl

/-- Fresnel transmission coefficient `t_Γ = 1 - r_Γ`. -/
noncomputable def fresnelTransmit (κ σ α β t : ℝ) : ℝ :=
  1 - fresnelReflect κ σ α β t

/-- Definitional unfolding of `fresnelTransmit`. -/
theorem fresnelTransmit_def (κ σ α β t : ℝ) :
    fresnelTransmit κ σ α β t = 1 - fresnelReflect κ σ α β t :=
  rfl

/-- Energy conservation identity `r + t = 1` for the Fresnel reflection and transmission
coefficients. -/
@[simp]
theorem fresnelReflect_add_fresnelTransmit (κ σ α β t : ℝ) :
    fresnelReflect κ σ α β t + fresnelTransmit κ σ α β t = 1 := by
  simp only [fresnelTransmit_def]
  ring

/-- Transmitted parallel amplitude formula in terms of wave impedances `z₁, z₂` and incidence
and refraction cosines `ci, ct`. -/
noncomputable def fresnelTPar (z₁ z₂ ci ct aPar : ℝ) : ℝ :=
  2 * z₁ * ci / (z₂ * ci + z₁ * ct) * aPar

/-- Definitional unfolding of `fresnelTPar`. -/
theorem fresnelTPar_def (z₁ z₂ ci ct aPar : ℝ) :
    fresnelTPar z₁ z₂ ci ct aPar = 2 * z₁ * ci / (z₂ * ci + z₁ * ct) * aPar :=
  rfl

/-- Transmitted perpendicular amplitude formula in terms of wave impedances `z₁, z₂` and incidence
and refraction cosines `ci, ct`. -/
noncomputable def fresnelTPerp (z₁ z₂ ci ct aPerp : ℝ) : ℝ :=
  2 * z₁ * ci / (z₁ * ci + z₂ * ct) * aPerp

/-- Definitional unfolding of `fresnelTPerp`. -/
theorem fresnelTPerp_def (z₁ z₂ ci ct aPerp : ℝ) :
    fresnelTPerp z₁ z₂ ci ct aPerp = 2 * z₁ * ci / (z₁ * ci + z₂ * ct) * aPerp :=
  rfl

/-- Reflected parallel amplitude formula in terms of wave impedances `z₁, z₂` and incidence and
refraction cosines `ci, ct`. -/
noncomputable def fresnelRPar (z₁ z₂ ci ct aPar : ℝ) : ℝ :=
  (z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * aPar

/-- Definitional unfolding of `fresnelRPar`. -/
theorem fresnelRPar_def (z₁ z₂ ci ct aPar : ℝ) :
    fresnelRPar z₁ z₂ ci ct aPar = (z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * aPar :=
  rfl

/-- Reflected perpendicular amplitude formula in terms of wave impedances `z₁, z₂` and incidence
and refraction cosines `ci, ct`. -/
noncomputable def fresnelRPerp (z₁ z₂ ci ct aPerp : ℝ) : ℝ :=
  (z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * aPerp

/-- Definitional unfolding of `fresnelRPerp`. -/
theorem fresnelRPerp_def (z₁ z₂ ci ct aPerp : ℝ) :
    fresnelRPerp z₁ z₂ ci ct aPerp = (z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * aPerp :=
  rfl

/-- The Fresnel amplitude formulas `fresnelTPar`, `fresnelTPerp`, `fresnelRPar`, and
`fresnelRPerp` solve the electromagnetic tangential boundary system uniquely whenever `z₁ ≠ 0`
and the two impedance-cosine denominators are nonzero. -/
theorem fresnelBoundary_iff {z₁ z₂ ci ct aPar aPerp tPar tPerp rPar rPerp : ℝ}
    (hz₁ : z₁ ≠ 0) (hdenPar : z₂ * ci + z₁ * ct ≠ 0) (hdenPerp : z₁ * ci + z₂ * ct ≠ 0) :
    (aPerp + rPerp = tPerp ∧
      ci * (aPar - rPar) = ct * tPar ∧
      z₁ * aPar + z₁ * rPar = z₂ * tPar ∧
      ci * (z₁ * aPerp - z₁ * rPerp) = ct * (z₂ * tPerp)) ↔
    (tPar = fresnelTPar z₁ z₂ ci ct aPar ∧
      tPerp = fresnelTPerp z₁ z₂ ci ct aPerp ∧
      rPar = fresnelRPar z₁ z₂ ci ct aPar ∧
      rPerp = fresnelRPerp z₁ z₂ ci ct aPerp) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have htPar : tPar = fresnelTPar z₁ z₂ ci ct aPar := by
      have hsum : (z₂ * ci + z₁ * ct) * tPar = 2 * z₁ * ci * aPar := by
        calc
          (z₂ * ci + z₁ * ct) * tPar = ci * (z₂ * tPar) + z₁ * (ct * tPar) := by ring
          _ = ci * (z₁ * aPar + z₁ * rPar) + z₁ * (ci * (aPar - rPar)) := by rw [h3, h2]
          _ = 2 * z₁ * ci * aPar := by ring
      rw [fresnelTPar_def, div_mul_eq_mul_div, eq_div_iff hdenPar]
      linarith
    have hrPar : rPar = fresnelRPar z₁ z₂ ci ct aPar := by
      have hz1r : z₁ * rPar = z₁ * fresnelRPar z₁ z₂ ci ct aPar := by
        have hid : z₁ * fresnelRPar z₁ z₂ ci ct aPar =
            z₂ * fresnelTPar z₁ z₂ ci ct aPar - z₁ * aPar := by
          apply mul_left_cancel₀ hdenPar
          rw [fresnelRPar_def, fresnelTPar_def]
          calc
            (z₂ * ci + z₁ * ct) * (z₁ * ((z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * aPar))
                = z₁ * aPar * ((z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) *
                    (z₂ * ci + z₁ * ct)) := by ring
            _ = z₁ * aPar * (z₂ * ci - z₁ * ct) := by rw [div_mul_cancel₀ _ hdenPar]
            _ = z₂ * aPar * (2 * z₁ * ci) - (z₂ * ci + z₁ * ct) * (z₁ * aPar) := by ring
            _ = z₂ * aPar * ((2 * z₁ * ci) / (z₂ * ci + z₁ * ct) * (z₂ * ci + z₁ * ct)) -
                  (z₂ * ci + z₁ * ct) * (z₁ * aPar) := by rw [div_mul_cancel₀ _ hdenPar]
            _ = (z₂ * ci + z₁ * ct) *
                  (z₂ * (2 * z₁ * ci / (z₂ * ci + z₁ * ct) * aPar) - z₁ * aPar) := by ring
        rw [hid, ← htPar]
        linarith
      exact mul_left_cancel₀ hz₁ hz1r
    have htPerp : tPerp = fresnelTPerp z₁ z₂ ci ct aPerp := by
      have hsum : (z₁ * ci + z₂ * ct) * tPerp = 2 * z₁ * ci * aPerp := by
        calc
          (z₁ * ci + z₂ * ct) * tPerp = ci * (z₁ * tPerp) + ct * (z₂ * tPerp) := by ring
          _ = ci * (z₁ * (aPerp + rPerp)) + ci * (z₁ * aPerp - z₁ * rPerp) := by rw [h1, h4]
          _ = 2 * z₁ * ci * aPerp := by ring
      rw [fresnelTPerp_def, div_mul_eq_mul_div, eq_div_iff hdenPerp]
      linarith
    have hrPerp : rPerp = fresnelRPerp z₁ z₂ ci ct aPerp := by
      have hsub : rPerp = fresnelTPerp z₁ z₂ ci ct aPerp - aPerp := by linarith
      apply mul_left_cancel₀ hdenPerp
      rw [hsub, fresnelTPerp_def, fresnelRPerp_def]
      calc
        (z₁ * ci + z₂ * ct) * (2 * z₁ * ci / (z₁ * ci + z₂ * ct) * aPerp - aPerp)
            = aPerp * (2 * z₁ * ci / (z₁ * ci + z₂ * ct) * (z₁ * ci + z₂ * ct)) -
                (z₁ * ci + z₂ * ct) * aPerp := by ring
        _ = aPerp * (2 * z₁ * ci) - (z₁ * ci + z₂ * ct) * aPerp := by
          rw [div_mul_cancel₀ _ hdenPerp]
        _ = aPerp * (z₁ * ci - z₂ * ct) := by ring
        _ = aPerp * ((z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * (z₁ * ci + z₂ * ct)) := by
          rw [div_mul_cancel₀ _ hdenPerp]
        _ = (z₁ * ci + z₂ * ct) * ((z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * aPerp) := by ring
    exact ⟨htPar, htPerp, hrPar, hrPerp⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hdenPerp
      rw [fresnelRPerp_def, fresnelTPerp_def]
      calc
        (z₁ * ci + z₂ * ct) * (aPerp + (z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * aPerp)
            = (z₁ * ci + z₂ * ct) * aPerp +
                aPerp * ((z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * (z₁ * ci + z₂ * ct)) := by
          ring
        _ = (z₁ * ci + z₂ * ct) * aPerp + aPerp * (z₁ * ci - z₂ * ct) := by
          rw [div_mul_cancel₀ _ hdenPerp]
        _ = aPerp * (2 * z₁ * ci) := by ring
        _ = aPerp * (2 * z₁ * ci / (z₁ * ci + z₂ * ct) * (z₁ * ci + z₂ * ct)) := by
          rw [div_mul_cancel₀ _ hdenPerp]
        _ = (z₁ * ci + z₂ * ct) * (2 * z₁ * ci / (z₁ * ci + z₂ * ct) * aPerp) := by ring
    · apply mul_left_cancel₀ hdenPar
      rw [fresnelRPar_def, fresnelTPar_def]
      calc
        (z₂ * ci + z₁ * ct) * (ci * (aPar - (z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * aPar))
            = (z₂ * ci + z₁ * ct) * (ci * aPar) -
                ci * aPar * ((z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * (z₂ * ci + z₁ * ct)) := by
          ring
        _ = (z₂ * ci + z₁ * ct) * (ci * aPar) - ci * aPar * (z₂ * ci - z₁ * ct) := by
          rw [div_mul_cancel₀ _ hdenPar]
        _ = ct * aPar * (2 * z₁ * ci) := by ring
        _ = ct * aPar * (2 * z₁ * ci / (z₂ * ci + z₁ * ct) * (z₂ * ci + z₁ * ct)) := by
          rw [div_mul_cancel₀ _ hdenPar]
        _ = (z₂ * ci + z₁ * ct) * (ct * (2 * z₁ * ci / (z₂ * ci + z₁ * ct) * aPar)) := by ring
    · apply mul_left_cancel₀ hdenPar
      rw [fresnelRPar_def, fresnelTPar_def]
      calc
        (z₂ * ci + z₁ * ct) * (z₁ * aPar + z₁ * ((z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * aPar))
            = (z₂ * ci + z₁ * ct) * (z₁ * aPar) +
                z₁ * aPar * ((z₂ * ci - z₁ * ct) / (z₂ * ci + z₁ * ct) * (z₂ * ci + z₁ * ct)) := by
          ring
        _ = (z₂ * ci + z₁ * ct) * (z₁ * aPar) + z₁ * aPar * (z₂ * ci - z₁ * ct) := by
          rw [div_mul_cancel₀ _ hdenPar]
        _ = z₂ * aPar * (2 * z₁ * ci) := by ring
        _ = z₂ * aPar * (2 * z₁ * ci / (z₂ * ci + z₁ * ct) * (z₂ * ci + z₁ * ct)) := by
          rw [div_mul_cancel₀ _ hdenPar]
        _ = (z₂ * ci + z₁ * ct) * (z₂ * (2 * z₁ * ci / (z₂ * ci + z₁ * ct) * aPar)) := by ring
    · apply mul_left_cancel₀ hdenPerp
      rw [fresnelRPerp_def, fresnelTPerp_def]
      calc
        (z₁ * ci + z₂ * ct) *
            (ci * (z₁ * aPerp - z₁ * ((z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * aPerp)))
            = (z₁ * ci + z₂ * ct) * (ci * z₁ * aPerp) -
                ci * z₁ * aPerp *
                  ((z₁ * ci - z₂ * ct) / (z₁ * ci + z₂ * ct) * (z₁ * ci + z₂ * ct)) := by ring
        _ = (z₁ * ci + z₂ * ct) * (ci * z₁ * aPerp) - ci * z₁ * aPerp * (z₁ * ci - z₂ * ct) := by
          rw [div_mul_cancel₀ _ hdenPerp]
        _ = ct * z₂ * aPerp * (2 * z₁ * ci) := by ring
        _ = ct * z₂ * aPerp * (2 * z₁ * ci / (z₁ * ci + z₂ * ct) * (z₁ * ci + z₂ * ct)) := by
          rw [div_mul_cancel₀ _ hdenPerp]
        _ = (z₁ * ci + z₂ * ct) * (ct * (z₂ * (2 * z₁ * ci / (z₁ * ci + z₂ * ct) * aPerp))) := by
          ring

/-- Existence and uniqueness of the solution to the tangential Fresnel boundary system. -/
theorem existsUnique_fresnelBoundary {z₁ z₂ ci ct aPar aPerp : ℝ}
    (hz₁ : z₁ ≠ 0) (hdenPar : z₂ * ci + z₁ * ct ≠ 0) (hdenPerp : z₁ * ci + z₂ * ct ≠ 0) :
    ∃! sol : ℝ × ℝ × ℝ × ℝ,
      aPerp + sol.2.2.2 = sol.2.1 ∧
      ci * (aPar - sol.2.2.1) = ct * sol.1 ∧
      z₁ * aPar + z₁ * sol.2.2.1 = z₂ * sol.1 ∧
      ci * (z₁ * aPerp - z₁ * sol.2.2.2) = ct * (z₂ * sol.2.1) := by
  refine ⟨(fresnelTPar z₁ z₂ ci ct aPar, fresnelTPerp z₁ z₂ ci ct aPerp,
    fresnelRPar z₁ z₂ ci ct aPar, fresnelRPerp z₁ z₂ ci ct aPerp), ?_, ?_⟩
  · exact (fresnelBoundary_iff hz₁ hdenPar hdenPerp).2 ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨tPar, tPerp, rPar, rPerp⟩ hsol
    obtain ⟨h1, h2, h3, h4⟩ := (fresnelBoundary_iff hz₁ hdenPar hdenPerp).1 hsol
    simp only [Prod.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩

/-- Permittivity-permeability form of the tangential Fresnel boundary system, identifying
wave impedances `z₁ = √(μ₁ / ε₁)` and `z₂ = √(μ₂ / ε₂)`. -/
theorem fresnelBoundary_permittivity_iff
    {ε₁ μ₁ ε₂ μ₂ ci ct aPar aPerp tPar tPerp rPar rPerp : ℝ}
    (hμ₁ : 0 < μ₁ / ε₁)
    (hdenPar : Real.sqrt (μ₂ / ε₂) * ci + Real.sqrt (μ₁ / ε₁) * ct ≠ 0)
    (hdenPerp : Real.sqrt (μ₁ / ε₁) * ci + Real.sqrt (μ₂ / ε₂) * ct ≠ 0) :
    (aPerp + rPerp = tPerp ∧
      ci * (aPar - rPar) = ct * tPar ∧
      aPar / Real.sqrt (ε₁ / μ₁) + rPar / Real.sqrt (ε₁ / μ₁) = tPar / Real.sqrt (ε₂ / μ₂) ∧
      ci * (aPerp / Real.sqrt (ε₁ / μ₁) - rPerp / Real.sqrt (ε₁ / μ₁)) =
        ct * (tPerp / Real.sqrt (ε₂ / μ₂))) ↔
    (tPar = fresnelTPar (Real.sqrt (μ₁ / ε₁)) (Real.sqrt (μ₂ / ε₂)) ci ct aPar ∧
      tPerp = fresnelTPerp (Real.sqrt (μ₁ / ε₁)) (Real.sqrt (μ₂ / ε₂)) ci ct aPerp ∧
      rPar = fresnelRPar (Real.sqrt (μ₁ / ε₁)) (Real.sqrt (μ₂ / ε₂)) ci ct aPar ∧
      rPerp = fresnelRPerp (Real.sqrt (μ₁ / ε₁)) (Real.sqrt (μ₂ / ε₂)) ci ct aPerp) := by
  have hz₁ : Real.sqrt (μ₁ / ε₁) ≠ 0 := (Real.sqrt_pos.2 hμ₁).ne'
  have hinv₁ : ∀ u : ℝ, u / Real.sqrt (ε₁ / μ₁) = Real.sqrt (μ₁ / ε₁) * u := by
    intro u
    rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div, mul_comm]
  have hinv₂ : ∀ u : ℝ, u / Real.sqrt (ε₂ / μ₂) = Real.sqrt (μ₂ / ε₂) * u := by
    intro u
    rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div, mul_comm]
  simpa only [hinv₁, hinv₂, ← mul_sub] using fresnelBoundary_iff hz₁ hdenPar hdenPerp

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Vector form of the transmitted parallel Fresnel amplitude along Snell's law
`x - κ • m = lam • ν` with `lam ≠ 0`. -/
theorem fresnelTPar_snell {x m ν : V} {κ lam z₁ z₂ aPar : ℝ}
    (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    fresnelTPar z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPar =
      2 * z₁ * ⟪x, x - κ • m⟫ / ⟪z₂ • x + z₁ • m, x - κ • m⟫ * aPar := by
  have hν : ν = lam⁻¹ • (x - κ • m) := by rw [hsnell, inv_smul_smul₀ hlam]
  rw [fresnelTPar_def, hν, inner_smul_right, inner_smul_right, inner_add_left,
    inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hnum : 2 * z₁ * (lam⁻¹ * ⟪x, x - κ • m⟫) = lam⁻¹ * (2 * z₁ * ⟪x, x - κ • m⟫) := by ring
  have hden : z₂ * (lam⁻¹ * ⟪x, x - κ • m⟫) + z₁ * (lam⁻¹ * ⟪m, x - κ • m⟫) =
      lam⁻¹ * (z₂ * ⟪x, x - κ • m⟫ + z₁ * ⟪m, x - κ • m⟫) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hlam)]

/-- Vector form of the transmitted perpendicular Fresnel amplitude along Snell's law
`x - κ • m = lam • ν` with `lam ≠ 0`. -/
theorem fresnelTPerp_snell {x m ν : V} {κ lam z₁ z₂ aPerp : ℝ}
    (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    fresnelTPerp z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPerp =
      2 * z₁ * ⟪x, x - κ • m⟫ / ⟪z₁ • x + z₂ • m, x - κ • m⟫ * aPerp := by
  have hν : ν = lam⁻¹ • (x - κ • m) := by rw [hsnell, inv_smul_smul₀ hlam]
  rw [fresnelTPerp_def, hν, inner_smul_right, inner_smul_right, inner_add_left,
    inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hnum : 2 * z₁ * (lam⁻¹ * ⟪x, x - κ • m⟫) = lam⁻¹ * (2 * z₁ * ⟪x, x - κ • m⟫) := by ring
  have hden : z₁ * (lam⁻¹ * ⟪x, x - κ • m⟫) + z₂ * (lam⁻¹ * ⟪m, x - κ • m⟫) =
      lam⁻¹ * (z₁ * ⟪x, x - κ • m⟫ + z₂ * ⟪m, x - κ • m⟫) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hlam)]

/-- Vector form of the reflected parallel Fresnel amplitude along Snell's law
`x - κ • m = lam • ν` with `lam ≠ 0`. -/
theorem fresnelRPar_snell {x m ν : V} {κ lam z₁ z₂ aPar : ℝ}
    (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    fresnelRPar z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPar =
      ⟪z₂ • x - z₁ • m, x - κ • m⟫ / ⟪z₂ • x + z₁ • m, x - κ • m⟫ * aPar := by
  have hν : ν = lam⁻¹ • (x - κ • m) := by rw [hsnell, inv_smul_smul₀ hlam]
  rw [fresnelRPar_def, hν, inner_smul_right, inner_smul_right, inner_sub_left, inner_add_left,
    inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hnum : z₂ * (lam⁻¹ * ⟪x, x - κ • m⟫) - z₁ * (lam⁻¹ * ⟪m, x - κ • m⟫) =
      lam⁻¹ * (z₂ * ⟪x, x - κ • m⟫ - z₁ * ⟪m, x - κ • m⟫) := by ring
  have hden : z₂ * (lam⁻¹ * ⟪x, x - κ • m⟫) + z₁ * (lam⁻¹ * ⟪m, x - κ • m⟫) =
      lam⁻¹ * (z₂ * ⟪x, x - κ • m⟫ + z₁ * ⟪m, x - κ • m⟫) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hlam)]

/-- Vector form of the reflected perpendicular Fresnel amplitude along Snell's law
`x - κ • m = lam • ν` with `lam ≠ 0`. -/
theorem fresnelRPerp_snell {x m ν : V} {κ lam z₁ z₂ aPerp : ℝ}
    (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    fresnelRPerp z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPerp =
      ⟪z₁ • x - z₂ • m, x - κ • m⟫ / ⟪z₁ • x + z₂ • m, x - κ • m⟫ * aPerp := by
  have hν : ν = lam⁻¹ • (x - κ • m) := by rw [hsnell, inv_smul_smul₀ hlam]
  rw [fresnelRPerp_def, hν, inner_smul_right, inner_smul_right, inner_sub_left, inner_add_left,
    inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hnum : z₁ * (lam⁻¹ * ⟪x, x - κ • m⟫) - z₂ * (lam⁻¹ * ⟪m, x - κ • m⟫) =
      lam⁻¹ * (z₁ * ⟪x, x - κ • m⟫ - z₂ * ⟪m, x - κ • m⟫) := by ring
  have hden : z₁ * (lam⁻¹ * ⟪x, x - κ • m⟫) + z₂ * (lam⁻¹ * ⟪m, x - κ • m⟫) =
      lam⁻¹ * (z₁ * ⟪x, x - κ • m⟫ + z₂ * ⟪m, x - κ • m⟫) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hlam)]

private lemma inner_lin_comb_snell {x m : V} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (a b κ : ℝ) :
    ⟪a • x + b • m, x - κ • m⟫ = a - κ * b + (b - κ * a) * ⟪x, m⟫ := by
  have hxx : ⟪x, x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hmm : ⟪m, m⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hmx : ⟪m, x⟫ = ⟪x, m⟫ := real_inner_comm x m
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, hxx, hmm, hmx]
  ring

/-- Unit-sphere expansion of the reflected parallel Fresnel amplitude ratio in terms of `⟪x, m⟫`.
-/
theorem fresnelRPar_snell_unit {x m ν : V} {κ lam z₁ z₂ aPar : ℝ}
    (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    fresnelRPar z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPar =
      (z₂ + κ * z₁ - (z₁ + κ * z₂) * ⟪x, m⟫) /
        (z₂ - κ * z₁ + (z₁ - κ * z₂) * ⟪x, m⟫) * aPar := by
  rw [fresnelRPar_snell hsnell hlam, sub_eq_add_neg, ← neg_smul,
    inner_lin_comb_snell hx hm z₂ (-z₁) κ, inner_lin_comb_snell hx hm z₂ z₁ κ]
  ring_nf

/-- Unit-sphere expansion of the reflected perpendicular Fresnel amplitude ratio in terms of
`⟪x, m⟫`. -/
theorem fresnelRPerp_snell_unit {x m ν : V} {κ lam z₁ z₂ aPerp : ℝ}
    (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    fresnelRPerp z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPerp =
      (z₁ + κ * z₂ - (z₂ + κ * z₁) * ⟪x, m⟫) /
        (z₁ - κ * z₂ + (z₂ - κ * z₁) * ⟪x, m⟫) * aPerp := by
  rw [fresnelRPerp_snell hsnell hlam, sub_eq_add_neg, ← neg_smul,
    inner_lin_comb_snell hx hm z₁ (-z₂) κ, inner_lin_comb_snell hx hm z₁ z₂ κ]
  ring_nf

end InnerProduct

/-- Expresses `fresnelP κ (z₂ / z₁) t` in unnormalized impedance form. -/
theorem fresnelP_impedance (κ z₁ z₂ t : ℝ) (hz₁ : z₁ ≠ 0) :
    fresnelP κ (z₂ / z₁) t =
      (z₂ + κ * z₁ - (z₁ + κ * z₂) * t) / (z₂ - κ * z₁ + (z₁ - κ * z₂) * t) := by
  rw [fresnelP_def]
  have hnum : z₂ / z₁ + κ - (1 + κ * (z₂ / z₁)) * t =
      (z₂ + κ * z₁ - (z₁ + κ * z₂) * t) / z₁ := by
    field_simp
  have hden : z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t =
      (z₂ - κ * z₁ + (z₁ - κ * z₂) * t) / z₁ := by
    field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hz₁]

/-- Expresses `fresnelQ κ (z₂ / z₁) t` in unnormalized impedance form. -/
theorem fresnelQ_impedance (κ z₁ z₂ t : ℝ) (hz₁ : z₁ ≠ 0) :
    fresnelQ κ (z₂ / z₁) t =
      (z₁ + κ * z₂ - (z₂ + κ * z₁) * t) / (z₁ - κ * z₂ + (z₂ - κ * z₁) * t) := by
  rw [fresnelQ_def]
  have hnum : 1 + κ * (z₂ / z₁) - (z₂ / z₁ + κ) * t =
      (z₁ + κ * z₂ - (z₂ + κ * z₁) * t) / z₁ := by
    field_simp
  have hden : 1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t =
      (z₁ - κ * z₂ + (z₂ - κ * z₁) * t) / z₁ := by
    field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hz₁]

/-- Equivalence between the dimensionless Fresnel reflection coefficient at `σ = z₂ / z₁` with
polarization weights `aPar^2 / (aPar^2 + aPerp^2)` and `aPerp^2 / (aPar^2 + aPerp^2)` and the
wave-impedance Fresnel formula. -/
theorem fresnelReflect_eq_impedance (κ z₁ z₂ aPar aPerp t : ℝ) (hz₁ : z₁ ≠ 0) :
    fresnelReflect κ (z₂ / z₁) (aPar ^ 2 / (aPar ^ 2 + aPerp ^ 2))
        (aPerp ^ 2 / (aPar ^ 2 + aPerp ^ 2)) t =
      ((z₂ + κ * z₁ - (z₁ + κ * z₂) * t) / (z₂ - κ * z₁ + (z₁ - κ * z₂) * t)) ^ 2 *
          (aPar ^ 2 / (aPar ^ 2 + aPerp ^ 2)) +
        ((z₁ + κ * z₂ - (z₂ + κ * z₁) * t) / (z₁ - κ * z₂ + (z₂ - κ * z₁) * t)) ^ 2 *
          (aPerp ^ 2 / (aPar ^ 2 + aPerp ^ 2)) := by
  rw [fresnelReflect_def, fresnelP_impedance κ z₁ z₂ t hz₁, fresnelQ_impedance κ z₁ z₂ t hz₁]
  ring

/-- Along Snell's law on the unit sphere, the reflected energy ratio `(R_∥^2 + R_⊥^2) /
(A_∥^2 + A_⊥^2)` equals `fresnelReflect κ (z₂ / z₁) α β ⟪x, m⟫` with `α = A_∥^2 /
(A_∥^2 + A_⊥^2)` and `β = A_⊥^2 / (A_∥^2 + A_⊥^2)`. -/
theorem fresnelReflect_snell_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x m ν : V} {κ lam z₁ z₂ aPar aPerp : ℝ}
    (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0)
    (hz₁ : z₁ ≠ 0) :
    (fresnelRPar z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPar ^ 2 + fresnelRPerp z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPerp ^ 2) /
        (aPar ^ 2 + aPerp ^ 2) =
      fresnelReflect κ (z₂ / z₁) (aPar ^ 2 / (aPar ^ 2 + aPerp ^ 2))
        (aPerp ^ 2 / (aPar ^ 2 + aPerp ^ 2)) ⟪x, m⟫ := by
  rw [fresnelRPar_snell_unit hx hm hsnell hlam, fresnelRPerp_snell_unit hx hm hsnell hlam,
    fresnelReflect_eq_impedance κ z₁ z₂ aPar aPerp ⟪x, m⟫ hz₁]
  ring

/-- Along Snell's law on the unit sphere, the transmitted energy ratio
`1 - (R_∥^2 + R_⊥^2) / (A_∥^2 + A_⊥^2)` equals `fresnelTransmit κ (z₂ / z₁) α β ⟪x, m⟫`
with `α = A_∥^2 / (A_∥^2 + A_⊥^2)` and `β = A_⊥^2 / (A_∥^2 + A_⊥^2)`. -/
theorem fresnelTransmit_snell_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x m ν : V} {κ lam z₁ z₂ aPar aPerp : ℝ}
    (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0)
    (hz₁ : z₁ ≠ 0) :
    1 - (fresnelRPar z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPar ^ 2 +
          fresnelRPerp z₁ z₂ ⟪x, ν⟫ ⟪m, ν⟫ aPerp ^ 2) / (aPar ^ 2 + aPerp ^ 2) =
      fresnelTransmit κ (z₂ / z₁) (aPar ^ 2 / (aPar ^ 2 + aPerp ^ 2))
        (aPerp ^ 2 / (aPar ^ 2 + aPerp ^ 2)) ⟪x, m⟫ := by
  rw [fresnelTransmit_def, fresnelReflect_snell_eq hx hm hsnell hlam hz₁]

/-- Remark `\label{rem2.3}` (reflection): once `SnellRefracts κ x m ν` holds (`κ ≠ 0`),
`fresnelReflect κ σ α β ⟪x, m⟫` depends only on `x` and the unit normal `ν`, through
`refractDir κ x ν`. -/
theorem fresnelReflect_eq_of_snellRefracts {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (σ α β : ℝ)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : SnellRefracts κ x m ν) :
    fresnelReflect κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫ =
      fresnelReflect κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)),
          refractDir κ (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))⟫ := by
  rw [snellRefracts_refractDir_eq hκ h]

/-- Remark `\label{rem2.3}` (transmission): once `SnellRefracts κ x m ν` holds (`κ ≠ 0`),
`fresnelTransmit κ σ α β ⟪x, m⟫` depends only on `x` and the unit normal `ν`, through
`refractDir κ x ν`. -/
theorem fresnelTransmit_eq_of_snellRefracts {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (σ α β : ℝ)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : SnellRefracts κ x m ν) :
    fresnelTransmit κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫ =
      fresnelTransmit κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)),
          refractDir κ (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))⟫ := by
  rw [snellRefracts_refractDir_eq hκ h]

/-- Two refracted directions `m₁, m₂` sharing the same unit interface normal `ν` for incident
direction `x` have identical Fresnel reflection coefficients. -/
theorem fresnelReflect_eq_of_snellRefracts_same_normal {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (σ α β : ℝ)
    {x m₁ m₂ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h₁ : SnellRefracts κ x m₁ ν) (h₂ : SnellRefracts κ x m₂ ν) :
    fresnelReflect κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)), (m₁ : EuclideanSpace ℝ (Fin n))⟫ =
      fresnelReflect κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)), (m₂ : EuclideanSpace ℝ (Fin n))⟫ := by
  rw [fresnelReflect_eq_of_snellRefracts hκ σ α β h₁,
    fresnelReflect_eq_of_snellRefracts hκ σ α β h₂]

/-- Two refracted directions `m₁, m₂` sharing the same unit interface normal `ν` for incident
direction `x` have identical Fresnel transmission coefficients. -/
theorem fresnelTransmit_eq_of_snellRefracts_same_normal {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (σ α β : ℝ)
    {x m₁ m₂ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h₁ : SnellRefracts κ x m₁ ν) (h₂ : SnellRefracts κ x m₂ ν) :
    fresnelTransmit κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)), (m₁ : EuclideanSpace ℝ (Fin n))⟫ =
      fresnelTransmit κ σ α β
        ⟪(x : EuclideanSpace ℝ (Fin n)), (m₂ : EuclideanSpace ℝ (Fin n))⟫ := by
  rw [fresnelTransmit_eq_of_snellRefracts hκ σ α β h₁,
    fresnelTransmit_eq_of_snellRefracts hκ σ α β h₂]

/-! ### Denominator Positivity -/

private lemma affine_pos_of_endpoints {a c d t : ℝ} (ha : a < 1) (hat : a ≤ t) (ht1 : t ≤ 1)
    (hfa : 0 < c + d * a) (hf1 : 0 < c + d * 1) : 0 < c + d * t := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have hid : (1 - a) * (c + d * t) = (t - a) * (c + d * 1) + (1 - t) * (c + d * a) := by ring
  have hsum : 0 < (t - a) * (c + d * 1) + (1 - t) * (c + d * a) := by
    rcases lt_or_eq_of_le ht1 with ht | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hat) hf1.le)
        (mul_pos (sub_pos.mpr ht) hfa)
    · rw [sub_self, zero_mul, add_zero]
      exact mul_pos (sub_pos.mpr ha) hf1
  rw [← hid] at hsum
  exact pos_of_mul_pos_right hsum h1a.le

/-- Positivity of the denominator of `fresnelP` when `κ < -1`, `0 < σ`, and `t ∈ [1 / κ, 1]`. -/
theorem fresnelPDen_pos_of_lt_neg_one {κ σ t : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (ht₁ : 1 / κ ≤ t) (ht₂ : t ≤ 1) :
    0 < σ - κ + (1 - κ * σ) * t := by
  have hκ0 : κ < 0 := by linarith
  have ha : 1 / κ < 1 := (div_lt_one_of_neg hκ0).mpr (by linarith)
  have hfa : 0 < σ - κ + (1 - κ * σ) * (1 / κ) := by
    have heq : σ - κ + (1 - κ * σ) * (1 / κ) = (κ ^ 2 - 1) / (-κ) := by
      field_simp [hκ0.ne]
      ring
    rw [heq]
    exact div_pos (by nlinarith) (neg_pos.mpr hκ0)
  have hf1 : 0 < σ - κ + (1 - κ * σ) * 1 := by
    have heq : σ - κ + (1 - κ * σ) * 1 = (σ + 1) * (1 - κ) := by ring
    rw [heq]
    exact mul_pos (by linarith) (by linarith)
  exact affine_pos_of_endpoints ha ht₁ ht₂ hfa hf1

/-- Positivity of the denominator of `fresnelQ` when `κ < -1`, `0 < σ`, and `t ∈ [1 / κ, 1]`. -/
theorem fresnelQDen_pos_of_lt_neg_one {κ σ t : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (ht₁ : 1 / κ ≤ t) (ht₂ : t ≤ 1) :
    0 < 1 - κ * σ + (σ - κ) * t := by
  have hκ0 : κ < 0 := by linarith
  have ha : 1 / κ < 1 := (div_lt_one_of_neg hκ0).mpr (by linarith)
  have hfa : 0 < 1 - κ * σ + (σ - κ) * (1 / κ) := by
    have heq : 1 - κ * σ + (σ - κ) * (1 / κ) = σ * (κ ^ 2 - 1) / (-κ) := by
      field_simp [hκ0.ne]
      ring
    rw [heq]
    exact div_pos (mul_pos hσ (by nlinarith)) (neg_pos.mpr hκ0)
  have hf1 : 0 < 1 - κ * σ + (σ - κ) * 1 := by
    have heq : 1 - κ * σ + (σ - κ) * 1 = (σ + 1) * (1 - κ) := by ring
    rw [heq]
    exact mul_pos (by linarith) (by linarith)
  exact affine_pos_of_endpoints ha ht₁ ht₂ hfa hf1

/-- Positivity of the denominator of `fresnelP` when `-1 < κ < 0`, `0 < σ`, and `t ∈ [κ, 1]`. -/
theorem fresnelPDen_pos_of_neg_one_lt {κ σ t : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (ht₁ : κ ≤ t) (ht₂ : t ≤ 1) :
    0 < σ - κ + (1 - κ * σ) * t := by
  have hfa : 0 < σ - κ + (1 - κ * σ) * κ := by
    have heq : σ - κ + (1 - κ * σ) * κ = σ * ((1 - κ) * (1 + κ)) := by ring
    rw [heq]
    exact mul_pos hσ (mul_pos (by linarith) (by linarith))
  have hf1 : 0 < σ - κ + (1 - κ * σ) * 1 := by
    have heq : σ - κ + (1 - κ * σ) * 1 = (σ + 1) * (1 - κ) := by ring
    rw [heq]
    exact mul_pos (by linarith) (by linarith)
  exact affine_pos_of_endpoints (by linarith) ht₁ ht₂ hfa hf1

/-- Positivity of the denominator of `fresnelQ` when `-1 < κ < 0`, `0 < σ`, and `t ∈ [κ, 1]`. -/
theorem fresnelQDen_pos_of_neg_one_lt {κ σ t : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (ht₁ : κ ≤ t) (ht₂ : t ≤ 1) :
    0 < 1 - κ * σ + (σ - κ) * t := by
  have hfa : 0 < 1 - κ * σ + (σ - κ) * κ := by
    have heq : 1 - κ * σ + (σ - κ) * κ = (1 - κ) * (1 + κ) := by ring
    rw [heq]
    exact mul_pos (by linarith) (by linarith)
  have hf1 : 0 < 1 - κ * σ + (σ - κ) * 1 := by
    have heq : 1 - κ * σ + (σ - κ) * 1 = (σ + 1) * (1 - κ) := by ring
    rw [heq]
    exact mul_pos (by linarith) (by linarith)
  exact affine_pos_of_endpoints (by linarith) ht₁ ht₂ hfa hf1

end Papers.arxiv_2603_11092

end
