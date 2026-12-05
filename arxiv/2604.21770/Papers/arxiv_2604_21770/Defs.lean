module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Core Definitions and Autonomous Vector Fields for Interacting Matter Creation

Canonical definitions from Sections 2 and 3 of Halder et al. (`arXiv:2604.21770v2`),
Section `\label{sec-basic-eqns}` and Section `\label{sec-dyn-analysis}`:

* Compact physical phase space `physicalDomain` (`[0, 1] × [0, 1]`), density parameter
  `omegaF`, deceleration parameter `decelerationParam`, creation pressure `creationPressure`,
  and effective equation-of-state parameters `effectiveEosDm`, `effectiveEosF`.
* Interaction prescriptions `interactionA` through `interactionF`.
* Unregularized autonomous system `generalSystem` and the six regularized planar vector fields
  `vfA` through `vfF`, with shared second component `regZ`.

## Main declarations

* `physicalDomain`, `omegaF`, `decelerationParam`, `creationPressure`, `effectiveEosDm`,
  `effectiveEosF`
* `interactionA`, `interactionB`, `interactionC`, `interactionD`, `interactionE`, `interactionF`
* `generalSystem`, `regZ`, `vfA`, `vfB`, `vfC`, `vfD`, `vfE`, `vfF`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 2 (`\label{sec-basic-eqns}`, lines 204–349) and Sec. 3 (`\label{sec-dyn-analysis}`,
  lines 356–447, 545–566, 666–685, 720–742, 781–799, 874–894).

## Formalization notes

None in the definitions themselves.
-/

public section

open Set

namespace Papers.arxiv_2604_21770

/-! ### 1. Physical Domain and Cosmological Quantities -/

/-- Compact physical phase space `𝔻 = [0, 1] × [0, 1]` for `(x, z)` where
`x = κ² ρ_dm / (3 H²)` and `z = H₀ / (H₀ + H)`. -/
def physicalDomain : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Definitional equality for `physicalDomain`. -/
theorem physicalDomain_def :
    physicalDomain = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by rfl

@[simp, grind =] theorem mem_physicalDomain_iff {p : ℝ × ℝ} :
    p ∈ physicalDomain ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [physicalDomain_def, Icc_prod_Icc, mem_Icc, Prod.le_def]
  tauto

/-- Second-fluid density parameter `Ω_f = 1 - x` from the flat Friedmann constraint. -/
def omegaF (x : ℝ) : ℝ := 1 - x

/-- Definitional equality for `omegaF`. -/
theorem omegaF_def (x : ℝ) : omegaF x = 1 - x := by rfl

@[simp, grind =] theorem omegaF_apply (x : ℝ) : omegaF x = 1 - x := by rfl

/-- Deceleration parameter `q = (1 / 2) * (1 + 3 w (1 - x) - α x z / (1 - z))`
for `z ≠ 1`. Guarded by `z < 1` in cosmological theorems. -/
noncomputable def decelerationParam (w α x z : ℝ) : ℝ :=
  (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2

/-- Definitional equality for `decelerationParam`. -/
theorem decelerationParam_def (w α x z : ℝ) :
    decelerationParam w α x z = (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2 := by rfl

@[simp, grind =] theorem decelerationParam_apply (w α x z : ℝ) :
    decelerationParam w α x z = (1 + 3 * w * (1 - x) - α * x * z / (1 - z)) / 2 := by rfl

/-- Adiabatic creation pressure `p_c = -(Ψ / (3 H)) * ρ_dm`. Guarded by `H ≠ 0`. -/
noncomputable def creationPressure (Ψ H ρdm : ℝ) : ℝ := -(Ψ / (3 * H)) * ρdm

/-- Definitional equality for `creationPressure`. -/
theorem creationPressure_def (Ψ H ρdm : ℝ) :
    creationPressure Ψ H ρdm = -(Ψ / (3 * H)) * ρdm := by rfl

@[simp, grind =] theorem creationPressure_apply (Ψ H ρdm : ℝ) :
    creationPressure Ψ H ρdm = -(Ψ / (3 * H)) * ρdm := by rfl

/-- Effective dark matter equation-of-state parameter
`w_dm^{eff} = Q / (3 H ρ_dm) - Ψ / (3 H)`. Guarded by `H ≠ 0` and `ρ_dm ≠ 0`. -/
noncomputable def effectiveEosDm (Q Ψ H ρdm : ℝ) : ℝ :=
  Q / (3 * H * ρdm) - Ψ / (3 * H)

/-- Definitional equality for `effectiveEosDm`. -/
theorem effectiveEosDm_def (Q Ψ H ρdm : ℝ) :
    effectiveEosDm Q Ψ H ρdm = Q / (3 * H * ρdm) - Ψ / (3 * H) := by rfl

@[simp, grind =] theorem effectiveEosDm_apply (Q Ψ H ρdm : ℝ) :
    effectiveEosDm Q Ψ H ρdm = Q / (3 * H * ρdm) - Ψ / (3 * H) := by rfl

/-- Effective second-fluid equation-of-state parameter `w_f^{eff} = w - Q / (3 H ρ_f)`.
Guarded by `H ≠ 0` and `ρ_f ≠ 0`. -/
noncomputable def effectiveEosF (w Q H ρf : ℝ) : ℝ :=
  w - Q / (3 * H * ρf)

/-- Definitional equality for `effectiveEosF`. -/
theorem effectiveEosF_def (w Q H ρf : ℝ) :
    effectiveEosF w Q H ρf = w - Q / (3 * H * ρf) := by rfl

@[simp, grind =] theorem effectiveEosF_apply (w Q H ρf : ℝ) :
    effectiveEosF w Q H ρf = w - Q / (3 * H * ρf) := by rfl

/-! ### 2. Six Phenomenological Interaction Prescriptions -/

/-- Model A global dark-matter interaction `Q = μ H ρ_dm`. -/
def interactionA (μ H ρdm : ℝ) : ℝ := μ * H * ρdm

theorem interactionA_def (μ H ρdm : ℝ) : interactionA μ H ρdm = μ * H * ρdm := by rfl

@[simp, grind =] theorem interactionA_apply (μ H ρdm : ℝ) :
    interactionA μ H ρdm = μ * H * ρdm := by rfl

/-- Model B local dark-matter interaction `Q = Γ ρ_dm`. -/
def interactionB (Γ ρdm : ℝ) : ℝ := Γ * ρdm

theorem interactionB_def (Γ ρdm : ℝ) : interactionB Γ ρdm = Γ * ρdm := by rfl

@[simp, grind =] theorem interactionB_apply (Γ ρdm : ℝ) :
    interactionB Γ ρdm = Γ * ρdm := by rfl

/-- Model C global second-fluid interaction `Q = ξ H ρ_f`. -/
def interactionC (ξ H ρf : ℝ) : ℝ := ξ * H * ρf

theorem interactionC_def (ξ H ρf : ℝ) : interactionC ξ H ρf = ξ * H * ρf := by rfl

@[simp, grind =] theorem interactionC_apply (ξ H ρf : ℝ) :
    interactionC ξ H ρf = ξ * H * ρf := by rfl

/-- Model D local second-fluid interaction `Q = Γ̃ ρ_f`. -/
def interactionD (Γt ρf : ℝ) : ℝ := Γt * ρf

theorem interactionD_def (Γt ρf : ℝ) : interactionD Γt ρf = Γt * ρf := by rfl

@[simp, grind =] theorem interactionD_apply (Γt ρf : ℝ) :
    interactionD Γt ρf = Γt * ρf := by rfl

/-- Model E global mixed interaction `Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`.
Guarded by `ρ_dm + ρ_f ≠ 0`. -/
noncomputable def interactionE (δ H ρdm ρf : ℝ) : ℝ :=
  δ * H * (ρdm * ρf / (ρdm + ρf))

theorem interactionE_def (δ H ρdm ρf : ℝ) :
    interactionE δ H ρdm ρf = δ * H * (ρdm * ρf / (ρdm + ρf)) := by rfl

@[simp, grind =] theorem interactionE_apply (δ H ρdm ρf : ℝ) :
    interactionE δ H ρdm ρf = δ * H * (ρdm * ρf / (ρdm + ρf)) := by rfl

/-- Model F local mixed interaction `Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`.
Guarded by `ρ_dm + ρ_f ≠ 0`. -/
noncomputable def interactionF (Γb ρdm ρf : ℝ) : ℝ :=
  Γb * (ρdm * ρf / (ρdm + ρf))

theorem interactionF_def (Γb ρdm ρf : ℝ) :
    interactionF Γb ρdm ρf = Γb * (ρdm * ρf / (ρdm + ρf)) := by rfl

@[simp, grind =] theorem interactionF_apply (Γb ρdm ρf : ℝ) :
    interactionF Γb ρdm ρf = Γb * (ρdm * ρf / (ρdm + ρf)) := by rfl

/-! ### 3. Unregularized and Regularized Autonomous Dynamical Systems -/

/-- General autonomous ODE vector field `(dx/dN, dz/dN)` parameterized by
`qNorm = κ² Q / (3 H³)` at state `(x, z)` (valid for `z < 1`). -/
noncomputable def generalSystem (w α qNorm : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-qNorm + p.1 * (1 - p.1) * (3 * w + α * p.2 / (1 - p.2)),
    (3 / 2) * p.2 * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))

theorem generalSystem_def (w α qNorm : ℝ) (p : ℝ × ℝ) :
    generalSystem w α qNorm p =
      (-qNorm + p.1 * (1 - p.1) * (3 * w + α * p.2 / (1 - p.2)),
        (3 / 2) * p.2 * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by rfl

@[simp, grind =] theorem generalSystem_apply (w α qNorm : ℝ) (p : ℝ × ℝ) :
    generalSystem w α qNorm p =
      (-qNorm + p.1 * (1 - p.1) * (3 * w + α * p.2 / (1 - p.2)),
        (3 / 2) * p.2 * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by rfl

/-- Shared regularized second component `dz/dτ` across Models A–F:
`(3 / 2) z (1 - z) [(1 + w (1 - x))(1 - z) - α x z / 3]`. -/
noncomputable def regZ (w α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)

theorem regZ_def (w α : ℝ) (p : ℝ × ℝ) :
    regZ w α p =
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) := by
  rfl

@[simp, grind =] theorem regZ_apply (w α : ℝ) (p : ℝ × ℝ) :
    regZ w α p =
      (3 / 2) * p.2 * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) := by
  rfl

/-- Model A regularized vector field for `Q = μ H ρ_dm`. -/
noncomputable def vfA (w α μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-μ * p.1 * (1 - p.2) + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p)

theorem vfA_def (w α μ : ℝ) (p : ℝ × ℝ) :
    vfA w α μ p =
      (-μ * p.1 * (1 - p.2) + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        regZ w α p) := by rfl

@[simp, grind =] theorem vfA_apply (w α μ : ℝ) (p : ℝ × ℝ) :
    vfA w α μ p =
      (-μ * p.1 * (1 - p.2) + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) *
          ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rw [vfA_def, regZ_def]

/-- Model B regularized vector field for `Q = Γ ρ_dm` (`β = Γ / H₀`). -/
noncomputable def vfB (w α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-β * p.1 * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p)

theorem vfB_def (w α β : ℝ) (p : ℝ × ℝ) :
    vfB w α β p =
      (-β * p.1 * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
  rfl

@[simp, grind =] theorem vfB_apply (w α β : ℝ) (p : ℝ × ℝ) :
    vfB w α β p =
      (-β * p.1 * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) *
          ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rw [vfB_def, regZ_def]

/-- Model C regularized vector field for `Q = ξ H ρ_f`. -/
noncomputable def vfC (w α ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.1) * (-ξ * (1 - p.2) + 3 * w * p.1 * (1 - p.2) + α * p.1 * p.2), regZ w α p)

theorem vfC_def (w α ξ : ℝ) (p : ℝ × ℝ) :
    vfC w α ξ p =
      ((1 - p.1) * (-ξ * (1 - p.2) + 3 * w * p.1 * (1 - p.2) + α * p.1 * p.2),
        regZ w α p) := by rfl

@[simp, grind =] theorem vfC_apply (w α ξ : ℝ) (p : ℝ × ℝ) :
    vfC w α ξ p =
      ((1 - p.1) * (-ξ * (1 - p.2) + 3 * w * p.1 * (1 - p.2) + α * p.1 * p.2),
        (3 / 2) * p.2 * (1 - p.2) *
          ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rw [vfC_def, regZ_def]

/-- Model D regularized vector field for `Q = Γ̃ ρ_f` (`γ = Γ̃ / H₀`). -/
noncomputable def vfD (w α γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-γ * (1 - p.1) * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2), regZ w α p)

theorem vfD_def (w α γ : ℝ) (p : ℝ × ℝ) :
    vfD w α γ p =
      (-γ * (1 - p.1) * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        regZ w α p) := by rfl

@[simp, grind =] theorem vfD_apply (w α γ : ℝ) (p : ℝ × ℝ) :
    vfD w α γ p =
      (-γ * (1 - p.1) * p.2 + p.1 * (1 - p.1) * (3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) *
          ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rw [vfD_def, regZ_def]

/-- Model E regularized vector field for `Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`. -/
noncomputable def vfE (w α δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2), regZ w α p)

theorem vfE_def (w α δ : ℝ) (p : ℝ × ℝ) :
    vfE w α δ p =
      (p.1 * (1 - p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2), regZ w α p) := by
  rfl

@[simp, grind =] theorem vfE_apply (w α δ : ℝ) (p : ℝ × ℝ) :
    vfE w α δ p =
      (p.1 * (1 - p.1) * (-δ * (1 - p.2) + 3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) *
          ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rw [vfE_def, regZ_def]

/-- Model F regularized vector field for `Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)` (`ν = Γ̄ / H₀`). -/
noncomputable def vfF (w α ν : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2), regZ w α p)

theorem vfF_def (w α ν : ℝ) (p : ℝ × ℝ) :
    vfF w α ν p =
      (p.1 * (1 - p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2), regZ w α p) := by rfl

@[simp, grind =] theorem vfF_apply (w α ν : ℝ) (p : ℝ × ℝ) :
    vfF w α ν p =
      (p.1 * (1 - p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2),
        (3 / 2) * p.2 * (1 - p.2) *
          ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3)) := by
  rw [vfF_def, regZ_def]

end Papers.arxiv_2604_21770
