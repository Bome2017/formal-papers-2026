module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.SecondOrderBalance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Viscous Wall-Unit Scaling and Particle Anisotropy Decomposition (§2.1, §3.2)

Rescales the phase-space JPDF and fluid velocity difference into viscous wall units (`jpdfPlus`,
`velDiffPlus`), derives the wall-unit second-order balance `second_order_balance_viscous`
(`\eqref{SoSF}`), proves the diagnostic flux-difference identity (`⟨ω'_i²⟩⁺ - ⟨Δu'_i ω'_i⟩⁺`),
establishes the anisotropy decomposition `η^{(p)} = η_C + η_F`, and records the isotropy and
pancake/column asymptotic regimes for `η^{(p)}` under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2607.03455v1`), §2.1 (lines 192–216):
  viscous-unit second-order balance `\eqref{SoSF}` and anisotropy extremes/isotropy of
  `\eqref{particle_aniso}`.
- `main.tex`, §3.2 (lines 442–468): exact diagnostic evaluation
  of the flux term and the `η^{(p)} = η_C + η_F` decomposition.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open MeasureTheory Filter
open scoped Topology

/-! ### Viscous Wall-Unit Scaling -/

/-- Phase-space JPDF rescaled into viscous wall units `(r⁺, z⁺, ξ⁺)`. -/
def jpdfPlus (uτ ν : ℝ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (rPlus zPlus : ℝ)
    (ξPlus : ℝ × ℝ × ℝ) : ℝ :=
  uτ ^ 3 * P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus)

theorem jpdfPlus_def : jpdfPlus = fun uτ ν P rPlus zPlus ξPlus ↦
    uτ ^ 3 * P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) := by
  rfl

@[simp]
theorem jpdfPlus_apply (uτ ν : ℝ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (rPlus zPlus : ℝ)
    (ξPlus : ℝ × ℝ × ℝ) : jpdfPlus uτ ν P rPlus zPlus ξPlus =
      uτ ^ 3 * P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) := by
  rfl

/-- Fluid–particle relative velocity field rescaled into viscous wall units. -/
def velDiffPlus (uτ ν : ℝ) (U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp)
    (rPlus zPlus : ℝ) (ξPlus : ℝ × ℝ × ℝ) : ℝ :=
  uτ⁻¹ * U c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus)

theorem velDiffPlus_def : velDiffPlus = fun uτ ν U c rPlus zPlus ξPlus ↦
    uτ⁻¹ * U c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) := by
  rfl

@[simp]
theorem velDiffPlus_apply (uτ ν : ℝ) (U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp)
    (rPlus zPlus : ℝ) (ξPlus : ℝ × ℝ × ℝ) : velDiffPlus uτ ν U c rPlus zPlus ξPlus =
      uτ⁻¹ * U c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) := by
  rfl

private theorem integral_mul_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (g : ℝ × ℝ × ℝ → ℝ) (rPlus zPlus : ℝ) :
    ∫ ξPlus : ℝ × ℝ × ℝ, g (uτ • ξPlus) * jpdfPlus uτ ν P rPlus zPlus ξPlus =
      ∫ ξ : ℝ × ℝ × ℝ, g ξ * P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  rw [show (fun ξPlus : ℝ × ℝ × ℝ ↦ g (uτ • ξPlus) * jpdfPlus uτ ν P rPlus zPlus ξPlus) =
      fun ξPlus ↦ uτ ^ 3 *
        (g (uτ • ξPlus) * P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus))
      from by ext ξPlus; simp only [jpdfPlus_apply]; ring,
    integral_const_mul, Measure.integral_comp_smul_of_nonneg (volume : Measure (ℝ × ℝ × ℝ))
      (fun ξ ↦ g ξ * P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ) uτ (hR := huτ.le),
    hfin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 huτ.ne'), one_mul]

private theorem deriv_const_mul_ne {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact deriv_const_mul c hf
  · exact (deriv_zero_of_not_differentiableAt fun h ↦ hf <| by
      simpa [hc] using h.const_mul c⁻¹).trans
      (by rw [deriv_zero_of_not_differentiableAt hf, mul_zero])

private theorem partialZ_rescale {A c : ℝ} (hA : A ≠ 0) (f : ℝ → ℝ → ℝ) (rPlus zPlus : ℝ) :
    partialZ (fun r z ↦ A * f (c * r) (c * z)) rPlus zPlus =
      A * c * partialZ f (c * rPlus) (c * zPlus) := by
  rw [partialZ_apply, partialZ_apply, deriv_const_mul_ne hA,
    deriv_comp_mul_left c (fun z ↦ f (c * rPlus) z) zPlus, smul_eq_mul]; ring

private theorem partialR_rescale {A c : ℝ} (hA : A ≠ 0) (f : ℝ → ℝ → ℝ) (rPlus zPlus : ℝ) :
    partialR (fun r z ↦ A * f (c * r) (c * z)) rPlus zPlus =
      A * c * partialR f (c * rPlus) (c * zPlus) := by
  rw [partialR_apply, partialR_apply, deriv_const_mul_ne hA,
    deriv_comp_mul_left c (fun r ↦ f r (c * zPlus)) rPlus, smul_eq_mul]; ring

private theorem radialDiv_rescale {A c : ℝ} (hA : A ≠ 0) (hc : c ≠ 0)
    (f : ℝ → ℝ → ℝ) (rPlus zPlus : ℝ) :
    radialDiv (fun r z ↦ A * f (c * r) (c * z)) rPlus zPlus =
      A * c * radialDiv f (c * rPlus) (c * zPlus) := by
  rw [radialDiv_apply, radialDiv_apply, show (fun s : ℝ ↦ s * (A * f (c * s) (c * zPlus))) =
      fun s ↦ (A / c) * ((c * s) * f (c * s) (c * zPlus)) from by ext s; field_simp [hc],
    deriv_const_mul_ne (div_ne_zero hA hc),
    deriv_comp_mul_left c (fun t ↦ t * f t (c * zPlus)) rPlus, smul_eq_mul]
  rcases eq_or_ne rPlus 0 with rfl | hr <;> [simp; field_simp [hc, hr]]

/-- Marginal density is invariant under viscous velocity rescaling. -/
theorem marginalDensity_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (rPlus zPlus : ℝ) : marginalDensity (jpdfPlus uτ ν P) rPlus zPlus =
      marginalDensity P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  simpa [marginalDensity_apply] using integral_mul_jpdfPlus huτ P (fun _ ↦ 1) rPlus zPlus

private theorem condMean_rescale_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ)
    (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (k : ℕ) (gPlus g : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (rPlus zPlus : ℝ)
    (hg : ∀ ξPlus : ℝ × ℝ × ℝ, gPlus rPlus zPlus ξPlus =
      (uτ ^ k)⁻¹ * g ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus)) :
    condMean (jpdfPlus uτ ν P) gPlus rPlus zPlus =
      (uτ ^ k)⁻¹ * condMean P g ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  simp only [condMean_apply, marginalDensity_jpdfPlus huτ]
  rw [show (fun ξPlus : ℝ × ℝ × ℝ ↦ gPlus rPlus zPlus ξPlus * jpdfPlus uτ ν P rPlus zPlus ξPlus) =
      fun ξPlus ↦ (uτ ^ k)⁻¹ * (g ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) *
        jpdfPlus uτ ν P rPlus zPlus ξPlus) from by ext ξPlus; rw [hg ξPlus]; ring,
    integral_const_mul, integral_mul_jpdfPlus huτ P
      (fun ξ ↦ g ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ) rPlus zPlus]; ring

/-- Conditioned mean vertical velocity scales by `uτ⁻¹` under viscous rescaling. -/
theorem meanW_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (rPlus zPlus : ℝ) :
    meanW (jpdfPlus uτ ν P) rPlus zPlus =
      uτ⁻¹ * meanW P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  simpa [meanW_apply] using condMean_rescale_jpdfPlus huτ P 1 (fun _ _ ↦ velW) (fun _ _ ↦ velW)
    rPlus zPlus fun ξPlus ↦ by
      simp only [velW_apply, Prod.smul_fst, smul_eq_mul, pow_one]; field_simp [huτ.ne']

/-- Conditioned mean relative velocity scales by `uτ⁻¹` under viscous rescaling. -/
theorem meanComp_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (c : SFComp) (rPlus zPlus : ℝ) : meanComp (jpdfPlus uτ ν P) c rPlus zPlus =
      uτ⁻¹ * meanComp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  simpa [meanComp_apply] using condMean_rescale_jpdfPlus huτ P 1 (fun _ _ ↦ velComp c)
    (fun _ _ ↦ velComp c) rPlus zPlus fun ξPlus ↦ by
      cases c <;> simp only [velComp_par, velComp_vert, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul, pow_one] <;> field_simp [huτ.ne']

private theorem flucW_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (rPlus zPlus : ℝ) (ξPlus : ℝ × ℝ × ℝ) : flucW (jpdfPlus uτ ν P) rPlus zPlus ξPlus =
      uτ⁻¹ * flucW P ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) := by
  simp only [flucW_apply, meanW_jpdfPlus huτ, velW_apply, Prod.smul_fst, smul_eq_mul]
  field_simp [huτ.ne']

private theorem flucComp_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (c : SFComp) (rPlus zPlus : ℝ) (ξPlus : ℝ × ℝ × ℝ) :
    flucComp (jpdfPlus uτ ν P) c rPlus zPlus ξPlus =
      uτ⁻¹ * flucComp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) (uτ • ξPlus) := by
  simp only [flucComp_apply, meanComp_jpdfPlus huτ]
  cases c <;> simp only [velComp_par, velComp_vert, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] <;>
    field_simp [huτ.ne']

/-- Second-order particle structure function scales by `(uτ ^ 2)⁻¹` under viscous rescaling. -/
theorem particleSoSF_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp)
    (rPlus zPlus : ℝ) : particleSoSF (jpdfPlus uτ ν P) c rPlus zPlus =
      (uτ ^ 2)⁻¹ * particleSoSF P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  rw [particleSoSF_apply, particleSoSF_apply]
  exact condMean_rescale_jpdfPlus huτ P 2 _ _ rPlus zPlus fun ξ ↦ by
    rw [flucComp_jpdfPlus huτ]; ring

/-- Fluid–particle relative velocity covariance scales by `(uτ ^ 2)⁻¹` under viscous
rescaling. -/
theorem fluidParticleCov_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (rPlus zPlus : ℝ) :
    fluidParticleCov (jpdfPlus uτ ν P) (velDiffPlus uτ ν U) c rPlus zPlus =
      (uτ ^ 2)⁻¹ * fluidParticleCov P U c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  have hmeanU : condMean (jpdfPlus uτ ν P) (velDiffPlus uτ ν U c) rPlus zPlus =
      uτ⁻¹ * condMean P (U c) ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
    simpa using condMean_rescale_jpdfPlus huτ P 1 (velDiffPlus uτ ν U c) (U c) rPlus zPlus
      fun ξPlus ↦ by simp only [velDiffPlus_apply, pow_one]
  rw [fluidParticleCov_apply, fluidParticleCov_apply]
  refine condMean_rescale_jpdfPlus huτ P 2 _ _ rPlus zPlus fun ξPlus ↦ ?_
  rw [condFluc_apply, velDiffPlus_apply, hmeanU, condFluc_apply, flucComp_jpdfPlus huτ]; ring

/-- Mean transport operator `𝒟_i` scales by `ν / uτ ^ 4` under viscous rescaling. -/
theorem transportOp_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp)
    (rPlus zPlus : ℝ) : transportOp (jpdfPlus uτ ν P) c rPlus zPlus =
      (ν / uτ ^ 4) * transportOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  rw [transportOp_apply, marginalDensity_jpdfPlus huτ, meanW_jpdfPlus huτ, meanComp_jpdfPlus huτ,
    show particleSoSF (jpdfPlus uτ ν P) c =
      fun r z ↦ (uτ ^ 2)⁻¹ * particleSoSF P c ((ν / uτ) * r) ((ν / uτ) * z)
      from funext fun r ↦ funext fun z ↦ particleSoSF_jpdfPlus huτ P c r z,
    partialZ_rescale (inv_ne_zero (pow_ne_zero 2 huτ.ne')),
    partialR_rescale (inv_ne_zero (pow_ne_zero 2 huτ.ne')), transportOp_apply]; ring

/-- Mean-gradient coupling operator `ℳ_i` scales by `ν / uτ ^ 4` under viscous rescaling. -/
theorem meanCouplingOp_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (c : SFComp) (rPlus zPlus : ℝ) : meanCouplingOp (jpdfPlus uτ ν P) c rPlus zPlus =
      (ν / uτ ^ 4) * meanCouplingOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  have hcw : covWComp (jpdfPlus uτ ν P) c rPlus zPlus =
      (uτ ^ 2)⁻¹ * covWComp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
    rw [covWComp_apply, covWComp_apply]; exact condMean_rescale_jpdfPlus huτ P 2 _ _ rPlus zPlus
      fun ξ ↦ by rw [flucW_jpdfPlus huτ, flucComp_jpdfPlus huτ]; ring
  have hcp : covParComp (jpdfPlus uτ ν P) c rPlus zPlus =
      (uτ ^ 2)⁻¹ * covParComp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
    rw [covParComp_apply, covParComp_apply]; exact condMean_rescale_jpdfPlus huτ P 2 _ _ rPlus zPlus
      fun ξ ↦ by rw [flucComp_jpdfPlus huτ, flucComp_jpdfPlus huτ]; ring
  rw [meanCouplingOp_apply, marginalDensity_jpdfPlus huτ, hcw, hcp,
    show meanComp (jpdfPlus uτ ν P) c =
      fun r z ↦ uτ⁻¹ * meanComp P c ((ν / uτ) * r) ((ν / uτ) * z)
      from funext fun r ↦ funext fun z ↦ meanComp_jpdfPlus huτ P c r z,
    partialZ_rescale (inv_ne_zero huτ.ne'), partialR_rescale (inv_ne_zero huτ.ne'),
    meanCouplingOp_apply]; ring

/-- Energy-flux divergence operator `ℱ_i` scales by `ν / uτ ^ 4` under viscous rescaling. -/
theorem fluxOp_jpdfPlus {uτ ν : ℝ} (huτ : 0 < uτ) (hν : 0 < ν) (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (c : SFComp) (rPlus zPlus : ℝ) : fluxOp (jpdfPlus uτ ν P) c rPlus zPlus =
      (ν / uτ ^ 4) * fluxOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) := by
  have hfw (r z : ℝ) : fluxWCompSq (jpdfPlus uτ ν P) c r z =
      (uτ ^ 3)⁻¹ * fluxWCompSq P c ((ν / uτ) * r) ((ν / uτ) * z) := by
    rw [fluxWCompSq_apply, fluxWCompSq_apply]; exact condMean_rescale_jpdfPlus huτ P 3 _ _ r z
      fun ξ ↦ by rw [flucW_jpdfPlus huτ, flucComp_jpdfPlus huτ]; ring
  have hfp (r z : ℝ) : fluxParCompSq (jpdfPlus uτ ν P) c r z =
      (uτ ^ 3)⁻¹ * fluxParCompSq P c ((ν / uτ) * r) ((ν / uτ) * z) := by
    rw [fluxParCompSq_apply, fluxParCompSq_apply]; exact condMean_rescale_jpdfPlus huτ P 3 _ _ r z
      fun ξ ↦ by rw [flucComp_jpdfPlus huτ, flucComp_jpdfPlus huτ]; ring
  rw [fluxOp_apply,
    show (fun r z ↦ marginalDensity (jpdfPlus uτ ν P) r z * fluxWCompSq (jpdfPlus uτ ν P) c r z) =
      fun r z ↦ (uτ ^ 3)⁻¹ * (marginalDensity P ((ν / uτ) * r) ((ν / uτ) * z) *
        fluxWCompSq P c ((ν / uτ) * r) ((ν / uτ) * z)) from by
      ext r z; rw [marginalDensity_jpdfPlus huτ, hfw]; ring,
    show (fun r z ↦ marginalDensity (jpdfPlus uτ ν P) r z *
        fluxParCompSq (jpdfPlus uτ ν P) c r z) =
      fun r z ↦ (uτ ^ 3)⁻¹ * (marginalDensity P ((ν / uτ) * r) ((ν / uτ) * z) *
        fluxParCompSq P c ((ν / uτ) * r) ((ν / uτ) * z)) from by
      ext r z; rw [marginalDensity_jpdfPlus huτ, hfp]; ring,
    partialZ_rescale (inv_ne_zero (pow_ne_zero 3 huτ.ne'))
      (fun r z ↦ marginalDensity P r z * fluxWCompSq P c r z),
    radialDiv_rescale (inv_ne_zero (pow_ne_zero 3 huτ.ne')) (div_ne_zero hν.ne' huτ.ne')
      (fun r z ↦ marginalDensity P r z * fluxParCompSq P c r z), fluxOp_apply]; ring

/-- Viscous wall-unit second-order structure function balance equation derived from
`second_order_balance_dimensional` (`\eqref{SoSF}`). -/
theorem second_order_balance_viscous {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {τp uτ ν rPlus zPlus : ℝ} (c : SFComp)
    (huτ : 0 < uτ) (hν : 0 < ν) (hrPlus : rPlus ≠ 0) (hτ : τp ≠ 0)
    (hρ : marginalDensity (jpdfPlus uτ ν P) rPlus zPlus ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))
    (haccel : match c with
      | .par => ∀ ξ : ℝ × ℝ × ℝ, parDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ =
          τp⁻¹ * (U .par ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ - velComp .par ξ)
      | .vert => ∀ ξ : ℝ × ℝ × ℝ, vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ =
          τp⁻¹ * (U .vert ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ - velComp .vert ξ)) :
    marginalDensity (jpdfPlus uτ ν P) rPlus zPlus * particleSoSF (jpdfPlus uτ ν P) c rPlus zPlus =
      marginalDensity (jpdfPlus uτ ν P) rPlus zPlus *
          fluidParticleCov (jpdfPlus uτ ν P) (velDiffPlus uτ ν U) c rPlus zPlus -
        (1 / 2 : ℝ) * stokesPlus τp uτ ν * (transportOp (jpdfPlus uτ ν P) c rPlus zPlus +
          meanCouplingOp (jpdfPlus uτ ν P) c rPlus zPlus +
          fluxOp (jpdfPlus uτ ν P) c rPlus zPlus) := by
  have hbal := second_order_balance_dimensional c (mul_ne_zero (div_ne_zero hν.ne' huτ.ne') hrPlus)
    (by rwa [← marginalDensity_jpdfPlus huτ]) hτ hpde hreg haccel
  rw [marginalDensity_jpdfPlus huτ, particleSoSF_jpdfPlus huτ, fluidParticleCov_jpdfPlus huτ,
    transportOp_jpdfPlus huτ, meanCouplingOp_jpdfPlus huτ, fluxOp_jpdfPlus huτ hν, stokesPlus_apply]
  have hbal_scaled := congrArg ((uτ ^ 2)⁻¹ * ·) hbal
  rw [show (1 / 2 : ℝ) * (τp * uτ ^ 2 / ν) *
        ((ν / uτ ^ 4) * transportOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
          (ν / uτ ^ 4) * meanCouplingOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
          (ν / uτ ^ 4) * fluxOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus)) =
      (uτ ^ 2)⁻¹ * ((τp / 2) * (transportOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
        meanCouplingOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) +
        fluxOp P c ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))) by field_simp [huτ.ne', hν.ne']]
  linarith [hbal_scaled]

/-- Exact diagnostic difference identity (`main.tex:442, 446`): the flux contribution equals
`⟨ω'_i²⟩⁺ - ⟨Δu'_i ω'_i⟩⁺` directly from `second_order_balance_viscous` without differentiating
higher-order moments. -/
theorem particleSoSF_sub_fluidParticleCov_eq
    {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {τp uτ ν rPlus zPlus : ℝ} (c : SFComp)
    (huτ : 0 < uτ) (hν : 0 < ν) (hrPlus : rPlus ≠ 0) (hτ : τp ≠ 0)
    (hρ : marginalDensity (jpdfPlus uτ ν P) rPlus zPlus ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))
    (haccel : match c with
      | .par => ∀ ξ : ℝ × ℝ × ℝ, parDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ =
          τp⁻¹ * (U .par ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ - velComp .par ξ)
      | .vert => ∀ ξ : ℝ × ℝ × ℝ, vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ =
          τp⁻¹ * (U .vert ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ - velComp .vert ξ)) :
    let PPlus := jpdfPlus uτ ν P
    particleSoSF PPlus c rPlus zPlus -
        fluidParticleCov PPlus (velDiffPlus uτ ν U) c rPlus zPlus =
      -(1 / 2 : ℝ) * stokesPlus τp uτ ν *
        (transportOp PPlus c rPlus zPlus + meanCouplingOp PPlus c rPlus zPlus +
          fluxOp PPlus c rPlus zPlus) / marginalDensity PPlus rPlus zPlus := by
  have hbal := second_order_balance_viscous c huτ hν hrPlus hτ hρ hpde hreg haccel
  dsimp only
  field_simp [hρ]
  linarith

/-! ### Particle Phase Anisotropy Decomposition and Limiting Regimes -/

/-- Exact decomposition `η^{(p)} = η_C + η_F` and `η^{(p)} = η_C + (1/2) * η_F^{printed}`
from the viscous second-order structure function balance for both components. -/
theorem particleAniso_eq_anisoCorr_add_anisoFlux
    {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {τp uτ ν rPlus zPlus : ℝ}
    (huτ : 0 < uτ) (hν : 0 < ν) (hrPlus : rPlus ≠ 0) (hτ : τp ≠ 0)
    (hρ : marginalDensity (jpdfPlus uτ ν P) rPlus zPlus ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus))
    (hpar : ∀ ξ : ℝ × ℝ × ℝ, parDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ =
        τp⁻¹ * (U .par ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ - velComp .par ξ))
    (hvert : ∀ ξ : ℝ × ℝ × ℝ, vertDot ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ =
        τp⁻¹ * (U .vert ((ν / uτ) * rPlus) ((ν / uτ) * zPlus) ξ - velComp .vert ξ)) :
    let PPlus := jpdfPlus uτ ν P; let UPlus := velDiffPlus uτ ν U
    let opPar := transportOp PPlus .par rPlus zPlus + meanCouplingOp PPlus .par rPlus zPlus +
      fluxOp PPlus .par rPlus zPlus
    let opVert := transportOp PPlus .vert rPlus zPlus + meanCouplingOp PPlus .vert rPlus zPlus +
      fluxOp PPlus .vert rPlus zPlus
    particleAniso (particleSoSF PPlus .par rPlus zPlus) (particleSoSF PPlus .vert rPlus zPlus) =
        anisoCorr (fluidParticleCov PPlus UPlus .par rPlus zPlus)
          (fluidParticleCov PPlus UPlus .vert rPlus zPlus)
          (particleSoSF PPlus .par rPlus zPlus) (particleSoSF PPlus .vert rPlus zPlus) +
        anisoFlux (stokesPlus τp uτ ν) (marginalDensity PPlus rPlus zPlus) opPar opVert
          (particleSoSF PPlus .par rPlus zPlus) (particleSoSF PPlus .vert rPlus zPlus) ∧
      particleAniso (particleSoSF PPlus .par rPlus zPlus) (particleSoSF PPlus .vert rPlus zPlus) =
        anisoCorr (fluidParticleCov PPlus UPlus .par rPlus zPlus)
          (fluidParticleCov PPlus UPlus .vert rPlus zPlus)
          (particleSoSF PPlus .par rPlus zPlus) (particleSoSF PPlus .vert rPlus zPlus) +
        (1 / 2 : ℝ) * anisoFluxPrinted (stokesPlus τp uτ ν) (marginalDensity PPlus rPlus zPlus)
          opPar opVert (particleSoSF PPlus .par rPlus zPlus)
          (particleSoSF PPlus .vert rPlus zPlus) := by
  intro PPlus UPlus opPar opVert
  let sP := particleSoSF PPlus .par rPlus zPlus
  let sV := particleSoSF PPlus .vert rPlus zPlus
  let cP := fluidParticleCov PPlus UPlus .par rPlus zPlus
  let cV := fluidParticleCov PPlus UPlus .vert rPlus zPlus
  let ρP := marginalDensity PPlus rPlus zPlus
  have hbalPar := second_order_balance_viscous .par huτ hν hrPlus hτ hρ hpde hreg hpar
  have hbalVert := second_order_balance_viscous .vert huτ hν hrPlus hτ hρ hpde hreg hvert
  have hmain : particleAniso sP sV = anisoCorr cP cV sP sV +
      anisoFlux (stokesPlus τp uτ ν) ρP opPar opVert sP sV := by
    simp only [particleAniso_apply, anisoCorr_apply, anisoFlux_apply]
    by_cases hsum : sP + sV = 0
    · rw [hsum, show ρP * sP + ρP * sV = 0 from by rw [← mul_add, hsum, mul_zero],
        div_zero, div_zero, div_zero, mul_zero, add_zero]
    · have hsub : ρP * (sP - sV) =
          ρP * (cP - cV) - (1 / 2 : ℝ) * stokesPlus τp uτ ν * (opPar - opVert) := by
        dsimp only [ρP, sP, sV, cP, cV, PPlus, UPlus, opPar, opVert] at hbalPar hbalVert ⊢
        linarith
      have hdiff := congrArg (· / ρP) hsub
      rw [mul_div_cancel_left₀ _ hρ, sub_div, mul_div_cancel_left₀ _ hρ] at hdiff
      rw [hdiff, show ρP * sP + ρP * sV = ρP * (sP + sV) by ring]; field_simp [hρ, hsum]; ring
  exact ⟨hmain, by rw [hmain, anisoFlux_eq_half_printed]⟩

/-- Isotropy characterization (`main.tex:216`): when `parSoSF + vertSoSF ≠ 0`,
`η^{(p)} = 0` if and only if horizontal and vertical structure functions are equal. -/
theorem particleAniso_eq_zero_iff {parSoSF vertSoSF : ℝ} (hsum : parSoSF + vertSoSF ≠ 0) :
    particleAniso parSoSF vertSoSF = 0 ↔ parSoSF = vertSoSF := by
  rw [particleAniso_apply, div_eq_zero_iff]
  simp [hsum, sub_eq_zero]

/-- Pancake-like asymptotic regime (`main.tex:216`): if `parSoSF > 0` eventually and
`vertSoSF / parSoSF → 0`, then `η^{(p)} → 1`. -/
theorem tendsto_particleAniso_one_of_ratio_zero {ι : Type*} {l : Filter ι}
    {parSoSF vertSoSF : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < parSoSF i)
    (hrat : Tendsto (fun i ↦ vertSoSF i / parSoSF i) l (𝓝 0)) :
    Tendsto (fun i ↦ particleAniso (parSoSF i) (vertSoSF i)) l (𝓝 1) := by
  have hlim : Tendsto (fun i ↦ (1 - vertSoSF i / parSoSF i) / (1 + vertSoSF i / parSoSF i))
      l (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hrat).div (tendsto_const_nhds.add hrat) (by norm_num)
  have hnorm : ((1 : ℝ) - 0) / (1 + 0) = 1 := by norm_num
  rw [hnorm] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with i hi
  rw [particleAniso_apply]
  field_simp [hi.ne']

/-- Column-like asymptotic regime (`main.tex:216`): if `vertSoSF > 0` eventually and
`parSoSF / vertSoSF → 0`, then `η^{(p)} → -1`. -/
theorem tendsto_particleAniso_neg_one_of_ratio_zero {ι : Type*} {l : Filter ι}
    {parSoSF vertSoSF : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < vertSoSF i)
    (hrat : Tendsto (fun i ↦ parSoSF i / vertSoSF i) l (𝓝 0)) :
    Tendsto (fun i ↦ particleAniso (parSoSF i) (vertSoSF i)) l (𝓝 (-1)) := by
  have hlim : Tendsto (fun i ↦ (parSoSF i / vertSoSF i - 1) / (parSoSF i / vertSoSF i + 1))
      l (𝓝 ((0 - 1) / (0 + 1))) :=
    (hrat.sub tendsto_const_nhds).div (hrat.add tendsto_const_nhds) (by norm_num)
  have hnorm : ((0 : ℝ) - 1) / (0 + 1) = -1 := by norm_num
  rw [hnorm] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with i hi
  rw [particleAniso_apply]
  field_simp [hi.ne']

end Papers.arxiv_2607_03455

end
end
