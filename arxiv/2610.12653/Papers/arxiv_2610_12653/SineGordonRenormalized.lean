module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_12653.ConvergenceBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Renormalized Tropical Sine-Gordon Loop Equation and Perturbative Expansion

Formalization of Section 3.4 (renormalized coupling `α_ren = α exp(-g^2 / ε)`, regulated and
renormalized tropical loop operators `\mathcal{P}_D^\ren` and `\mathcal{P}^\ren`, vacuum
counterterm subtraction, `ε → 0` limit, non-trivial witnesses, and explicit perturbative
coefficients and Taylor expansions up to `α_ren^3`) of Borinsky, Radkovski, and Rajalingam
Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_12653

open Filter Set Topology

/-! ### Section 1 (§3.4): Renormalized Tropical Loop Equation and Perturbative Expansion -/

/-- Bare mass coupling `α = α_ren * exp(g^2 / ε)` in `D = 2 - ε` dimensions. -/
noncomputable def bareAlpha (α_ren g ε : ℝ) : ℝ := α_ren * Real.exp (g ^ 2 / ε)

/-- Unfolding equality for `bareAlpha`. -/
theorem bareAlpha_def : bareAlpha = fun α_ren g ε ↦ α_ren * Real.exp (g ^ 2 / ε) := by
  unfold bareAlpha; rfl

/-- Pointwise evaluation formula for `bareAlpha`. -/
@[simp, grind =] theorem bareAlpha_apply (α_ren g ε : ℝ) :
    bareAlpha α_ren g ε = α_ren * Real.exp (g ^ 2 / ε) := by unfold bareAlpha; rfl

/-- Renormalized mass coupling `α_ren = α * exp(-g^2 / ε)` in `D = 2 - ε` dimensions. -/
noncomputable def renAlpha (α g ε : ℝ) : ℝ := α * Real.exp (-(g ^ 2) / ε)

/-- Unfolding equality for `renAlpha`. -/
theorem renAlpha_def : renAlpha = fun α g ε ↦ α * Real.exp (-(g ^ 2) / ε) := by
  unfold renAlpha; rfl

/-- Pointwise evaluation formula for `renAlpha`. -/
@[simp, grind =] theorem renAlpha_apply (α g ε : ℝ) :
    renAlpha α g ε = α * Real.exp (-(g ^ 2) / ε) := by unfold renAlpha; rfl

/-- `bareAlpha` and `renAlpha` are mutual inverses for every `ε : ℝ`. -/
theorem bareAlpha_renAlpha (α g ε : ℝ) : bareAlpha (renAlpha α g ε) g ε = α := by
  rw [bareAlpha_apply, renAlpha_apply, mul_assoc, ← Real.exp_add,
    show -(g ^ 2) / ε + g ^ 2 / ε = 0 by ring, Real.exp_zero, mul_one]

/-- `renAlpha` and `bareAlpha` are mutual inverses for every `ε : ℝ`. -/
theorem renAlpha_bareAlpha (α_ren g ε : ℝ) : renAlpha (bareAlpha α_ren g ε) g ε = α_ren := by
  rw [renAlpha_apply, bareAlpha_apply, mul_assoc, ← Real.exp_add,
    show g ^ 2 / ε + -(g ^ 2) / ε = 0 by ring, Real.exp_zero, mul_one]

/-- Linear functional `gradForm3 dφ dα dg (vφ, vα, vg) = dφ * vφ + dα * vα + dg * vg`. -/
noncomputable def gradForm3 (dφ dα dg : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  dφ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    dα • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    dg • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Unfolding equality for `gradForm3`. -/
theorem gradForm3_def (dφ dα dg : ℝ) :
    gradForm3 dφ dα dg =
      dφ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        dα • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        dg • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
  unfold gradForm3; rfl

/-- Pointwise evaluation formula for `gradForm3`. -/
@[simp, grind =] theorem gradForm3_apply (dφ dα dg : ℝ) (v : ℝ × ℝ × ℝ) :
    gradForm3 dφ dα dg v = dφ * v.1 + dα * v.2.1 + dg * v.2.2 := by
  rw [gradForm3_def]; simp [smul_eq_mul, add_assoc]

/-- Pullback `Γ_bare(φ, α, g) = Γ_ren(φ, α * exp(-g^2 / ε), g)` of a renormalized action. -/
noncomputable def bareActionOfRen (Γ_ren : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Γ_ren (p.1, renAlpha p.2.1 p.2.2 ε, p.2.2)

/-- Unfolding equality for `bareActionOfRen`. -/
theorem bareActionOfRen_def (Γ_ren : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) :
    bareActionOfRen Γ_ren ε = fun p : ℝ × ℝ × ℝ ↦ Γ_ren (p.1, renAlpha p.2.1 p.2.2 ε, p.2.2) := by
  unfold bareActionOfRen; rfl

/-- Pointwise evaluation formula for `bareActionOfRen`. -/
@[simp, grind =] theorem bareActionOfRen_apply (Γ_ren : ℝ × ℝ × ℝ → ℝ) (ε : ℝ)
    (p : ℝ × ℝ × ℝ) :
    bareActionOfRen Γ_ren ε p = Γ_ren (p.1, renAlpha p.2.1 p.2.2 ε, p.2.2) := by
  unfold bareActionOfRen; rfl

private lemma hasFDerivAt_renCoordMap {ε : ℝ} (hε : ε ≠ 0) (φ α g : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ (p.1, renAlpha p.2.1 p.2.2 ε, p.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((gradForm3 0 (Real.exp (-(g ^ 2) / ε))
          (-(2 * g / ε) * (α * Real.exp (-(g ^ 2) / ε)))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      (φ, α, g) := by
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (φ, α, g) := hasFDerivAt_fst
  have hf3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    hasFDerivAt_snd.comp (φ, α, g) hasFDerivAt_snd
  have hf2_1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (φ, α, g) :=
    hasFDerivAt_fst.comp (φ, α, g) hasFDerivAt_snd
  have hexp : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-(p.2.2 ^ 2) / ε))
      ((Real.exp (-(g ^ 2) / ε) * (-(2 * g) / ε)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (φ, α,
          g) := by
    have hin : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ -(p.2.2 ^ 2) / ε)
        ((-(2 * g) / ε) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (φ, α, g) := by
      have hsq : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2)
          ((2 * g) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (φ, α, g) :=
        ((hf3.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp [smul_eq_mul]))
      refine ((hsq.const_mul (-(1 / ε))).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ by ring)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      ring
    exact (hin.exp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [smul_eq_mul]; ring)
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ renAlpha p.2.1 p.2.2 ε)
      (gradForm3 0 (Real.exp (-(g ^ 2) / ε)) (-(2 * g / ε) * (α * Real.exp (-(g ^ 2) / ε))))
      (φ, α, g) := by
    refine ((hf2_1.mul hexp).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp [renAlpha_apply])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, gradForm3_apply,
      zero_mul, zero_add]
    field_simp [hε]; ring
  exact hf1.prodMk (hf2.prodMk hf3)

/-- Chain-rule transformation of `Γ_bare(φ, α, g) = Γ_ren(φ, α * exp(-g^2 / ε), g)`
verifying `α ∂_α Γ_bare = α_ren ∂_{α_ren} Γ_ren` and
`g ∂_g Γ_bare = g ∂_g Γ_ren - (2 g^2 / ε) α_ren ∂_{α_ren} Γ_ren`. -/
theorem hasFDerivAt_bareActionOfRen {Γ_ren : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    {φ α g dφ dα dg : ℝ}
    (hΓ : HasFDerivAt Γ_ren (gradForm3 dφ dα dg) (φ, renAlpha α g ε, g)) :
    let α_ren := renAlpha α g ε
    HasFDerivAt (bareActionOfRen Γ_ren ε)
      (gradForm3 dφ (Real.exp (-(g ^ 2) / ε) * dα) (dg - (2 * g / ε) * α_ren * dα)) (φ, α, g) ∧
    HasDerivAt (fun t ↦ bareActionOfRen Γ_ren ε (t, α, g)) dφ φ ∧
    HasDerivAt (fun a ↦ bareActionOfRen Γ_ren ε (φ, a, g)) (Real.exp (-(g ^ 2) / ε) * dα) α ∧
    α * (Real.exp (-(g ^ 2) / ε) * dα) = α_ren * dα ∧
    HasDerivAt (fun u ↦ bareActionOfRen Γ_ren ε (φ, α, u))
      (dg - (2 * g / ε) * α_ren * dα) g ∧
    g * (dg - (2 * g / ε) * α_ren * dα) = g * dg - (2 * g ^ 2 / ε) * α_ren * dα := by
  intro α_ren
  have hcomp : HasFDerivAt (bareActionOfRen Γ_ren ε)
      (gradForm3 dφ (Real.exp (-(g ^ 2) / ε) * dα) (dg - (2 * g / ε) * α_ren * dα))
      (φ, α, g) := by
    refine (hΓ.comp (φ, α, g) (hasFDerivAt_renCoordMap hε φ α g)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp
    simp only [gradForm3_apply, α_ren, renAlpha_apply]
    ring
  have hdφ : HasDerivAt (fun t ↦ bareActionOfRen Γ_ren ε (t, α, g)) dφ φ := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, α, g)) (1, 0, 0) φ :=
      (hasDerivAt_id φ).prodMk ((hasDerivAt_const φ α).prodMk (hasDerivAt_const φ g))
    have hc : HasDerivAt (bareActionOfRen Γ_ren ε ∘ fun t : ℝ ↦ (t, α, g)) _ φ :=
      hcomp.comp_hasDerivAt φ hline
    exact hc.congr_deriv (by rw [gradForm3_apply]; ring)
  have hdα : HasDerivAt (fun a ↦ bareActionOfRen Γ_ren ε (φ, a, g))
      (Real.exp (-(g ^ 2) / ε) * dα) α := by
    have hline : HasDerivAt (fun a : ℝ ↦ (φ, a, g)) (0, 1, 0) α :=
      (hasDerivAt_const α φ).prodMk ((hasDerivAt_id α).prodMk (hasDerivAt_const α g))
    have hc : HasDerivAt (bareActionOfRen Γ_ren ε ∘ fun a : ℝ ↦ (φ, a, g)) _ α :=
      hcomp.comp_hasDerivAt α hline
    exact hc.congr_deriv (by rw [gradForm3_apply]; ring)
  have hdg : HasDerivAt (fun u ↦ bareActionOfRen Γ_ren ε (φ, α, u))
      (dg - (2 * g / ε) * α_ren * dα) g := by
    have hline : HasDerivAt (fun u : ℝ ↦ (φ, α, u)) (0, 0, 1) g :=
      (hasDerivAt_const g φ).prodMk ((hasDerivAt_const g α).prodMk (hasDerivAt_id g))
    have hc : HasDerivAt (bareActionOfRen Γ_ren ε ∘ fun u : ℝ ↦ (φ, α, u)) _ g :=
      hcomp.comp_hasDerivAt g hline
    exact hc.congr_deriv (by rw [gradForm3_apply]; ring)
  refine ⟨hcomp, hdφ, hdα, ?_, hdg, ?_⟩
  · simp [α_ren, renAlpha_apply]; ring
  · ring

/-- Bare sine-Gordon tropical loop operator `\mathcal{P}_D` from `\eqref{eq:PDsG}`. -/
noncomputable def pbareSGOp (D φ α g Γ Γ_φ Γ_α Γ_g : ℝ) : ℝ :=
  -D * Γ - (1 - D / 2) * φ * Γ_φ + (1 - D / 2) * g * Γ_g + 2 * α * Γ_α

/-- Unfolding equality for `pbareSGOp`. -/
theorem pbareSGOp_def : pbareSGOp = fun D φ α g Γ Γ_φ Γ_α Γ_g ↦
    -D * Γ - (1 - D / 2) * φ * Γ_φ + (1 - D / 2) * g * Γ_g + 2 * α * Γ_α := by
  unfold pbareSGOp; rfl

/-- Pointwise evaluation formula for `pbareSGOp`. -/
@[simp, grind =] theorem pbareSGOp_apply (D φ α g Γ Γ_φ Γ_α Γ_g : ℝ) :
    pbareSGOp D φ α g Γ Γ_φ Γ_α Γ_g =
      -D * Γ - (1 - D / 2) * φ * Γ_φ + (1 - D / 2) * g * Γ_g + 2 * α * Γ_α := by
  unfold pbareSGOp; rfl

/-- Regulated renormalized operator `\mathcal{P}_D^\ren` from `\eqref{eq:PDeps}`. -/
noncomputable def prenEpsOp (ε φ α_ren g Γ Γ_φ Γ_α Γ_g : ℝ) : ℝ :=
  -2 * Γ + (ε / 2) * (2 * Γ - φ * Γ_φ + g * Γ_g) + (2 - g ^ 2) * α_ren * Γ_α

/-- Unfolding equality for `prenEpsOp`. -/
theorem prenEpsOp_def : prenEpsOp = fun ε φ α_ren g Γ Γ_φ Γ_α Γ_g ↦
    -2 * Γ + (ε / 2) * (2 * Γ - φ * Γ_φ + g * Γ_g) + (2 - g ^ 2) * α_ren * Γ_α := by
  unfold prenEpsOp; rfl

/-- Pointwise evaluation formula for `prenEpsOp`. -/
@[simp, grind =] theorem prenEpsOp_apply (ε φ α_ren g Γ Γ_φ Γ_α Γ_g : ℝ) :
    prenEpsOp ε φ α_ren g Γ Γ_φ Γ_α Γ_g =
      -2 * Γ + (ε / 2) * (2 * Γ - φ * Γ_φ + g * Γ_g) + (2 - g ^ 2) * α_ren * Γ_α := by
  unfold prenEpsOp; rfl

/-- Renormalized `ε → 0` tropical loop operator `\mathcal{P}^\ren` from `\eqref{eq:Pren}`. -/
def prenOp (g α_ren Γ Γ_α : ℝ) : ℝ :=
  -2 * Γ + (2 - g ^ 2) * α_ren * Γ_α

/-- Unfolding equality for `prenOp`. -/
theorem prenOp_def : prenOp = fun g α_ren Γ Γ_α ↦ -2 * Γ + (2 - g ^ 2) * α_ren * Γ_α := by
  unfold prenOp; rfl

/-- Pointwise evaluation formula for `prenOp`. -/
@[simp, grind =] theorem prenOp_apply (g α_ren Γ Γ_α : ℝ) :
    prenOp g α_ren Γ Γ_α = -2 * Γ + (2 - g ^ 2) * α_ren * Γ_α := by
  unfold prenOp; rfl

/-- Exact operator identity `\eqref{eq:PDeps}`: under `α = α_ren * exp(g^2 / ε)` and
`D = 2 - ε`, `\mathcal{P}_{2 - ε} Γ_bare = \mathcal{P}_D^\ren Γ_ren`. -/
theorem pbareSGOp_two_sub_eq_prenEpsOp {ε : ℝ} (hε : ε ≠ 0) (φ α g Γ dφ dα dg : ℝ) :
    let α_ren := renAlpha α g ε
    pbareSGOp (2 - ε) φ α g Γ dφ (Real.exp (-(g ^ 2) / ε) * dα)
      (dg - (2 * g / ε) * α_ren * dα) = prenEpsOp ε φ α_ren g Γ dφ dα dg := by
  intro α_ren
  simp only [pbareSGOp_apply, prenEpsOp_apply, α_ren, renAlpha_apply]
  field_simp [hε]; ring

/-- Predicate for the `ε`-regulated renormalized tropical loop PDE
`\eqref{eq:TrLoopEqRen}` on `U`. -/
def SolvesRegRenSGLoopEq (ε : ℝ) (Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
    HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
    HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧
    HasDerivAt (fun u ↦ Γ (p.1, p.2.1, u)) (Γ_g p) p.2.2 ∧
    Γ_φφ p ≠ 1 ∧
    prenEpsOp ε p.1 p.2.1 p.2.2 (Γ p) (Γ_φ p) (Γ_α p) (Γ_g p) = (1 - Γ_φφ p)⁻¹ - 1

/-- Unfolding characterization of `SolvesRegRenSGLoopEq`. -/
theorem SolvesRegRenSGLoopEq_def (ε : ℝ) (Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    SolvesRegRenSGLoopEq ε Γ Γ_φ Γ_φφ Γ_α Γ_g U ↔
      ∀ p ∈ U, HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
        HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
        HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧
        HasDerivAt (fun u ↦ Γ (p.1, p.2.1, u)) (Γ_g p) p.2.2 ∧ Γ_φφ p ≠ 1 ∧
        prenEpsOp ε p.1 p.2.1 p.2.2 (Γ p) (Γ_φ p) (Γ_α p) (Γ_g p) = (1 - Γ_φφ p)⁻¹ - 1 :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesRegRenSGLoopEq`. -/
@[simp, grind =] theorem SolvesRegRenSGLoopEq_iff (ε : ℝ) (Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    SolvesRegRenSGLoopEq ε Γ Γ_φ Γ_φφ Γ_α Γ_g U ↔
      ∀ p ∈ U, HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
        HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
        HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧
        HasDerivAt (fun u ↦ Γ (p.1, p.2.1, u)) (Γ_g p) p.2.2 ∧ Γ_φφ p ≠ 1 ∧
        prenEpsOp ε p.1 p.2.1 p.2.2 (Γ p) (Γ_φ p) (Γ_α p) (Γ_g p) = (1 - Γ_φφ p)⁻¹ - 1 :=
  Iff.rfl

/-- Vacuum counterterm `Λ = -(α_ren / g^2) * exp(g^2 / ε)` from Section 3.4. -/
noncomputable def vacuumCounterterm (α_ren g ε : ℝ) : ℝ :=
  -(α_ren / g ^ 2) * Real.exp (g ^ 2 / ε)

/-- Unfolding equality for `vacuumCounterterm`. -/
theorem vacuumCounterterm_def :
    vacuumCounterterm = fun α_ren g ε ↦ -(α_ren / g ^ 2) * Real.exp (g ^ 2 / ε) := by
  unfold vacuumCounterterm; rfl

/-- Pointwise evaluation formula for `vacuumCounterterm`. -/
@[simp, grind =] theorem vacuumCounterterm_apply (α_ren g ε : ℝ) :
    vacuumCounterterm α_ren g ε = -(α_ren / g ^ 2) * Real.exp (g ^ 2 / ε) := by
  unfold vacuumCounterterm; rfl

/-- `φ`-derivative of `vacuumCounterterm` vanishes identically (`∂_φ Λ = 0`, `∂_φ^2 Λ = 0`). -/
theorem hasDerivAt_vacuumCounterterm_phi (α_ren g ε φ : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ vacuumCounterterm α_ren g ε) 0 φ :=
  hasDerivAt_const φ _

/-- `α_ren`-derivative of `vacuumCounterterm` is `-(1 / g^2) * exp(g^2 / ε)`. -/
theorem hasDerivAt_vacuumCounterterm_alpha (α_ren g ε : ℝ) :
    HasDerivAt (fun a ↦ vacuumCounterterm a g ε) (-(1 / g ^ 2) * Real.exp (g ^ 2 / ε)) α_ren := by
  have h : HasDerivAt (fun a : ℝ ↦ (-(1 / g ^ 2) * Real.exp (g ^ 2 / ε)) * a)
      (-(1 / g ^ 2) * Real.exp (g ^ 2 / ε)) α_ren :=
    ((hasDerivAt_id α_ren).const_mul (-(1 / g ^ 2) * Real.exp (g ^ 2 / ε))).congr_deriv
      (mul_one _)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
    simp only [vacuumCounterterm_apply]; ring)

/-- `g`-derivative of `vacuumCounterterm` for `g ≠ 0` and `ε ≠ 0`. -/
theorem hasDerivAt_vacuumCounterterm_g {g ε : ℝ} (hg : g ≠ 0) (hε : ε ≠ 0) (α_ren : ℝ) :
    HasDerivAt (fun u ↦ vacuumCounterterm α_ren u ε)
      (α_ren * Real.exp (g ^ 2 / ε) * (2 / g ^ 3 - 2 / (g * ε))) g := by
  have hinv : HasDerivAt (fun u : ℝ ↦ -(α_ren / u ^ 2)) (2 * α_ren / g ^ 3) g := by
    refine (((hasDerivAt_pow 2 g).inv (pow_ne_zero 2 hg)).const_mul (-α_ren)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [Pi.inv_apply]; ring) |>.congr_deriv ?_
    field_simp [hg]; ring
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2 / ε))
      (Real.exp (g ^ 2 / ε) * (2 * g / ε)) g :=
    (((hasDerivAt_pow 2 g).div_const ε).congr_deriv (by ring)).exp
  refine ((hinv.mul hexp).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (vacuumCounterterm_apply α_ren u ε).symm)).congr_deriv ?_
  field_simp [hg, hε]; ring

/-- The vacuum counterterm `Λ` is in the kernel of `\mathcal{P}_D^\ren`:
`\mathcal{P}_D^\ren Λ = 0`. -/
theorem prenEpsOp_vacuumCounterterm {g ε : ℝ} (hg : g ≠ 0) (hε : ε ≠ 0) (φ α_ren : ℝ) :
    prenEpsOp ε φ α_ren g (vacuumCounterterm α_ren g ε) 0
      (-(1 / g ^ 2) * Real.exp (g ^ 2 / ε))
      (α_ren * Real.exp (g ^ 2 / ε) * (2 / g ^ 3 - 2 / (g * ε))) = 0 := by
  simp only [prenEpsOp_apply, vacuumCounterterm_apply, mul_zero, sub_zero]
  field_simp [hg, hε]; ring

/-- Subtracting the vacuum counterterm `Λ` preserves `SolvesRegRenSGLoopEq ε` on
`{p | p.2.2 ≠ 0}`. -/
theorem solvesRegRenSGLoopEq_sub_vacuumCounterterm {ε : ℝ} (hε : ε ≠ 0)
    {Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : ∀ p : ℝ × ℝ × ℝ, p ∈ U → p.2.2 ≠ 0)
    (hΓ : SolvesRegRenSGLoopEq ε Γ Γ_φ Γ_φφ Γ_α Γ_g U) :
    SolvesRegRenSGLoopEq ε
      (fun p ↦ Γ p - vacuumCounterterm p.2.1 p.2.2 ε) Γ_φ Γ_φφ
      (fun p ↦ Γ_α p - (-(1 / p.2.2 ^ 2) * Real.exp (p.2.2 ^ 2 / ε)))
      (fun p ↦ Γ_g p - (p.2.1 * Real.exp (p.2.2 ^ 2 / ε) * (2 / p.2.2 ^ 3 - 2 / (p.2.2 * ε))))
      U := by
  intro p hp
  have hg : p.2.2 ≠ 0 := hU p hp
  obtain ⟨hdφ, hdφφ, hdα, hdg, hne, hpde⟩ := hΓ p hp
  refine ⟨(hdφ.sub (hasDerivAt_vacuumCounterterm_phi p.2.1 p.2.2 ε p.1)).congr_deriv
      (sub_zero _),
    hdφφ, hdα.sub (hasDerivAt_vacuumCounterterm_alpha p.2.1 p.2.2 ε),
    hdg.sub (hasDerivAt_vacuumCounterterm_g hg hε p.2.1), hne, ?_⟩
  have hlin : prenEpsOp ε p.1 p.2.1 p.2.2
      (Γ p - vacuumCounterterm p.2.1 p.2.2 ε) (Γ_φ p)
      (Γ_α p - (-(1 / p.2.2 ^ 2) * Real.exp (p.2.2 ^ 2 / ε)))
      (Γ_g p - (p.2.1 * Real.exp (p.2.2 ^ 2 / ε) * (2 / p.2.2 ^ 3 - 2 / (p.2.2 * ε)))) =
      prenEpsOp ε p.1 p.2.1 p.2.2 (Γ p) (Γ_φ p) (Γ_α p) (Γ_g p) -
      prenEpsOp ε p.1 p.2.1 p.2.2 (vacuumCounterterm p.2.1 p.2.2 ε) 0
        (-(1 / p.2.2 ^ 2) * Real.exp (p.2.2 ^ 2 / ε))
        (p.2.1 * Real.exp (p.2.2 ^ 2 / ε) * (2 / p.2.2 ^ 3 - 2 / (p.2.2 * ε))) := by
    simp only [prenEpsOp_apply]; ring
  rw [hlin, prenEpsOp_vacuumCounterterm hg hε p.1 p.2.1, sub_zero, hpde]

/-- Predicate for the renormalized `ε → 0` tropical loop PDE
`\mathcal{P}^\ren Γ = (1 - ∂_φ^2 Γ)⁻¹ - 1` (`\eqref{eq:PDEren}`, `\eqref{eq:Pren}`) on `U`. -/
def SolvesRenSGLoopEq (Γ Γ_φ Γ_φφ Γ_α : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
    HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
    HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧
    Γ_φφ p ≠ 1 ∧
    prenOp p.2.2 p.2.1 (Γ p) (Γ_α p) = (1 - Γ_φφ p)⁻¹ - 1

/-- Unfolding characterization of `SolvesRenSGLoopEq`. -/
theorem SolvesRenSGLoopEq_def (Γ Γ_φ Γ_φφ Γ_α : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) :
    SolvesRenSGLoopEq Γ Γ_φ Γ_φφ Γ_α U ↔
      ∀ p ∈ U, HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
        HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
        HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧ Γ_φφ p ≠ 1 ∧
        prenOp p.2.2 p.2.1 (Γ p) (Γ_α p) = (1 - Γ_φφ p)⁻¹ - 1 :=
  Iff.rfl

/-- `@[simp]` characterization of `SolvesRenSGLoopEq`. -/
@[simp, grind =] theorem SolvesRenSGLoopEq_iff (Γ Γ_φ Γ_φφ Γ_α : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    SolvesRenSGLoopEq Γ Γ_φ Γ_φφ Γ_α U ↔
      ∀ p ∈ U, HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
        HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
        HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧ Γ_φφ p ≠ 1 ∧
        prenOp p.2.2 p.2.1 (Γ p) (Γ_α p) = (1 - Γ_φφ p)⁻¹ - 1 :=
  Iff.rfl

/-- Operator limit `\lim_{ε → 0} \mathcal{P}_D^\ren = \mathcal{P}^\ren` (`\eqref{eq:Pren}`). -/
theorem tendsto_prenEpsOp_zero (φ α_ren g Γ Γ_φ Γ_α Γ_g : ℝ) :
    Tendsto (fun ε ↦ prenEpsOp ε φ α_ren g Γ Γ_φ Γ_α Γ_g) (𝓝 0)
      (𝓝 (prenOp g α_ren Γ Γ_α)) := by
  have hlim : Tendsto (fun ε : ℝ ↦
      -2 * Γ + (ε / 2) * (2 * Γ - φ * Γ_φ + g * Γ_g) + (2 - g ^ 2) * α_ren * Γ_α)
      (𝓝 0) (𝓝 (-2 * Γ + (0 / 2) * (2 * Γ - φ * Γ_φ + g * Γ_g) + (2 - g ^ 2) * α_ren * Γ_α)) :=
    ((tendsto_const_nhds.add ((tendsto_id.div_const 2).mul_const _)).add tendsto_const_nhds)
  exact (hlim.congr (fun ε ↦ by simp [prenEpsOp_apply])).trans_eq (by simp [prenOp_apply])

/-- Passage from `SolvesRegRenSGLoopEq ε` to `SolvesRenSGLoopEq` in the `ε → 0` limit. -/
theorem solvesRenSGLoopEq_of_tendsto_reg
    {Γε Γε_φ Γε_φφ Γε_α Γε_g : ℝ → ℝ × ℝ × ℝ → ℝ}
    {Γ Γ_φ Γ_φφ Γ_α Γ_g : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hreg : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), SolvesRegRenSGLoopEq ε (Γε ε) (Γε_φ ε) (Γε_φφ ε) (Γε_α ε)
      (Γε_g ε) U)
    (hder : ∀ p ∈ U,
      HasDerivAt (fun t ↦ Γ (t, p.2.1, p.2.2)) (Γ_φ p) p.1 ∧
      HasDerivAt (fun t ↦ Γ_φ (t, p.2.1, p.2.2)) (Γ_φφ p) p.1 ∧
      HasDerivAt (fun a ↦ Γ (p.1, a, p.2.2)) (Γ_α p) p.2.1 ∧
      Γ_φφ p ≠ 1)
    (hlim : ∀ p ∈ U,
      Tendsto (fun ε ↦ Γε ε p) (𝓝[≠] 0) (𝓝 (Γ p)) ∧
      Tendsto (fun ε ↦ Γε_φ ε p) (𝓝[≠] 0) (𝓝 (Γ_φ p)) ∧
      Tendsto (fun ε ↦ Γε_φφ ε p) (𝓝[≠] 0) (𝓝 (Γ_φφ p)) ∧
      Tendsto (fun ε ↦ Γε_α ε p) (𝓝[≠] 0) (𝓝 (Γ_α p)) ∧
      Tendsto (fun ε ↦ Γε_g ε p) (𝓝[≠] 0) (𝓝 (Γ_g p))) :
    SolvesRenSGLoopEq Γ Γ_φ Γ_φφ Γ_α U := by
  intro p hp
  obtain ⟨hdφ, hdφφ, hdα, hne⟩ := hder p hp
  obtain ⟨h0, h1, h2, h3, h4⟩ := hlim p hp
  refine ⟨hdφ, hdφφ, hdα, hne, ?_⟩
  have hlhs : Tendsto (fun ε ↦ prenEpsOp ε p.1 p.2.1 p.2.2 (Γε ε p) (Γε_φ ε p) (Γε_α ε p)
      (Γε_g ε p)) (𝓝[≠] 0) (𝓝 (prenOp p.2.2 p.2.1 (Γ p) (Γ_α p))) := by
    have ht : Tendsto (fun ε : ℝ ↦
        -2 * Γε ε p + (ε / 2) * (2 * Γε ε p - p.1 * Γε_φ ε p + p.2.2 * Γε_g ε p) +
          (2 - p.2.2 ^ 2) * p.2.1 * Γε_α ε p)
        (𝓝[≠] 0)
        (𝓝 (-2 * Γ p + (0 / 2) * (2 * Γ p - p.1 * Γ_φ p + p.2.2 * Γ_g p) +
          (2 - p.2.2 ^ 2) * p.2.1 * Γ_α p)) :=
      ((tendsto_const_nhds.mul h0).add
        (((tendsto_id.mono_left nhdsWithin_le_nhds).div_const 2).mul
          (((tendsto_const_nhds.mul h0).sub (tendsto_const_nhds.mul h1)).add
            (tendsto_const_nhds.mul h4)))).add (tendsto_const_nhds.mul h3)
    exact (ht.congr (fun ε ↦ by simp [prenEpsOp_apply])).trans_eq (by simp [prenOp_apply])
  have hrhs : Tendsto (fun ε ↦ (1 - Γε_φφ ε p)⁻¹ - 1) (𝓝[≠] 0) (𝓝 ((1 - Γ_φφ p)⁻¹ - 1)) :=
    ((tendsto_const_nhds.sub h2).inv₀ (sub_ne_zero.mpr hne.symm)).sub tendsto_const_nhds
  exact tendsto_nhds_unique (hlhs.congr' (hreg.mono fun ε hε ↦ (hε p hp).2.2.2.2.2)) hrhs

/-- Non-degenerate witness showing `SolvesRegRenSGLoopEq ε` is inhabited on `{p | 0 < p.2.1}`
for every `ε ≠ 0` by `(α_ren * exp(g^2 / ε)) ^ (1 - ε / 2)`. -/
theorem solvesRegRenSGLoopEq_nonempty_witness :
    ∀ ε : ℝ, ε ≠ 0 →
      SolvesRegRenSGLoopEq ε
        (fun p ↦ (p.2.1 * Real.exp (p.2.2 ^ 2 / ε)) ^ (1 - ε / 2))
        (fun _ ↦ 0)
        (fun _ ↦ 0)
        (fun p ↦ (1 - ε / 2) * Real.exp (p.2.2 ^ 2 / ε) *
          (p.2.1 * Real.exp (p.2.2 ^ 2 / ε)) ^ (-(ε / 2)))
        (fun p ↦ (2 * p.2.2 / ε) * (1 - ε / 2) *
          (p.2.1 * Real.exp (p.2.2 ^ 2 / ε)) ^ (1 - ε / 2))
        {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
  intro ε hε ⟨φ, α, g⟩ (hα : 0 < α)
  set X : ℝ := α * Real.exp (g ^ 2 / ε)
  have hpos : 0 < X := mul_pos hα (Real.exp_pos _)
  have hdφ : HasDerivAt (fun _ : ℝ ↦ X ^ (1 - ε / 2)) 0 φ := hasDerivAt_const φ _
  have hdφφ : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 φ := hasDerivAt_const φ _
  have hα_in : HasDerivAt (fun a : ℝ ↦ a * Real.exp (g ^ 2 / ε)) (Real.exp (g ^ 2 / ε)) α := by
    simpa using (hasDerivAt_id α).mul_const (Real.exp (g ^ 2 / ε))
  have hdα : HasDerivAt (fun a : ℝ ↦ (a * Real.exp (g ^ 2 / ε)) ^ (1 - ε / 2))
      ((1 - ε / 2) * Real.exp (g ^ 2 / ε) * X ^ (-(ε / 2))) α := by
    refine (hα_in.rpow_const (Or.inl hpos.ne')).congr_deriv ?_
    rw [show (1 - ε / 2) - 1 = -(ε / 2) by ring]; ring
  have hg_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2 / ε))
      (Real.exp (g ^ 2 / ε) * (2 * g / ε)) g :=
    (((hasDerivAt_pow 2 g).div_const ε).congr_deriv (by ring)).exp
  have hg_in : HasDerivAt (fun u : ℝ ↦ α * Real.exp (u ^ 2 / ε))
      (α * (Real.exp (g ^ 2 / ε) * (2 * g / ε))) g :=
    hg_exp.const_mul α
  have hdg : HasDerivAt (fun u : ℝ ↦ (α * Real.exp (u ^ 2 / ε)) ^ (1 - ε / 2))
      ((2 * g / ε) * (1 - ε / 2) * X ^ (1 - ε / 2)) g := by
    refine (hg_in.rpow_const (Or.inl hpos.ne')).congr_deriv ?_
    have hr : X ^ (1 - ε / 2 - 1) * X = X ^ (1 - ε / 2) := by
      conv_lhs => arg 2; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hpos]; ring_nf
    calc (α * (Real.exp (g ^ 2 / ε) * (2 * g / ε))) * (1 - ε / 2) * X ^ (1 - ε / 2 - 1)
        = (2 * g / ε) * (1 - ε / 2) * (X ^ (1 - ε / 2 - 1) * X) := by ring
      _ = (2 * g / ε) * (1 - ε / 2) * X ^ (1 - ε / 2) := by rw [hr]
  refine ⟨hdφ, hdφφ, hdα, hdg, zero_ne_one, ?_⟩
  simp only [prenEpsOp_apply, sub_zero, inv_one, sub_self]
  have hrpow : α * Real.exp (g ^ 2 / ε) * X ^ (-(ε / 2)) = X ^ (1 - ε / 2) := by
    have hX1 : X ^ (1 : ℝ) = X := Real.rpow_one X
    calc α * Real.exp (g ^ 2 / ε) * X ^ (-(ε / 2))
        = X ^ (1 : ℝ) * X ^ (-(ε / 2)) := by rw [hX1]
      _ = X ^ (1 - ε / 2) := by rw [← Real.rpow_add hpos, sub_eq_add_neg]
  calc -2 * X ^ (1 - ε / 2) +
        (ε / 2) * (2 * X ^ (1 - ε / 2) - φ * 0 +
          g * ((2 * g / ε) * (1 - ε / 2) * X ^ (1 - ε / 2))) +
        (2 - g ^ 2) * α * ((1 - ε / 2) * Real.exp (g ^ 2 / ε) * X ^ (-(ε / 2)))
      = -2 * X ^ (1 - ε / 2) +
          (ε / 2) * (2 * X ^ (1 - ε / 2) +
            g * ((2 * g / ε) * (1 - ε / 2) * X ^ (1 - ε / 2))) +
          (2 - g ^ 2) * (1 - ε / 2) * (α * Real.exp (g ^ 2 / ε) * X ^ (-(ε / 2))) := by ring
    _ = -2 * X ^ (1 - ε / 2) +
          (ε / 2) * (2 * X ^ (1 - ε / 2) +
            g * ((2 * g / ε) * (1 - ε / 2) * X ^ (1 - ε / 2))) +
          (2 - g ^ 2) * (1 - ε / 2) * X ^ (1 - ε / 2) := by rw [hrpow]
    _ = 0 := by field_simp [hε]; ring

/-- Non-degenerate witness showing `SolvesRenSGLoopEq` is inhabited by a non-trivial function
`Γ(φ, α, g) = α ^ (2 / (2 - g^2))` on `{p | p.2.2 ^ 2 < 2 ∧ 0 < p.2.1}`. -/
theorem solvesRenSGLoopEq_nonempty_witness :
    SolvesRenSGLoopEq
      (fun p ↦ p.2.1 ^ (2 / (2 - p.2.2 ^ 2)))
      (fun _ ↦ 0)
      (fun _ ↦ 0)
      (fun p ↦ (2 / (2 - p.2.2 ^ 2)) * p.2.1 ^ (2 / (2 - p.2.2 ^ 2) - 1))
      {p : ℝ × ℝ × ℝ | p.2.2 ^ 2 < 2 ∧ 0 < p.2.1} := by
  rintro ⟨φ, α, g⟩ ⟨hg, hα⟩
  have h2g : 2 - g ^ 2 ≠ 0 := sub_ne_zero.mpr hg.ne'
  have hdφ : HasDerivAt (fun _ : ℝ ↦ α ^ (2 / (2 - g ^ 2))) 0 φ := hasDerivAt_const φ _
  have hdφφ : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 φ := hasDerivAt_const φ _
  have hdα : HasDerivAt (fun a : ℝ ↦ a ^ (2 / (2 - g ^ 2)))
      ((2 / (2 - g ^ 2)) * α ^ (2 / (2 - g ^ 2) - 1)) α :=
    Real.hasDerivAt_rpow_const (Or.inl hα.ne')
  refine ⟨hdφ, hdφφ, hdα, zero_ne_one, ?_⟩
  simp only [prenOp_apply, sub_zero, inv_one, sub_self]
  have hrpow : α * α ^ (2 / (2 - g ^ 2) - 1) = α ^ (2 / (2 - g ^ 2)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one α]
    rw [← Real.rpow_add hα]; ring_nf
  calc -2 * α ^ (2 / (2 - g ^ 2)) +
        (2 - g ^ 2) * α * ((2 / (2 - g ^ 2)) * α ^ (2 / (2 - g ^ 2) - 1))
      = -2 * α ^ (2 / (2 - g ^ 2)) +
          ((2 - g ^ 2) * (2 / (2 - g ^ 2))) * (α * α ^ (2 / (2 - g ^ 2) - 1)) := by ring
    _ = -2 * α ^ (2 / (2 - g ^ 2)) + 2 * α ^ (2 / (2 - g ^ 2)) := by
          rw [hrpow]; field_simp [h2g]
    _ = 0 := by ring

private lemma renRecursionRHS_three_one {g : ℝ} (hg : g ^ 2 ≠ 0) (hg1 : 1 - g ^ 2 ≠ 0) :
    renRecursionRHS g (renAnsatzCoeff g) 3 1 = -(3 - g ^ 2) / (4 * (1 + g ^ 2)) := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hg1' : 1 + g ^ 2 ≠ 0 := by positivity
  rw [renRecursionRHS_apply, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, renAnsatzCoeff_one,
    renAnsatzCoeff_two_zero hg, renAnsatzCoeff_two_one, renAnsatzCoeff_two_two hg,
    zero_ne_one, ↓reduceIte, mul_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num; field_simp [hg0, hg1, hg1']; ring

private lemma renRecursionRHS_three_three {g : ℝ} (hg : g ^ 2 ≠ 0) (_hg1 : 1 - g ^ 2 ≠ 0) :
    renRecursionRHS g (renAnsatzCoeff g) 3 3 = -(1 - 3 * g ^ 2) / (4 * (1 + g ^ 2)) := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hg1' : 1 + g ^ 2 ≠ 0 := by positivity
  rw [renRecursionRHS_apply, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, renAnsatzCoeff_one,
    renAnsatzCoeff_two_zero hg, renAnsatzCoeff_two_one, renAnsatzCoeff_two_two hg,
    zero_ne_one, ↓reduceIte, mul_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num; field_simp [hg0, hg1']; ring

/-- Explicit third-order coefficient `c_{3,0}(g) = 0`. -/
theorem renAnsatzCoeff_three_zero (g : ℝ) : renAnsatzCoeff g 3 0 = 0 :=
  renAnsatzCoeff_eq_zero_of_odd_add g 3 0 (by decide)

/-- Explicit third-order coefficient `c_{3,1}(g) = -(3 - g^2) / (8 (1 + g^2) (2 - g^2))`. -/
theorem renAnsatzCoeff_three_one {g : ℝ} (hg : g ^ 2 ≠ 0) (hg1 : 1 - g ^ 2 ≠ 0)
    (hg2 : 2 - g ^ 2 ≠ 0) :
    renAnsatzCoeff g 3 1 = -(3 - g ^ 2) / (8 * (1 + g ^ 2) * (2 - g ^ 2)) := by
  have hg1' : 1 + g ^ 2 ≠ 0 := by positivity
  rw [renAnsatzCoeff_of_two_le g (by decide),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ 3) h),
    renRecursionRHS_three_one hg hg1, renModeB_apply,
    show (2 - g ^ 2) * ((3 : ℕ) : ℝ) - 2 + ((1 : ℕ) : ℝ) ^ 2 * g ^ 2 = 2 * (2 - g ^ 2) by
      norm_num; ring]
  field_simp [hg1', hg2]; ring

/-- Explicit third-order coefficient `c_{3,2}(g) = 0`. -/
theorem renAnsatzCoeff_three_two (g : ℝ) : renAnsatzCoeff g 3 2 = 0 :=
  renAnsatzCoeff_eq_zero_of_odd_add g 3 2 (by decide)

/-- Explicit third-order coefficient `c_{3,3}(g) = -(1 - 3 g^2) / (8 (1 + g^2) (2 + 3 g^2))`. -/
theorem renAnsatzCoeff_three_three {g : ℝ} (hg : g ^ 2 ≠ 0) (hg1 : 1 - g ^ 2 ≠ 0)
    (hg3 : 2 + 3 * g ^ 2 ≠ 0) :
    renAnsatzCoeff g 3 3 = -(1 - 3 * g ^ 2) / (8 * (1 + g ^ 2) * (2 + 3 * g ^ 2)) := by
  have hg1' : 1 + g ^ 2 ≠ 0 := by positivity
  rw [renAnsatzCoeff_of_two_le g (by decide),
    ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 3) h),
    renRecursionRHS_three_three hg hg1, renModeB_apply,
    show (2 - g ^ 2) * ((3 : ℕ) : ℝ) - 2 + ((3 : ℕ) : ℝ) ^ 2 * g ^ 2 = 2 * (2 + 3 * g ^ 2) by
      norm_num; ring]
  field_simp [hg1', hg3]; ring

/-- Order-`k` trigonometric mode sum `∑_{j=0}^k c_{k,j}(g) cos(j g φ)` in `\eqref{eq:ansatz}`. -/
noncomputable def renModePoly (g : ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ)

/-- Unfolding equality for `renModePoly`. -/
theorem renModePoly_def (g : ℝ) (k : ℕ) :
    renModePoly g k = fun φ ↦
      ∑ j ∈ Finset.range (k + 1), renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ) := by
  unfold renModePoly; rfl

/-- Pointwise evaluation formula for `renModePoly`. -/
@[simp, grind =] theorem renModePoly_apply (g : ℝ) (k : ℕ) (φ : ℝ) :
    renModePoly g k φ =
      ∑ j ∈ Finset.range (k + 1), renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ) := by
  unfold renModePoly; rfl

private lemma iteratedDeriv_cos_mul_zero (c : ℝ) :
    iteratedDeriv 0 (fun φ : ℝ ↦ Real.cos (c * φ)) 0 = 1 ∧
    iteratedDeriv 1 (fun φ : ℝ ↦ Real.cos (c * φ)) 0 = 0 ∧
    iteratedDeriv 2 (fun φ : ℝ ↦ Real.cos (c * φ)) 0 = -(c ^ 2) ∧
    iteratedDeriv 3 (fun φ : ℝ ↦ Real.cos (c * φ)) 0 = 0 ∧
    iteratedDeriv 4 (fun φ : ℝ ↦ Real.cos (c * φ)) 0 = c ^ 4 := by
  have hd01 : ∀ φ, HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * φ)) φ :=
    fun φ ↦ ((Real.hasDerivAt_cos (c * φ)).comp φ ((hasDerivAt_id φ).const_mul c)).congr_deriv
      (by ring)
  have hd12 : ∀ φ, HasDerivAt (fun t : ℝ ↦ -c * Real.sin (c * t))
      (-(c ^ 2) * Real.cos (c * φ)) φ := fun φ ↦
    (((Real.hasDerivAt_sin (c * φ)).comp φ ((hasDerivAt_id φ).const_mul c)).const_mul
      (-c)).congr_deriv (by ring)
  have hd23 : ∀ φ, HasDerivAt (fun t : ℝ ↦ -(c ^ 2) * Real.cos (c * t))
      (c ^ 3 * Real.sin (c * φ)) φ := fun φ ↦
    (((Real.hasDerivAt_cos (c * φ)).comp φ ((hasDerivAt_id φ).const_mul c)).const_mul
      (-(c ^ 2))).congr_deriv (by ring)
  have hd34 : ∀ φ, HasDerivAt (fun t : ℝ ↦ c ^ 3 * Real.sin (c * t))
      (c ^ 4 * Real.cos (c * φ)) φ := fun φ ↦
    (((Real.hasDerivAt_sin (c * φ)).comp φ ((hasDerivAt_id φ).const_mul c)).const_mul
      (c ^ 3)).congr_deriv (by ring)
  have h1 : iteratedDeriv 1 (fun φ : ℝ ↦ Real.cos (c * φ)) = fun φ ↦ -c * Real.sin (c * φ) :=
    funext fun φ ↦ by rw [iteratedDeriv_one]; exact (hd01 φ).deriv
  have h2 : iteratedDeriv 2 (fun φ : ℝ ↦ Real.cos (c * φ)) =
      fun φ ↦ -(c ^ 2) * Real.cos (c * φ) := funext fun φ ↦ by
    rw [iteratedDeriv_succ, h1]; exact (hd12 φ).deriv
  have h3 : iteratedDeriv 3 (fun φ : ℝ ↦ Real.cos (c * φ)) =
      fun φ ↦ c ^ 3 * Real.sin (c * φ) := funext fun φ ↦ by
    rw [iteratedDeriv_succ, h2]; exact (hd23 φ).deriv
  have h4 : iteratedDeriv 4 (fun φ : ℝ ↦ Real.cos (c * φ)) =
      fun φ ↦ c ^ 4 * Real.cos (c * φ) := funext fun φ ↦ by
    rw [iteratedDeriv_succ, h3]; exact (hd34 φ).deriv
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4]

private lemma iteratedDeriv_renModePoly_zero (g : ℝ) (k : ℕ) :
    iteratedDeriv 0 (renModePoly g k) 0 = ∑ j ∈ Finset.range (k + 1), renAnsatzCoeff g k j ∧
    iteratedDeriv 1 (renModePoly g k) 0 = 0 ∧
    iteratedDeriv 2 (renModePoly g k) 0 =
      -(g ^ 2) * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 * renAnsatzCoeff g k j ∧
    iteratedDeriv 3 (renModePoly g k) 0 = 0 ∧
    iteratedDeriv 4 (renModePoly g k) 0 =
      g ^ 4 * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 4 * renAnsatzCoeff g k j := by
  have hfun : renModePoly g k =
      ∑ j ∈ Finset.range (k + 1), fun φ ↦ renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ) := by
    ext φ; simp [renModePoly_apply]
  have hsm : ∀ j ∈ Finset.range (k + 1), ∀ n : ℕ,
      ContDiff ℝ n (fun φ ↦ renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ)) := fun j _ n ↦
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hsum : ∀ n : ℕ, iteratedDeriv n (renModePoly g k) 0 =
      ∑ j ∈ Finset.range (k + 1),
        renAnsatzCoeff g k j * iteratedDeriv n (fun φ : ℝ ↦ Real.cos ((j : ℝ) * g * φ)) 0 := by
    intro n
    rw [hfun, iteratedDeriv_sum (fun j hj ↦ ((hsm j hj n).of_le le_rfl).contDiffAt)]
    change (∑ j ∈ Finset.range (k + 1),
      iteratedDeriv n (fun φ : ℝ ↦ renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ)) 0) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact iteratedDeriv_const_mul (renAnsatzCoeff g k j)
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_rfl).contDiffAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(iteratedDeriv_cos_mul_zero ((j : ℝ) * g)).1, mul_one]
  · rw [hsum 1]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(iteratedDeriv_cos_mul_zero ((j : ℝ) * g)).2.1, mul_zero]
  · rw [hsum 2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(iteratedDeriv_cos_mul_zero ((j : ℝ) * g)).2.2.1]; ring
  · rw [hsum 3]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(iteratedDeriv_cos_mul_zero ((j : ℝ) * g)).2.2.2.1, mul_zero]
  · rw [hsum 4, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(iteratedDeriv_cos_mul_zero ((j : ℝ) * g)).2.2.2.2]; ring

/-- Exact `φ`-Taylor coefficients of `renModePoly g 1` at `φ = 0` matching
`\eqref{eq:expansion_ren}` (`α_ren^1 * (1 / g^2 - φ^2 / 2 + g^2 φ^4 / 24 + ...)`). -/
theorem renModePoly_one_taylor_coeffs {g : ℝ} (hg : g ^ 2 ≠ 0) :
    iteratedDeriv 0 (renModePoly g 1) 0 = 1 / g ^ 2 ∧
    iteratedDeriv 1 (renModePoly g 1) 0 = 0 ∧
    iteratedDeriv 2 (renModePoly g 1) 0 / 2 = -(1 / 2) ∧
    iteratedDeriv 3 (renModePoly g 1) 0 = 0 ∧
    iteratedDeriv 4 (renModePoly g 1) 0 / 24 = g ^ 2 / 24 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := iteratedDeriv_renModePoly_zero g 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_mul,
    renAnsatzCoeff_one, zero_ne_one, ↓reduceIte, Nat.cast_one, one_pow, one_mul] at h0 h2 h4
  refine ⟨by rw [h0, one_div], h1, ?_, h3, ?_⟩
  · rw [h2, show -(g ^ 2) * (g ^ 2)⁻¹ / 2 = -(g ^ 2 * (g ^ 2)⁻¹) / 2 by ring,
      mul_inv_cancel₀ hg]
    ring
  · rw [h4, show g ^ 4 * (g ^ 2)⁻¹ / 24 = g ^ 2 * (g ^ 2 * (g ^ 2)⁻¹) / 24 by ring,
      mul_inv_cancel₀ hg, mul_one]

/-- Exact `φ`-Taylor coefficients of `renModePoly g 2` at `φ = 0` and their `g^2`-expansions
matching `\eqref{eq:expansion_ren}` up to `O(g^4)`. -/
theorem renModePoly_two_taylor_coeffs {g : ℝ} (hg : g ^ 2 ≠ 0) (hg1 : 1 - g ^ 2 ≠ 0) :
    iteratedDeriv 0 (renModePoly g 2) 0 = 1 / 2 + g ^ 4 / (2 * (1 - g ^ 4)) ∧
    iteratedDeriv 2 (renModePoly g 2) 0 / 2 =
      -(g ^ 2 / 2) + g ^ 2 * (g ^ 2 / 2) - g ^ 6 / (2 * (1 + g ^ 2)) ∧
    iteratedDeriv 4 (renModePoly g 2) 0 / 24 =
      g ^ 4 / 6 + g ^ 2 * (-(g ^ 4 / 6)) + g ^ 8 / (6 * (1 + g ^ 2)) := by
  obtain ⟨h0, _, h2, _, h4⟩ := iteratedDeriv_renModePoly_zero g 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_mul,
    renAnsatzCoeff_two_zero hg, renAnsatzCoeff_two_one, renAnsatzCoeff_two_two hg,
    Nat.cast_one, one_pow, one_mul, add_zero, Nat.cast_ofNat] at h0 h2 h4
  have hg1p : 1 + g ^ 2 ≠ 0 := by positivity
  have hg4 : 1 - g ^ 4 ≠ 0 := by
    rw [show 1 - g ^ 4 = (1 - g ^ 2) * (1 + g ^ 2) by ring]
    exact mul_ne_zero hg1 hg1p
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; field_simp [hg1, hg1p, hg4]; ring
  · rw [h2]; field_simp [hg1p]; ring
  · rw [h4]; field_simp [hg1p]; ring

/-- Exact `φ`-Taylor coefficients of `renModePoly g 3` at `φ = 0` and their exact `g^2`-expansion
remainders matching `\eqref{eq:expansion_ren}` (`-α_ren^3 (1/4 - 3g^2 φ^2/8 + 7g^4 φ^4/32)
- g^2 α_ren^3 (-1/2 + 13g^2 φ^2/8 - 7g^4 φ^4/6) + O(g^4)`). -/
theorem renModePoly_three_taylor_coeffs {g : ℝ} (hg : g ^ 2 ≠ 0) (hg1 : 1 - g ^ 2 ≠ 0)
    (hg2 : 2 - g ^ 2 ≠ 0) (hg3 : 2 + 3 * g ^ 2 ≠ 0) :
    iteratedDeriv 0 (renModePoly g 3) 0 - (-(1 / 4) - g ^ 2 * (-(1 / 2))) =
      g ^ 4 * (-15 - 5 * g ^ 2 + 6 * g ^ 4) /
        (4 * (1 + g ^ 2) * (2 - g ^ 2) * (2 + 3 * g ^ 2)) ∧
    iteratedDeriv 2 (renModePoly g 3) 0 / 2 - (-(-(3 * g ^ 2 / 8)) - g ^ 2 * (13 * g ^ 2 / 8)) =
      g ^ 6 * (113 + 22 * g ^ 2 - 39 * g ^ 4) /
        (8 * (1 + g ^ 2) * (2 - g ^ 2) * (2 + 3 * g ^ 2)) ∧
    iteratedDeriv 4 (renModePoly g 3) 0 / 24 - (-(7 * g ^ 4 / 32) - g ^ 2 * (-(7 * g ^ 4 / 6))) =
      g ^ 8 * (-995 - 175 * g ^ 2 + 336 * g ^ 4) /
        (96 * (1 + g ^ 2) * (2 - g ^ 2) * (2 + 3 * g ^ 2)) := by
  obtain ⟨h0, _, h2, _, h4⟩ := iteratedDeriv_renModePoly_zero g 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_mul,
    renAnsatzCoeff_three_zero, renAnsatzCoeff_three_one hg hg1 hg2, renAnsatzCoeff_three_two,
    renAnsatzCoeff_three_three hg hg1 hg3, Nat.cast_one, one_pow, one_mul, add_zero,
    Nat.cast_ofNat] at h0 h2 h4
  have hg1p : 1 + g ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; field_simp [hg1p, hg2, hg3]; ring
  · rw [h2]; field_simp [hg1p, hg2, hg3]; ring
  · rw [h4]; field_simp [hg1p, hg2, hg3]; ring

private lemma isBigO_pow_mul_rat3 (f : ℝ → ℝ) (k : ℕ) (a0 a2 a4 d0 : ℝ) (hd0 : d0 ≠ 0)
    (heq : ∀ᶠ g : ℝ in 𝓝[≠] 0, f g = g ^ k *
      ((a0 + a2 * g ^ 2 + a4 * g ^ 4) / (d0 * (1 + g ^ 2) * (2 - g ^ 2) * (2 + 3 * g ^ 2)))) :
    f =O[𝓝[≠] 0] (fun g ↦ g ^ k) := by
  let r : ℝ → ℝ := fun g ↦
    (a0 + a2 * g ^ 2 + a4 * g ^ 4) / (d0 * (1 + g ^ 2) * (2 - g ^ 2) * (2 + 3 * g ^ 2))
  have hlim : Tendsto r (𝓝[≠] 0) (𝓝 (r 0)) :=
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hd0])).tendsto.mono_left
      nhdsWithin_le_nhds
  have hbo : (fun g : ℝ ↦ g ^ k * r g) =O[𝓝[≠] 0] (fun g : ℝ ↦ g ^ k) := by
    simpa using (Asymptotics.isBigO_refl (fun g : ℝ ↦ g ^ k) (𝓝[≠] 0)).mul
      (Asymptotics.isBigO_const_of_tendsto hlim one_ne_zero)
  exact hbo.congr' (heq.mono fun _ h ↦ h.symm) EventuallyEq.rfl

/-- Asymptotic `O(g^4)` verification of the `α_ren^3` expansion in `\eqref{eq:expansion_ren}`
as `g → 0`. -/
theorem renModePoly_three_taylor_isBigO :
    (fun g : ℝ ↦ iteratedDeriv 0 (renModePoly g 3) 0 - (-(1 / 4) - g ^ 2 * (-(1 / 2))))
      =O[𝓝[≠] 0] (fun g ↦ g ^ 4) ∧
    (fun g : ℝ ↦ iteratedDeriv 2 (renModePoly g 3) 0 / 2 -
      (-(-(3 * g ^ 2 / 8)) - g ^ 2 * (13 * g ^ 2 / 8))) =O[𝓝[≠] 0] (fun g ↦ g ^ 6) ∧
    (fun g : ℝ ↦ iteratedDeriv 4 (renModePoly g 3) 0 / 24 -
      (-(7 * g ^ 4 / 32) - g ^ 2 * (-(7 * g ^ 4 / 6)))) =O[𝓝[≠] 0] (fun g ↦ g ^ 8) := by
  have hnhds : ∀ᶠ g : ℝ in 𝓝[≠] 0,
      g ^ 2 ≠ 0 ∧ 1 - g ^ 2 ≠ 0 ∧ 2 - g ^ 2 ≠ 0 ∧ 2 + 3 * g ^ 2 ≠ 0 := by
    have hlt : ∀ᶠ g : ℝ in 𝓝[≠] 0, |g| < 1 :=
      (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    filter_upwards [self_mem_nhdsWithin, hlt] with g hg0 habs
    have hsq : g ^ 2 < 1 := by nlinarith [abs_lt.mp habs]
    refine ⟨pow_ne_zero 2 hg0, by linarith, by linarith, by positivity⟩
  refine ⟨isBigO_pow_mul_rat3 _ 4 (-15) (-5) 6 4 (by norm_num)
      (hnhds.mono fun g ⟨hg, hg1, hg2, hg3⟩ ↦ by
        rw [(renModePoly_three_taylor_coeffs hg hg1 hg2 hg3).1]; ring),
    isBigO_pow_mul_rat3 _ 6 113 22 (-39) 8 (by norm_num)
      (hnhds.mono fun g ⟨hg, hg1, hg2, hg3⟩ ↦ by
        rw [(renModePoly_three_taylor_coeffs hg hg1 hg2 hg3).2.1]; ring),
    isBigO_pow_mul_rat3 _ 8 (-995) (-175) 336 96 (by norm_num)
      (hnhds.mono fun g ⟨hg, hg1, hg2, hg3⟩ ↦ by
        rw [(renModePoly_three_taylor_coeffs hg hg1 hg2 hg3).2.2]; ring)⟩

end Papers.arxiv_2610_12653
