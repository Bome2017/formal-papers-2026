module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby E. Nixson, Helen M. Byrne, Joe M.
   Pitt-Francis, Philip K. Maini, "Parameter Identifiability Under Limited Experimental Data in
   Age-Structured Models of the Cell Cycle", arXiv:2603.06751 (v1),
   https://arxiv.org/abs/2603.06751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06751.CellCyclePDE
public import Papers.arxiv_2603_06751.CaseOneIdentifiability

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reduced Two-Phase Cell Cycle Model and Delay Upper Bounds

Formalizes the reduced two-phase (`G₁`, merged `S/G₂/M`, `Q`) cell-cycle PDE system of Section
4.3.2 (`article_text.tex` lines 483–529, eqs. (28)–(33), Figure 5),
its BEG reduction, uniqueness of `λ > 0`, non-vacuity, and analytical plus Figure 5 delay upper
bounds, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `reducedTotalPopulation`, `IsReducedCellCyclePDESolution`: two-phase `P(t)` and PDE system.
* `reducedCharRHS`, `reducedBegG₁Prop`, `reducedBegSProp`, `reducedBegQProp`,
  `reducedBegProps_pos`, `reducedBegProps_sum_eq_one`, `reducedBegProps_mem_Ioo_zero_one`.
* `reducedBegG₁Profile`, `reducedBegSProfile`, `reducedBegQProfile`,
  `isReducedCellCyclePDESolution_begProfile`: BEG separable profiles solving the reduced PDE.
* `existsUnique_pos_reducedCharRoot`, `exists_nontrivial_reducedCellCyclePDESolution`.
* `reduced_delay_upperBounds`: analytical bounds `T₁ < T₁*`, `T₂ < T₂*` and Figure 5 check.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_06751

/-! ### Reduced two-phase PDE system -/

/-- Total cell population `P(t)` in the reduced two-phase (`G₁`, `S/G₂/M`, `Q`) model. -/
def reducedTotalPopulation (G₁ S Q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in Ioi 0, G₁ a t + Q a t) + ∫ b in Ioi 0, S b t

/-- Definitional unfolding of `reducedTotalPopulation`. -/
theorem reducedTotalPopulation_def (G₁ S Q : ℝ → ℝ → ℝ) (t : ℝ) :
    reducedTotalPopulation G₁ S Q t =
      (∫ a in Ioi 0, G₁ a t + Q a t) + ∫ b in Ioi 0, S b t := by
  unfold reducedTotalPopulation; rfl

/-- Predicate expressing that `(G₁, S, Q)` solves the reduced two-phase (`G₁`, `S/G₂/M`, `Q`)
age-structured PDE system (eqs. (28)–(31)) with density-independent rates `β₄, β₅`. -/
def IsReducedCellCyclePDESolution (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ : ℝ) (G₁ S Q : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    IntegrableOn (fun a ↦ G₁ a t) (Ioi 0) ∧ IntegrableOn (fun a ↦ Q a t) (Ioi 0) ∧
    IntegrableOn (fun b ↦ S b t) (Ioi 0) ∧
    IntegrableOn (fun a ↦ delayedGammaHazard α₁ β₁ T₁ a * G₁ a t) (Ioi 0) ∧
    IntegrableOn (fun b ↦ delayedGammaHazard α₂ β₂ T₂ b * S b t) (Ioi 0) ∧
    (∀ a : ℝ, 0 < a → a ≠ T₁ → ∃ dG₁t dG₁a, HasDerivAt (fun τ ↦ G₁ a τ) dG₁t t ∧
      HasDerivAt (fun ξ ↦ G₁ ξ t) dG₁a a ∧
      dG₁t + dG₁a = -delayedGammaHazard α₁ β₁ T₁ a * G₁ a t + β₄ * Q a t - β₅ * G₁ a t) ∧
    (∀ b : ℝ, 0 < b → b ≠ T₂ → ∃ dSt dSb, HasDerivAt (fun τ ↦ S b τ) dSt t ∧
      HasDerivAt (fun ξ ↦ S ξ t) dSb b ∧
      dSt + dSb = -delayedGammaHazard α₂ β₂ T₂ b * S b t) ∧
    (∀ a : ℝ, 0 < a → HasDerivAt (fun τ ↦ Q a τ) (-β₄ * Q a t + β₅ * G₁ a t) t) ∧
    G₁ 0 t = 2 * ∫ b in Ioi 0, delayedGammaHazard α₂ β₂ T₂ b * S b t ∧
    S 0 t = ∫ a in Ioi 0, delayedGammaHazard α₁ β₁ T₁ a * G₁ a t

/-- Definitional unfolding of `IsReducedCellCyclePDESolution`. -/
theorem IsReducedCellCyclePDESolution_def (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ : ℝ)
    (G₁ S Q : ℝ → ℝ → ℝ) :
    IsReducedCellCyclePDESolution α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ G₁ S Q = (∀ t : ℝ,
      IntegrableOn (fun a ↦ G₁ a t) (Ioi 0) ∧ IntegrableOn (fun a ↦ Q a t) (Ioi 0) ∧
      IntegrableOn (fun b ↦ S b t) (Ioi 0) ∧
      IntegrableOn (fun a ↦ delayedGammaHazard α₁ β₁ T₁ a * G₁ a t) (Ioi 0) ∧
      IntegrableOn (fun b ↦ delayedGammaHazard α₂ β₂ T₂ b * S b t) (Ioi 0) ∧
      (∀ a : ℝ, 0 < a → a ≠ T₁ → ∃ dG₁t dG₁a, HasDerivAt (fun τ ↦ G₁ a τ) dG₁t t ∧
        HasDerivAt (fun ξ ↦ G₁ ξ t) dG₁a a ∧
        dG₁t + dG₁a = -delayedGammaHazard α₁ β₁ T₁ a * G₁ a t + β₄ * Q a t - β₅ * G₁ a t) ∧
      (∀ b : ℝ, 0 < b → b ≠ T₂ → ∃ dSt dSb, HasDerivAt (fun τ ↦ S b τ) dSt t ∧
        HasDerivAt (fun ξ ↦ S ξ t) dSb b ∧
        dSt + dSb = -delayedGammaHazard α₂ β₂ T₂ b * S b t) ∧
      (∀ a : ℝ, 0 < a → HasDerivAt (fun τ ↦ Q a τ) (-β₄ * Q a t + β₅ * G₁ a t) t) ∧
      G₁ 0 t = 2 * ∫ b in Ioi 0, delayedGammaHazard α₂ β₂ T₂ b * S b t ∧
      S 0 t = ∫ a in Ioi 0, delayedGammaHazard α₁ β₁ T₁ a * G₁ a t) := by
  unfold IsReducedCellCyclePDESolution; rfl

/-! ### Reduced BEG characteristic equation and phase proportions -/

/-- Right-hand side `2 * F(λ) * Φ₂(λ)` of the reduced two-phase BEG characteristic equation. -/
def reducedCharRHS (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) : ℝ :=
  2 * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * phaseLaplaceFactor α₂ β₂ T₂ lam

/-- Definitional unfolding of `reducedCharRHS`. -/
theorem reducedCharRHS_def (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) :
    reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam =
      2 * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * phaseLaplaceFactor α₂ β₂ T₂ lam := by
  unfold reducedCharRHS; rfl

/-- Analytical BEG proportion in `G₁` phase for the reduced two-phase model. -/
def reducedBegG₁Prop (α₁ β₁ T₁ β₄ β₅ lam : ℝ) : ℝ := begG₁Prop α₁ β₁ T₁ β₄ β₅ lam

/-- Definitional unfolding of `reducedBegG₁Prop`. -/
theorem reducedBegG₁Prop_def (α₁ β₁ T₁ β₄ β₅ lam : ℝ) :
    reducedBegG₁Prop α₁ β₁ T₁ β₄ β₅ lam = begG₁Prop α₁ β₁ T₁ β₄ β₅ lam := by
  unfold reducedBegG₁Prop; rfl

/-- Analytical BEG proportion in the merged `S/G₂/M` phase for the reduced two-phase model. -/
def reducedBegSProp (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) : ℝ :=
  2 * (1 - phaseLaplaceFactor α₂ β₂ T₂ lam) * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam

/-- Definitional unfolding of `reducedBegSProp`. -/
theorem reducedBegSProp_def (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) :
    reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam =
      2 * (1 - phaseLaplaceFactor α₂ β₂ T₂ lam) * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam := by
  unfold reducedBegSProp; rfl

/-- `reducedBegSProp` coincides with `begSProp`. -/
theorem reducedBegSProp_eq_begSProp (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) :
    reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam =
      begSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam := by
  rw [reducedBegSProp_def, begSProp_def, phaseLaplaceFactor_def]

/-- Analytical BEG proportion in quiescent `Q` phase for the reduced two-phase model. -/
def reducedBegQProp (α₁ β₁ T₁ β₄ β₅ lam : ℝ) : ℝ := begQProp α₁ β₁ T₁ β₄ β₅ lam

/-- Definitional unfolding of `reducedBegQProp`. -/
theorem reducedBegQProp_def (α₁ β₁ T₁ β₄ β₅ lam : ℝ) :
    reducedBegQProp α₁ β₁ T₁ β₄ β₅ lam = begQProp α₁ β₁ T₁ β₄ β₅ lam := by
  unfold reducedBegQProp; rfl

/-- Under `reducedCharRHS = 1`, `reducedBegSProp` equals
`(phaseLaplaceFactor α₂ β₂ T₂ lam)⁻¹ - 1`. -/
theorem reducedBegSProp_eq_inv_sub_one {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ} (hβ₂ : 0 < β₂)
    (hlam : 0 < lam) (hchar : reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam = 1) :
    reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam = (phaseLaplaceFactor α₂ β₂ T₂ lam)⁻¹ - 1 := by
  have hΦ : phaseLaplaceFactor α₂ β₂ T₂ lam ≠ 0 := by
    rw [phaseLaplaceFactor_def]
    exact (mul_pos (Real.rpow_pos_of_pos (div_pos hβ₂ (by linarith)) α₂) (Real.exp_pos _)).ne'
  rw [reducedBegSProp_def]; rw [reducedCharRHS_def] at hchar; field_simp [hΦ]
  linear_combination (1 - phaseLaplaceFactor α₂ β₂ T₂ lam) * hchar

/-- Positivity of the reduced-model analytical BEG phase proportions (`0 ≤ reducedBegQProp`). -/
theorem reducedBegProps_pos {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hβ₄ : 0 < β₄)
    (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) :
    0 < reducedBegG₁Prop α₁ β₁ T₁ β₄ β₅ lam ∧
    0 < reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam ∧
    0 ≤ reducedBegQProp α₁ β₁ T₁ β₄ β₅ lam := by
  obtain ⟨h1, h2, _, h4⟩ := begProps_pos (α := ![α₁, α₂, 1]) (β := ![β₁, β₂, 1])
    (T := ![T₁, T₂, 0]) (fun i ↦ match i with | 0 => hα₁ | 1 => hα₂ | 2 => zero_lt_one)
    (fun i ↦ match i with | 0 => hβ₁ | 1 => hβ₂ | 2 => zero_lt_one)
    (fun i ↦ match i with | 0 => hT₁ | 1 => hT₂ | 2 => le_rfl) hβ₄ hβ₅ hlam
  rw [reducedBegG₁Prop_def, reducedBegSProp_eq_begSProp, reducedBegQProp_def]
  exact ⟨h1, h2, h4⟩

/-- The reduced-model BEG phase proportions sum to `1` whenever `reducedCharRHS = 1`. -/
theorem reducedBegProps_sum_eq_one {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ} (hβ₄ : 0 < β₄)
    (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam)
    (hchar : reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam = 1) :
    reducedBegG₁Prop α₁ β₁ T₁ β₄ β₅ lam +
      reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam +
      reducedBegQProp α₁ β₁ T₁ β₄ β₅ lam = 1 := by
  have hf : 0 ≤ quiescenceRateFn β₄ β₅ lam := by
    rw [quiescenceRateFn_def]; exact div_nonneg (mul_nonneg hlam.le hβ₅) (by linarith)
  have hL : lam + quiescenceRateFn β₄ β₅ lam ≠ 0 := by linarith
  rw [reducedBegG₁Prop_def, begG₁Prop_def, reducedBegSProp_def, reducedBegQProp_def, begQProp_def]
  rw [reducedCharRHS_def] at hchar
  have hGQ : 2 * lam / (lam + quiescenceRateFn β₄ β₅ lam) *
        (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) +
      2 * quiescenceRateFn β₄ β₅ lam / (lam + quiescenceRateFn β₄ β₅ lam) *
        (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) =
      2 * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) := by field_simp [hL]
  linarith [hGQ, hchar]

/-- Under `reducedCharRHS = 1`, the reduced BEG proportions lie in `(0, 1)` for `G₁, S` and
`[0, 1)` for `Q`. -/
theorem reducedBegProps_mem_Ioo_zero_one {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hβ₄ : 0 < β₄)
    (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam)
    (hchar : reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam = 1) :
    reducedBegG₁Prop α₁ β₁ T₁ β₄ β₅ lam ∈ Ioo 0 1 ∧
      reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam ∈ Ioo 0 1 ∧
      reducedBegQProp α₁ β₁ T₁ β₄ β₅ lam ∈ Ico 0 1 := by
  obtain ⟨h1, h2, h3⟩ := reducedBegProps_pos hα₁ hα₂ hβ₁ hβ₂ hT₁ hT₂ hβ₄ hβ₅ hlam
  have hsum := reducedBegProps_sum_eq_one hβ₄ hβ₅ hlam hchar
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩⟩

/-! ### Reduced BEG separable profiles and PDE verification -/

/-- Explicit BEG age profile `G̃₁(a)` in the reduced two-phase model for `C = G̃₁(0)`. -/
def reducedBegG₁Profile (α₁ β₁ T₁ β₄ β₅ lam C a : ℝ) : ℝ :=
  C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * a) *
    survivalFun (delayedGammaMeasure α₁ β₁ T₁) a

/-- Definitional unfolding of `reducedBegG₁Profile`. -/
theorem reducedBegG₁Profile_def (α₁ β₁ T₁ β₄ β₅ lam C a : ℝ) :
    reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a =
      C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * a) *
        survivalFun (delayedGammaMeasure α₁ β₁ T₁) a := by
  unfold reducedBegG₁Profile; rfl

/-- Explicit BEG age profile `S̃(b)` in the reduced two-phase model for `C = G̃₁(0)`. -/
def reducedBegSProfile (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C b : ℝ) : ℝ :=
  C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * Real.exp (-lam * b) *
    survivalFun (delayedGammaMeasure α₂ β₂ T₂) b

/-- Definitional unfolding of `reducedBegSProfile`. -/
theorem reducedBegSProfile_def (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C b : ℝ) :
    reducedBegSProfile α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C b =
      C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * Real.exp (-lam * b) *
        survivalFun (delayedGammaMeasure α₂ β₂ T₂) b := by
  unfold reducedBegSProfile; rfl

/-- Explicit BEG age profile `Q̃(a)` in the reduced two-phase model for `C = G̃₁(0)`. -/
def reducedBegQProfile (α₁ β₁ T₁ β₄ β₅ lam C a : ℝ) : ℝ :=
  (β₅ / (lam + β₄)) * reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a

/-- Definitional unfolding of `reducedBegQProfile`. -/
theorem reducedBegQProfile_def (α₁ β₁ T₁ β₄ β₅ lam C a : ℝ) :
    reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C a =
      (β₅ / (lam + β₄)) * reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a := by
  unfold reducedBegQProfile; rfl

private lemma hasDerivAt_const_mul_exp_neg_mul_survivalFun {α β T : ℝ} (K L a : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (ha : a ≠ T) :
    HasDerivAt (fun x ↦ K * Real.exp (-L * x) * survivalFun (delayedGammaMeasure α β T) x)
      (-(L + delayedGammaHazard α β T a) *
        (K * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)) a := by
  have hS : HasDerivAt (survivalFun (delayedGammaMeasure α β T))
      (-(delayedGammaHazard α β T a * survivalFun (delayedGammaMeasure α β T) a)) a := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [delayedGammaHazard_of_le hlt.le, zero_mul, neg_zero]
      exact hasDerivAt_survivalFun_delayedGammaMeasure_of_lt hα hβ hlt
    · exact hasDerivAt_survivalFun_delayedGammaMeasure_of_gt hα hβ hgt
  exact (((((hasDerivAt_id' a).const_mul (-L)).exp).const_mul K).mul hS).congr_deriv (by ring)

private lemma phase_exp_integrals {α β T L : ℝ} (K : ℝ) (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T)
    (hL : 0 < L) :
    IntegrableOn (fun a ↦ K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a) (Ioi 0) ∧
    IntegrableOn (fun a ↦ delayedGammaHazard α β T a * (K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a)) (Ioi 0) ∧
    ∫ a in Ioi 0, K * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a =
      K * (1 - phaseLaplaceFactor α β T L) / L ∧
    ∫ a in Ioi 0, delayedGammaHazard α β T a * (K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a) = K * phaseLaplaceFactor α β T L := by
  obtain ⟨hSi, hSv⟩ := integral_exp_neg_mul_survivalFun_delayedGammaMeasure hα hβ hT hL
  obtain ⟨hHi, hHv⟩ := integral_hazard_mul_exp_neg_mul_survivalFun_delayedGammaMeasure hα hβ hT hL
  have h1 : (fun a ↦ K * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a) =
      fun a ↦ K * (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a) := by ext; ring
  have h2 : (fun a ↦ delayedGammaHazard α β T a * (K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a)) = fun a ↦ K * (delayedGammaHazard α β T a *
      (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)) := by ext; ring
  refine ⟨h1 ▸ hSi.const_mul K, h2 ▸ hHi.const_mul K, ?_, ?_⟩
  · rw [h1, integral_const_mul, hSv, phaseLaplaceFactor_def]; ring
  · rw [h2, integral_const_mul, hHv, phaseLaplaceFactor_def]; ring

/-- The BEG separable ansatz constructed from `reducedBeg*Profile` solves
`IsReducedCellCyclePDESolution` whenever `reducedCharRHS = 1`, has total population
`(C / (2 * λ)) * exp (λ * t)`, and matches the reduced BEG phase proportions at all times `t`. -/
theorem isReducedCellCyclePDESolution_begProfile {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) (hC : 0 < C)
    (hchar : reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam = 1) :
    let G₁ := fun a t ↦ reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a * Real.exp (lam * t)
    let S := fun b t ↦ reducedBegSProfile α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C b * Real.exp (lam * t)
    let Q := fun a t ↦ reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C a * Real.exp (lam * t)
    IsReducedCellCyclePDESolution α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ G₁ S Q ∧
      (∀ t : ℝ, reducedTotalPopulation G₁ S Q t = (C / (2 * lam)) * Real.exp (lam * t)) ∧
      (∀ t : ℝ,
        (∫ a in Ioi 0, G₁ a t) / reducedTotalPopulation G₁ S Q t =
          reducedBegG₁Prop α₁ β₁ T₁ β₄ β₅ lam ∧
        (∫ b in Ioi 0, S b t) / reducedTotalPopulation G₁ S Q t =
          reducedBegSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam ∧
        (∫ a in Ioi 0, Q a t) / reducedTotalPopulation G₁ S Q t =
          reducedBegQProp α₁ β₁ T₁ β₄ β₅ lam) := by
  intro G₁ S Q
  have hf : 0 ≤ quiescenceRateFn β₄ β₅ lam := by
    rw [quiescenceRateFn_def]; exact div_nonneg (mul_nonneg hlam.le hβ₅) (by linarith)
  have hL₁ : 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith
  have hF := g1LaplaceFactor_eq_phaseLaplaceFactor α₁ β₁ T₁ β₄ β₅ lam hβ₁ (by linarith)
  obtain ⟨h1i, hH1i, h1v, hH1v⟩ := phase_exp_integrals C hα₁ hβ₁ hT₁ hL₁
  obtain ⟨h2i, hH2i, h2v, hH2v⟩ :=
    phase_exp_integrals (C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) hα₂ hβ₂ hT₂ hlam
  have hG₁_eq := funext (reducedBegG₁Profile_def α₁ β₁ T₁ β₄ β₅ lam C)
  have hS_eq := funext (reducedBegSProfile_def α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C)
  have hQ_eq := funext (reducedBegQProfile_def α₁ β₁ T₁ β₄ β₅ lam C)
  have hG₁i : IntegrableOn (reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C) (Ioi 0) := hG₁_eq ▸ h1i
  have hQi : IntegrableOn (reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C) (Ioi 0) :=
    hQ_eq ▸ hG₁i.const_mul _
  have hG₁v : ∫ a in Ioi 0, reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a =
      C * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) / (lam + quiescenceRateFn β₄ β₅ lam) := by
    rw [hG₁_eq, h1v, hF]
  have hQv : ∫ a in Ioi 0, reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C a =
      C * (quiescenceRateFn β₄ β₅ lam / lam) * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) /
        (lam + quiescenceRateFn β₄ β₅ lam) := by
    rw [hQ_eq, integral_const_mul, hG₁v, quiescenceRateFn_def]
    field_simp [hlam.ne', (by linarith : lam + β₄ ≠ 0), hL₁.ne']
  have hSv : ∫ b in Ioi 0, reducedBegSProfile α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C b =
      C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * (1 - phaseLaplaceFactor α₂ β₂ T₂ lam) / lam := by
    rw [hS_eq, h2v]
  have hchar' : 2 * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * phaseLaplaceFactor α₂ β₂ T₂ lam = 1 := by
    simpa only [reducedCharRHS_def] using hchar
  have hP0 : (∫ a in Ioi 0, reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a +
        reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C a) +
      ∫ b in Ioi 0, reducedBegSProfile α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam C b = C / (2 * lam) := by
    rw [integral_add hG₁i hQi, hG₁v, hQv, hSv, show C * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) /
      (lam + quiescenceRateFn β₄ β₅ lam) + C * (quiescenceRateFn β₄ β₅ lam / lam) *
      (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) / (lam + quiescenceRateFn β₄ β₅ lam) =
      C * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) / lam by field_simp [hlam.ne', hL₁.ne'],
      show C * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) / lam + C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅
      lam * (1 - phaseLaplaceFactor α₂ β₂ T₂ lam) / lam = C * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅
      lam * phaseLaplaceFactor α₂ β₂ T₂ lam) / lam by ring,
      show g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * phaseLaplaceFactor α₂ β₂ T₂ lam = 1 / 2 by
      linear_combination hchar' / 2]; ring
  have hS10 := survivalFun_delayedGammaMeasure_of_le hα₁ hβ₁ hT₁
  have hS20 := survivalFun_delayedGammaMeasure_of_le hα₂ hβ₂ hT₂
  have hsol : IsReducedCellCyclePDESolution α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ G₁ S Q := fun t ↦ by
    have hexp_t : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (lam * Real.exp (lam * t)) t :=
      (((hasDerivAt_id' t).const_mul lam).exp).congr_deriv (by ring)
    have h1_fn : (fun a ↦ delayedGammaHazard α₁ β₁ T₁ a * G₁ a t) = fun a ↦
        (delayedGammaHazard α₁ β₁ T₁ a * (C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * a) *
          survivalFun (delayedGammaMeasure α₁ β₁ T₁) a)) * Real.exp (lam * t) := by
      ext a; dsimp only [G₁]; rw [reducedBegG₁Profile_def]; ring
    have h2_fn : (fun b ↦ delayedGammaHazard α₂ β₂ T₂ b * S b t) = fun b ↦
        (delayedGammaHazard α₂ β₂ T₂ b * ((C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) *
          Real.exp (-lam * b) * survivalFun (delayedGammaMeasure α₂ β₂ T₂) b)) *
          Real.exp (lam * t) := by ext b; dsimp only [S]; rw [reducedBegSProfile_def]; ring
    refine ⟨(hG₁_eq ▸ h1i).mul_const _, hQi.mul_const _, (hS_eq ▸ h2i).mul_const _,
      h1_fn ▸ hH1i.mul_const _, h2_fn ▸ hH2i.mul_const _, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _ ha
      refine ⟨_, -((lam + quiescenceRateFn β₄ β₅ lam) + delayedGammaHazard α₁ β₁ T₁ a) * G₁ a t,
        hexp_t.const_mul _, ?_, ?_⟩
      · have hd := (hasDerivAt_const_mul_exp_neg_mul_survivalFun C
          (lam + quiescenceRateFn β₄ β₅ lam) a hα₁ hβ₁ ha).mul_const (Real.exp (lam * t))
        rw [show (fun ξ ↦ G₁ ξ t) = fun ξ ↦
          C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * ξ) *
            survivalFun (delayedGammaMeasure α₁ β₁ T₁) ξ * Real.exp (lam * t) from
            funext fun ξ ↦ by dsimp only [G₁]; rw [reducedBegG₁Profile_def]]
        exact hd.congr_deriv (by dsimp only [G₁]; rw [reducedBegG₁Profile_def]; ring)
      · dsimp only [G₁, Q]; rw [reducedBegQProfile_def, quiescenceRateFn_def]
        field_simp [(by linarith : lam + β₄ ≠ 0)]; ring
    · intro b _ hb
      refine ⟨_, -(lam + delayedGammaHazard α₂ β₂ T₂ b) * S b t, hexp_t.const_mul _, ?_, by ring⟩
      have hd := (hasDerivAt_const_mul_exp_neg_mul_survivalFun
        (C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) lam b hα₂ hβ₂ hb).mul_const (Real.exp (lam * t))
      rw [show (fun ξ ↦ S ξ t) = fun ξ ↦
        C * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam * Real.exp (-lam * ξ) *
          survivalFun (delayedGammaMeasure α₂ β₂ T₂) ξ * Real.exp (lam * t) from
          funext fun ξ ↦ by dsimp only [S]; rw [reducedBegSProfile_def]]
      exact hd.congr_deriv (by dsimp only [S]; rw [reducedBegSProfile_def]; ring)
    · intro a _; convert hexp_t.const_mul (reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C a) using 1
      dsimp only [Q, G₁]; rw [reducedBegQProfile_def]
      field_simp [(by linarith : lam + β₄ ≠ 0)]; ring
    · rw [h2_fn, integral_mul_const, hH2v]; dsimp only [G₁]
      rw [reducedBegG₁Profile_def, hS10, mul_zero, Real.exp_zero, mul_one]
      linear_combination -C * Real.exp (lam * t) * hchar'
    · rw [h1_fn, integral_mul_const, hH1v, ← hF]; dsimp only [S]
      rw [reducedBegSProfile_def, hS20, mul_zero, Real.exp_zero, mul_one, mul_one]
  have htot : ∀ t : ℝ, reducedTotalPopulation G₁ S Q t = (C / (2 * lam)) * Real.exp (lam * t) :=
    fun t ↦ by
      rw [reducedTotalPopulation_def, show (fun a ↦ G₁ a t + Q a t) = fun a ↦
        (reducedBegG₁Profile α₁ β₁ T₁ β₄ β₅ lam C a + reducedBegQProfile α₁ β₁ T₁ β₄ β₅ lam C a) *
        Real.exp (lam * t) by ext a; dsimp only [G₁, Q]; ring]
      dsimp only [S]; simp_rw [integral_mul_const]; rw [← add_mul, hP0]
  refine ⟨hsol, htot, fun t ↦ ?_⟩
  rw [htot t]; dsimp only [G₁, S, Q]
  simp_rw [integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [hG₁v, reducedBegG₁Prop_def, begG₁Prop_def]; field_simp [hC.ne', hlam.ne', hL₁.ne']
  · rw [hSv, reducedBegSProp_def]; field_simp [hC.ne', hlam.ne']
  · rw [hQv, reducedBegQProp_def, begQProp_def]; field_simp [hC.ne', hlam.ne', hL₁.ne']

/-! ### Existence and uniqueness of the positive growth rate and non-vacuity -/

/-- Existence and uniqueness of the positive exponential growth rate `λ > 0` satisfying the
reduced two-phase BEG characteristic equation `reducedCharRHS ... λ = 1` (by splitting the
second delayed-gamma phase into two half-shape, half-delay phases). -/
theorem existsUnique_pos_reducedCharRoot {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) :
    ∃! lam : ℝ, 0 < lam ∧ reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam = 1 := by
  let α := ![α₁, α₂ / 2, α₂ / 2]; let β := ![β₁, β₂, β₂]; let T := ![T₁, T₂ / 2, T₂ / 2]
  have hα : ∀ i, 0 < α i := fun i ↦ match i with
    | 0 => hα₁ | 1 => half_pos hα₂ | 2 => half_pos hα₂
  have hβ : ∀ i, 0 < β i := fun i ↦ match i with | 0 => hβ₁ | 1 => hβ₂ | 2 => hβ₂
  have hT : ∀ i, 0 ≤ T i := fun i ↦ match i with
    | 0 => hT₁ | 1 => div_nonneg hT₂ zero_le_two | 2 => div_nonneg hT₂ zero_le_two
  have heq : ∀ lam : ℝ, 0 < lam →
      charRHS α β T β₄ β₅ lam = reducedCharRHS α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam := fun lam hlam ↦ by
    rw [charRHS_def, reducedCharRHS_def]
    dsimp only [α, β, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsplit : phaseLaplaceFactor (α₂ / 2) β₂ (T₂ / 2) lam *
        phaseLaplaceFactor (α₂ / 2) β₂ (T₂ / 2) lam = phaseLaplaceFactor α₂ β₂ T₂ lam := by
      rw [phaseLaplaceFactor_def, phaseLaplaceFactor_def, mul_mul_mul_comm,
        ← Real.rpow_add (div_pos hβ₂ (add_pos hβ₂ hlam)), ← Real.exp_add]; ring_nf
    rw [mul_assoc (2 * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam), hsplit]
  obtain ⟨lam, ⟨hlam, hchar⟩, huniq⟩ := existsUnique_pos_charRoot hα hβ hT hβ₄ hβ₅
  refine ⟨lam, ⟨hlam, by rw [← heq lam hlam, hchar]⟩, fun lam' ⟨hlam', hchar'⟩ ↦
    huniq lam' ⟨hlam', by rw [heq lam' hlam', hchar']⟩⟩

/-- Non-vacuity witness: every valid reduced-model parameter tuple admits an explicit
`IsReducedCellCyclePDESolution` with strictly positive `reducedTotalPopulation` at all times. -/
theorem exists_nontrivial_reducedCellCyclePDESolution {α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) :
    ∃ G₁ S Q : ℝ → ℝ → ℝ,
      IsReducedCellCyclePDESolution α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ G₁ S Q ∧
        ∀ t : ℝ, 0 < reducedTotalPopulation G₁ S Q t := by
  obtain ⟨lam, ⟨hlam, hchar⟩, _⟩ :=
    existsUnique_pos_reducedCharRoot hα₁ hα₂ hβ₁ hβ₂ hT₁ hT₂ hβ₄ hβ₅
  obtain ⟨hsol, htot, _⟩ := isReducedCellCyclePDESolution_begProfile (C := 1)
    hα₁ hα₂ hβ₁ hβ₂ hT₁ hT₂ hβ₄ hβ₅ hlam zero_lt_one hchar
  exact ⟨_, _, _, hsol, fun t ↦ by rw [htot t]; positivity⟩

/-! ### Reduced-model delay upper bounds and Figure 5 sanity check -/

/-- Analytical delay upper bounds in the reduced two-phase (`Ḡ₂ = 0`) model (eqs. (32)–(33))
together with the Figure 5 parameter sanity check (`T₁* ∈ (4, 5)` and `T₂* ∈ (16, 17)` for
`Ḡ₁ = 0.247`, `S̄ = 0.693`, `Q̄ = 0.060`, `T_D = 22`). -/
theorem reduced_delay_upperBounds {lam fLam α₁ β₁ T₁ α₂ β₂ T₂ Gbar1 Sbar Qbar : ℝ}
    (hlam : 0 < lam) (hf : 0 ≤ fLam) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hG₁ : 0 < Gbar1) (hS : 0 < Sbar) (hQ : 0 ≤ Qbar)
    (hsum : Gbar1 + Sbar + Qbar = 1)
    (hgrp₁ : groupingValue (lam + fLam) α₁ β₁ T₁ = 1 - (Qbar + Gbar1) / 2)
    (hgrp₂ : groupingValue lam α₂ β₂ T₂ = 1 / (2 - Qbar - Gbar1)) :
    T₁ < phaseOneDelayUpperBound lam fLam Gbar1 Qbar ∧
    0 < phaseOneDelayUpperBound lam fLam Gbar1 Qbar ∧
    phaseTwoDelayUpperBound lam Gbar1 Sbar Qbar = (1 / lam) * Real.log (2 - Gbar1 - Qbar) ∧
    T₂ < (1 / lam) * Real.log (2 - Gbar1 - Qbar) ∧
    0 < (1 / lam) * Real.log (2 - Gbar1 - Qbar) ∧
    (let G₁f : ℝ := 247 / 1000
     let Sf : ℝ := 693 / 1000
     let Qf : ℝ := 60 / 1000
     let lamf := growthRateOfDoublingTime 22
     let fLamf := (Qf / G₁f) * lamf
     G₁f + Sf + Qf = 1 ∧ 0 < lamf ∧ 0 < fLamf ∧
       4 < phaseOneDelayUpperBound lamf fLamf G₁f Qf ∧
       phaseOneDelayUpperBound lamf fLamf G₁f Qf < 5 ∧
       16 < phaseTwoDelayUpperBound lamf G₁f Sf Qf ∧
       phaseTwoDelayUpperBound lamf G₁f Sf Qf < 17) := by
  have h1 := phaseOneDelay_lt_upperBound hlam hf hα₁ hβ₁ (by linarith) (by linarith) hgrp₁
  have hgrp₂' : groupingValue lam α₂ β₂ T₂ = (1 + 0) / (2 - Qbar - Gbar1) := by
    rw [hgrp₂, add_zero]
  have h2 := phaseTwoDelay_lt_upperBound hlam hα₂ hβ₂ hS (by norm_num : (-1 : ℝ) < 0)
    (by linarith : Gbar1 + Sbar + 0 + Qbar = 1) hgrp₂'
  have hred := phaseTwoDelayUpperBound_reduced (lam := lam) hsum
  refine ⟨h1.1, h1.2, hred, hred ▸ h2.1, hred ▸ h2.2, ?_⟩
  intro G₁f Sf Qf lamf fLamf
  have hsumf : G₁f + Sf + Qf = 1 := by norm_num [G₁f, Sf, Qf]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlamf : 0 < lamf := by dsimp only [lamf]; rw [growthRateOfDoublingTime_def]; positivity
  have hfLamf : 0 < fLamf := by dsimp only [fLamf, Qf, G₁f]; exact mul_pos (by norm_num) hlamf
  have hT1f : phaseOneDelayUpperBound lamf fLamf G₁f Qf =
      (5434 / 307) * Real.log (2000 / 1693) / Real.log 2 := by
    rw [phaseOneDelayUpperBound_def]; dsimp only [lamf, fLamf, G₁f, Qf]
    rw [growthRateOfDoublingTime_def,
      show ((2 : ℝ) - 247 / 1000 - 60 / 1000) / 2 = (2000 / 1693)⁻¹ by norm_num, Real.log_inv]
    field_simp [hlog2.ne']; ring
  have hT2f : phaseTwoDelayUpperBound lamf G₁f Sf Qf =
      22 * Real.log (1693 / 1000) / Real.log 2 := by
    rw [phaseTwoDelayUpperBound_reduced (lam := lamf) hsumf]; dsimp only [lamf, G₁f, Qf]
    rw [growthRateOfDoublingTime_def,
      show (2 : ℝ) - 247 / 1000 - 60 / 1000 = 1693 / 1000 by norm_num]
    field_simp [hlog2.ne']
  have hpow1_lo : 3 * Real.log 2 < 13 * Real.log (2000 / 1693) := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num)
      (by norm_num : (2 : ℝ) ^ 3 < (2000 / 1693) ^ 13)
  have hpow1_hi : 4 * Real.log (2000 / 1693) < Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num)
      (by norm_num : (2000 / 1693 : ℝ) ^ 4 < 2)
  have hpow2_lo : 8 * Real.log 2 < 11 * Real.log (1693 / 1000) := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num)
      (by norm_num : (2 : ℝ) ^ 8 < (1693 / 1000) ^ 11)
  have hpow2_hi : 22 * Real.log (1693 / 1000) < 17 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num)
      (by norm_num : (1693 / 1000 : ℝ) ^ 22 < 2 ^ 17)
  refine ⟨hsumf, hlamf, hfLamf, ?_, ?_, ?_, ?_⟩
  · rw [hT1f, lt_div_iff₀ hlog2]; linarith [hpow1_lo]
  · rw [hT1f, div_lt_iff₀ hlog2]; linarith [hpow1_hi]
  · rw [hT2f, lt_div_iff₀ hlog2]; linarith [hpow2_lo]
  · rw [hT2f, div_lt_iff₀ hlog2]; exact hpow2_hi

end Papers.arxiv_2603_06751
