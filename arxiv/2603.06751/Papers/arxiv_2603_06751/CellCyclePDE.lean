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

public import Papers.arxiv_2603_06751.DelayedGamma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Age-Structured Cell Cycle PDE and Balanced Exponential Growth

Formalizes the three-compartment age-structured cell-cycle PDE system (`G₁`, `S`, `G₂`, plus
quiescent compartment `Q`) with delayed-gamma phase-transition hazards, its balanced exponential
growth (BEG) reduction, uniqueness of the positive exponential growth rate `λ`, and the
identifiable parameter groupings under BEG proportions.

## Main declarations

* `totalPopulation`, `IsCellCyclePDESolution`: total cell count `P(t)` and the PDE/boundary
  system (eqs. (1)-(8)).
* `quiescenceRateFn`, `phaseLaplaceFactor`, `g1LaplaceFactor`, `charRHS`: BEG quiescence rate
  `f(λ)`, phase Laplace factors, `F(λ)`, and characteristic equation RHS (eqs. (16)-(18)).
* `begG₁Prop`, `begSProp`, `begG₂Prop`, `begQProp`: analytical BEG phase proportions
  (eqs. (12)-(15)), with positivity, `(0, 1)` bounds, and unit sum (`begProps_pos`,
  `begProps_mem_Ioo_zero_one`, `begProps_sum_eq_one`).
* `begG₁Profile`, `begSProfile`, `begG₂Profile`, `begQProfile`: explicit BEG age profiles.
* `isCellCyclePDESolution_begProfile`, `separable_beg_derivation`: verification and uniqueness
  derivation of the BEG separable solution, plus differentiability at `a = T i` for `1 < α i`.
* `existsUnique_pos_charRoot`, `exists_nontrivial_cellCyclePDESolution`: existence and uniqueness
  of the positive growth rate `λ` and non-vacuity of `IsCellCyclePDESolution`.
* `quiescenceRateFn_eq_of_begProps`, `g1LaplaceFactor_eq_of_begProps`,
  `phaseLaplaceFactor_two_eq_of_begProps`, `phaseLaplaceFactor_three_eq_of_begProps`,
  `identifiableGroupings_mem_Ioo_half_one`: identifiable groupings (eqs. (21)-(24)).

## Source correspondence

* `article_text.tex` (`arXiv:2603.06751v1`):
  - Section 2, eqs. `\eqref{X_pde}`–`\eqref{progress_bc2}` (age-structured PDE system).
  - Section 3, eqs. `\eqref{X_prop}`–`\eqref{BEG_char}` (BEG derivation and proportions).
  - Section 4, eq. `\eqref{f_alt_def}`, and Section 4.1, eqs. `\eqref{eta_1}`–`\eqref{eta_3}`
    (identifiable parameter groupings).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_06751

/-! ### Age-structured PDE system -/

/-- Total cell population `P(t)` at time `t` (eq. (5)). -/
def totalPopulation (G₁ S G₂ Q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in Ioi 0, G₁ a t + Q a t) + (∫ b in Ioi 0, S b t) + ∫ c in Ioi 0, G₂ c t

/-- Definitional unfolding of `totalPopulation`. -/
theorem totalPopulation_def (G₁ S G₂ Q : ℝ → ℝ → ℝ) (t : ℝ) :
    totalPopulation G₁ S G₂ Q t =
      (∫ a in Ioi 0, G₁ a t + Q a t) + (∫ b in Ioi 0, S b t) + ∫ c in Ioi 0, G₂ c t := by
  unfold totalPopulation; rfl

/-- Predicate expressing that `(G₁, S, G₂, Q)` solves the age-structured cell-cycle PDE system
(eqs. (1)-(4)) with boundary conditions (eqs. (6)-(8)) and delayed-gamma hazards. -/
def IsCellCyclePDESolution (α β T : Fin 3 → ℝ) (β₄ β₅ : ℝ) (G₁ S G₂ Q : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    IntegrableOn (fun a ↦ G₁ a t) (Ioi 0) ∧ IntegrableOn (fun a ↦ Q a t) (Ioi 0) ∧
    IntegrableOn (fun b ↦ S b t) (Ioi 0) ∧ IntegrableOn (fun c ↦ G₂ c t) (Ioi 0) ∧
    IntegrableOn (fun a ↦ delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t) (Ioi 0) ∧
    IntegrableOn (fun b ↦ delayedGammaHazard (α 1) (β 1) (T 1) b * S b t) (Ioi 0) ∧
    IntegrableOn (fun c ↦ delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t) (Ioi 0) ∧
    (∀ a : ℝ, 0 < a → a ≠ T 0 → ∃ dG₁t dG₁a, HasDerivAt (fun τ ↦ G₁ a τ) dG₁t t ∧
      HasDerivAt (fun ξ ↦ G₁ ξ t) dG₁a a ∧ dG₁t + dG₁a =
        -delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t + β₄ * Q a t - β₅ * G₁ a t) ∧
    (∀ b : ℝ, 0 < b → b ≠ T 1 → ∃ dSt dSb, HasDerivAt (fun τ ↦ S b τ) dSt t ∧
      HasDerivAt (fun ξ ↦ S ξ t) dSb b ∧
      dSt + dSb = -delayedGammaHazard (α 1) (β 1) (T 1) b * S b t) ∧
    (∀ c : ℝ, 0 < c → c ≠ T 2 → ∃ dG₂t dG₂c, HasDerivAt (fun τ ↦ G₂ c τ) dG₂t t ∧
      HasDerivAt (fun ξ ↦ G₂ ξ t) dG₂c c ∧
      dG₂t + dG₂c = -delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t) ∧
    (∀ a : ℝ, 0 < a → HasDerivAt (fun τ ↦ Q a τ) (-β₄ * Q a t + β₅ * G₁ a t) t) ∧
    G₁ 0 t = 2 * ∫ c in Ioi 0, delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t ∧
    S 0 t = ∫ a in Ioi 0, delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t ∧
    G₂ 0 t = ∫ b in Ioi 0, delayedGammaHazard (α 1) (β 1) (T 1) b * S b t

/-- Definitional unfolding of `IsCellCyclePDESolution`. -/
theorem IsCellCyclePDESolution_def (α β T : Fin 3 → ℝ) (β₄ β₅ : ℝ) (G₁ S G₂ Q : ℝ → ℝ → ℝ) :
    IsCellCyclePDESolution α β T β₄ β₅ G₁ S G₂ Q = (∀ t : ℝ,
      IntegrableOn (fun a ↦ G₁ a t) (Ioi 0) ∧ IntegrableOn (fun a ↦ Q a t) (Ioi 0) ∧
      IntegrableOn (fun b ↦ S b t) (Ioi 0) ∧ IntegrableOn (fun c ↦ G₂ c t) (Ioi 0) ∧
      IntegrableOn (fun a ↦ delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t) (Ioi 0) ∧
      IntegrableOn (fun b ↦ delayedGammaHazard (α 1) (β 1) (T 1) b * S b t) (Ioi 0) ∧
      IntegrableOn (fun c ↦ delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t) (Ioi 0) ∧
      (∀ a : ℝ, 0 < a → a ≠ T 0 → ∃ dG₁t dG₁a, HasDerivAt (fun τ ↦ G₁ a τ) dG₁t t ∧
        HasDerivAt (fun ξ ↦ G₁ ξ t) dG₁a a ∧ dG₁t + dG₁a =
          -delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t + β₄ * Q a t - β₅ * G₁ a t) ∧
      (∀ b : ℝ, 0 < b → b ≠ T 1 → ∃ dSt dSb, HasDerivAt (fun τ ↦ S b τ) dSt t ∧
        HasDerivAt (fun ξ ↦ S ξ t) dSb b ∧
        dSt + dSb = -delayedGammaHazard (α 1) (β 1) (T 1) b * S b t) ∧
      (∀ c : ℝ, 0 < c → c ≠ T 2 → ∃ dG₂t dG₂c, HasDerivAt (fun τ ↦ G₂ c τ) dG₂t t ∧
        HasDerivAt (fun ξ ↦ G₂ ξ t) dG₂c c ∧
        dG₂t + dG₂c = -delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t) ∧
      (∀ a : ℝ, 0 < a → HasDerivAt (fun τ ↦ Q a τ) (-β₄ * Q a t + β₅ * G₁ a t) t) ∧
      G₁ 0 t = 2 * ∫ c in Ioi 0, delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t ∧
      S 0 t = ∫ a in Ioi 0, delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t ∧
      G₂ 0 t = ∫ b in Ioi 0, delayedGammaHazard (α 1) (β 1) (T 1) b * S b t) := by
  unfold IsCellCyclePDESolution; rfl

/-! ### BEG factors, characteristic equation, and phase proportions -/

/-- Effective quiescence exit rate `f(λ) = λ * β₅ / (λ + β₄)` (eq. (16)). -/
def quiescenceRateFn (β₄ β₅ lam : ℝ) : ℝ := lam * β₅ / (lam + β₄)

/-- Definitional unfolding of `quiescenceRateFn`. -/
theorem quiescenceRateFn_def (β₄ β₅ lam : ℝ) :
    quiescenceRateFn β₄ β₅ lam = lam * β₅ / (lam + β₄) := by
  unfold quiescenceRateFn; rfl

/-- Laplace factor `(β / (β + L)) ^ α * exp (-L * T)` of a delayed-gamma phase. -/
def phaseLaplaceFactor (α β T L : ℝ) : ℝ := (β / (β + L)) ^ α * Real.exp (-L * T)

/-- Definitional unfolding of `phaseLaplaceFactor`. -/
theorem phaseLaplaceFactor_def (α β T L : ℝ) :
    phaseLaplaceFactor α β T L = (β / (β + L)) ^ α * Real.exp (-L * T) := by
  unfold phaseLaplaceFactor; rfl

/-- `G₁` Laplace factor `F(λ)` accounting for quiescence transitions (eq. (17)). -/
def g1LaplaceFactor (α₁ β₁ T₁ β₄ β₅ lam : ℝ) : ℝ :=
  Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * T₁) *
    (1 + (lam + quiescenceRateFn β₄ β₅ lam) / β₁) ^ (-α₁)

/-- Definitional unfolding of `g1LaplaceFactor`. -/
theorem g1LaplaceFactor_def (α₁ β₁ T₁ β₄ β₅ lam : ℝ) :
    g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam =
      Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * T₁) *
        (1 + (lam + quiescenceRateFn β₄ β₅ lam) / β₁) ^ (-α₁) := by
  unfold g1LaplaceFactor; rfl

/-- Rewriting `g1LaplaceFactor` in terms of `phaseLaplaceFactor`. -/
theorem g1LaplaceFactor_eq_phaseLaplaceFactor (α₁ β₁ T₁ β₄ β₅ lam : ℝ) (hβ₁ : 0 < β₁)
    (hL : -β₁ < lam + quiescenceRateFn β₄ β₅ lam) :
    g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam =
      phaseLaplaceFactor α₁ β₁ T₁ (lam + quiescenceRateFn β₄ β₅ lam) := by
  have hpos : 0 < β₁ + (lam + quiescenceRateFn β₄ β₅ lam) := by linarith
  have h1pos : 0 < 1 + (lam + quiescenceRateFn β₄ β₅ lam) / β₁ := by
    rw [show 1 + (lam + quiescenceRateFn β₄ β₅ lam) / β₁ =
      (β₁ + (lam + quiescenceRateFn β₄ β₅ lam)) / β₁ by field_simp [hβ₁.ne']]
    exact div_pos hpos hβ₁
  have hinv : (1 + (lam + quiescenceRateFn β₄ β₅ lam) / β₁)⁻¹ =
      β₁ / (β₁ + (lam + quiescenceRateFn β₄ β₅ lam)) := by field_simp [hβ₁.ne', hpos.ne']
  rw [g1LaplaceFactor_def, phaseLaplaceFactor_def, mul_comm, Real.rpow_neg h1pos.le,
    ← Real.inv_rpow h1pos.le, hinv]

/-- Right-hand side of the BEG characteristic equation (eq. (18)). -/
def charRHS (α β T : Fin 3 → ℝ) (β₄ β₅ lam : ℝ) : ℝ :=
  2 * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
    phaseLaplaceFactor (α 1) (β 1) (T 1) lam * phaseLaplaceFactor (α 2) (β 2) (T 2) lam

/-- Definitional unfolding of `charRHS`. -/
theorem charRHS_def (α β T : Fin 3 → ℝ) (β₄ β₅ lam : ℝ) :
    charRHS α β T β₄ β₅ lam =
      2 * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
        phaseLaplaceFactor (α 1) (β 1) (T 1) lam * phaseLaplaceFactor (α 2) (β 2) (T 2) lam := by
  unfold charRHS; rfl

/-- Analytical BEG proportion in `G₁` phase (eq. (12)). -/
def begG₁Prop (α₁ β₁ T₁ β₄ β₅ lam : ℝ) : ℝ :=
  2 * lam / (lam + quiescenceRateFn β₄ β₅ lam) * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam)

/-- Definitional unfolding of `begG₁Prop`. -/
theorem begG₁Prop_def (α₁ β₁ T₁ β₄ β₅ lam : ℝ) :
    begG₁Prop α₁ β₁ T₁ β₄ β₅ lam =
      2 * lam / (lam + quiescenceRateFn β₄ β₅ lam) * (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) := by
  unfold begG₁Prop; rfl

/-- Analytical BEG proportion in `S` phase (eq. (13)). -/
def begSProp (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) : ℝ :=
  2 * (1 - (β₂ / (β₂ + lam)) ^ α₂ * Real.exp (-lam * T₂)) * g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam

/-- Definitional unfolding of `begSProp`. -/
theorem begSProp_def (α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam : ℝ) :
    begSProp α₁ β₁ T₁ α₂ β₂ T₂ β₄ β₅ lam =
      2 * (1 - (β₂ / (β₂ + lam)) ^ α₂ * Real.exp (-lam * T₂)) *
        g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam := by
  unfold begSProp; rfl

/-- Analytical BEG proportion in `G₂` phase (eq. (14)). -/
def begG₂Prop (α₃ β₃ T₃ lam : ℝ) : ℝ := (β₃ / (β₃ + lam)) ^ (-α₃) * Real.exp (lam * T₃) - 1

/-- Definitional unfolding of `begG₂Prop`. -/
theorem begG₂Prop_def (α₃ β₃ T₃ lam : ℝ) :
    begG₂Prop α₃ β₃ T₃ lam = (β₃ / (β₃ + lam)) ^ (-α₃) * Real.exp (lam * T₃) - 1 := by
  unfold begG₂Prop; rfl

/-- Analytical BEG proportion in quiescent `Q` phase (eq. (15)). -/
def begQProp (α₁ β₁ T₁ β₄ β₅ lam : ℝ) : ℝ :=
  2 * quiescenceRateFn β₄ β₅ lam / (lam + quiescenceRateFn β₄ β₅ lam) *
    (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam)

/-- Definitional unfolding of `begQProp`. -/
theorem begQProp_def (α₁ β₁ T₁ β₄ β₅ lam : ℝ) :
    begQProp α₁ β₁ T₁ β₄ β₅ lam =
      2 * quiescenceRateFn β₄ β₅ lam / (lam + quiescenceRateFn β₄ β₅ lam) *
        (1 - g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam) := by
  unfold begQProp; rfl

private lemma quiescenceRateFn_nonneg {β₄ β₅ lam : ℝ} (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅)
    (hlam : 0 ≤ lam) : 0 ≤ quiescenceRateFn β₄ β₅ lam := by
  rw [quiescenceRateFn_def]; exact div_nonneg (mul_nonneg hlam hβ₅) (by linarith)

private lemma phaseLaplaceFactor_zero (α : ℝ) {β : ℝ} (T : ℝ) (hβ : 0 < β) :
    phaseLaplaceFactor α β T 0 = 1 := by
  rw [phaseLaplaceFactor_def, add_zero, div_self hβ.ne', Real.one_rpow, neg_zero, zero_mul,
    Real.exp_zero, mul_one]

private lemma phaseLaplaceFactor_pos (α : ℝ) {β : ℝ} (T L : ℝ) (hβ : 0 < β) (hL : -β < L) :
    0 < phaseLaplaceFactor α β T L := by
  rw [phaseLaplaceFactor_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hβ (by linarith)) α) (Real.exp_pos _)

private lemma phaseLaplaceFactor_lt_one {α β T L : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T)
    (hL : 0 < L) : phaseLaplaceFactor α β T L < 1 := by
  rw [phaseLaplaceFactor_def]
  have hrp := Real.rpow_lt_one (div_pos hβ (by linarith)).le
    ((div_lt_one (add_pos hβ hL)).2 (by linarith)) hα
  exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos (div_pos hβ (add_pos hβ hL)) α).le
    (Real.exp_le_one_iff.2 (by nlinarith))).trans_lt hrp

private lemma begG₂Prop_eq_inv_sub_one (α₃ : ℝ) {β₃ : ℝ} (T₃ lam : ℝ) (hβ₃ : 0 < β₃)
    (hlam : -β₃ < lam) : begG₂Prop α₃ β₃ T₃ lam = (phaseLaplaceFactor α₃ β₃ T₃ lam)⁻¹ - 1 := by
  rw [begG₂Prop_def, phaseLaplaceFactor_def, Real.rpow_neg (div_pos hβ₃ (by linarith)).le,
    mul_inv, ← Real.exp_neg, neg_mul, neg_neg]

/-- Positivity of the analytical BEG phase proportions (`0 ≤ begQProp`, with strict positivity of
`begQProp` when `0 < β₅`). -/
theorem begProps_pos {α β T : Fin 3 → ℝ} {β₄ β₅ lam : ℝ} (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) :
    0 < begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam ∧
    0 < begSProp (α 0) (β 0) (T 0) (α 1) (β 1) (T 1) β₄ β₅ lam ∧
    0 < begG₂Prop (α 2) (β 2) (T 2) lam ∧
    0 ≤ begQProp (α 0) (β 0) (T 0) β₄ β₅ lam := by
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hL : 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith
  have hF_eq := g1LaplaceFactor_eq_phaseLaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam (hβ 0)
    (by linarith [hβ 0])
  have hF_pos : 0 < g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam := by
    rw [hF_eq]; exact phaseLaplaceFactor_pos (α 0) (T 0) _ (hβ 0) (by linarith [hβ 0])
  have hF_lt : g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam < 1 := by
    rw [hF_eq]; exact phaseLaplaceFactor_lt_one (hα 0) (hβ 0) (hT 0) hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [begG₁Prop_def]; exact mul_pos (div_pos (by linarith) hL) (sub_pos.2 hF_lt)
  · rw [begSProp_def, ← phaseLaplaceFactor_def]
    exact mul_pos (mul_pos zero_lt_two (sub_pos.2 (phaseLaplaceFactor_lt_one (hα 1) (hβ 1)
      (hT 1) hlam))) hF_pos
  · rw [begG₂Prop_eq_inv_sub_one (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2]), sub_pos]
    exact (one_lt_inv₀ (phaseLaplaceFactor_pos (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2]))).2
      (phaseLaplaceFactor_lt_one (hα 2) (hβ 2) (hT 2) hlam)
  · rw [begQProp_def]; exact mul_nonneg (div_nonneg (by linarith) hL.le) (sub_pos.2 hF_lt).le

/-- The analytical BEG phase proportions sum to `1` whenever `charRHS = 1`. -/
theorem begProps_sum_eq_one {α β T : Fin 3 → ℝ} {β₄ β₅ lam : ℝ} (hβ : ∀ i, 0 < β i)
    (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) (hchar : charRHS α β T β₄ β₅ lam = 1) :
    begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam +
      begSProp (α 0) (β 0) (T 0) (α 1) (β 1) (T 1) β₄ β₅ lam +
      begG₂Prop (α 2) (β 2) (T 2) lam + begQProp (α 0) (β 0) (T 0) β₄ β₅ lam = 1 := by
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hL : lam + quiescenceRateFn β₄ β₅ lam ≠ 0 := by linarith
  rw [begG₁Prop_def, begSProp_def, ← phaseLaplaceFactor_def,
    begG₂Prop_eq_inv_sub_one (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2]), begQProp_def]
  rw [charRHS_def] at hchar
  have hprod := eq_inv_of_mul_eq_one_left hchar
  have hGQ : 2 * lam / (lam + quiescenceRateFn β₄ β₅ lam) *
        (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) +
      2 * quiescenceRateFn β₄ β₅ lam / (lam + quiescenceRateFn β₄ β₅ lam) *
        (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) =
      2 * (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) := by field_simp [hL]
  linarith [hGQ, hprod]

/-- Under `charRHS = 1`, each analytical BEG phase proportion lies in `[0, 1)` (strictly in
`(0, 1)` for `G₁`, `S`, and `G₂`, and `[0, 1)` for `Q`, `article_text.tex` Section 4.3.1). -/
theorem begProps_mem_Ioo_zero_one {α β T : Fin 3 → ℝ} {β₄ β₅ lam : ℝ} (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam)
    (hchar : charRHS α β T β₄ β₅ lam = 1) :
    begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam ∈ Ioo 0 1 ∧
      begSProp (α 0) (β 0) (T 0) (α 1) (β 1) (T 1) β₄ β₅ lam ∈ Ioo 0 1 ∧
      begG₂Prop (α 2) (β 2) (T 2) lam ∈ Ioo 0 1 ∧
      begQProp (α 0) (β 0) (T 0) β₄ β₅ lam ∈ Ico 0 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := begProps_pos hα hβ hT hβ₄ hβ₅ hlam
  have hsum := begProps_sum_eq_one hβ hβ₄ hβ₅ hlam hchar
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩

/-! ### BEG separable profiles, PDE verification, and derivation -/

/-- Explicit BEG age profile `G̃₁(a)` determined by initial density `C = G̃₁(0)`. -/
def begG₁Profile (α β T : Fin 3 → ℝ) (β₄ β₅ lam C a : ℝ) : ℝ :=
  C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * a) *
    survivalFun (delayedGammaMeasure (α 0) (β 0) (T 0)) a

/-- Definitional unfolding of `begG₁Profile`. -/
theorem begG₁Profile_def (α β T : Fin 3 → ℝ) (β₄ β₅ lam C a : ℝ) :
    begG₁Profile α β T β₄ β₅ lam C a =
      C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * a) *
        survivalFun (delayedGammaMeasure (α 0) (β 0) (T 0)) a := by
  unfold begG₁Profile; rfl

/-- Explicit BEG age profile `S̃(b)` determined by `C = G̃₁(0)`. -/
def begSProfile (α β T : Fin 3 → ℝ) (β₄ β₅ lam C b : ℝ) : ℝ :=
  C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam * Real.exp (-lam * b) *
    survivalFun (delayedGammaMeasure (α 1) (β 1) (T 1)) b

/-- Definitional unfolding of `begSProfile`. -/
theorem begSProfile_def (α β T : Fin 3 → ℝ) (β₄ β₅ lam C b : ℝ) :
    begSProfile α β T β₄ β₅ lam C b =
      C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam * Real.exp (-lam * b) *
        survivalFun (delayedGammaMeasure (α 1) (β 1) (T 1)) b := by
  unfold begSProfile; rfl

/-- Explicit BEG age profile `G̃₂(c)` determined by `C = G̃₁(0)`. -/
def begG₂Profile (α β T : Fin 3 → ℝ) (β₄ β₅ lam C c : ℝ) : ℝ :=
  C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
    phaseLaplaceFactor (α 1) (β 1) (T 1) lam * Real.exp (-lam * c) *
    survivalFun (delayedGammaMeasure (α 2) (β 2) (T 2)) c

/-- Definitional unfolding of `begG₂Profile`. -/
theorem begG₂Profile_def (α β T : Fin 3 → ℝ) (β₄ β₅ lam C c : ℝ) :
    begG₂Profile α β T β₄ β₅ lam C c =
      C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
        phaseLaplaceFactor (α 1) (β 1) (T 1) lam * Real.exp (-lam * c) *
        survivalFun (delayedGammaMeasure (α 2) (β 2) (T 2)) c := by
  unfold begG₂Profile; rfl

/-- Explicit BEG age profile `Q̃(a)` determined by `C = G̃₁(0)`. -/
def begQProfile (α β T : Fin 3 → ℝ) (β₄ β₅ lam C a : ℝ) : ℝ :=
  (β₅ / (lam + β₄)) * begG₁Profile α β T β₄ β₅ lam C a

/-- Definitional unfolding of `begQProfile`. -/
theorem begQProfile_def (α β T : Fin 3 → ℝ) (β₄ β₅ lam C a : ℝ) :
    begQProfile α β T β₄ β₅ lam C a = (β₅ / (lam + β₄)) * begG₁Profile α β T β₄ β₅ lam C a := by
  unfold begQProfile; rfl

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
  have hexp : HasDerivAt (fun x ↦ K * Real.exp (-L * x)) (K * (-L * Real.exp (-L * a))) a :=
    ((((hasDerivAt_id' a).const_mul (-L)).exp).const_mul K).congr_deriv (by ring)
  exact (hexp.mul hS).congr_deriv (by ring)

private lemma phase_exp_integrals {α β T L : ℝ} (K : ℝ) (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T)
    (hL : 0 < L) :
    IntegrableOn (fun a ↦ K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a) (Ioi 0) ∧
    IntegrableOn (fun a ↦ delayedGammaHazard α β T a * (K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a)) (Ioi 0) ∧
    ∫ a in Ioi 0, K * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a =
      K * (1 - phaseLaplaceFactor α β T L) / L ∧
    ∫ a in Ioi 0, delayedGammaHazard α β T a *
      (K * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a) =
      K * phaseLaplaceFactor α β T L := by
  obtain ⟨hSi, hSv⟩ := integral_exp_neg_mul_survivalFun_delayedGammaMeasure hα hβ hT hL
  obtain ⟨hHi, hHv⟩ := integral_hazard_mul_exp_neg_mul_survivalFun_delayedGammaMeasure hα hβ hT hL
  have h1eq : (fun a ↦ K * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a) =
      fun a ↦ K * (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a) := by
    ext a; ring
  have h2eq : (fun a ↦ delayedGammaHazard α β T a * (K * Real.exp (-L * a) *
      survivalFun (delayedGammaMeasure α β T) a)) = fun a ↦ K * (delayedGammaHazard α β T a *
      (Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a)) := by ext a; ring
  refine ⟨h1eq ▸ hSi.const_mul K, h2eq ▸ hHi.const_mul K, ?_, ?_⟩
  · rw [h1eq, integral_const_mul, hSv, phaseLaplaceFactor_def]; ring
  · rw [h2eq, integral_const_mul, hHv, phaseLaplaceFactor_def]; ring

private lemma begProfile_tot_and_props {α β T : Fin 3 → ℝ} {β₄ β₅ lam C : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i) (hβ₄ : 0 < β₄)
    (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) (hchar : charRHS α β T β₄ β₅ lam = 1) :
    (∫ a in Ioi 0, begG₁Profile α β T β₄ β₅ lam C a + begQProfile α β T β₄ β₅ lam C a) +
      (∫ b in Ioi 0, begSProfile α β T β₄ β₅ lam C b) +
      (∫ c in Ioi 0, begG₂Profile α β T β₄ β₅ lam C c) = C / (2 * lam) ∧
    (C ≠ 0 →
      (∫ a in Ioi 0, begG₁Profile α β T β₄ β₅ lam C a) / (C / (2 * lam)) =
        begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam ∧
      (∫ b in Ioi 0, begSProfile α β T β₄ β₅ lam C b) / (C / (2 * lam)) =
        begSProp (α 0) (β 0) (T 0) (α 1) (β 1) (T 1) β₄ β₅ lam ∧
      (∫ c in Ioi 0, begG₂Profile α β T β₄ β₅ lam C c) / (C / (2 * lam)) =
        begG₂Prop (α 2) (β 2) (T 2) lam ∧
      (∫ a in Ioi 0, begQProfile α β T β₄ β₅ lam C a) / (C / (2 * lam)) =
        begQProp (α 0) (β 0) (T 0) β₄ β₅ lam) := by
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hL₁ : 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith
  have hF := g1LaplaceFactor_eq_phaseLaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam (hβ 0)
    (by linarith [hβ 0])
  obtain ⟨h1i, _, h1v, _⟩ := phase_exp_integrals C (hα 0) (hβ 0) (hT 0) hL₁
  obtain ⟨_, _, h2v, _⟩ := phase_exp_integrals (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam)
    (hα 1) (hβ 1) (hT 1) hlam
  obtain ⟨_, _, h3v, _⟩ := phase_exp_integrals (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
    phaseLaplaceFactor (α 1) (β 1) (T 1) lam) (hα 2) (hβ 2) (hT 2) hlam
  have hG₁_eq := funext (begG₁Profile_def α β T β₄ β₅ lam C)
  have hQ_eq := funext (begQProfile_def α β T β₄ β₅ lam C)
  have hG₁i : IntegrableOn (begG₁Profile α β T β₄ β₅ lam C) (Ioi 0) := hG₁_eq ▸ h1i
  have hQi : IntegrableOn (begQProfile α β T β₄ β₅ lam C) (Ioi 0) := hQ_eq ▸ hG₁i.const_mul _
  have hG₁v : ∫ a in Ioi 0, begG₁Profile α β T β₄ β₅ lam C a = C * (1 - g1LaplaceFactor
      (α 0) (β 0) (T 0) β₄ β₅ lam) / (lam + quiescenceRateFn β₄ β₅ lam) := by rw [hG₁_eq, h1v, hF]
  have hQv : ∫ a in Ioi 0, begQProfile α β T β₄ β₅ lam C a =
      C * (quiescenceRateFn β₄ β₅ lam / lam) * (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) /
        (lam + quiescenceRateFn β₄ β₅ lam) := by
    rw [hQ_eq, integral_const_mul, hG₁v, quiescenceRateFn_def]
    field_simp [hlam.ne', (by linarith : lam + β₄ ≠ 0), hL₁.ne']
  have hSv : ∫ b in Ioi 0, begSProfile α β T β₄ β₅ lam C b = C * g1LaplaceFactor (α 0) (β 0)
      (T 0) β₄ β₅ lam * (1 - phaseLaplaceFactor (α 1) (β 1) (T 1) lam) / lam := by
    rw [funext (begSProfile_def α β T β₄ β₅ lam C), h2v]
  have hG₂v : ∫ c in Ioi 0, begG₂Profile α β T β₄ β₅ lam C c = C * g1LaplaceFactor (α 0) (β 0)
      (T 0) β₄ β₅ lam * phaseLaplaceFactor (α 1) (β 1) (T 1) lam *
      (1 - phaseLaplaceFactor (α 2) (β 2) (T 2) lam) / lam := by
    rw [funext (begG₂Profile_def α β T β₄ β₅ lam C), h3v]
  rw [charRHS_def] at hchar
  have hhalf : g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
      phaseLaplaceFactor (α 1) (β 1) (T 1) lam * phaseLaplaceFactor (α 2) (β 2) (T 2) lam =
      1 / 2 := by linear_combination hchar / 2
  have hΦ₃ := phaseLaplaceFactor_pos (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2])
  refine ⟨?_, fun hC ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [integral_add hG₁i hQi, hG₁v, hQv, hSv, hG₂v]
    have hGQ : C * (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) /
          (lam + quiescenceRateFn β₄ β₅ lam) + C * (quiescenceRateFn β₄ β₅ lam / lam) *
          (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) /
          (lam + quiescenceRateFn β₄ β₅ lam) =
        C * (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) / lam := by
      field_simp [hlam.ne', hL₁.ne']
    rw [hGQ]
    have htele : C * (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) / lam +
        C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
          (1 - phaseLaplaceFactor (α 1) (β 1) (T 1) lam) / lam +
        C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
          phaseLaplaceFactor (α 1) (β 1) (T 1) lam *
          (1 - phaseLaplaceFactor (α 2) (β 2) (T 2) lam) / lam =
        C * (1 - g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
          phaseLaplaceFactor (α 1) (β 1) (T 1) lam *
          phaseLaplaceFactor (α 2) (β 2) (T 2) lam) / lam := by ring
    rw [htele, hhalf]; ring
  · rw [hG₁v, begG₁Prop_def]; field_simp [hC, hlam.ne', hL₁.ne']
  · rw [hSv, begSProp_def, ← phaseLaplaceFactor_def]; field_simp [hC, hlam.ne']
  · rw [hG₂v, begG₂Prop_eq_inv_sub_one (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2])]
    field_simp [hC, hlam.ne', hΦ₃.ne']; nlinarith [hchar]
  · rw [hQv, begQProp_def]; field_simp [hC, hlam.ne', hL₁.ne']

/-- The BEG separable ansatz constructed from `beg*Profile` solves `IsCellCyclePDESolution`
whenever `charRHS = 1`, has total population `(C / (2 * λ)) * exp (λ * t)`, and matches the
analytical BEG phase proportions at every time `t`. -/
theorem isCellCyclePDESolution_begProfile {α β T : Fin 3 → ℝ} {β₄ β₅ lam C : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i)
    (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) (hC : 0 < C)
    (hchar : charRHS α β T β₄ β₅ lam = 1) :
    let G₁ := fun a t ↦ begG₁Profile α β T β₄ β₅ lam C a * Real.exp (lam * t)
    let S := fun b t ↦ begSProfile α β T β₄ β₅ lam C b * Real.exp (lam * t)
    let G₂ := fun c t ↦ begG₂Profile α β T β₄ β₅ lam C c * Real.exp (lam * t)
    let Q := fun a t ↦ begQProfile α β T β₄ β₅ lam C a * Real.exp (lam * t)
    IsCellCyclePDESolution α β T β₄ β₅ G₁ S G₂ Q ∧
      (∀ t : ℝ, totalPopulation G₁ S G₂ Q t = (C / (2 * lam)) * Real.exp (lam * t)) ∧
      (∀ t : ℝ,
        (∫ a in Ioi 0, G₁ a t) / totalPopulation G₁ S G₂ Q t =
          begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam ∧
        (∫ b in Ioi 0, S b t) / totalPopulation G₁ S G₂ Q t =
          begSProp (α 0) (β 0) (T 0) (α 1) (β 1) (T 1) β₄ β₅ lam ∧
        (∫ c in Ioi 0, G₂ c t) / totalPopulation G₁ S G₂ Q t =
          begG₂Prop (α 2) (β 2) (T 2) lam ∧
        (∫ a in Ioi 0, Q a t) / totalPopulation G₁ S G₂ Q t =
          begQProp (α 0) (β 0) (T 0) β₄ β₅ lam) := by
  intro G₁ S G₂ Q
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hL₁ : 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith
  have hF := g1LaplaceFactor_eq_phaseLaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam (hβ 0)
    (by linarith [hβ 0])
  obtain ⟨h1i, hH1i, _, hH1v⟩ := phase_exp_integrals C (hα 0) (hβ 0) (hT 0) hL₁
  obtain ⟨h2i, hH2i, _, hH2v⟩ := phase_exp_integrals (C *
    g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) (hα 1) (hβ 1) (hT 1) hlam
  obtain ⟨h3i, hH3i, _, hH3v⟩ := phase_exp_integrals (C *
    g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam * phaseLaplaceFactor (α 1) (β 1) (T 1) lam)
    (hα 2) (hβ 2) (hT 2) hlam
  have hG₁_eq := funext (begG₁Profile_def α β T β₄ β₅ lam C)
  have hS_eq := funext (begSProfile_def α β T β₄ β₅ lam C)
  have hG₂_eq := funext (begG₂Profile_def α β T β₄ β₅ lam C)
  have hQ_eq := funext (begQProfile_def α β T β₄ β₅ lam C)
  obtain ⟨hP0, hPprops⟩ := begProfile_tot_and_props (C := C) hα hβ hT hβ₄ hβ₅ hlam hchar
  obtain ⟨hpG₁, hpS, hpG₂, hpQ⟩ := hPprops hC.ne'
  have hS0 : ∀ i, survivalFun (delayedGammaMeasure (α i) (β i) (T i)) 0 = 1 :=
    fun i ↦ survivalFun_delayedGammaMeasure_of_le (hα i) (hβ i) (hT i)
  have hsol : IsCellCyclePDESolution α β T β₄ β₅ G₁ S G₂ Q := fun t ↦ by
    have hexp_t : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (lam * Real.exp (lam * t)) t :=
      (((hasDerivAt_id' t).const_mul lam).exp).congr_deriv (by ring)
    have h1_fn : (fun a ↦ delayedGammaHazard (α 0) (β 0) (T 0) a * G₁ a t) = fun a ↦
        (delayedGammaHazard (α 0) (β 0) (T 0) a * (C * Real.exp (-(lam +
          quiescenceRateFn β₄ β₅ lam) * a) * survivalFun (delayedGammaMeasure (α 0) (β 0) (T 0))
          a)) * Real.exp (lam * t) := by ext a; dsimp only [G₁]; rw [begG₁Profile_def]; ring
    have h2_fn : (fun b ↦ delayedGammaHazard (α 1) (β 1) (T 1) b * S b t) = fun b ↦
        (delayedGammaHazard (α 1) (β 1) (T 1) b * ((C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅
          lam) * Real.exp (-lam * b) * survivalFun (delayedGammaMeasure (α 1) (β 1) (T 1)) b)) *
          Real.exp (lam * t) := by ext b; dsimp only [S]; rw [begSProfile_def]; ring
    have h3_fn : (fun c ↦ delayedGammaHazard (α 2) (β 2) (T 2) c * G₂ c t) = fun c ↦
        (delayedGammaHazard (α 2) (β 2) (T 2) c * ((C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅
          lam * phaseLaplaceFactor (α 1) (β 1) (T 1) lam) * Real.exp (-lam * c) *
          survivalFun (delayedGammaMeasure (α 2) (β 2) (T 2)) c)) * Real.exp (lam * t) := by
      ext c; dsimp only [G₂]; rw [begG₂Profile_def]; ring
    refine ⟨(hG₁_eq ▸ h1i).mul_const _, (hQ_eq ▸ (hG₁_eq ▸ h1i).const_mul _).mul_const _,
      (hS_eq ▸ h2i).mul_const _, (hG₂_eq ▸ h3i).mul_const _, h1_fn ▸ hH1i.mul_const _,
      h2_fn ▸ hH2i.mul_const _, h3_fn ▸ hH3i.mul_const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _ ha
      refine ⟨_, -((lam + quiescenceRateFn β₄ β₅ lam) +
          delayedGammaHazard (α 0) (β 0) (T 0) a) * G₁ a t, hexp_t.const_mul _, ?_, ?_⟩
      · have hd := (hasDerivAt_const_mul_exp_neg_mul_survivalFun C
          (lam + quiescenceRateFn β₄ β₅ lam) a (hα 0) (hβ 0) ha).mul_const (Real.exp (lam * t))
        have hfn : (fun ξ ↦ G₁ ξ t) = fun ξ ↦
            C * Real.exp (-(lam + quiescenceRateFn β₄ β₅ lam) * ξ) *
              survivalFun (delayedGammaMeasure (α 0) (β 0) (T 0)) ξ * Real.exp (lam * t) := by
          ext ξ; dsimp only [G₁]; rw [begG₁Profile_def]
        rw [hfn]; exact hd.congr_deriv (by dsimp only [G₁]; rw [begG₁Profile_def]; ring)
      · dsimp only [G₁, Q]; rw [begQProfile_def, quiescenceRateFn_def]
        field_simp [(by linarith : lam + β₄ ≠ 0)]; ring
    · intro b _ hb
      refine ⟨_, -(lam + delayedGammaHazard (α 1) (β 1) (T 1) b) * S b t,
        hexp_t.const_mul _, ?_, by ring⟩
      have hd := (hasDerivAt_const_mul_exp_neg_mul_survivalFun
        (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) lam b (hα 1) (hβ 1) hb).mul_const
        (Real.exp (lam * t))
      have hfn : (fun ξ ↦ S ξ t) = fun ξ ↦
          C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam * Real.exp (-lam * ξ) *
            survivalFun (delayedGammaMeasure (α 1) (β 1) (T 1)) ξ * Real.exp (lam * t) := by
        ext ξ; dsimp only [S]; rw [begSProfile_def]
      rw [hfn]; exact hd.congr_deriv (by dsimp only [S]; rw [begSProfile_def]; ring)
    · intro c _ hc
      refine ⟨_, -(lam + delayedGammaHazard (α 2) (β 2) (T 2) c) * G₂ c t,
        hexp_t.const_mul _, ?_, by ring⟩
      have hd := (hasDerivAt_const_mul_exp_neg_mul_survivalFun
        (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
          phaseLaplaceFactor (α 1) (β 1) (T 1) lam) lam c (hα 2) (hβ 2) hc).mul_const
        (Real.exp (lam * t))
      have hfn : (fun ξ ↦ G₂ ξ t) = fun ξ ↦
          C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
            phaseLaplaceFactor (α 1) (β 1) (T 1) lam * Real.exp (-lam * ξ) *
            survivalFun (delayedGammaMeasure (α 2) (β 2) (T 2)) ξ * Real.exp (lam * t) := by
        ext ξ; dsimp only [G₂]; rw [begG₂Profile_def]
      rw [hfn]; exact hd.congr_deriv (by dsimp only [G₂]; rw [begG₂Profile_def]; ring)
    · intro a _
      convert hexp_t.const_mul (begQProfile α β T β₄ β₅ lam C a) using 1
      dsimp only [Q, G₁]; rw [begQProfile_def]; field_simp [(by linarith : lam + β₄ ≠ 0)]; ring
    · rw [h3_fn, integral_mul_const, hH3v]
      dsimp only [G₁]; rw [begG₁Profile_def, hS0 0, mul_zero, Real.exp_zero, mul_one]
      rw [charRHS_def] at hchar; linear_combination -C * Real.exp (lam * t) * hchar
    · rw [h1_fn, integral_mul_const, hH1v, ← hF]
      dsimp only [S]; rw [begSProfile_def, hS0 1, mul_zero, Real.exp_zero, mul_one, mul_one]
    · rw [h2_fn, integral_mul_const, hH2v]
      dsimp only [G₂]; rw [begG₂Profile_def, hS0 2, mul_zero, Real.exp_zero, mul_one, mul_one]
  have htot : ∀ t : ℝ, totalPopulation G₁ S G₂ Q t = (C / (2 * lam)) * Real.exp (lam * t) := by
    intro t
    have heq : (fun a ↦ G₁ a t + Q a t) = fun a ↦
        (begG₁Profile α β T β₄ β₅ lam C a + begQProfile α β T β₄ β₅ lam C a) *
          Real.exp (lam * t) := by ext a; dsimp only [G₁, Q]; ring
    rw [totalPopulation_def, heq]; dsimp only [S, G₂]
    simp_rw [integral_mul_const]; rw [← add_mul, ← add_mul, hP0]
  refine ⟨hsol, htot, fun t ↦ ?_⟩
  rw [htot t]; dsimp only [G₁, S, G₂, Q]
  simp_rw [integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  exact ⟨hpG₁, hpS, hpG₂, hpQ⟩

/-- When `1 < α i`, the BEG separable solution also satisfies PDEs (1)-(3) at the delay
boundaries `a = T 0`, `b = T 1`, `c = T 2`. -/
theorem isCellCyclePDESolution_begProfile_at_delay {α β T : Fin 3 → ℝ} {β₄ β₅ lam C t : ℝ}
    (hα : ∀ i, 1 < α i) (hβ : ∀ i, 0 < β i) (hβ₄ : 0 < β₄) (hlam : 0 < lam) :
    let G₁ := fun a τ ↦ begG₁Profile α β T β₄ β₅ lam C a * Real.exp (lam * τ)
    let S := fun b τ ↦ begSProfile α β T β₄ β₅ lam C b * Real.exp (lam * τ)
    let G₂ := fun c τ ↦ begG₂Profile α β T β₄ β₅ lam C c * Real.exp (lam * τ)
    let Q := fun a τ ↦ begQProfile α β T β₄ β₅ lam C a * Real.exp (lam * τ)
    (∃ dG₁t dG₁a, HasDerivAt (fun τ ↦ G₁ (T 0) τ) dG₁t t ∧
      HasDerivAt (fun ξ ↦ G₁ ξ t) dG₁a (T 0) ∧ dG₁t + dG₁a =
        -delayedGammaHazard (α 0) (β 0) (T 0) (T 0) * G₁ (T 0) t +
          β₄ * Q (T 0) t - β₅ * G₁ (T 0) t) ∧
    (∃ dSt dSb, HasDerivAt (fun τ ↦ S (T 1) τ) dSt t ∧
      HasDerivAt (fun ξ ↦ S ξ t) dSb (T 1) ∧
      dSt + dSb = -delayedGammaHazard (α 1) (β 1) (T 1) (T 1) * S (T 1) t) ∧
    (∃ dG₂t dG₂c, HasDerivAt (fun τ ↦ G₂ (T 2) τ) dG₂t t ∧
      HasDerivAt (fun ξ ↦ G₂ ξ t) dG₂c (T 2) ∧
      dG₂t + dG₂c = -delayedGammaHazard (α 2) (β 2) (T 2) (T 2) * G₂ (T 2) t) := by
  intro G₁ S G₂ Q
  have hS_at : ∀ (i : Fin 3) (K L : ℝ), HasDerivAt (fun x ↦ K * Real.exp (-L * x) *
      survivalFun (delayedGammaMeasure (α i) (β i) (T i)) x) (-L * (K * Real.exp (-L * T i) *
      survivalFun (delayedGammaMeasure (α i) (β i) (T i)) (T i))) (T i) := fun i K L ↦ by
    have hexp : HasDerivAt (fun x ↦ K * Real.exp (-L * x)) (K * (-L * Real.exp (-L * T i)))
        (T i) := ((((hasDerivAt_id' (T i)).const_mul (-L)).exp).const_mul K).congr_deriv (by ring)
    exact (hexp.mul (hasDerivAt_survivalFun_delayedGammaMeasure_at_delay (hα i)
      (hβ i))).congr_deriv (by ring)
  have hexp_t : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (lam * Real.exp (lam * t)) t :=
    (((hasDerivAt_id' t).const_mul lam).exp).congr_deriv (by ring)
  let L₁ := lam + quiescenceRateFn β₄ β₅ lam
  refine ⟨⟨_, -L₁ * G₁ (T 0) t, hexp_t.const_mul _, ?_, ?_⟩,
    ⟨_, -lam * S (T 1) t, hexp_t.const_mul _, ?_, by rw [delayedGammaHazard_of_le le_rfl]; ring⟩,
    ⟨_, -lam * G₂ (T 2) t, hexp_t.const_mul _, ?_, by rw [delayedGammaHazard_of_le le_rfl]; ring⟩⟩
  · have hfn : (fun ξ ↦ G₁ ξ t) = fun ξ ↦
        C * Real.exp (-L₁ * ξ) * survivalFun (delayedGammaMeasure (α 0) (β 0) (T 0)) ξ *
          Real.exp (lam * t) := by
      ext ξ; dsimp only [G₁, L₁]; rw [begG₁Profile_def]
    rw [hfn]; exact ((hS_at 0 C L₁).mul_const (Real.exp (lam * t))).congr_deriv
      (by dsimp only [G₁, L₁]; rw [begG₁Profile_def]; ring)
  · rw [delayedGammaHazard_of_le le_rfl]
    dsimp only [G₁, Q, L₁]; rw [begQProfile_def, quiescenceRateFn_def]
    field_simp [(by linarith : lam + β₄ ≠ 0)]; ring
  · have hfn : (fun ξ ↦ S ξ t) = fun ξ ↦
        C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam * Real.exp (-lam * ξ) *
          survivalFun (delayedGammaMeasure (α 1) (β 1) (T 1)) ξ * Real.exp (lam * t) := by
      ext ξ; dsimp only [S]; rw [begSProfile_def]
    rw [hfn]; exact ((hS_at 1 (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) lam).mul_const
      (Real.exp (lam * t))).congr_deriv (by dsimp only [S]; rw [begSProfile_def]; ring)
  · have hfn : (fun ξ ↦ G₂ ξ t) = fun ξ ↦
        C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
          phaseLaplaceFactor (α 1) (β 1) (T 1) lam * Real.exp (-lam * ξ) *
          survivalFun (delayedGammaMeasure (α 2) (β 2) (T 2)) ξ * Real.exp (lam * t) := by
      ext ξ; dsimp only [G₂]; rw [begG₂Profile_def]
    rw [hfn]; exact ((hS_at 2 (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
      phaseLaplaceFactor (α 1) (β 1) (T 1) lam) lam).mul_const
      (Real.exp (lam * t))).congr_deriv (by dsimp only [G₂]; rw [begG₂Profile_def]; ring)

private lemma separable_profile_ode {u : ℝ → ℝ} {α β T L : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Ici 0))
    (hu_deriv : ∀ a : ℝ, 0 < a → a ≠ T → HasDerivAt u (-(L + delayedGammaHazard α β T a) * u a) a) :
    ∀ a : ℝ, 0 ≤ a → u a = u 0 * Real.exp (-L * a) * survivalFun (delayedGammaMeasure α β T) a := by
  let S := survivalFun (delayedGammaMeasure α β T)
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-L * x) * S x
  let w : ℝ → ℝ := fun x ↦ u x / φ x
  have hφ_pos : ∀ x : ℝ, 0 < φ x := fun x ↦
    mul_pos (Real.exp_pos _) (survivalFun_delayedGammaMeasure_pos hα hβ T x)
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_survivalFun_delayedGammaMeasure hα hβ T)
  have hw_cont : ContinuousOn w (Ici 0) :=
    hu_cont.div hφ_cont.continuousOn fun x _ ↦ (hφ_pos x).ne'
  have hw_deriv : ∀ x : ℝ, 0 < x → x ≠ T → HasDerivAt w 0 x := fun x hx hxT ↦ by
    have hφ_eq : φ = fun y ↦ 1 * Real.exp (-L * y) *
        survivalFun (delayedGammaMeasure α β T) y := by
      ext y; dsimp only [φ, S]; ring
    have hφ_d : HasDerivAt φ (-(L + delayedGammaHazard α β T x) * φ x) x := by
      rw [hφ_eq]
      exact hasDerivAt_const_mul_exp_neg_mul_survivalFun 1 L x hα hβ hxT
    exact ((hu_deriv x hx hxT).div hφ_d (hφ_pos x).ne').congr_deriv (by dsimp only [φ, S]; ring)
  have hw_le : ∀ a : ℝ, 0 ≤ a → a ≤ T → w a = w 0 := fun a ha0 haT ↦ by
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rfl
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) ha_pos
        (hw_cont.mono Icc_subset_Ici_self) fun z hz ↦ hw_deriv z hz.1 (hz.2.trans_le haT).ne
      have h0 : w a - w 0 = 0 := by
        calc w a - w 0 = ((w a - w 0) / (a - 0)) * (a - 0) :=
              (div_mul_cancel₀ _ (sub_ne_zero.2 ha_pos.ne')).symm
          _ = 0 * (a - 0) := by rw [← hc]
          _ = 0 := zero_mul _
      linarith
  have hw_all : ∀ a : ℝ, 0 ≤ a → w a = w 0 := fun a ha0 ↦ by
    rcases le_or_gt a T with haT | hTa
    · exact hw_le a ha0 haT
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) hTa
        (hw_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hT)))
        fun z hz ↦ hw_deriv z (hT.trans_lt hz.1) hz.1.ne'
      have h0 : w a - w T = 0 := by
        calc w a - w T = ((w a - w T) / (a - T)) * (a - T) :=
              (div_mul_cancel₀ _ (sub_ne_zero.2 hTa.ne')).symm
          _ = 0 * (a - T) := by rw [← hc]
          _ = 0 := zero_mul _
      linarith [hw_le T hT le_rfl]
  intro a ha0
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, S]
    rw [survivalFun_delayedGammaMeasure_of_le hα hβ hT, mul_zero, Real.exp_zero, mul_one]
  have hu_eq : u a = w 0 * φ a := by
    rw [← hw_all a ha0]; exact (div_mul_cancel₀ (u a) (hφ_pos a).ne').symm
  rw [hu_eq]; dsimp only [w]; rw [hφ0, div_one]; dsimp only [φ, S]; rw [mul_assoc]

private lemma hasDerivAt_const_mul_exp_zero (c lam : ℝ) :
    HasDerivAt (fun τ ↦ c * Real.exp (lam * τ)) (c * lam) 0 :=
  ((((hasDerivAt_id' (0 : ℝ)).const_mul lam).exp).const_mul c).congr_deriv
    (by simp only [mul_zero, Real.exp_zero]; ring)

/-- Derivation of the BEG solution: any separable solution `(a, t) ↦ X̃(a) * exp (λ * t)` of
`IsCellCyclePDESolution` with continuous profiles on `[0, ∞)`, `λ > 0`, and `G̃₁(0) ≠ 0`
recovers the `beg*Profile` formulas, forces `charRHS = 1`, and has normalized phase totals
equal to `(begG₁Prop, begSProp, begG₂Prop, begQProp)`. -/
theorem separable_beg_derivation {α β T : Fin 3 → ℝ} {β₄ β₅ lam : ℝ} {G₁t St G₂t Qt : ℝ → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅)
    (hlam : 0 < lam) (hG₁0 : G₁t 0 ≠ 0) (hG₁c : ContinuousOn G₁t (Ici 0))
    (hSc : ContinuousOn St (Ici 0)) (hG₂c : ContinuousOn G₂t (Ici 0))
    (hPDE : IsCellCyclePDESolution α β T β₄ β₅
      (fun a t ↦ G₁t a * Real.exp (lam * t)) (fun b t ↦ St b * Real.exp (lam * t))
      (fun c t ↦ G₂t c * Real.exp (lam * t)) (fun a t ↦ Qt a * Real.exp (lam * t))) :
    let C := G₁t 0
    let Ptot := (∫ a in Ioi 0, G₁t a + Qt a) + (∫ b in Ioi 0, St b) + ∫ c in Ioi 0, G₂t c
    (∀ a : ℝ, 0 < a → Qt a = (β₅ / (lam + β₄)) * G₁t a) ∧
    (∀ a : ℝ, 0 ≤ a → G₁t a = begG₁Profile α β T β₄ β₅ lam C a) ∧
    (∀ b : ℝ, 0 ≤ b → St b = begSProfile α β T β₄ β₅ lam C b) ∧
    (∀ c : ℝ, 0 ≤ c → G₂t c = begG₂Profile α β T β₄ β₅ lam C c) ∧
    charRHS α β T β₄ β₅ lam = 1 ∧
    (∫ a in Ioi 0, G₁t a) / Ptot = begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam ∧
    (∫ b in Ioi 0, St b) / Ptot = begSProp (α 0) (β 0) (T 0) (α 1) (β 1) (T 1) β₄ β₅ lam ∧
    (∫ c in Ioi 0, G₂t c) / Ptot = begG₂Prop (α 2) (β 2) (T 2) lam ∧
    (∫ a in Ioi 0, Qt a) / Ptot = begQProp (α 0) (β 0) (T 0) β₄ β₅ lam := by
  intro C Ptot
  obtain ⟨_, _, _, _, _, _, _, hG₁p, hSp, hG₂p, hQp, hBC₁, hBC₂, hBC₃⟩ := hPDE 0
  have hQ_eq : ∀ a : ℝ, 0 < a → Qt a = (β₅ / (lam + β₄)) * G₁t a := fun a ha ↦ by
    have hu := (hQp a ha).unique (hasDerivAt_const_mul_exp_zero (Qt a) lam)
    simp only [mul_zero, Real.exp_zero, mul_one] at hu
    field_simp [(by linarith : lam + β₄ ≠ 0)]; linarith
  have hG₁_ode : ∀ a : ℝ, 0 < a → a ≠ T 0 → HasDerivAt G₁t (-(lam +
      quiescenceRateFn β₄ β₅ lam + delayedGammaHazard (α 0) (β 0) (T 0) a) * G₁t a) a := by
    intro a ha haT
    obtain ⟨dGt, dGa, hdt, hda, heq⟩ := hG₁p a ha haT
    have ht_eq := hdt.unique (hasDerivAt_const_mul_exp_zero (G₁t a) lam)
    simp only [mul_zero, Real.exp_zero, mul_one] at heq hda
    rw [ht_eq, hQ_eq a ha] at heq
    refine (by simpa only [mul_one] using hda : HasDerivAt G₁t dGa a).congr_deriv ?_
    rw [quiescenceRateFn_def]; field_simp [(by linarith : lam + β₄ ≠ 0)] at heq ⊢; linarith [heq]
  have hG₁_prof : ∀ a : ℝ, 0 ≤ a → G₁t a = begG₁Profile α β T β₄ β₅ lam C a := fun a ha ↦ by
    rw [begG₁Profile_def]; exact separable_profile_ode (hα 0) (hβ 0) (hT 0) hG₁c hG₁_ode a ha
  have hphase_ode : ∀ (u : ℝ → ℝ) (i : Fin 3), (∀ x : ℝ, 0 < x → x ≠ T i →
      ∃ dt dx, HasDerivAt (fun τ ↦ u x * Real.exp (lam * τ)) dt 0 ∧
        HasDerivAt (fun ξ ↦ u ξ * Real.exp (lam * 0)) dx x ∧
        dt + dx = -delayedGammaHazard (α i) (β i) (T i) x * (u x * Real.exp (lam * 0))) →
      ∀ x : ℝ, 0 < x → x ≠ T i →
        HasDerivAt u (-(lam + delayedGammaHazard (α i) (β i) (T i) x) * u x) x := by
    intro u i hp x hx hxT
    obtain ⟨dt, dx, hdt, hdx, heq⟩ := hp x hx hxT
    have ht_eq := hdt.unique (hasDerivAt_const_mul_exp_zero (u x) lam)
    simp only [mul_zero, Real.exp_zero, mul_one] at heq hdx; rw [ht_eq] at heq
    exact (by simpa only [mul_one] using hdx : HasDerivAt u dx x).congr_deriv (by linarith [heq])
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hL₁ : 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith
  have hF := g1LaplaceFactor_eq_phaseLaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam (hβ 0)
    (by linarith [hβ 0])
  obtain ⟨_, _, _, hH1v⟩ := phase_exp_integrals C (hα 0) (hβ 0) (hT 0) hL₁
  obtain ⟨_, _, _, hH2v⟩ := phase_exp_integrals (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam)
    (hα 1) (hβ 1) (hT 1) hlam
  obtain ⟨_, _, _, hH3v⟩ := phase_exp_integrals (C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
    phaseLaplaceFactor (α 1) (β 1) (T 1) lam) (hα 2) (hβ 2) (hT 2) hlam
  have hS_0 : St 0 = C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam := by
    simp only [mul_zero, Real.exp_zero, mul_one] at hBC₂
    have hae : (fun a ↦ delayedGammaHazard (α 0) (β 0) (T 0) a * G₁t a) =ᵐ[volume.restrict (Ioi 0)]
        fun a ↦ delayedGammaHazard (α 0) (β 0) (T 0) a * (C * Real.exp
          (-(lam + quiescenceRateFn β₄ β₅ lam) * a) *
          survivalFun (delayedGammaMeasure (α 0) (β 0) (T 0)) a) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      rw [hG₁_prof a ha.le, begG₁Profile_def]
    rw [hBC₂, setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).1 hae),
      hH1v, hF]
  have hS_prof : ∀ b : ℝ, 0 ≤ b → St b = begSProfile α β T β₄ β₅ lam C b := fun b hb ↦ by
    rw [begSProfile_def, separable_profile_ode (hα 1) (hβ 1) (hT 1) hSc (hphase_ode St 1 hSp) b hb,
      hS_0, mul_assoc, mul_assoc]
  have hG₂_0 : G₂t 0 = C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
      phaseLaplaceFactor (α 1) (β 1) (T 1) lam := by
    simp only [mul_zero, Real.exp_zero, mul_one] at hBC₃
    have hae : (fun b ↦ delayedGammaHazard (α 1) (β 1) (T 1) b * St b) =ᵐ[volume.restrict (Ioi 0)]
        fun b ↦ delayedGammaHazard (α 1) (β 1) (T 1) b *
          ((C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam) * Real.exp (-lam * b) *
            survivalFun (delayedGammaMeasure (α 1) (β 1) (T 1)) b) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
      rw [hS_prof b hb.le, begSProfile_def]
    rw [hBC₃, setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).1 hae),
      hH2v]
  have hG₂_prof : ∀ c : ℝ, 0 ≤ c → G₂t c = begG₂Profile α β T β₄ β₅ lam C c := fun c hc ↦ by
    rw [begG₂Profile_def, separable_profile_ode (hα 2) (hβ 2) (hT 2) hG₂c
      (hphase_ode G₂t 2 hG₂p) c hc, hG₂_0, mul_assoc, mul_assoc]
  have hchar : charRHS α β T β₄ β₅ lam = 1 := by
    simp only [mul_zero, Real.exp_zero, mul_one] at hBC₁
    have hae : (fun c ↦ delayedGammaHazard (α 2) (β 2) (T 2) c * G₂t c) =ᵐ[volume.restrict (Ioi 0)]
        fun c ↦ delayedGammaHazard (α 2) (β 2) (T 2) c *
          ((C * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam *
            phaseLaplaceFactor (α 1) (β 1) (T 1) lam) * Real.exp (-lam * c) *
            survivalFun (delayedGammaMeasure (α 2) (β 2) (T 2)) c) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
      rw [hG₂_prof c hc.le, begG₂Profile_def]
    rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).1 hae),
      hH3v] at hBC₁
    exact mul_left_cancel₀ hG₁0
      (by rw [charRHS_def]; linarith : C * charRHS α β T β₄ β₅ lam = C * 1)
  obtain ⟨hP0, hPprops⟩ := begProfile_tot_and_props (C := C) hα hβ hT hβ₄ hβ₅ hlam hchar
  obtain ⟨hpG₁, hpS, hpG₂, hpQ⟩ := hPprops hG₁0
  have hI_G₁ : ∫ a in Ioi 0, G₁t a = ∫ a in Ioi 0, begG₁Profile α β T β₄ β₅ lam C a :=
    setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun a ha ↦ hG₁_prof a ha.le)
  have hI_S : ∫ b in Ioi 0, St b = ∫ b in Ioi 0, begSProfile α β T β₄ β₅ lam C b :=
    setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun b hb ↦ hS_prof b hb.le)
  have hI_G₂ : ∫ c in Ioi 0, G₂t c = ∫ c in Ioi 0, begG₂Profile α β T β₄ β₅ lam C c :=
    setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun c hc ↦ hG₂_prof c hc.le)
  have hI_Q : ∫ a in Ioi 0, Qt a = ∫ a in Ioi 0, begQProfile α β T β₄ β₅ lam C a :=
    setIntegral_congr_ae measurableSet_Ioi
      (Eventually.of_forall fun a ha ↦ by rw [hQ_eq a ha, begQProfile_def, hG₁_prof a ha.le])
  have hI_GQ : ∫ a in Ioi 0, G₁t a + Qt a =
      ∫ a in Ioi 0, begG₁Profile α β T β₄ β₅ lam C a + begQProfile α β T β₄ β₅ lam C a :=
    setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun a ha ↦ by
      rw [hG₁_prof a ha.le, hQ_eq a ha, begQProfile_def, hG₁_prof a ha.le])
  have hP_eq : Ptot = C / (2 * lam) := by dsimp only [Ptot]; rw [hI_GQ, hI_S, hI_G₂, hP0]
  refine ⟨hQ_eq, hG₁_prof, hS_prof, hG₂_prof, hchar, ?_, ?_, ?_, ?_⟩
  · rw [hP_eq, hI_G₁, hpG₁]
  · rw [hP_eq, hI_S, hpS]
  · rw [hP_eq, hI_G₂, hpG₂]
  · rw [hP_eq, hI_Q, hpQ]

/-! ### Existence and uniqueness of the positive characteristic root -/

private lemma phaseLaplaceFactor_strictAntiOn {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hT : 0 ≤ T) : StrictAntiOn (phaseLaplaceFactor α β T) (Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  have h1 : 0 < β + L₁ := by linarith [mem_Ici.1 hL₁]
  have h2 : 0 < β + L₂ := by linarith [mem_Ici.1 hL₂]
  have hrpow := Real.rpow_lt_rpow (div_pos hβ h2).le (div_lt_div_of_pos_left hβ h1 (by linarith)) hα
  have hexp : Real.exp (-L₂ * T) ≤ Real.exp (-L₁ * T) := Real.exp_le_exp.2 (by nlinarith)
  rw [phaseLaplaceFactor_def, phaseLaplaceFactor_def]
  calc (β / (β + L₂)) ^ α * Real.exp (-L₂ * T)
      ≤ (β / (β + L₂)) ^ α * Real.exp (-L₁ * T) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos (div_pos hβ h2) α).le
    _ < (β / (β + L₁)) ^ α * Real.exp (-L₁ * T) := mul_lt_mul_of_pos_right hrpow (Real.exp_pos _)

private lemma phaseLaplaceFactor_continuousOn (α : ℝ) {β : ℝ} (T : ℝ) (hβ : 0 < β) :
    ContinuousOn (phaseLaplaceFactor α β T) (Ici 0) := fun L hL ↦ by
  have hpos : β + L ≠ 0 := by linarith [mem_Ici.1 hL]
  have hadd : ContinuousAt (fun x : ℝ ↦ β + x) L := continuousAt_const.add continuousAt_id
  have hrpow : ContinuousAt (fun x : ℝ ↦ (β / (β + x)) ^ α) L :=
    (continuousAt_const.div hadd hpos).rpow_const
      (Or.inl (div_pos hβ (by linarith [mem_Ici.1 hL])).ne')
  exact (hrpow.mul ((continuousAt_id.neg).mul continuousAt_const).rexp).continuousWithinAt

private lemma phaseLaplaceFactor_tendsto_atTop {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hT : 0 ≤ T) : Tendsto (phaseLaplaceFactor α β T) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun L : ℝ ↦ β / (β + L)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := β)).div_atTop (tendsto_atTop_add_const_left atTop β tendsto_id)
  have hpow : Tendsto (fun L : ℝ ↦ (β / (β + L)) ^ α) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne'] using hdiv.rpow_const (Or.inr hα.le)
  refine squeeze_zero' ?_ ?_ hpow
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact (phaseLaplaceFactor_pos α T L hβ (by linarith)).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    rw [phaseLaplaceFactor_def]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (div_pos hβ (by linarith)) α).le
      (Real.exp_le_one_iff.2 (by nlinarith))

/-- Existence and uniqueness of the positive exponential growth rate `λ > 0` satisfying
the BEG characteristic equation `charRHS α β T β₄ β₅ λ = 1` (eq. (18)). -/
theorem existsUnique_pos_charRoot {α β T : Fin 3 → ℝ} {β₄ β₅ : ℝ} (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) :
    ∃! lam : ℝ, 0 < lam ∧ charRHS α β T β₄ β₅ lam = 1 := by
  let L₁ : ℝ → ℝ := fun lam ↦ lam + quiescenceRateFn β₄ β₅ lam
  have hL₁_nonneg : ∀ lam ∈ Ici (0 : ℝ), 0 ≤ L₁ lam := fun lam hlam ↦
    add_nonneg hlam (quiescenceRateFn_nonneg hβ₄ hβ₅ hlam)
  have hL₁_mono : StrictMonoOn L₁ (Ici 0) := fun x hx y hy hxy ↦ by
    have hfx : quiescenceRateFn β₄ β₅ x ≤ quiescenceRateFn β₄ β₅ y := by
      rw [quiescenceRateFn_def, quiescenceRateFn_def,
        div_le_div_iff₀ (by linarith [mem_Ici.1 hx]) (by linarith [mem_Ici.1 hy])]
      linarith [mul_nonneg (mul_nonneg (sub_pos.2 hxy).le hβ₅) hβ₄.le]
    dsimp only [L₁]; linarith
  have hL₁_cont : ContinuousOn L₁ (Ici 0) := continuousOn_id.add ((continuousOn_id.mul
    continuousOn_const).div (continuousOn_id.add continuousOn_const) fun lam hlam ↦ by
      linarith [mem_Ici.1 hlam])
  have hL₁_top : Tendsto L₁ atTop atTop := tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    dsimp only [L₁, id_eq]; linarith [quiescenceRateFn_nonneg hβ₄ hβ₅ hlam]) tendsto_id
  let g : ℝ → ℝ := fun lam ↦ 2 * phaseLaplaceFactor (α 0) (β 0) (T 0) (L₁ lam) *
    phaseLaplaceFactor (α 1) (β 1) (T 1) lam * phaseLaplaceFactor (α 2) (β 2) (T 2) lam
  have hg_eq : EqOn g (charRHS α β T β₄ β₅) (Ici 0) := fun lam hlam ↦ by
    have hlo : -β 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith [hβ 0, hL₁_nonneg lam hlam]
    dsimp only [g, L₁]
    rw [charRHS_def, g1LaplaceFactor_eq_phaseLaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam (hβ 0) hlo]
  have hg_0 : g 0 = 2 := by
    have hL0 : L₁ 0 = 0 := by simp [L₁, quiescenceRateFn_def]
    dsimp only [g]; rw [hL0, phaseLaplaceFactor_zero (α 0) (T 0) (hβ 0),
      phaseLaplaceFactor_zero (α 1) (T 1) (hβ 1), phaseLaplaceFactor_zero (α 2) (T 2) (hβ 2)]; ring
  have hg_anti : StrictAntiOn g (Ici 0) := fun x hx y hy hxy ↦ by
    have h0 := phaseLaplaceFactor_strictAntiOn (hα 0) (hβ 0) (hT 0) (hL₁_nonneg x hx)
      (hL₁_nonneg y hy) (hL₁_mono hx hy hxy)
    have h1 := phaseLaplaceFactor_strictAntiOn (hα 1) (hβ 1) (hT 1) hx hy hxy
    have h2 := phaseLaplaceFactor_strictAntiOn (hα 2) (hβ 2) (hT 2) hx hy hxy
    have hp0 := (phaseLaplaceFactor_pos (α 0) (T 0) (L₁ y) (hβ 0)
      (by linarith [hβ 0, hL₁_nonneg y hy])).le
    have hp1 := (phaseLaplaceFactor_pos (α 1) (T 1) y (hβ 1) (by linarith [hβ 1, mem_Ici.1 hy])).le
    have h1x := phaseLaplaceFactor_pos (α 1) (T 1) x (hβ 1) (by linarith [hβ 1, mem_Ici.1 hx])
    have h2x := phaseLaplaceFactor_pos (α 2) (T 2) x (hβ 2) (by linarith [hβ 2, mem_Ici.1 hx])
    dsimp only [g]
    calc 2 * phaseLaplaceFactor (α 0) (β 0) (T 0) (L₁ y) *
          phaseLaplaceFactor (α 1) (β 1) (T 1) y * phaseLaplaceFactor (α 2) (β 2) (T 2) y
        ≤ 2 * phaseLaplaceFactor (α 0) (β 0) (T 0) (L₁ y) *
            phaseLaplaceFactor (α 1) (β 1) (T 1) y * phaseLaplaceFactor (α 2) (β 2) (T 2) x :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ < 2 * phaseLaplaceFactor (α 0) (β 0) (T 0) (L₁ x) *
            phaseLaplaceFactor (α 1) (β 1) (T 1) x * phaseLaplaceFactor (α 2) (β 2) (T 2) x :=
          mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left h1.le (by positivity)).trans_lt
            (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h0 zero_lt_two) h1x)) h2x
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((continuousOn_const.mul ((phaseLaplaceFactor_continuousOn (α 0) (T 0) (hβ 0)).comp hL₁_cont
      hL₁_nonneg)).mul (phaseLaplaceFactor_continuousOn (α 1) (T 1) (hβ 1))).mul
      (phaseLaplaceFactor_continuousOn (α 2) (T 2) (hβ 2))
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((phaseLaplaceFactor_tendsto_atTop (hα 0) (hβ 0) (hT 0)).comp hL₁_top)).mul
      (phaseLaplaceFactor_tendsto_atTop (hα 1) (hβ 1) (hT 1))).mul
      (phaseLaplaceFactor_tendsto_atTop (hα 2) (hβ 2) (hT 2))
    dsimp only [g, Function.comp_def] at hlim ⊢; simpa only [mul_zero] using hlim
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hg_top.eventually (eventually_lt_nhds zero_lt_one))
  let M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hM_pos.le
    (hg_cont.mono Icc_subset_Ici_self) ⟨(hM₀ M (le_max_left M₀ 1)).le, by linarith [hg_0]⟩
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 fun h0 ↦ by
    rw [← h0, hg_0] at hlam_eq; norm_num at hlam_eq
  refine ⟨lam, ⟨hlam_pos, ?_⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ ↦ hg_anti.injOn hlam'_pos.le
    hlam_mem.1 ?_⟩
  · rw [← hg_eq hlam_mem.1, hlam_eq]
  · rw [hg_eq hlam'_pos.le, hg_eq hlam_mem.1, hlam'_eq, ← hg_eq hlam_mem.1, hlam_eq]

/-- Non-vacuity witness: every valid parameter tuple `(α, β, T, β₄, β₅)` admits an explicit
`IsCellCyclePDESolution` with strictly positive `totalPopulation` at all times `t`. -/
theorem exists_nontrivial_cellCyclePDESolution {α β T : Fin 3 → ℝ} {β₄ β₅ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 ≤ T i) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) :
    ∃ G₁ S G₂ Q : ℝ → ℝ → ℝ,
      IsCellCyclePDESolution α β T β₄ β₅ G₁ S G₂ Q ∧
        ∀ t : ℝ, 0 < totalPopulation G₁ S G₂ Q t := by
  obtain ⟨lam, ⟨hlam, hchar⟩, _⟩ := existsUnique_pos_charRoot hα hβ hT hβ₄ hβ₅
  obtain ⟨hsol, htot, _⟩ :=
    isCellCyclePDESolution_begProfile (C := 1) hα hβ hT hβ₄ hβ₅ hlam zero_lt_one hchar
  exact ⟨_, _, _, _, hsol, fun t ↦ by rw [htot t]; positivity⟩

/-! ### Identifiable parameter groupings (eqs. (21)-(24)) -/

/-- Recovering `f(λ)` from BEG proportions `Q̄` and `Ḡ₁` (eq. (21)). -/
theorem quiescenceRateFn_eq_of_begProps {α₁ β₁ T₁ β₄ β₅ lam : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hT₁ : 0 ≤ T₁) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam) :
    quiescenceRateFn β₄ β₅ lam =
      (begQProp α₁ β₁ T₁ β₄ β₅ lam / begG₁Prop α₁ β₁ T₁ β₄ β₅ lam) * lam := by
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hL : 0 < lam + quiescenceRateFn β₄ β₅ lam := by linarith
  have hF_lt : g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam < 1 := by
    rw [g1LaplaceFactor_eq_phaseLaplaceFactor α₁ β₁ T₁ β₄ β₅ lam hβ₁ (by linarith)]
    exact phaseLaplaceFactor_lt_one hα₁ hβ₁ hT₁ hL
  rw [begQProp_def, begG₁Prop_def]; field_simp [hlam.ne', hL.ne', (sub_pos.2 hF_lt).ne']

/-- Recovering `F(λ)` from `Q̄ + Ḡ₁` (eq. (22)). -/
theorem g1LaplaceFactor_eq_of_begProps {α₁ β₁ T₁ β₄ β₅ lam : ℝ} (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅)
    (hlam : 0 < lam) :
    g1LaplaceFactor α₁ β₁ T₁ β₄ β₅ lam =
      1 - (begQProp α₁ β₁ T₁ β₄ β₅ lam + begG₁Prop α₁ β₁ T₁ β₄ β₅ lam) / 2 := by
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  rw [begQProp_def, begG₁Prop_def]
  field_simp [(by linarith : lam + quiescenceRateFn β₄ β₅ lam ≠ 0)]; ring

/-- Recovering the `S`-phase identifiable grouping `η₂` from BEG proportions (eq. (23)). -/
theorem phaseLaplaceFactor_two_eq_of_begProps {α β T : Fin 3 → ℝ} {β₄ β₅ lam : ℝ}
    (hβ : ∀ i, 0 < β i) (hβ₄ : 0 < β₄) (hβ₅ : 0 ≤ β₅) (hlam : 0 < lam)
    (hchar : charRHS α β T β₄ β₅ lam = 1) :
    phaseLaplaceFactor (α 1) (β 1) (T 1) lam =
      (1 + begG₂Prop (α 2) (β 2) (T 2) lam) /
        (2 - begQProp (α 0) (β 0) (T 0) β₄ β₅ lam - begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam) := by
  have hF_eq : g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam = 1 -
      (begQProp (α 0) (β 0) (T 0) β₄ β₅ lam + begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam) / 2 :=
    g1LaplaceFactor_eq_of_begProps hβ₄ hβ₅ hlam
  have hΦ₃_pos := phaseLaplaceFactor_pos (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2])
  have hΦ₃_eq : 1 + begG₂Prop (α 2) (β 2) (T 2) lam =
      (phaseLaplaceFactor (α 2) (β 2) (T 2) lam)⁻¹ := by
    rw [begG₂Prop_eq_inv_sub_one (α 2) (T 2) lam (hβ 2) (by linarith [hβ 2]), add_sub_cancel]
  have hf := quiescenceRateFn_nonneg hβ₄ hβ₅ hlam.le
  have hF_pos : 0 < g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam := by
    rw [g1LaplaceFactor_eq_phaseLaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam (hβ 0)
      (by linarith [hβ 0])]
    exact phaseLaplaceFactor_pos (α 0) (T 0) _ (hβ 0) (by linarith [hβ 0])
  rw [hΦ₃_eq, show 2 - begQProp (α 0) (β 0) (T 0) β₄ β₅ lam -
    begG₁Prop (α 0) (β 0) (T 0) β₄ β₅ lam = 2 * g1LaplaceFactor (α 0) (β 0) (T 0) β₄ β₅ lam
    by linarith]
  rw [charRHS_def] at hchar; field_simp [hΦ₃_pos.ne', hF_pos.ne']; linarith [hchar]

/-- Recovering the `G₂`-phase identifiable grouping `η₃` from `Ḡ₂` (eq. (24)). -/
theorem phaseLaplaceFactor_three_eq_of_begProps {α₃ β₃ T₃ lam : ℝ} (hβ₃ : 0 < β₃)
    (hlam : 0 < lam) :
    phaseLaplaceFactor α₃ β₃ T₃ lam = 1 / (1 + begG₂Prop α₃ β₃ T₃ lam) := by
  rw [begG₂Prop_eq_inv_sub_one α₃ T₃ lam hβ₃ (by linarith), add_sub_cancel, one_div, inv_inv]

/-- Any valid BEG phase proportions `(Ḡ₁, S̄, Ḡ₂, Q̄)` with `Ḡ₁, S̄, Ḡ₂ > 0`, `Q̄ ≥ 0`, and
`Ḡ₁ + S̄ + Ḡ₂ + Q̄ = 1` place all three identifiable groupings strictly in `(1/2, 1)`. -/
theorem identifiableGroupings_mem_Ioo_half_one {G₁b Sb G₂b Qb : ℝ}
    (hG₁ : 0 < G₁b) (hS : 0 < Sb) (hG₂ : 0 < G₂b) (hQ : 0 ≤ Qb) (hsum : G₁b + Sb + G₂b + Qb = 1) :
    1 - (Qb + G₁b) / 2 ∈ Ioo (1 / 2 : ℝ) 1 ∧
      (1 + G₂b) / (2 - Qb - G₁b) ∈ Ioo (1 / 2 : ℝ) 1 ∧
      1 / (1 + G₂b) ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hden2 : 0 < 2 - Qb - G₁b := by linarith
  have hden3 : 0 < 1 + G₂b := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_lt_div_iff₀ zero_lt_two hden2]; linarith
  · rw [div_lt_one hden2]; linarith
  · rw [div_lt_div_iff₀ zero_lt_two hden3]; linarith
  · rw [div_lt_one hden3]; linarith

end Papers.arxiv_2603_06751
