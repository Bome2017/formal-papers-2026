/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_29521.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Envelopt Augmented Lagrangian and Partially-Eliminated Smooth Subproblem

Partial augmented Lagrangian, partially-eliminated smooth subproblem, proximal slack map
`u(x; ŷ, μ)`, dual multiplier map `y(x; ŷ, μ)`, Moreau-envelope `C¹` smoothness and gradient
formula (`prop:prox-moreau`), subproblem KKT / `ε`-KKT stationarity, and lifting
`ε`-stationarity from the subproblem to the constrained convex composite problem for
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §§2–3).

## Main declarations

* `Papers.arxiv_2609_29521.Problem.augLagr`: partial augmented Lagrangian `L(x, u; ŷ, μ)`.
* `Papers.arxiv_2609_29521.Problem.subproblemObj`: partially-eliminated smooth objective
  `f(x) + h_μ(F(x) + μ • ŷ)` and shifted form `Problem.elimAugLagr`.
* `Papers.arxiv_2609_29521.Problem.proxSlack`: `u(x; ŷ, μ) = prox_{μ h}(F(x) + μ • ŷ)`.
* `Papers.arxiv_2609_29521.Problem.dualUpdate`: `y(x; ŷ, μ) = ŷ + μ⁻¹ • (F(x) - u(x; ŷ, μ))`.
* `Papers.arxiv_2609_29521.Problem.moreauEnvelope_contDiff`,
  `Papers.arxiv_2609_29521.Problem.lipschitzWith_grad_moreauEnvelope`,
  `Papers.arxiv_2609_29521.Problem.proximalMap_continuous`: Proposition `prop:prox-moreau`.
* `Papers.arxiv_2609_29521.Problem.augLagr_eq_elimAugLagr_of_proxSlack`,
  `Papers.arxiv_2609_29521.Problem.hasGradientAt_subproblemObj`,
  `Papers.arxiv_2609_29521.Problem.contDiff_subproblemObj`: elimination and `C¹` smoothness.
* `Papers.arxiv_2609_29521.Problem.IsSubproblemKKT`, `Problem.IsSubproblemEpsKKT`,
  `Papers.arxiv_2609_29521.Problem.isEpsKKT_of_isSubproblemEpsKKT`: Lemma `lem:eps-stationarity`.

## Source correspondence

* `envelopt.tex`: Proposition `prop:prox-moreau`,
  `\eqref{eq:Moreau_envelope_deriv}`, `\eqref{eq:augmented-lagrangian}`,
  `\eqref{eq:def-partially-eliminated-AL}`, `\eqref{eq:partially-eliminated-subproblem}`,
  `\eqref{eq:KKT_subproblem}`, `\eqref{eq:approxKKT_subproblem}`, Lemma `lem:eps-stationarity`.

## Formalization Notes

None.
-/

open scoped NNReal RealInnerProductSpace Gradient

public section

noncomputable section

namespace Papers.arxiv_2609_29521

section Subproblem

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Partial augmented Lagrangian (extended-real) for the lifted problem:
`L(x, u; ŷ, μ) = f(x) + h(u) + ⟪ŷ, F(x) - u⟫ + (2 * μ)⁻¹ * ‖F(x) - u‖^2`. -/
def Problem.augLagr (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) (u : Y) : EReal :=
  ((P.f x + ⟪yhat, P.F x - u⟫ + ‖P.F x - u‖ ^ 2 / (2 * (μ : ℝ)) : ℝ) : EReal) + P.h u

/-- Definitional formula for `Problem.augLagr`. -/
theorem Problem.augLagr_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) (u : Y) :
    P.augLagr yhat μ x u =
      ((P.f x + ⟪yhat, P.F x - u⟫ + ‖P.F x - u‖ ^ 2 / (2 * (μ : ℝ)) : ℝ) : EReal) + P.h u :=
  (rfl)

/-- Square-completion identity for `Problem.augLagr` when `0 < μ`. -/
theorem Problem.augLagr_eq_completed_sq (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ)
    (x : X) (u : Y) :
    P.augLagr yhat μ x u =
      ((P.f x + ‖P.F x + (μ : ℝ) • yhat - u‖ ^ 2 / (2 * (μ : ℝ)) -
        ((μ : ℝ) / 2) * ‖yhat‖ ^ 2 : ℝ) : EReal) + P.h u := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  rw [Problem.augLagr_def]
  congr 2
  have hsq : ‖P.F x + (μ : ℝ) • yhat - u‖ ^ 2 =
      ‖P.F x - u‖ ^ 2 + 2 * (μ : ℝ) * ⟪P.F x - u, yhat⟫ + (μ : ℝ) ^ 2 * ‖yhat‖ ^ 2 := by
    rw [show P.F x + (μ : ℝ) • yhat - u = (P.F x - u) + (μ : ℝ) • yhat by abel,
      norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ'.le, mul_pow]
    ring
  rw [hsq, real_inner_comm yhat (P.F x - u)]
  field_simp
  ring

/-- Proximal slack mapping `u(x; ŷ, μ) := prox_{μ h}(F(x) + μ • ŷ)`. -/
def Problem.proxSlack (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) : Y :=
  TauCeti.proximalMap P.h μ (P.F x + (μ : ℝ) • yhat)

/-- Definitional formula for `Problem.proxSlack`. -/
theorem Problem.proxSlack_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) :
    P.proxSlack yhat μ x = TauCeti.proximalMap P.h μ (P.F x + (μ : ℝ) • yhat) := (rfl)

/-- Dual multiplier estimate update `y(x; ŷ, μ) := ŷ + μ⁻¹ • (F(x) - u(x; ŷ, μ))`. -/
def Problem.dualUpdate (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) : Y :=
  yhat + (μ : ℝ)⁻¹ • (P.F x - P.proxSlack yhat μ x)

/-- Definitional formula for `Problem.dualUpdate`. -/
theorem Problem.dualUpdate_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) :
    P.dualUpdate yhat μ x = yhat + (μ : ℝ)⁻¹ • (P.F x - P.proxSlack yhat μ x) := (rfl)

/-- Identity rewriting `y(x; ŷ, μ)` directly as the Moreau-envelope gradient
`(μ⁻¹) • ((F x + μ • ŷ) - prox_{μ h}(F x + μ • ŷ))`. -/
theorem Problem.dualUpdate_eq_inv_smul_sub (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ)
    (x : X) :
    P.dualUpdate yhat μ x =
      (μ : ℝ)⁻¹ • ((P.F x + (μ : ℝ) • yhat) - P.proxSlack yhat μ x) := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  rw [Problem.dualUpdate_def]
  calc yhat + (μ : ℝ)⁻¹ • (P.F x - P.proxSlack yhat μ x)
      = (μ : ℝ)⁻¹ • ((μ : ℝ) • yhat) + (μ : ℝ)⁻¹ • (P.F x - P.proxSlack yhat μ x) := by
          rw [inv_smul_smul₀ hμ'.ne']
    _ = (μ : ℝ)⁻¹ • ((P.F x + (μ : ℝ) • yhat) - P.proxSlack yhat μ x) := by
          rw [← smul_add]; congr 1; abel

/-- Partially-eliminated smooth subproblem objective `f(x) + h_μ(F(x) + μ • ŷ)`. -/
def Problem.subproblemObj (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) : ℝ :=
  P.f x + TauCeti.moreauEnvelope P.h μ (P.F x + (μ : ℝ) • yhat)

/-- Definitional formula for `Problem.subproblemObj`. -/
theorem Problem.subproblemObj_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) :
    P.subproblemObj yhat μ x =
      P.f x + TauCeti.moreauEnvelope P.h μ (P.F x + (μ : ℝ) • yhat) :=
  (rfl)

/-- Constant-shifted partially-eliminated augmented Lagrangian
`L(x; ŷ, μ) = f(x) + h_μ(F(x) + μ • ŷ) - (μ / 2) * ‖ŷ‖^2`. -/
def Problem.elimAugLagr (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) : ℝ :=
  P.subproblemObj yhat μ x - ((μ : ℝ) / 2) * ‖yhat‖ ^ 2

/-- Definitional formula for `Problem.elimAugLagr`. -/
theorem Problem.elimAugLagr_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) :
    P.elimAugLagr yhat μ x = P.subproblemObj yhat μ x - ((μ : ℝ) / 2) * ‖yhat‖ ^ 2 := (rfl)

/-- Single-valuedness and nonexpansiveness (hence continuity) of `prox_{μ P.h}` for `0 < μ`. -/
theorem Problem.proximalMap_continuous (P : Problem X Y Z) {μ : ℝ≥0} (hμ : 0 < μ) :
    Continuous (TauCeti.proximalMap P.h μ) :=
  (TauCeti.lipschitzWith_proximalMap P.isProper_h P.convex_h P.lsc_h hμ).continuous

/-- `1`-Lipschitzness of `prox_{μ P.h}` for `0 < μ`. -/
theorem Problem.norm_proximalMap_sub_le (P : Problem X Y Z) {μ : ℝ≥0} (hμ : 0 < μ) (u v : Y) :
    ‖TauCeti.proximalMap P.h μ u - TauCeti.proximalMap P.h μ v‖ ≤ ‖u - v‖ := by
  have hlip := TauCeti.lipschitzWith_proximalMap P.isProper_h P.convex_h P.lsc_h hμ
  simpa [dist_eq_norm] using hlip.dist_le_mul u v

/-- The Moreau envelope gradient `u ↦ μ⁻¹ • (u - prox_{μ P.h}(u))` is `μ⁻¹`-Lipschitz. -/
theorem Problem.lipschitzWith_grad_moreauEnvelope (P : Problem X Y Z) {μ : ℝ≥0} (hμ : 0 < μ) :
    LipschitzWith μ⁻¹ (fun u : Y ↦ (μ : ℝ)⁻¹ • (u - TauCeti.proximalMap P.h μ u)) :=
  TauCeti.lipschitzWith_smul_sub_proximalMap P.isProper_h P.convex_h P.lsc_h hμ

/-- `TauCeti.moreauEnvelope P.h μ` is convex and `C¹` with gradient
`μ⁻¹ • (u - prox_{μ P.h}(u))`. -/
theorem Problem.moreauEnvelope_contDiff (P : Problem X Y Z) {μ : ℝ≥0} (hμ : 0 < μ) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope P.h μ) ∧
      ConvexOn ℝ Set.univ (TauCeti.moreauEnvelope P.h μ) ∧
      ∀ u : Y, HasGradientAt (TauCeti.moreauEnvelope P.h μ)
        ((μ : ℝ)⁻¹ • (u - TauCeti.proximalMap P.h μ u)) u := by
  refine ⟨?_, TauCeti.convexOn_moreauEnvelope P.isProper_h P.convex_h P.lsc_h hμ,
    fun u ↦ TauCeti.hasGradientAt_moreauEnvelope P.isProper_h P.convex_h P.lsc_h hμ u⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (TauCeti.hasGradientAt_moreauEnvelope P.isProper_h P.convex_h P.lsc_h hμ
      u).hasFDerivAt.differentiableAt,
    ?_⟩
  have hgrad : fderiv ℝ (TauCeti.moreauEnvelope P.h μ) =
      fun u : Y ↦ InnerProductSpace.toDual ℝ Y
        ((μ : ℝ)⁻¹ • (u - TauCeti.proximalMap P.h μ u)) := by
    ext u v
    rw [(TauCeti.hasGradientAt_moreauEnvelope P.isProper_h P.convex_h P.lsc_h hμ
      u).hasFDerivAt.fderiv]
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ Y).continuous.comp
    (P.lipschitzWith_grad_moreauEnvelope hμ).continuous

/-- `P.proxSlack yhat μ x` belongs to the effective domain of `P.h`. -/
theorem Problem.h_proxSlack_ne_top (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ) (x : X) :
    P.h (P.proxSlack yhat μ x) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top P.isProper_h P.convex_h P.lsc_h hμ _

/-- `y(x; ŷ, μ) ∈ ∂h(u(x; ŷ, μ))` for every `0 < μ`. -/
theorem Problem.dualUpdate_mem_subdifferential (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0}
    (hμ : 0 < μ) (x : X) :
    P.dualUpdate yhat μ x ∈ TauCeti.subdifferential (innerₗ Y) P.h (P.proxSlack yhat μ x) := by
  rw [Problem.dualUpdate_eq_inv_smul_sub P yhat hμ x, Problem.proxSlack_def]
  exact TauCeti.smul_sub_proximalMap_mem_subdifferential P.isProper_h P.convex_h P.lsc_h hμ _

/-- `P.elimAugLagr yhat μ x` realizes the exact partial minimum of `P.augLagr yhat μ x u` at
`u = P.proxSlack yhat μ x`. -/
theorem Problem.augLagr_eq_elimAugLagr_of_proxSlack (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0}
    (hμ : 0 < μ) (x : X) :
    P.augLagr yhat μ x (P.proxSlack yhat μ x) = (P.elimAugLagr yhat μ x : EReal) ∧
      ∀ u : Y, (P.elimAugLagr yhat μ x : EReal) ≤ P.augLagr yhat μ x u := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  set p : Y := P.proxSlack yhat μ x
  have hp_top : P.h p ≠ ⊤ := P.h_proxSlack_ne_top yhat hμ x
  have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div P.isProper_h P.convex_h P.lsc_h hμ
    (P.F x + (μ : ℝ) • yhat)
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [Problem.augLagr_eq_completed_sq P yhat hμ x p, Problem.elimAugLagr_def,
      Problem.subproblemObj_def]
    rw [← EReal.coe_toReal hp_top (P.isProper_h.ne_bot _), ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp only [p] at henv_eq ⊢
    rw [Problem.proxSlack_def]
    rw [henv_eq, norm_sub_rev (P.F x + (μ : ℝ) • yhat) _]
    ring
  · rw [Problem.augLagr_eq_completed_sq P yhat hμ x u, Problem.elimAugLagr_def,
      Problem.subproblemObj_def]
    rcases eq_or_ne (P.h u) ⊤ with hu_top | hu_top
    · rw [hu_top, EReal.coe_add_top]; exact le_top
    have henv_le := TauCeti.moreauEnvelope_le_toReal_add_div P.isProper_h P.convex_h P.lsc_h hμ
      (P.F x + (μ : ℝ) • yhat) hu_top
    rw [← EReal.coe_toReal hu_top (P.isProper_h.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Gradient formula for the partially-eliminated smooth subproblem objective:
`∇ (subproblemObj ŷ μ) x = ∇f(x) + ∇F(x) y(x; ŷ, μ)`. -/
theorem Problem.hasGradientAt_subproblemObj (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0}
    (hμ : 0 < μ) (x : X) :
    HasGradientAt (P.subproblemObj yhat μ) (P.gradF x + P.adjF x (P.dualUpdate yhat μ x)) x := by
  have hg1 := P.hasGradientAt_f x
  have hshift : HasGradientAt (fun z : Y ↦ TauCeti.moreauEnvelope P.h μ (z + (μ : ℝ) • yhat))
      (P.dualUpdate yhat μ x) (P.F x) := by
    have hm := TauCeti.hasGradientAt_moreauEnvelope P.isProper_h P.convex_h P.lsc_h hμ
      (P.F x + (μ : ℝ) • yhat)
    rw [hasGradientAt_iff_hasFDerivAt] at hm ⊢
    have htr :
        HasFDerivAt (fun z : Y ↦ z + (μ : ℝ) • yhat) (ContinuousLinearMap.id ℝ Y) (P.F x) :=
      (hasFDerivAt_id (P.F x)).add_const _
    have hcomp := hm.comp (P.F x) htr
    have heq :
        (InnerProductSpace.toDual ℝ Y ((μ : ℝ)⁻¹ • (P.F x + (μ : ℝ) • yhat -
          TauCeti.proximalMap P.h μ (P.F x + (μ : ℝ) • yhat)))).comp
          (ContinuousLinearMap.id ℝ Y) =
        InnerProductSpace.toDual ℝ Y (P.dualUpdate yhat μ x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        InnerProductSpace.toDual_apply_apply, Problem.dualUpdate_eq_inv_smul_sub P yhat hμ x,
        Problem.proxSlack_def]
    exact heq ▸ hcomp
  have hg2 := P.hasGradientAt_comp_F hshift
  rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
  have heq : InnerProductSpace.toDual ℝ X (P.gradF x) +
      InnerProductSpace.toDual ℝ X (P.adjF x (P.dualUpdate yhat μ x)) =
      InnerProductSpace.toDual ℝ X (P.gradF x + P.adjF x (P.dualUpdate yhat μ x)) := by
    ext v
    simp only [add_apply, map_add]
  have hfun : P.subproblemObj yhat μ =
      fun z ↦ P.f z + TauCeti.moreauEnvelope P.h μ (P.F z + (μ : ℝ) • yhat) :=
    funext (P.subproblemObj_def yhat μ)
  rw [hfun]
  exact heq ▸ (hg1.add hg2)

/-- `P.subproblemObj yhat μ` is continuously differentiable (`C¹`) on `X` for every `0 < μ`. -/
theorem Problem.contDiff_subproblemObj (P : Problem X Y Z) (yhat : Y) {μ : ℝ≥0} (hμ : 0 < μ) :
    ContDiff ℝ 1 (P.subproblemObj yhat μ) := by
  have hfun : P.subproblemObj yhat μ =
      fun z ↦ P.f z + TauCeti.moreauEnvelope P.h μ (P.F z + (μ : ℝ) • yhat) :=
    funext (P.subproblemObj_def yhat μ)
  rw [hfun]
  exact P.contDiff_f.add ((P.moreauEnvelope_contDiff hμ).1.comp (P.contDiff_F.add contDiff_const))

/-- Exact KKT stationarity of `x` for the partially-eliminated smooth subproblem. -/
def Problem.IsSubproblemKKT (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) : Prop :=
  P.c x ∈ P.C ∧ ∃ z : Z,
    z ∈ VariationalAnalysis.convexNormalCone P.C (P.c x) ∧
    P.gradF x + P.adjF x (P.dualUpdate yhat μ x) + P.adjC x z = 0

/-- Definitional formula for `Problem.IsSubproblemKKT`. -/
theorem Problem.isSubproblemKKT_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (x : X) :
    P.IsSubproblemKKT yhat μ x ↔
      P.c x ∈ P.C ∧ ∃ z : Z,
        z ∈ VariationalAnalysis.convexNormalCone P.C (P.c x) ∧
        P.gradF x + P.adjF x (P.dualUpdate yhat μ x) + P.adjC x z = 0 := (Iff.rfl)

/-- Simp characterization of `Problem.IsSubproblemKKT`. -/
@[simp, grind =]
theorem Problem.isSubproblemKKT_iff (P : Problem X Y Z) {yhat : Y} {μ : ℝ≥0} {x : X} :
    P.IsSubproblemKKT yhat μ x ↔
      P.c x ∈ P.C ∧ ∃ z : Z,
        z ∈ VariationalAnalysis.convexNormalCone P.C (P.c x) ∧
        P.gradF x + P.adjF x (P.dualUpdate yhat μ x) + P.adjC x z = 0 := (Iff.rfl)

/-- Approximate `ε`-KKT stationarity of `x` for the partially-eliminated smooth subproblem. -/
def Problem.IsSubproblemEpsKKT (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (ε : ℝ) (x : X) :
    Prop :=
  ∃ (w z : Z),
    w ∈ P.C ∧
    z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
    ‖P.gradF x + P.adjF x (P.dualUpdate yhat μ x) + P.adjC x z‖ ≤ ε ∧
    ‖P.c x - w‖ ≤ ε

/-- Definitional formula for `Problem.IsSubproblemEpsKKT`. -/
theorem Problem.isSubproblemEpsKKT_def (P : Problem X Y Z) (yhat : Y) (μ : ℝ≥0) (ε : ℝ)
    (x : X) :
    P.IsSubproblemEpsKKT yhat μ ε x ↔
      ∃ (w z : Z),
        w ∈ P.C ∧
        z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        ‖P.gradF x + P.adjF x (P.dualUpdate yhat μ x) + P.adjC x z‖ ≤ ε ∧
        ‖P.c x - w‖ ≤ ε := (Iff.rfl)

/-- Simp characterization of `Problem.IsSubproblemEpsKKT`. -/
@[simp, grind =]
theorem Problem.isSubproblemEpsKKT_iff (P : Problem X Y Z) {yhat : Y} {μ : ℝ≥0} {ε : ℝ}
    {x : X} :
    P.IsSubproblemEpsKKT yhat μ ε x ↔
      ∃ (w z : Z),
        w ∈ P.C ∧
        z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        ‖P.gradF x + P.adjF x (P.dualUpdate yhat μ x) + P.adjC x z‖ ≤ ε ∧
        ‖P.c x - w‖ ≤ ε := (Iff.rfl)

/-- If `0 < μ`, `x` is `ε`-stationary for the smooth subproblem, and `‖F(x) - u(x; ŷ, μ)‖ ≤ ε`,
then `x` is `ε`-stationary for `P`. -/
theorem Problem.isEpsKKT_of_isSubproblemEpsKKT (P : Problem X Y Z) {yhat : Y} {μ : ℝ≥0}
    (hμ : 0 < μ) {ε : ℝ} {x : X} (hx : P.IsSubproblemEpsKKT yhat μ ε x)
    (hFeas : ‖P.F x - P.proxSlack yhat μ x‖ ≤ ε) :
    P.IsEpsKKT ε x := by
  rcases hx with ⟨w, z, hw, hz, hgrad, hc⟩
  exact P.isEpsKKT_iff.2 ⟨P.proxSlack yhat μ x, P.dualUpdate yhat μ x, w, z,
    P.h_proxSlack_ne_top yhat hμ x, P.dualUpdate_mem_subdifferential yhat hμ x, hw, hz, hgrad,
    hFeas, hc⟩

end Subproblem

end Papers.arxiv_2609_29521

end

end
