module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvie Bronsard, Charles S. Peskin, "A
   Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design",
   arXiv:2605.15409, https://arxiv.org/abs/2605.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2605_15409.Defs
public import Papers.arxiv_2605_15409.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Profiles and Perturbation Hierarchy ($g' \to 0^+$)

Formalization of the small-gravity asymptotic scaling ($g' \to 0^+$ with
$\sigma' = \sqrt{g'}\,\sigma_0$), leading-order profiles and ODE uniqueness, the rigorous
$O(1)$ and $O(g')$ perturbation hierarchy for `IsAsympExpansionFamily`, flux compatibility,
and asymptotic efficiency invariance (`arXiv:2605.15409`, Sections 4 and 5). The closed-form
logarithmic flux equation, existence and uniqueness of $\Phi^{(0)}$, and optimal tradeoff bounds
live in `Papers/arxiv_2605_15409/AsymptoticsTradeoff.lean`.

## Main declarations

- **Profiles & $O(1)$ ODE**: `asympParams`, `asympTempDiff`, `asympTemp1`, `asympTemp2`,
  `asympEfficiencyRatio`, `asymp_O1_energy_unique`, `asympFluxLHS`, `asympFluxRHS`.
- **Hierarchy (`IsAsympExpansionFamily`)**: `asymp_p1_zero_order_eq`, `asymp_p2_zero_order_eq`,
  `asymp_T_zero_order_ode`, `asymp_T_zero_order_eq`, `asymp_pInt_zero_order_eq`,
  `asymp_rho_zero_order_eq`, `asymp_outflow_first_order_bc`, `asymp_inflow_energy_first_order_bc`,
  `asymp_inflow_adiabatic_first_order_bc`, `asymp_inflow_pressure_first_order_bc`,
  `asymp_momentum_first_order_integral`, `asymp_pInt_first_order_eq_tube1`,
  `asymp_pInt_first_order_eq_tube2`, `asymp_flux_compatibility`, `tendsto_dimlessEfficiency_asymp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`): Section 4
(`\label{numexp}`, lines 574–587) and Section 5 (`\label{section5}`, lines 700–768), proved under
standard Lean axioms.

## Formalization Notes

None in the asymptotic profile and perturbation hierarchy formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Asymptotic Parameters, Leading-Order Profiles, and ODE Uniqueness -/

section AsymptoticProfiles

private lemma const_on_Icc_of_hasDerivWithinAt_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x y, x ∈ Icc a b → y ∈ Icc a b → f x = f y := fun x y hx hy ↦
  (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hf z hz).differentiableWithinAt) (fun z hz ↦ by
      rw [(hf z hz).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab z hz)]; ext; simp) hx hy

private lemma hasDerivWithinAt_mul_id_zero {h : ℝ → ℝ} {s : Set ℝ}
    (hc : ContinuousWithinAt h s 0) : HasDerivWithinAt (fun g ↦ g * h g) (h 0) s 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (hc.tendsto.mono_left (nhdsWithin_mono 0 sdiff_subset)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  simp only [slope_def_field, sub_zero, zero_mul]; exact (mul_div_cancel_left₀ _ hg.2).symm

/-- Asymptotically scaled dimensionless parameters $(T_{\mathrm{int}}', g', \sqrt{g'}\,\sigma_0)$.
-/
noncomputable def asympParams (TInt' σ0 g' : ℝ) : DimensionlessParams where
  TInt' := TInt'; g' := g'; σ' := Real.sqrt g' * σ0
lemma asympParams_def (TInt' σ0 g' : ℝ) :
    asympParams TInt' σ0 g' = { TInt' := TInt', g' := g', σ' := Real.sqrt g' * σ0 } := rfl
@[simp, grind =] lemma asympParams_TInt' (TInt' σ0 g' : ℝ) :
    (asympParams TInt' σ0 g').TInt' = TInt' := rfl
@[simp, grind =] lemma asympParams_g' (TInt' σ0 g' : ℝ) : (asympParams TInt' σ0 g').g' = g' := rfl
@[simp, grind =] lemma asympParams_σ' (TInt' σ0 g' : ℝ) :
    (asympParams TInt' σ0 g').σ' = Real.sqrt g' * σ0 := rfl

/-- Admissibility of `asympParams TInt' σ0 g'` for $T_{\mathrm{int}}' > 1$, $\sigma_0 \ge 0$,
and $g' > 0$. -/
theorem asympParams_isAdmissible {TInt' σ0 g' : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hg : 0 < g') :
    (asympParams TInt' σ0 g').IsAdmissible := by
  rw [DimensionlessParams.isAdmissible_iff, asympParams_TInt', asympParams_g', asympParams_σ']
  exact ⟨hT, hg, mul_nonneg (Real.sqrt_nonneg g') hσ⟩

/-- Leading-order constant inter-tube temperature difference $T_D^{(0)}$. -/
noncomputable def asympTempDiff (TInt' σ0 Φ0 : ℝ) : ℝ :=
  (TInt' - 1) / (1 + (2 / 7 : ℝ) * σ0 / Φ0)
lemma asympTempDiff_def (TInt' σ0 Φ0 : ℝ) :
    asympTempDiff TInt' σ0 Φ0 = (TInt' - 1) / (1 + (2 / 7 : ℝ) * σ0 / Φ0) := rfl
@[simp, grind =] lemma asympTempDiff_apply (TInt' σ0 Φ0 : ℝ) :
    asympTempDiff TInt' σ0 Φ0 = (TInt' - 1) / (1 + (2 / 7 : ℝ) * σ0 / Φ0) := rfl

/-- Leading-order dimensionless temperature profile in tube 1. -/
noncomputable def asympTemp1 (TInt' σ0 Φ0 z : ℝ) : ℝ :=
  -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 * z + TInt'
lemma asympTemp1_def (TInt' σ0 Φ0 z : ℝ) : asympTemp1 TInt' σ0 Φ0 z =
    -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 * z + TInt' := rfl
@[simp, grind =] lemma asympTemp1_apply (TInt' σ0 Φ0 z : ℝ) : asympTemp1 TInt' σ0 Φ0 z =
    -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 * z + TInt' := rfl

/-- Leading-order dimensionless temperature profile in tube 2. -/
noncomputable def asympTemp2 (TInt' σ0 Φ0 z : ℝ) : ℝ :=
  -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 * (z - 1) + 1
lemma asympTemp2_def (TInt' σ0 Φ0 z : ℝ) : asympTemp2 TInt' σ0 Φ0 z =
    -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 * (z - 1) + 1 := rfl
@[simp, grind =] lemma asympTemp2_apply (TInt' σ0 Φ0 z : ℝ) : asympTemp2 TInt' σ0 Φ0 z =
    -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 * (z - 1) + 1 := rfl

/-- Leading-order asymptotic efficiency ratio. -/
noncomputable def asympEfficiencyRatio (σ0 Φ0 : ℝ) : ℝ :=
  ((2 / 7 : ℝ) * σ0 / Φ0) / (1 + (2 / 7 : ℝ) * σ0 / Φ0)
lemma asympEfficiencyRatio_def (σ0 Φ0 : ℝ) : asympEfficiencyRatio σ0 Φ0 =
    ((2 / 7 : ℝ) * σ0 / Φ0) / (1 + (2 / 7 : ℝ) * σ0 / Φ0) := rfl
@[simp, grind =] lemma asympEfficiencyRatio_apply (σ0 Φ0 : ℝ) : asympEfficiencyRatio σ0 Φ0 =
    ((2 / 7 : ℝ) * σ0 / Φ0) / (1 + (2 / 7 : ℝ) * σ0 / Φ0) := rfl
lemma asympTemp1_zero (TInt' σ0 Φ0 : ℝ) : asympTemp1 TInt' σ0 Φ0 0 = TInt' := by simp
lemma asympTemp2_one (TInt' σ0 Φ0 : ℝ) : asympTemp2 TInt' σ0 Φ0 1 = 1 := by simp

/-- Constant inter-tube temperature difference $T_1^{(0)}(z) - T_2^{(0)}(z) = T_D^{(0)}$. -/
lemma asympTemp1_sub_asympTemp2 (TInt' σ0 Φ0 : ℝ) (hden : 1 + (2 / 7 : ℝ) * σ0 / Φ0 ≠ 0)
    (z : ℝ) : asympTemp1 TInt' σ0 Φ0 z - asympTemp2 TInt' σ0 Φ0 z = asympTempDiff TInt' σ0 Φ0 := by
  rw [asympTemp1_apply, asympTemp2_apply, asympTempDiff_apply]
  by_cases hΦ : Φ0 = 0
  · subst hΦ; simp
  have hden' : 7 * Φ0 + 2 * σ0 ≠ 0 := fun h ↦ hden (by field_simp [hΦ]; linarith)
  field_simp [hΦ, hden']; ring

lemma asympTemp1_hasDerivAt (TInt' σ0 Φ0 z : ℝ) : HasDerivAt (asympTemp1 TInt' σ0 Φ0)
    (-(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0) z := by
  let c := -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0
  exact ((((hasDerivAt_id z).const_mul c).add_const TInt').congr_deriv
    (mul_one c)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
lemma asympTemp2_hasDerivAt (TInt' σ0 Φ0 z : ℝ) : HasDerivAt (asympTemp2 TInt' σ0 Φ0)
    (-(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0) z := by
  let c := -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0
  exact (((((hasDerivAt_id z).sub_const 1).const_mul c).add_const 1).congr_deriv
    (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
lemma asympTemp1_continuous (TInt' σ0 Φ0 : ℝ) : Continuous (asympTemp1 TInt' σ0 Φ0) := by
  change Continuous (fun x ↦ _ * x + TInt'); fun_prop
lemma asympTemp2_continuous (TInt' σ0 Φ0 : ℝ) : Continuous (asympTemp2 TInt' σ0 Φ0) := by
  change Continuous (fun x ↦ _ * (x - 1) + 1); fun_prop
lemma asympTempDiff_pos {TInt' σ0 Φ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0) :
    0 < asympTempDiff TInt' σ0 Φ0 := by
  rw [asympTempDiff_apply]; exact div_pos (by linarith) (by positivity)
lemma one_le_asympTemp2 {TInt' σ0 Φ0 z : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0)
    (hz : z ≤ 1) : 1 ≤ asympTemp2 TInt' σ0 Φ0 z := by
  rw [asympTemp2_apply]; have := asympTempDiff_pos hT hσ hΦ
  linarith [mul_nonneg (by positivity : 0 ≤ (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0)
    (sub_nonneg.mpr hz)]
lemma asympTemp2_lt_asympTemp1 {TInt' σ0 Φ0 : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0)
    (z : ℝ) : asympTemp2 TInt' σ0 Φ0 z < asympTemp1 TInt' σ0 Φ0 z := by
  linarith [asympTemp1_sub_asympTemp2 TInt' σ0 Φ0 (by positivity) z, asympTempDiff_pos hT hσ hΦ]
lemma asympTemp2_pos {TInt' σ0 Φ0 z : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0)
    (hz : z ≤ 1) : 0 < asympTemp2 TInt' σ0 Φ0 z :=
  lt_of_lt_of_le zero_lt_one (one_le_asympTemp2 hT hσ hΦ hz)
lemma asympTemp1_pos {TInt' σ0 Φ0 z : ℝ} (hT : 1 < TInt') (hσ : 0 ≤ σ0) (hΦ : 0 < Φ0)
    (hz : z ≤ 1) : 0 < asympTemp1 TInt' σ0 Φ0 z :=
  (asympTemp2_pos hT hσ hΦ hz).trans (asympTemp2_lt_asympTemp1 hT hσ hΦ z)

/-- Uniqueness of the $O(1)$ energy ODE with leading-order inflow temperature BCs on `[0, 1]`. -/
theorem asymp_O1_energy_unique {TInt' σ0 Φ0 : ℝ} {T₁ T₂ : ℝ → ℝ}
    (hden : 1 + (2 / 7 : ℝ) * σ0 / Φ0 ≠ 0) (hbc1 : T₁ 0 = TInt') (hbc2 : T₂ 1 = 1)
    (hode1 : ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T₁ x) (-(σ0 / Φ0) * (T₁ z - T₂ z)) (Icc 0 1) z)
    (hode2 : ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T₂ x) (-(σ0 / Φ0) * (T₁ z - T₂ z)) (Icc 0 1) z) :
    ∀ z ∈ Icc 0 1, T₁ z = asympTemp1 TInt' σ0 Φ0 z ∧ T₂ z = asympTemp2 TInt' σ0 Φ0 z := by
  let TD : ℝ := T₁ 0 - T₂ 0
  have hdiff_zero : ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun y ↦ T₁ y - T₂ y) 0 (Icc 0 1) x :=
    fun x hx ↦ by
      have hm := ((hode1 x hx).sub (hode2 x hx)).const_mul (2 / 7 : ℝ)
      rw [sub_self, mul_zero] at hm; exact hm.congr (fun _ _ ↦ by dsimp; ring) (by dsimp; ring)
  have hdiff_const : ∀ z ∈ Icc 0 1, T₁ z - T₂ z = TD := fun z hz ↦
    const_on_Icc_of_hasDerivWithinAt_zero zero_lt_one hdiff_zero z 0 hz ⟨le_rfl, zero_le_one⟩
  have hconst : ∀ {T : ℝ → ℝ} (c0 : ℝ) (_ : c0 ∈ Icc 0 1)
      (_ : ∀ z ∈ Icc 0 1,
        HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T x) (-(σ0 / Φ0) * (T₁ z - T₂ z)) (Icc 0 1) z),
      ∀ z ∈ Icc 0 1, T z + (2 / 7 : ℝ) * (σ0 / Φ0) * TD * (z - c0) = T c0 :=
    fun {T} c0 hc0 hode z hz ↦ by
      have hz0 : ∀ x ∈ Icc 0 1, HasDerivWithinAt
          (fun y ↦ T y + (2 / 7 : ℝ) * (σ0 / Φ0) * TD * (y - c0)) 0 (Icc 0 1) x := fun x hx ↦ by
        have h := ((hode x hx).const_mul (2 / 7 : ℝ)).add
          (((hasDerivWithinAt_id x (Icc 0 1)).sub_const c0).const_mul
            ((2 / 7 : ℝ) * (σ0 / Φ0) * TD))
        rw [show (2 / 7 : ℝ) * (-(σ0 / Φ0) * (T₁ x - T₂ x)) +
            (2 / 7 : ℝ) * (σ0 / Φ0) * TD * 1 = 0 by rw [hdiff_const x hx]; ring] at h
        exact h.congr (fun _ _ ↦ by dsimp; ring) (by dsimp; ring)
      linarith [const_on_Icc_of_hasDerivWithinAt_zero zero_lt_one hz0 z c0 hz hc0]
  have hT2_0 : T₂ 0 = 1 + (2 / 7 : ℝ) * (σ0 / Φ0) * TD := by
    have := hconst 1 ⟨zero_le_one, le_rfl⟩ hode2 0 ⟨le_rfl, zero_le_one⟩
    rw [hbc2] at this; linarith
  have hTD_eq : TD = asympTempDiff TInt' σ0 Φ0 := by
    have hsum : TD + (2 / 7 : ℝ) * (σ0 / Φ0) * TD = TInt' - 1 := by
      dsimp only [TD] at hT2_0 ⊢; linarith
    rw [asympTempDiff_apply, eq_div_iff hden, mul_comm TD]
    linarith [show (1 + (2 / 7 : ℝ) * σ0 / Φ0) * TD = TD + (2 / 7 : ℝ) * (σ0 / Φ0) * TD by ring]
  intro z hz
  have h1z := hconst 0 ⟨le_rfl, zero_le_one⟩ hode1 z hz
  have h2z := hconst 1 ⟨zero_le_one, le_rfl⟩ hode2 z hz
  rw [hbc1, hTD_eq, sub_zero] at h1z; rw [hbc2, hTD_eq] at h2z
  exact ⟨by rw [asympTemp1_apply]; linarith, by rw [asympTemp2_apply]; linarith⟩

end AsymptoticProfiles

/-! ### 2. Rigorous Perturbation Hierarchy from `IsAsympExpansionFamily` -/

section ExpansionHierarchy

/-- Leading-order flux-balance left-hand side $\mathrm{LHS}(\Phi^{(0)})$. -/
noncomputable def asympFluxLHS (TInt' Φ0 : ℝ) : ℝ := Φ0 ^ 2 * ((TInt' + 1) / 2)
lemma asympFluxLHS_def (TInt' Φ0 : ℝ) : asympFluxLHS TInt' Φ0 = Φ0 ^ 2 * ((TInt' + 1) / 2) := rfl
@[simp, grind =] lemma asympFluxLHS_apply (TInt' Φ0 : ℝ) :
    asympFluxLHS TInt' Φ0 = Φ0 ^ 2 * ((TInt' + 1) / 2) := rfl

/-- Leading-order buoyancy-integral right-hand side. -/
noncomputable def asympFluxRHS (TInt' σ0 Φ0 : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, (1 / asympTemp2 TInt' σ0 Φ0 z - 1 / asympTemp1 TInt' σ0 Φ0 z)
lemma asympFluxRHS_def (TInt' σ0 Φ0 : ℝ) : asympFluxRHS TInt' σ0 Φ0 =
    ∫ z in (0 : ℝ)..1, (1 / asympTemp2 TInt' σ0 Φ0 z - 1 / asympTemp1 TInt' σ0 Φ0 z) := rfl
@[simp, grind =] lemma asympFluxRHS_apply (TInt' σ0 Φ0 : ℝ) : asympFluxRHS TInt' σ0 Φ0 =
    ∫ z in (0 : ℝ)..1, (1 / asympTemp2 TInt' σ0 Φ0 z - 1 / asympTemp1 TInt' σ0 Φ0 z) := rfl

/-- First-order small-gravity asymptotic expansion family of dimensionless BVP solutions
`S g'` as $g' \to 0^+$ with $\sigma' = \sqrt{g'}\,\sigma_0$. -/
def IsAsympExpansionFamily (TInt' σ0 : ℝ) (S : ℝ → DimlessState)
    (T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0 T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 : ℝ → ℝ)
    (pInt0 pInt1 Φ0 Φ1 : ℝ) : Prop :=
  1 < TInt' ∧ 0 ≤ σ0 ∧ 0 < Φ0 ∧ ContinuousOn T₁_0 (Icc 0 1) ∧ ContinuousOn T₂_0 (Icc 0 1) ∧
    HasDerivWithinAt (fun g ↦ if g = 0 then pInt0 else (S g).pInt) pInt1 (Ici 0) 0 ∧
    HasDerivWithinAt (fun g ↦ if g = 0 then Φ0 else (S g).Φ / Real.sqrt g) Φ1 (Ici 0) 0 ∧
    (∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun g ↦ if g = 0 then T₁_0 z else (S g).T₁ z) (T₁_1 z) (Ici 0) 0 ∧
      HasDerivWithinAt (fun g ↦ if g = 0 then T₂_0 z else (S g).T₂ z) (T₂_1 z) (Ici 0) 0 ∧
      HasDerivWithinAt (fun g ↦ if g = 0 then p₁_0 z else (S g).p₁ z) (p₁_1 z) (Ici 0) 0 ∧
      HasDerivWithinAt (fun g ↦ if g = 0 then p₂_0 z else (S g).p₂ z) (p₂_1 z) (Ici 0) 0 ∧
      HasDerivWithinAt (fun g ↦ if g = 0 then ρ₁_0 z else (S g).ρ₁ z) (ρ₁_1 z) (Ici 0) 0 ∧
      Tendsto (fun g ↦ (S g).ρ₂ z) (𝓝[>] 0) (𝓝 (ρ₂_0 z))) ∧
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ c M : ℝ, 0 < c ∧ ∀ g ∈ Ioo 0 g₀,
      IsDimlessSolution (asympParams TInt' σ0 g) (S g) ∧
      ContinuousOn (S g).T₁ (Icc 0 1) ∧ ContinuousOn (S g).T₂ (Icc 0 1) ∧
      ContinuousOn (S g).ρ₁ (Icc 0 1) ∧ ContinuousOn (S g).ρ₂ (Icc 0 1) ∧
      ContinuousOn (S g).p₁ (Icc 0 1) ∧ ContinuousOn (S g).p₂ (Icc 0 1) ∧
      ∀ z ∈ Icc 0 1, c ≤ (S g).ρ₁ z ∧ c ≤ (S g).ρ₂ z ∧ (S g).ρ₁ z ≤ M ∧ (S g).ρ₂ z ≤ M ∧
        |(S g).T₁ z| ≤ M ∧ |(S g).T₂ z| ≤ M

lemma isAsympExpansionFamily_def (TInt' σ0 : ℝ) (S : ℝ → DimlessState)
    (T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0 T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 : ℝ → ℝ)
    (pInt0 pInt1 Φ0 Φ1 : ℝ) :
    IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0 T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1
        pInt0 pInt1 Φ0 Φ1 =
      (1 < TInt' ∧ 0 ≤ σ0 ∧ 0 < Φ0 ∧ ContinuousOn T₁_0 (Icc 0 1) ∧ ContinuousOn T₂_0 (Icc 0 1) ∧
        HasDerivWithinAt (fun g ↦ if g = 0 then pInt0 else (S g).pInt) pInt1 (Ici 0) 0 ∧
        HasDerivWithinAt (fun g ↦ if g = 0 then Φ0 else (S g).Φ / Real.sqrt g) Φ1 (Ici 0) 0 ∧
        (∀ z ∈ Icc 0 1,
          HasDerivWithinAt (fun g ↦ if g = 0 then T₁_0 z else (S g).T₁ z) (T₁_1 z) (Ici 0) 0 ∧
          HasDerivWithinAt (fun g ↦ if g = 0 then T₂_0 z else (S g).T₂ z) (T₂_1 z) (Ici 0) 0 ∧
          HasDerivWithinAt (fun g ↦ if g = 0 then p₁_0 z else (S g).p₁ z) (p₁_1 z) (Ici 0) 0 ∧
          HasDerivWithinAt (fun g ↦ if g = 0 then p₂_0 z else (S g).p₂ z) (p₂_1 z) (Ici 0) 0 ∧
          HasDerivWithinAt (fun g ↦ if g = 0 then ρ₁_0 z else (S g).ρ₁ z) (ρ₁_1 z) (Ici 0) 0 ∧
          Tendsto (fun g ↦ (S g).ρ₂ z) (𝓝[>] 0) (𝓝 (ρ₂_0 z))) ∧
        ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ c M : ℝ, 0 < c ∧ ∀ g ∈ Ioo 0 g₀,
          IsDimlessSolution (asympParams TInt' σ0 g) (S g) ∧
          ContinuousOn (S g).T₁ (Icc 0 1) ∧ ContinuousOn (S g).T₂ (Icc 0 1) ∧
          ContinuousOn (S g).ρ₁ (Icc 0 1) ∧ ContinuousOn (S g).ρ₂ (Icc 0 1) ∧
          ContinuousOn (S g).p₁ (Icc 0 1) ∧ ContinuousOn (S g).p₂ (Icc 0 1) ∧
          ∀ z ∈ Icc 0 1, c ≤ (S g).ρ₁ z ∧ c ≤ (S g).ρ₂ z ∧ (S g).ρ₁ z ≤ M ∧ (S g).ρ₂ z ≤ M ∧
            |(S g).T₁ z| ≤ M ∧ |(S g).T₂ z| ≤ M) := rfl

private lemma tendsto_nhdsGT_ext {a₀ a₁ : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt (fun g ↦ if g = 0 then a₀ else f g) a₁ (Ici 0) 0) :
    Tendsto f (𝓝[>] 0) (𝓝 a₀) := by
  have ht : Tendsto (fun g ↦ if g = 0 then a₀ else f g) (𝓝[>] 0) (𝓝 a₀) := by
    simpa using hf.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine ht.congr' ?_; filter_upwards [self_mem_nhdsWithin] with g hg; simp [(ne_of_gt hg)]

private lemma tendsto_slope_nhdsGT_ext {a₀ a₁ : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt (fun g ↦ if g = 0 then a₀ else f g) a₁ (Ici 0) 0) :
    Tendsto (fun g ↦ (f g - a₀) / g) (𝓝[>] 0) (𝓝 a₁) := by
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono 0 fun g (hg : g ∈ Ioi (0 : ℝ)) ↦ ⟨hg.le, hg.ne'⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg; simp [slope_def_field, hg.ne']

private lemma tendsto_phi_pow_div_rho_pow_zero {Φ0 Φ1 c g₀ : ℝ} (k : ℕ) {Φ ρ : ℝ → ℝ}
    (hΦ : HasDerivWithinAt (fun g ↦ if g = 0 then Φ0 else Φ g / Real.sqrt g) Φ1 (Ici 0) 0)
    (hg₀ : 0 < g₀) (hc : 0 < c) (hρ : ∀ g ∈ Ioo 0 g₀, c ≤ ρ g) :
    Tendsto (fun g ↦ (Φ g) ^ 2 / (ρ g) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hnum : Tendsto (fun g ↦ g * (Φ g / Real.sqrt g) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul ((tendsto_nhdsGT_ext hΦ).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hnum.div_const (c ^ k))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀) fun g hg ↦
      div_nonneg (sq_nonneg _) (pow_nonneg (hc.le.trans (hρ g hg)) k)) ?_
  filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
  rw [show (Φ g) ^ 2 = g * (Φ g / Real.sqrt g) ^ 2 by
    rw [div_pow, Real.sq_sqrt hg.1.le]; field_simp [hg.1.ne']]
  exact div_le_div_of_nonneg_left (mul_nonneg hg.1.le (sq_nonneg _)) (pow_pos hc k)
    (pow_le_pow_left₀ hc.le (hρ g hg) k)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {F f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hF : ∀ x ∈ Icc 0 1, HasDerivWithinAt F (f x) (Icc 0 1) x) (hf : ContinuousOn f (Icc 0 1)) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx ↦ (hF x (Icc_subset_Icc ha.1 hb.2 hx)).continuousWithinAt.mono
      (Icc_subset_Icc ha.1 hb.2))
    (fun x hx ↦ (hF x (Icc_subset_Icc ha.1 hb.2 (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2)))
    ((hf.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)

private lemma integral_hasDerivWithinAt_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∀ z ∈ Icc 0 1, HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x) (f z) (Icc 0 1) z := by
  let ext : ℝ → ℝ := fun x ↦ f (max 0 (min 1 x))
  have hext_cont : Continuous ext := hf.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩)
  have hext_eq : ∀ x ∈ Icc (0 : ℝ) 1, ext x = f x := fun x hx ↦ by
    dsimp only [ext]; rw [min_eq_right hx.2, max_eq_right hx.1]
  intro z hz
  have hd := intervalIntegral.integral_hasDerivAt_right (hext_cont.intervalIntegrable 0 z)
    hext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hext_cont.continuousAt
  rw [hext_eq z hz] at hd
  refine hd.hasDerivWithinAt.congr (fun u hu ↦ intervalIntegral.integral_congr fun x hx ↦ ?_)
    (intervalIntegral.integral_congr fun x hx ↦ ?_)
  · rw [uIcc_of_le hu.1] at hx; exact (hext_eq x ⟨hx.1, hx.2.trans hu.2⟩).symm
  · rw [uIcc_of_le hz.1] at hx; exact (hext_eq x ⟨hx.1, hx.2.trans hz.2⟩).symm

private lemma adiabatic_rpow_elim_1 {p ρ T pInt TInt : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hpInt : 0 < pInt) (hTInt : 0 < TInt) (heos : p = T * ρ)
    (had : p / ρ ^ (7 / 5 : ℝ) = pInt / (pInt / TInt) ^ (7 / 5 : ℝ)) :
    pInt = p * (TInt / T) ^ (7 / 2 : ℝ) := by
  have hsub : ∀ x : ℝ, 0 < x → x / x ^ (7 / 5 : ℝ) = x ^ (-2 / 5 : ℝ) := fun x hx ↦ by
    rw [show x / x ^ (7 / 5 : ℝ) = x ^ (1 : ℝ) / x ^ (7 / 5 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hx]; norm_num
  have hL : p / ρ ^ (7 / 5 : ℝ) = p ^ (-2 / 5 : ℝ) * T ^ (7 / 5 : ℝ) := by
    rw [show ρ = p / T from (eq_div_iff hT.ne').mpr (by linarith), Real.div_rpow hp.le hT.le,
      div_div_eq_mul_div, mul_div_right_comm, hsub p hp]
  have hR : pInt / (pInt / TInt) ^ (7 / 5 : ℝ) = pInt ^ (-2 / 5 : ℝ) * TInt ^ (7 / 5 : ℝ) := by
    rw [Real.div_rpow hpInt.le hTInt.le, div_div_eq_mul_div, mul_div_right_comm, hsub pInt hpInt]
  rw [hL, hR] at had
  have hpInt_pow : pInt ^ (-2 / 5 : ℝ) = p ^ (-2 / 5 : ℝ) * (T / TInt) ^ (7 / 5 : ℝ) := by
    rw [Real.div_rpow hT.le hTInt.le]; field_simp [(Real.rpow_pos_of_pos hTInt _).ne']; linarith
  have hpow := congrArg (fun x : ℝ ↦ x ^ (-5 / 2 : ℝ)) hpInt_pow
  rw [← Real.rpow_mul hpInt.le, show (-2 / 5 : ℝ) * (-5 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg (div_nonneg hT.le hTInt.le) _),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul (div_nonneg hT.le hTInt.le),
    show (-2 / 5 : ℝ) * (-5 / 2 : ℝ) = 1 by norm_num,
    show (7 / 5 : ℝ) * (-5 / 2 : ℝ) = -(7 / 2 : ℝ) by norm_num, Real.rpow_one,
    Real.rpow_neg (div_nonneg hT.le hTInt.le), ← Real.inv_rpow (div_nonneg hT.le hTInt.le),
    inv_div] at hpow
  exact hpow

private lemma adiabatic_rpow_elim_2 {p ρ T : ℝ} (hp : 0 < p) (hT : 0 < T) (heos : p = T * ρ)
    (had : p / ρ ^ (7 / 5 : ℝ) = 1) : p = T ^ (7 / 2 : ℝ) := by
  have h1 := adiabatic_rpow_elim_1 hp hT zero_lt_one zero_lt_one heos (by simpa using had)
  rw [eq_comm, mul_eq_one_iff_eq_inv₀ (Real.rpow_pos_of_pos (div_pos zero_lt_one hT) _).ne'] at h1
  rw [h1, ← Real.inv_rpow (div_nonneg zero_le_one hT.le), inv_div, div_one]

private lemma tendsto_integral_neg_rho_mul_g_zero {g₀ M a b : ℝ} (hg₀ : 0 < g₀) (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1) {ρ : ℝ → ℝ → ℝ}
    (hbd : ∀ g ∈ Ioo 0 g₀, ∀ x ∈ Icc 0 1, 0 ≤ ρ g x ∧ ρ g x ≤ M) :
    Tendsto (fun g ↦ ∫ x in a..b, -(ρ g x) * g) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_const_nhds (x := max M 0 * (b - a))).mul hid))
  filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
  have hle : ∀ x ∈ uIoc a b, ‖-(ρ g x) * g‖ ≤ max M 0 * g := fun x hx ↦ by
    rw [uIoc_of_le hab] at hx; have hρ := hbd g hg x ⟨ha.trans hx.1.le, hx.2.trans hb⟩
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hρ.1, abs_of_pos hg.1]
    exact mul_le_mul_of_nonneg_right (hρ.2.trans (le_max_left M 0)) hg.1.le
  calc ‖∫ x in a..b, -(ρ g x) * g‖ ≤ (max M 0 * g) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hle
    _ = (max M 0 * (b - a)) * g := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

section HierarchyTheorems

variable {TInt' σ0 : ℝ} {S : ℝ → DimlessState}
  {T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0 T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 : ℝ → ℝ}
  {pInt0 pInt1 Φ0 Φ1 : ℝ}

/-- Leading-order pressure in tube 1 is identically $1$ on $[0, 1]$. -/
theorem asymp_p1_zero_order_eq
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) : ∀ z ∈ Icc 0 1, p₁_0 z = 1 := by
  rcases hexp with ⟨_, _, _, _, _, _, hΦ, hpt, g₀, hg₀, c, M, hc, hsol⟩; intro z hz
  have hp1_1 : ∀ᶠ g in 𝓝[>] 0, (S g).p₁ 1 = 1 := Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀)
    fun g hg ↦ (isDimlessSolution_iff.mp (hsol g hg).1).2.2.2.2.2.2.1
  have hLHS := ((tendsto_const_nhds.congr' (hp1_1.mono fun _ h ↦ h.symm)).add
    ((tendsto_phi_pow_div_rho_pow_zero 1 hΦ hg₀ hc
      fun g hg ↦ ((hsol g hg).2.2.2.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).1).congr
        (fun _ ↦ by rw [pow_one]))).sub ((tendsto_nhdsGT_ext (hpt z hz).2.2.1).add
      ((tendsto_phi_pow_div_rho_pow_zero 1 hΦ hg₀ hc
        fun g hg ↦ ((hsol g hg).2.2.2.2.2.2.2 z hz).1).congr (fun _ ↦ by rw [pow_one])))
  have hRHS := tendsto_integral_neg_rho_mul_g_zero hg₀ hz.2 hz.1 le_rfl
    (ρ := fun g x ↦ (S g).ρ₁ x) fun g hg x hx ↦
      ⟨hc.le.trans ((hsol g hg).2.2.2.2.2.2.2 x hx).1, ((hsol g hg).2.2.2.2.2.2.2 x hx).2.2.1⟩
  have heq : ∀ᶠ g in 𝓝[>] 0, ((S g).p₁ 1 + (S g).Φ ^ 2 / (S g).ρ₁ 1) -
      ((S g).p₁ z + (S g).Φ ^ 2 / (S g).ρ₁ z) = ∫ x in z..1, -(S g).ρ₁ x * g :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀) fun g hg ↦
      (integral_eq_sub_of_hasDerivWithinAt_Icc hz ⟨zero_le_one, le_rfl⟩ hz.2
        (fun x hx ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 x hx).2.2.1)
        ((hsol g hg).2.2.2.1.neg.mul continuousOn_const)).symm
  simp only [add_zero] at hLHS; linarith [tendsto_nhds_unique (hLHS.congr' heq) hRHS]

/-- Leading-order pressure in tube 2 is identically $p_{\mathrm{int}}^{(0)}$ on $[0, 1]$. -/
theorem asymp_p2_zero_order_eq
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) : ∀ z ∈ Icc 0 1, p₂_0 z = pInt0 := by
  rcases hexp with ⟨_, _, _, _, _, hpInt, hΦ, hpt, g₀, hg₀, c, M, hc, hsol⟩; intro z hz
  have hp2_0 : Tendsto (fun g ↦ (S g).p₂ 0) (𝓝[>] 0) (𝓝 pInt0) :=
    (tendsto_nhdsGT_ext hpInt).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀) fun g hg ↦
      (isDimlessSolution_iff.mp (hsol g hg).1).2.2.2.2.2.2.2.symm)
  have hLHS := ((tendsto_nhdsGT_ext (hpt z hz).2.2.2.1).add
    ((tendsto_phi_pow_div_rho_pow_zero 1 hΦ hg₀ hc
      fun g hg ↦ ((hsol g hg).2.2.2.2.2.2.2 z hz).2.1).congr (fun _ ↦ by rw [pow_one]))).sub
    (hp2_0.add ((tendsto_phi_pow_div_rho_pow_zero 1 hΦ hg₀ hc
      fun g hg ↦ ((hsol g hg).2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.1).congr
        (fun _ ↦ by rw [pow_one])))
  have hRHS := tendsto_integral_neg_rho_mul_g_zero hg₀ hz.1 le_rfl hz.2
    (ρ := fun g x ↦ (S g).ρ₂ x) fun g hg x hx ↦
      ⟨hc.le.trans ((hsol g hg).2.2.2.2.2.2.2 x hx).2.1, ((hsol g hg).2.2.2.2.2.2.2 x hx).2.2.2.1⟩
  have heq : ∀ᶠ g in 𝓝[>] 0, ((S g).p₂ z + (S g).Φ ^ 2 / (S g).ρ₂ z) -
      ((S g).p₂ 0 + (S g).Φ ^ 2 / (S g).ρ₂ 0) = ∫ x in (0 : ℝ)..z, -(S g).ρ₂ x * g :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀) fun g hg ↦
      (integral_eq_sub_of_hasDerivWithinAt_Icc ⟨le_rfl, zero_le_one⟩ hz hz.1
        (fun x hx ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 x hx).2.2.2.1)
        ((hsol g hg).2.2.2.2.1.neg.mul continuousOn_const)).symm
  simp only [add_zero] at hLHS; linarith [tendsto_nhds_unique (hLHS.congr' heq) hRHS]

private lemma asymp_energy_integral_tube {σ0 Φ0 Φ1 g₀ c : ℝ} {S : ℝ → DimlessState}
    {T_g ρ_g : ℝ → ℝ → ℝ} {T_0 T₁_0 T₂_0 : ℝ → ℝ} (hg₀ : 0 < g₀) (hc : 0 < c)
    (hΦ : HasDerivWithinAt (fun g ↦ if g = 0 then Φ0 else (S g).Φ / Real.sqrt g) Φ1 (Ici 0) 0)
    (hT_lim : ∀ u ∈ Icc 0 1, Tendsto (fun g ↦ T_g g u) (𝓝[>] 0) (𝓝 (T_0 u)))
    (hρ_bd : ∀ g ∈ Ioo 0 g₀, ∀ u ∈ Icc 0 1, c ≤ ρ_g g u)
    (hInt_lim : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun g ↦ ∫ x in (0 : ℝ)..u,
        (-(Real.sqrt g * σ0 / (S g).Φ) * ((S g).T₁ x - (S g).T₂ x) - g))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..u, -(σ0 / Φ0) * (T₁_0 x - T₂_0 x))))
    (hftc_g : ∀ g ∈ Ioo 0 g₀, ∀ u ∈ Icc (0 : ℝ) 1,
      ((7 / 2 : ℝ) * T_g g u + (1 / 2 : ℝ) * ((S g).Φ / ρ_g g u) ^ 2) -
        ((7 / 2 : ℝ) * T_g g 0 + (1 / 2 : ℝ) * ((S g).Φ / ρ_g g 0) ^ 2) =
        ∫ x in (0 : ℝ)..u, -(Real.sqrt g * σ0 / (S g).Φ) * ((S g).T₁ x - (S g).T₂ x) - g) :
    ∀ u ∈ Icc (0 : ℝ) 1, (7 / 2 : ℝ) * T_0 u - (7 / 2 : ℝ) * T_0 0 =
        ∫ x in (0 : ℝ)..u, -(σ0 / Φ0) * (T₁_0 x - T₂_0 x) := fun u hu ↦ by
  have hqu := (tendsto_phi_pow_div_rho_pow_zero 2 hΦ hg₀ hc (fun g hg ↦ hρ_bd g hg u hu)).congr
    (fun g ↦ by rw [← div_pow])
  have hq0 := (tendsto_phi_pow_div_rho_pow_zero 2 hΦ hg₀ hc
    (fun g hg ↦ hρ_bd g hg 0 ⟨le_rfl, zero_le_one⟩)).congr (fun g ↦ by rw [← div_pow])
  have hLHS := (((tendsto_const_nhds (x := (7 / 2 : ℝ))).mul (hT_lim u hu)).add
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hqu)).sub
    (((tendsto_const_nhds (x := (7 / 2 : ℝ))).mul (hT_lim 0 ⟨le_rfl, zero_le_one⟩)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hq0))
  simp only [mul_zero, add_zero] at hLHS
  exact tendsto_nhds_unique (hLHS.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀)
    fun g hg ↦ hftc_g g hg u hu)) (hInt_lim u hu)

/-- Leading-order temperature profiles `T₁_0` and `T₂_0` satisfy the $O(1)$ energy ODE and
inflow boundary conditions $T_1^{(0)}(0) = T_{\mathrm{int}}'$ and $T_2^{(0)}(1) = 1$. -/
theorem asymp_T_zero_order_ode
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    T₁_0 0 = TInt' ∧ T₂_0 1 = 1 ∧
      (∀ z ∈ Icc 0 1, HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T₁_0 x)
        (-(σ0 / Φ0) * (T₁_0 z - T₂_0 z)) (Icc 0 1) z) ∧
      (∀ z ∈ Icc 0 1, HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T₂_0 x)
        (-(σ0 / Φ0) * (T₁_0 z - T₂_0 z)) (Icc 0 1) z) := by
  rcases hexp with ⟨hT, hσ, hΦ0, hT1c, hT2c, _, hΦ, hpt, g₀, hg₀, c, M, hc, hsol⟩
  have hΦ_lim := tendsto_nhdsGT_ext hΦ
  have h_in : ∀ {T_g ρ_g : ℝ → ℝ} {T0 T1 Tres : ℝ},
      HasDerivWithinAt (fun g ↦ if g = 0 then T0 else T_g g) T1 (Ici 0) 0 →
      (∀ g ∈ Ioo 0 g₀, c ≤ ρ_g g) → (∀ g ∈ Ioo 0 g₀,
        (7 / 2 : ℝ) * T_g g + (1 / 2 : ℝ) * ((S g).Φ / ρ_g g) ^ 2 = (7 / 2 : ℝ) * Tres) →
      T0 = Tres := fun {T_g ρ_g T0 T1 Tres} hTd hρ hev ↦ by
    have hq := (tendsto_phi_pow_div_rho_pow_zero 2 hΦ hg₀ hc hρ).congr (fun g ↦ by rw [← div_pow])
    have ht := ((tendsto_const_nhds (x := (7 / 2 : ℝ))).mul (tendsto_nhdsGT_ext hTd)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hq)
    linarith [tendsto_nhds_unique (ht.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀) hev))
      (tendsto_const_nhds (x := (7 / 2 : ℝ) * Tres))]
  have hT1_0 : T₁_0 0 = TInt' := h_in (hpt 0 ⟨le_rfl, zero_le_one⟩).1
    (fun g hg ↦ ((hsol g hg).2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1)
    (fun g hg ↦ (isDimlessSolution_iff.mp (hsol g hg).1).2.2.1)
  have hT2_1 : T₂_0 1 = 1 := h_in (hpt 1 ⟨zero_le_one, le_rfl⟩).2.1
    (fun g hg ↦ ((hsol g hg).2.2.2.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).2.1)
    (fun g hg ↦ by simpa using (isDimlessSolution_iff.mp (hsol g hg).1).2.2.2.2.1)
  have hInt_lim : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun g ↦ ∫ x in (0 : ℝ)..u,
      (-(Real.sqrt g * σ0 / (S g).Φ) * ((S g).T₁ x - (S g).T₂ x) - g))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..u, -(σ0 / Φ0) * (T₁_0 x - T₂_0 x))) := fun u hu ↦ by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (σ0 / (Φ0 / 2)) * (2 * M) + g₀) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg; rw [uIoc_of_le hu.1]
      exact (((continuousOn_const.mul ((hsol g hg).2.1.sub (hsol g hg).2.2.1)).sub
        continuousOn_const).mono (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right hu.2))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hg₀,
        hΦ_lim.eventually (le_mem_nhds (by linarith : Φ0 / 2 < Φ0))] with g hg hΦg
      refine Eventually.of_forall fun x hx ↦ ?_; rw [uIoc_of_le hu.1] at hx
      have hbd := (hsol g hg).2.2.2.2.2.2.2 x ⟨hx.1.le, hx.2.trans hu.2⟩
      have hsq_pos := Real.sqrt_pos.mpr hg.1
      have hΦ_pos := (isDimlessSolution_iff.mp (hsol g hg).1).1.1
      rw [show Real.sqrt g * σ0 / (S g).Φ = σ0 / ((S g).Φ / Real.sqrt g) by
        field_simp [hsq_pos.ne', hΦ_pos.ne'], Real.norm_eq_abs]
      calc |-(σ0 / ((S g).Φ / Real.sqrt g)) * ((S g).T₁ x - (S g).T₂ x) - g|
          ≤ (σ0 / ((S g).Φ / Real.sqrt g)) * |(S g).T₁ x - (S g).T₂ x| + g := by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hg.1]
        _ ≤ (σ0 / (Φ0 / 2)) * (2 * M) + g₀ := add_le_add
          (mul_le_mul (div_le_div_of_nonneg_left hσ (by positivity) hΦg)
            ((abs_sub _ _).trans (by linarith [hbd.2.2.2.2.1, hbd.2.2.2.2.2]))
            (abs_nonneg _) (by positivity)) hg.2.le
    · refine Eventually.of_forall fun x hx ↦ ?_; rw [uIoc_of_le hu.1] at hx
      have hx' : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2.trans hu.2⟩
      have hratio : Tendsto (fun g ↦ Real.sqrt g * σ0 / (S g).Φ) (𝓝[>] 0) (𝓝 (σ0 / Φ0)) := by
        refine ((tendsto_const_nhds (x := σ0)).div hΦ_lim hΦ0.ne').congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
        have hsq_pos := Real.sqrt_pos.mpr hg.1
        have hΦ_pos := (isDimlessSolution_iff.mp (hsol g hg).1).1.1
        simp only [Pi.div_apply]; field_simp [hsq_pos.ne', hΦ_pos.ne']
      simpa using ((hratio.neg.mul ((tendsto_nhdsGT_ext (hpt x hx').1).sub
        (tendsto_nhdsGT_ext (hpt x hx').2.1))).sub
        (nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
  have hderiv := integral_hasDerivWithinAt_Icc
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ -(σ0 / Φ0)) (Icc 0 1)).mul (hT1c.sub hT2c))
  have htube : ∀ {T_g ρ_g : ℝ → ℝ → ℝ} {T_0 : ℝ → ℝ},
      (∀ u ∈ Icc 0 1, Tendsto (fun g ↦ T_g g u) (𝓝[>] 0) (𝓝 (T_0 u))) →
      (∀ g ∈ Ioo 0 g₀, ∀ u ∈ Icc 0 1, c ≤ ρ_g g u) → (∀ g ∈ Ioo 0 g₀, ∀ u ∈ Icc (0 : ℝ) 1,
        ((7 / 2 : ℝ) * T_g g u + (1 / 2 : ℝ) * ((S g).Φ / ρ_g g u) ^ 2) -
          ((7 / 2 : ℝ) * T_g g 0 + (1 / 2 : ℝ) * ((S g).Φ / ρ_g g 0) ^ 2) =
          ∫ x in (0 : ℝ)..u, -(Real.sqrt g * σ0 / (S g).Φ) * ((S g).T₁ x - (S g).T₂ x) - g) →
      ∀ z ∈ Icc 0 1, HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * T_0 x)
        (-(σ0 / Φ0) * (T₁_0 z - T₂_0 z)) (Icc 0 1) z :=
    fun {T_g ρ_g T_0} hTl hρ hftc z hz ↦ by
    have hint := asymp_energy_integral_tube hg₀ hc hΦ hTl hρ hInt_lim hftc
    exact ((hderiv z hz).add_const ((7 / 2 : ℝ) * T_0 0)).congr
      (fun u hu ↦ by dsimp; linarith [hint u hu]) (by dsimp; linarith [hint z hz])
  exact ⟨hT1_0, hT2_1,
    htube (fun u hu ↦ tendsto_nhdsGT_ext (hpt u hu).1)
      (fun g hg u hu ↦ ((hsol g hg).2.2.2.2.2.2.2 u hu).1) (fun g hg u hu ↦
        (integral_eq_sub_of_hasDerivWithinAt_Icc ⟨le_rfl, zero_le_one⟩ hu hu.1
          (fun x hx ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 x hx).2.2.2.2.1)
          ((continuousOn_const.mul ((hsol g hg).2.1.sub (hsol g hg).2.2.1)).sub
            continuousOn_const)).symm),
    htube (fun u hu ↦ tendsto_nhdsGT_ext (hpt u hu).2.1)
      (fun g hg u hu ↦ ((hsol g hg).2.2.2.2.2.2.2 u hu).2.1) (fun g hg u hu ↦
        (integral_eq_sub_of_hasDerivWithinAt_Icc ⟨le_rfl, zero_le_one⟩ hu hu.1
          (fun x hx ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 x hx).2.2.2.2.2)
          ((continuousOn_const.mul ((hsol g hg).2.1.sub (hsol g hg).2.2.1)).sub
            continuousOn_const)).symm)⟩

/-- Leading-order temperature profiles `T₁_0` and `T₂_0` equal `asympTemp1` and `asympTemp2`. -/
theorem asymp_T_zero_order_eq
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    ∀ z ∈ Icc 0 1, T₁_0 z = asympTemp1 TInt' σ0 Φ0 z ∧ T₂_0 z = asympTemp2 TInt' σ0 Φ0 z := by
  have hden : 1 + (2 / 7 : ℝ) * σ0 / Φ0 ≠ 0 := by rcases hexp with ⟨_, hσ, hΦ0, _⟩; positivity
  obtain ⟨h1, h2, hode1, hode2⟩ := asymp_T_zero_order_ode hexp
  exact asymp_O1_energy_unique hden h1 h2 hode1 hode2

/-- Leading-order interior pressure equals $1$. -/
theorem asymp_pInt_zero_order_eq
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) : pInt0 = 1 := by
  have hp2 := asymp_p2_zero_order_eq hexp 1 ⟨zero_le_one, le_rfl⟩
  have hT2 := (asymp_T_zero_order_ode hexp).2.1
  rcases hexp with ⟨_, _, _, _, _, _, _, hpt, g₀, hg₀, _, _, _, hsol⟩
  have hev : ∀ᶠ g in 𝓝[>] 0, (S g).p₂ 1 = (S g).T₂ 1 ^ (7 / 2 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀) fun g hg ↦ by
      obtain ⟨hreg, hode, hbc⟩ := (isDimlessSolution_iff).mp (hsol g hg).1
      have hr := hreg.2.2 1 ⟨zero_le_one, le_rfl⟩
      have had := hbc.2.2.2.1; rw [diatomicGamma_eq] at had
      exact adiabatic_rpow_elim_2 hr.2.2.2.2.2 hr.2.1 (hode 1 ⟨zero_le_one, le_rfl⟩).2.1 had
  have hp2_1 := tendsto_nhds_unique ((tendsto_nhdsGT_ext
    (hpt 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1).congr' hev)
    ((tendsto_nhdsGT_ext (hpt 1 ⟨zero_le_one, le_rfl⟩).2.1).rpow_const
      (Or.inl (by rw [hT2]; norm_num)))
  rw [hp2, hT2, Real.one_rpow] at hp2_1; exact hp2_1

/-- Leading-order pressure in tube 2 is identically $1$ on $[0, 1]$. -/
theorem asymp_p2_zero_order_eq_one
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) : ∀ z ∈ Icc 0 1, p₂_0 z = 1 := fun z hz ↦
  (asymp_p2_zero_order_eq hexp z hz).trans (asymp_pInt_zero_order_eq hexp)

/-- Leading-order densities satisfy $\rho_i^{(0)}(z) = 1 / T_i^{(0)}(z)$ on $[0, 1]$. -/
theorem asymp_rho_zero_order_eq
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    ∀ z ∈ Icc 0 1, ρ₁_0 z = 1 / T₁_0 z ∧ ρ₂_0 z = 1 / T₂_0 z := by
  have hp1 := asymp_p1_zero_order_eq hexp; have hp2 := asymp_p2_zero_order_eq_one hexp
  rcases hexp with ⟨_, _, _, _, _, _, _, hpt, g₀, hg₀, _, _, _, hsol⟩; intro z hz
  have heos1 : p₁_0 z = T₁_0 z * ρ₁_0 z := tendsto_nhds_unique
    ((tendsto_nhdsGT_ext (hpt z hz).2.2.1).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀)
      fun g hg ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 z hz).1))
    ((tendsto_nhdsGT_ext (hpt z hz).1).mul (tendsto_nhdsGT_ext (hpt z hz).2.2.2.2.1))
  have heos2 : p₂_0 z = T₂_0 z * ρ₂_0 z := tendsto_nhds_unique
    ((tendsto_nhdsGT_ext (hpt z hz).2.2.2.1).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hg₀)
      fun g hg ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 z hz).2.1))
    ((tendsto_nhdsGT_ext (hpt z hz).2.1).mul (hpt z hz).2.2.2.2.2)
  rw [hp1 z hz] at heos1; rw [hp2 z hz] at heos2
  exact ⟨eq_one_div_of_mul_eq_one_right heos1.symm, eq_one_div_of_mul_eq_one_right heos2.symm⟩

/-- First-order outflow boundary conditions. -/
theorem asymp_outflow_first_order_bc
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) : p₁_1 1 = 0 ∧ p₂_1 0 = pInt1 := by
  have hp1_1 := asymp_p1_zero_order_eq hexp 1 ⟨zero_le_one, le_rfl⟩
  have hp2_0 := asymp_p2_zero_order_eq hexp 0 ⟨le_rfl, zero_le_one⟩
  rcases hexp with ⟨_, _, _, _, _, hpInt, _, hpt, g₀, hg₀, _, _, _, hsol⟩
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
  have hev1 : (fun g ↦ if g = 0 then p₁_0 1 else (S g).p₁ 1) =ᶠ[𝓝[Ici 0] 0] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Ico_mem_nhdsGE hg₀) fun g hg ↦ by
      rcases eq_or_lt_of_le hg.1 with rfl | hg_pos
      · simp [hp1_1]
      · simp [hg_pos.ne', (isDimlessSolution_iff.mp (hsol g ⟨hg_pos, hg.2⟩).1).2.2.2.2.2.2.1]
  have hev2 : (fun g ↦ if g = 0 then p₂_0 0 else (S g).p₂ 0) =ᶠ[𝓝[Ici 0] 0]
      fun g ↦ if g = 0 then pInt0 else (S g).pInt :=
    Filter.eventually_of_mem (Ico_mem_nhdsGE hg₀) fun g hg ↦ by
      rcases eq_or_lt_of_le hg.1 with rfl | hg_pos
      · simp [hp2_0]
      · simp [hg_pos.ne', (isDimlessSolution_iff.mp (hsol g ⟨hg_pos, hg.2⟩).1).2.2.2.2.2.2.2]
  exact ⟨((hpt 1 ⟨zero_le_one, le_rfl⟩).2.2.1.derivWithin huniq).symm.trans
      (((hasDerivWithinAt_const 0 _ 1).congr_of_eventuallyEq hev1 (by simp [hp1_1])).derivWithin
        huniq),
    ((hpt 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1.derivWithin huniq).symm.trans
      ((hpInt.congr_of_eventuallyEq hev2 (by simp [hp2_0])).derivWithin huniq)⟩

private lemma asymp_inflow_energy_bc_at {Φ0 Φ1 g₀ T0 T1 ρ0 TRes : ℝ} {S : ℝ → DimlessState}
    {T_g ρ_g : ℝ → ℝ} (hg₀ : 0 < g₀) (hρ0 : ρ0 ≠ 0) (hT0 : T0 = TRes)
    (hΦ : HasDerivWithinAt (fun g ↦ if g = 0 then Φ0 else (S g).Φ / Real.sqrt g) Φ1 (Ici 0) 0)
    (hTd : HasDerivWithinAt (fun g ↦ if g = 0 then T0 else T_g g) T1 (Ici 0) 0)
    (hρc : ContinuousWithinAt (fun g ↦ if g = 0 then ρ0 else ρ_g g) (Ici 0) 0)
    (hbc_g : ∀ g ∈ Ioo 0 g₀, (7 / 2 : ℝ) * T_g g + (1 / 2 : ℝ) * ((S g).Φ / ρ_g g) ^ 2 =
      (7 / 2 : ℝ) * TRes ∧ ρ_g g ≠ 0) :
    (7 / 2 : ℝ) * T1 + (1 / 2 : ℝ) * (Φ0 / ρ0) ^ 2 = 0 := by
  let phi : ℝ → ℝ := fun g ↦ if g = 0 then Φ0 else (S g).Φ / Real.sqrt g
  let r : ℝ → ℝ := fun g ↦ if g = 0 then ρ0 else ρ_g g
  let t : ℝ → ℝ := fun g ↦ if g = 0 then T0 else T_g g
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
  have hd := (hTd.const_mul (7 / 2 : ℝ)).add ((hasDerivWithinAt_mul_id_zero
    ((hΦ.continuousWithinAt.div hρc (by simpa [r] using hρ0)).pow 2)).const_mul (1 / 2))
  have hev : (fun g ↦ (7 / 2 : ℝ) * t g + (1 / 2 : ℝ) * (g * (phi g / r g) ^ 2)) =ᶠ[𝓝[Ici 0] 0]
      fun _ ↦ (7 / 2 : ℝ) * TRes := Filter.eventually_of_mem (Ico_mem_nhdsGE hg₀) fun g hg ↦ by
    rcases eq_or_lt_of_le hg.1 with rfl | hg_pos
    · simp [t, hT0]
    · obtain ⟨hbc, hr_ne⟩ := hbc_g g ⟨hg_pos, hg.2⟩
      have hsq : (Real.sqrt g) ^ 2 = g := Real.sq_sqrt hg_pos.le
      dsimp only [t, phi, r]; simp only [hg_pos.ne', ↓reduceIte]
      rw [← hbc]; field_simp [hg_pos.ne', hr_ne]; rw [hsq]; ring
  simpa [phi, r] using (hd.derivWithin huniq).symm.trans
    (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) ((7 / 2 : ℝ) * TRes)).congr_of_eventuallyEq
      hev (by simp [t, hT0])).derivWithin huniq)

/-- First-order inflow energy boundary conditions. -/
theorem asymp_inflow_energy_first_order_bc
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    (7 / 2 : ℝ) * T₁_1 0 + (1 / 2 : ℝ) * (Φ0 * TInt') ^ 2 = 0 ∧
      (7 / 2 : ℝ) * T₂_1 1 + (1 / 2 : ℝ) * Φ0 ^ 2 = 0 := by
  have hT_0 := (asymp_T_zero_order_ode hexp).1; have hT_1 := (asymp_T_zero_order_ode hexp).2.1
  have hρ_0 := (asymp_rho_zero_order_eq hexp 0 ⟨le_rfl, zero_le_one⟩).1
  have hρ_1 := (asymp_rho_zero_order_eq hexp 1 ⟨zero_le_one, le_rfl⟩).2
  rw [hT_0] at hρ_0; rw [hT_1, div_one] at hρ_1
  rcases hexp with ⟨hT, _, _, _, _, _, hΦ, hpt, g₀, hg₀, _, _, _, hsol⟩
  have h1 := asymp_inflow_energy_bc_at hg₀ (by rw [hρ_0]; positivity) hT_0 hΦ
    (hpt 0 ⟨le_rfl, zero_le_one⟩).1 (hpt 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1.continuousWithinAt
    (fun g hg ↦ ⟨(isDimlessSolution_iff.mp (hsol g hg).1).2.2.1,
      ((isDimlessSolution_iff.mp (hsol g hg).1).1.2.2 0 ⟨le_rfl, zero_le_one⟩).2.2.1.ne'⟩)
  have hr2c : ContinuousWithinAt (fun g ↦ if g = 0 then ρ₂_0 1 else (S g).ρ₂ 1) (Ici 0) 0 := by
    rw [ContinuousWithinAt, show (Ici (0 : ℝ)) = insert 0 (Ioi 0) from by
      ext x; simp [le_iff_eq_or_lt, eq_comm], nhdsWithin_insert, tendsto_sup]
    refine ⟨by simpa using tendsto_pure_nhds (fun g : ℝ ↦ if g = 0 then ρ₂_0 1 else (S g).ρ₂ 1) 0,
      ?_⟩
    simp only [↓reduceIte]; exact (hpt 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.2.congr'
      (Eventually.mono self_mem_nhdsWithin fun g hg ↦ by simp [ne_of_gt hg])
  have h2 := asymp_inflow_energy_bc_at hg₀ (by rw [hρ_1]; norm_num) hT_1 hΦ
    (hpt 1 ⟨zero_le_one, le_rfl⟩).2.1 hr2c
    (fun g hg ↦ ⟨by simpa using (isDimlessSolution_iff.mp (hsol g hg).1).2.2.2.2.1,
      ((isDimlessSolution_iff.mp (hsol g hg).1).1.2.2 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1.ne'⟩)
  rw [hρ_0, show Φ0 / (1 / TInt') = Φ0 * TInt' by field_simp [(by linarith : TInt' ≠ 0)]] at h1
  rw [hρ_1, div_one] at h2; exact ⟨h1, h2⟩

/-- First-order adiabatic inflow boundary conditions. -/
theorem asymp_inflow_adiabatic_first_order_bc
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    (7 / 5 : ℝ) * (T₁_1 0 / TInt') - (2 / 5 : ℝ) * p₁_1 0 = -(2 / 5 : ℝ) * pInt1 ∧
      (7 / 5 : ℝ) * T₂_1 1 - (2 / 5 : ℝ) * p₂_1 1 = 0 := by
  have hp1_0 := asymp_p1_zero_order_eq hexp 0 ⟨le_rfl, zero_le_one⟩
  have hT1_0 := (asymp_T_zero_order_ode hexp).1; have hT2_1 := (asymp_T_zero_order_ode hexp).2.1
  have hpInt_0 := asymp_pInt_zero_order_eq hexp
  have hp2_1 := asymp_p2_zero_order_eq_one hexp 1 ⟨zero_le_one, le_rfl⟩
  rcases hexp with ⟨hT, _, _, _, _, hpInt, _, hpt, g₀, hg₀, _, _, _, hsol⟩
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
  have hTInt_pos : 0 < TInt' := lt_trans zero_lt_one hT
  have h1 : (7 / 5 : ℝ) * (T₁_1 0 / TInt') - (2 / 5 : ℝ) * p₁_1 0 = -(2 / 5 : ℝ) * pInt1 := by
    let p1 : ℝ → ℝ := fun g ↦ if g = 0 then p₁_0 0 else (S g).p₁ 0
    let t1 : ℝ → ℝ := fun g ↦ if g = 0 then T₁_0 0 else (S g).T₁ 0
    let q : ℝ → ℝ := fun g ↦ TInt' / t1 g
    have ht1d : HasDerivWithinAt t1 (T₁_1 0) (Ici 0) 0 := (hpt 0 ⟨le_rfl, zero_le_one⟩).1
    have ht1_0 : t1 0 = TInt' := by dsimp [t1]; simp [hT1_0]
    have hq0 : q 0 = 1 := by simp [q, ht1_0, div_self hTInt_pos.ne']
    have hqd : HasDerivWithinAt q (-T₁_1 0 / TInt') (Ici 0) 0 := by
      refine ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) TInt').div ht1d
        (by rw [ht1_0]; exact hTInt_pos.ne')).congr_deriv ?_
      rw [ht1_0]; field_simp [hTInt_pos.ne']; ring
    have hrpow : HasDerivWithinAt (fun g ↦ q g ^ (7 / 2 : ℝ))
        ((7 / 2 : ℝ) * (-T₁_1 0 / TInt')) (Ici 0) 0 :=
      (hqd.rpow_const (p := (7 / 2 : ℝ)) (Or.inl (by rw [hq0]; norm_num))).congr_deriv
        (by rw [hq0, Real.one_rpow]; ring)
    have hprod : HasDerivWithinAt (fun g ↦ p1 g * q g ^ (7 / 2 : ℝ))
        (p₁_1 0 + (7 / 2 : ℝ) * (-T₁_1 0 / TInt')) (Ici 0) 0 :=
      ((hpt 0 ⟨le_rfl, zero_le_one⟩).2.2.1.mul hrpow).congr_deriv (by simp [hp1_0, hq0])
    have hev : (fun g ↦ if g = 0 then pInt0 else (S g).pInt) =ᶠ[𝓝[Ici 0] 0]
        fun g ↦ p1 g * q g ^ (7 / 2 : ℝ) := by
      filter_upwards [Ico_mem_nhdsGE hg₀] with g hg
      rcases eq_or_lt_of_le hg.1 with rfl | hg_pos
      · simp [p1, hp1_0, hpInt_0, hq0]
      · obtain ⟨hreg, hode, hbc⟩ := (isDimlessSolution_iff).mp (hsol g ⟨hg_pos, hg.2⟩).1
        have hr0 := hreg.2.2 0 ⟨le_rfl, zero_le_one⟩; have had := hbc.2.1
        rw [diatomicGamma_eq] at had; dsimp only [p1, q, t1]; simp only [hg_pos.ne', ↓reduceIte]
        exact adiabatic_rpow_elim_1 hr0.2.2.2.2.1 hr0.1 hreg.2.1 hTInt_pos
          (hode 0 ⟨le_rfl, zero_le_one⟩).1 had
    have hpInt_eq := (hpInt.derivWithin huniq).symm.trans
      ((hprod.congr_of_eventuallyEq hev (by simp [p1, hp1_0, hpInt_0, hq0])).derivWithin huniq)
    rw [neg_div] at hpInt_eq; linarith
  have h2 : (7 / 5 : ℝ) * T₂_1 1 - (2 / 5 : ℝ) * p₂_1 1 = 0 := by
    let t2 : ℝ → ℝ := fun g ↦ if g = 0 then T₂_0 1 else (S g).T₂ 1
    have ht2_0 : t2 0 = 1 := by dsimp [t2]; simp [hT2_1]
    have ht2_d : HasDerivWithinAt t2 (T₂_1 1) (Ici 0) 0 := (hpt 1 ⟨zero_le_one, le_rfl⟩).2.1
    have hrpow : HasDerivWithinAt (fun g ↦ t2 g ^ (7 / 2 : ℝ)) ((7 / 2 : ℝ) * T₂_1 1) (Ici 0) 0 :=
      (ht2_d.rpow_const (p := (7 / 2 : ℝ))
        (Or.inl (by rw [ht2_0]; norm_num))).congr_deriv (by rw [ht2_0, Real.one_rpow]; ring)
    have hev : (fun g ↦ if g = 0 then p₂_0 1 else (S g).p₂ 1) =ᶠ[𝓝[Ici 0] 0]
        fun g ↦ t2 g ^ (7 / 2 : ℝ) := Filter.eventually_of_mem (Ico_mem_nhdsGE hg₀) fun g hg ↦ by
      rcases eq_or_lt_of_le hg.1 with rfl | hg_pos
      · simp [hp2_1, ht2_0]
      · obtain ⟨hreg, hode, hbc⟩ := (isDimlessSolution_iff).mp (hsol g ⟨hg_pos, hg.2⟩).1
        have hr1 := hreg.2.2 1 ⟨zero_le_one, le_rfl⟩; have had := hbc.2.2.2.1
        rw [diatomicGamma_eq] at had; dsimp only [t2]; simp only [hg_pos.ne', ↓reduceIte]
        exact adiabatic_rpow_elim_2 hr1.2.2.2.2.2 hr1.2.1 (hode 1 ⟨zero_le_one, le_rfl⟩).2.1 had
    have hp2_eq := ((hpt 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1.derivWithin huniq).symm.trans
      ((hrpow.congr_of_eventuallyEq hev (by simp [hp2_1, ht2_0])).derivWithin huniq)
    linarith
  exact ⟨h1, h2⟩

/-- Eliminated first-order inflow pressures. -/
theorem asymp_inflow_pressure_first_order_bc
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    p₁_1 0 = pInt1 - (TInt' / 2) * Φ0 ^ 2 ∧ p₂_1 1 = -(1 / 2 : ℝ) * Φ0 ^ 2 := by
  have hT := hexp.1; obtain ⟨he1, he2⟩ := asymp_inflow_energy_first_order_bc hexp
  obtain ⟨ha1, ha2⟩ := asymp_inflow_adiabatic_first_order_bc hexp
  have hT_ne : TInt' ≠ 0 := (lt_trans zero_lt_one hT).ne'
  have h1 : p₁_1 0 = pInt1 - (TInt' / 2) * Φ0 ^ 2 := by
    have hcomb : 2 * ((7 / 2 : ℝ) * T₁_1 0 + (1 / 2 : ℝ) * (Φ0 * TInt') ^ 2) -
        5 * TInt' * ((7 / 5 : ℝ) * (T₁_1 0 / TInt') - (2 / 5 : ℝ) * p₁_1 0) =
        2 * 0 - 5 * TInt' * (-(2 / 5 : ℝ) * pInt1) := by rw [he1, ha1]
    apply mul_left_cancel₀ (by positivity : 2 * TInt' ≠ 0)
    nlinarith [hcomb, mul_div_cancel₀ (T₁_1 0) hT_ne]
  exact ⟨h1, by linarith⟩

private lemma asymp_momentum_first_order_tube {Φ0 Φ1 g₀ c M : ℝ} {S : ℝ → DimlessState}
    {p_g ρ_g : ℝ → ℝ → ℝ} {p0 p1 ρ0 T0 : ℝ → ℝ} (hg₀ : 0 < g₀) (hc : 0 < c)
    (hp_eq : p0 1 = 1 ∧ p0 0 = 1) (hρ0_eq : ρ0 1 = 1 / T0 1 ∧ ρ0 0 = 1 / T0 0)
    (hT_pos : 0 < T0 1 ∧ 0 < T0 0)
    (hΦ : HasDerivWithinAt (fun g ↦ if g = 0 then Φ0 else (S g).Φ / Real.sqrt g) Φ1 (Ici 0) 0)
    (hp1_d : HasDerivWithinAt (fun g ↦ if g = 0 then p0 1 else p_g g 1) (p1 1) (Ici 0) 0)
    (hp0_d : HasDerivWithinAt (fun g ↦ if g = 0 then p0 0 else p_g g 0) (p1 0) (Ici 0) 0)
    (hρ_lim : ∀ x ∈ Icc 0 1, Tendsto (fun g ↦ ρ_g g x) (𝓝[>] 0) (𝓝 (ρ0 x)))
    (hρ_cont : ∀ g ∈ Ioo 0 g₀, ContinuousOn (ρ_g g) (Icc 0 1))
    (hρ_bd : ∀ g ∈ Ioo 0 g₀, ∀ x ∈ Icc 0 1, c ≤ ρ_g g x ∧ ρ_g g x ≤ M)
    (hmom : ∀ g ∈ Ioo 0 g₀, ∀ x ∈ Icc 0 1,
      HasDerivWithinAt (fun y ↦ p_g g y + (S g).Φ ^ 2 / ρ_g g y) (-ρ_g g x * g) (Icc 0 1) x) :
    p1 1 - p1 0 = -(Φ0 ^ 2) * (T0 1 - T0 0) - ∫ z in (0 : ℝ)..1, ρ0 z := by
  have hΦ_lim := tendsto_nhdsGT_ext hΦ
  have hp_diff : Tendsto (fun g ↦ (p_g g 1 - p_g g 0) / g) (𝓝[>] 0) (𝓝 (p1 1 - p1 0)) := by
    refine ((tendsto_slope_nhdsGT_ext hp1_d).sub (tendsto_slope_nhdsGT_ext hp0_d)).congr'
      (Eventually.of_forall fun g ↦ ?_); rw [hp_eq.1, hp_eq.2]; ring
  have hk1 := (hΦ_lim.pow 2).div (hρ_lim 1 ⟨zero_le_one, le_rfl⟩)
    (by rw [hρ0_eq.1, one_div]; exact inv_ne_zero hT_pos.1.ne')
  have hk0 := (hΦ_lim.pow 2).div (hρ_lim 0 ⟨le_rfl, zero_le_one⟩)
    (by rw [hρ0_eq.2, one_div]; exact inv_ne_zero hT_pos.2.ne')
  have hRHS : Tendsto (fun g ↦ -∫ x in (0 : ℝ)..1, ρ_g g x) (𝓝[>] 0)
      (𝓝 (-∫ x in (0 : ℝ)..1, ρ0 x)) := by
    refine Tendsto.neg (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_)
    · filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg; rw [uIoc_of_le zero_le_one]
      exact ((hρ_cont g hg).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
      refine Eventually.of_forall fun x hx ↦ ?_; rw [uIoc_of_le zero_le_one] at hx
      have hbd := hρ_bd g hg x (Ioc_subset_Icc_self hx)
      rw [Real.norm_of_nonneg (hc.le.trans hbd.1)]; exact hbd.2.trans (le_max_left M 0)
    · refine Eventually.of_forall fun x hx ↦ ?_; rw [uIoc_of_le zero_le_one] at hx
      exact hρ_lim x (Ioc_subset_Icc_self hx)
  have hev : ∀ᶠ g in 𝓝[>] 0, (p_g g 1 - p_g g 0) / g + (((S g).Φ / Real.sqrt g) ^ 2 / ρ_g g 1 -
      ((S g).Φ / Real.sqrt g) ^ 2 / ρ_g g 0) = -∫ x in (0 : ℝ)..1, ρ_g g x := by
    filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ zero_le_one (hmom g hg) ((hρ_cont g hg).neg.mul continuousOn_const)
    rw [show (fun x ↦ -ρ_g g x * g) = fun x ↦ (-g) * ρ_g g x by ext x; ring,
      intervalIntegral.integral_const_mul] at hftc
    have hdiv := congrArg (· / g) hftc.symm
    change ((p_g g 1 + (S g).Φ ^ 2 / ρ_g g 1) - (p_g g 0 + (S g).Φ ^ 2 / ρ_g g 0)) / g =
      (-g * ∫ x in (0 : ℝ)..1, ρ_g g x) / g at hdiv
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hg.1.ne'] at hdiv
    have hr1 : ρ_g g 1 ≠ 0 := (hc.trans_le (hρ_bd g hg 1 ⟨zero_le_one, le_rfl⟩).1).ne'
    have hr0 : ρ_g g 0 ≠ 0 := (hc.trans_le (hρ_bd g hg 0 ⟨le_rfl, zero_le_one⟩).1).ne'
    rw [← hdiv, div_pow, Real.sq_sqrt hg.1.le]; field_simp [hg.1.ne', hr1, hr0]; ring
  have hEq := tendsto_nhds_unique ((hp_diff.add (hk1.sub hk0)).congr' hev) hRHS
  rw [hρ0_eq.1, hρ0_eq.2, one_div, one_div, div_inv_eq_mul, div_inv_eq_mul] at hEq; linarith

/-- Integrated $O(g')$ momentum balance in both tubes. -/
theorem asymp_momentum_first_order_integral
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    (p₁_1 1 - p₁_1 0 = -(Φ0 ^ 2) * (T₁_0 1 - T₁_0 0) - ∫ z in (0 : ℝ)..1, ρ₁_0 z) ∧
      (p₂_1 1 - p₂_1 0 = -(Φ0 ^ 2) * (T₂_0 1 - T₂_0 0) - ∫ z in (0 : ℝ)..1, ρ₂_0 z) := by
  have hp1_0 := asymp_p1_zero_order_eq hexp 0 ⟨le_rfl, zero_le_one⟩
  have hp1_1 := asymp_p1_zero_order_eq hexp 1 ⟨zero_le_one, le_rfl⟩
  have hp2_0 := asymp_p2_zero_order_eq_one hexp 0 ⟨le_rfl, zero_le_one⟩
  have hp2_1 := asymp_p2_zero_order_eq_one hexp 1 ⟨zero_le_one, le_rfl⟩
  have hT := asymp_T_zero_order_eq hexp
  have hρ_0 := asymp_rho_zero_order_eq hexp 0 ⟨le_rfl, zero_le_one⟩
  have hρ_1 := asymp_rho_zero_order_eq hexp 1 ⟨zero_le_one, le_rfl⟩
  rcases hexp with ⟨hT_gt, hσ, hΦ0, _, _, _, hΦ, hpt, g₀, hg₀, c, M, hc, hsol⟩
  exact ⟨asymp_momentum_first_order_tube hg₀ hc ⟨hp1_1, hp1_0⟩ ⟨hρ_1.1, hρ_0.1⟩
      ⟨(hT 1 ⟨zero_le_one, le_rfl⟩).1 ▸ asympTemp1_pos hT_gt hσ hΦ0 le_rfl,
       (hT 0 ⟨le_rfl, zero_le_one⟩).1 ▸ asympTemp1_pos hT_gt hσ hΦ0 zero_le_one⟩ hΦ
      (hpt 1 ⟨zero_le_one, le_rfl⟩).2.2.1 (hpt 0 ⟨le_rfl, zero_le_one⟩).2.2.1
      (fun x hx ↦ tendsto_nhdsGT_ext (hpt x hx).2.2.2.2.1) (fun g hg ↦ (hsol g hg).2.2.2.1)
      (fun g hg x hx ↦ ⟨((hsol g hg).2.2.2.2.2.2.2 x hx).1,
        ((hsol g hg).2.2.2.2.2.2.2 x hx).2.2.1⟩)
      (fun g hg x hx ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 x hx).2.2.1),
    asymp_momentum_first_order_tube hg₀ hc ⟨hp2_1, hp2_0⟩ ⟨hρ_1.2, hρ_0.2⟩
      ⟨(hT 1 ⟨zero_le_one, le_rfl⟩).2 ▸ asympTemp2_pos hT_gt hσ hΦ0 le_rfl,
       (hT 0 ⟨le_rfl, zero_le_one⟩).2 ▸ asympTemp2_pos hT_gt hσ hΦ0 zero_le_one⟩ hΦ
      (hpt 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1 (hpt 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1
      (fun x hx ↦ (hpt x hx).2.2.2.2.2) (fun g hg ↦ (hsol g hg).2.2.2.2.1)
      (fun g hg x hx ↦ ⟨((hsol g hg).2.2.2.2.2.2.2 x hx).2.1,
        ((hsol g hg).2.2.2.2.2.2.2 x hx).2.2.2.1⟩)
      (fun g hg x hx ↦ ((isDimlessSolution_iff.mp (hsol g hg).1).2.1 x hx).2.2.2.1)⟩

/-- First-order interior pressure formula from tube 1. -/
theorem asymp_pInt_first_order_eq_tube1
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    pInt1 = Φ0 ^ 2 * (TInt' / 2 - (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0) +
      ∫ z in (0 : ℝ)..1, 1 / asympTemp1 TInt' σ0 Φ0 z := by
  have hout := (asymp_outflow_first_order_bc hexp).1
  have hin := (asymp_inflow_pressure_first_order_bc hexp).1
  have hmom := (asymp_momentum_first_order_integral hexp).1
  have hT := asymp_T_zero_order_eq hexp; have hρ := asymp_rho_zero_order_eq hexp
  have hTdiff : T₁_0 1 - T₁_0 0 = -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 := by
    rw [(hT 1 ⟨zero_le_one, le_rfl⟩).1, (hT 0 ⟨le_rfl, zero_le_one⟩).1, asympTemp1_apply,
      asympTemp1_apply]; ring
  have hint_eq : ∫ z in (0 : ℝ)..1, ρ₁_0 z = ∫ z in (0 : ℝ)..1, 1 / asympTemp1 TInt' σ0 Φ0 z :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le zero_le_one] at hz; rw [(hρ z hz).1, (hT z hz).1]
  rw [hout, hin, hTdiff, hint_eq] at hmom; linarith

/-- First-order interior pressure formula from tube 2. -/
theorem asymp_pInt_first_order_eq_tube2
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    pInt1 = Φ0 ^ 2 * (-(1 / 2 : ℝ) - (2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0) +
      ∫ z in (0 : ℝ)..1, 1 / asympTemp2 TInt' σ0 Φ0 z := by
  have hout := (asymp_outflow_first_order_bc hexp).2
  have hin := (asymp_inflow_pressure_first_order_bc hexp).2
  have hmom := (asymp_momentum_first_order_integral hexp).2
  have hT := asymp_T_zero_order_eq hexp; have hρ := asymp_rho_zero_order_eq hexp
  have hTdiff : T₂_0 1 - T₂_0 0 = -(2 / 7 : ℝ) * (σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0 := by
    rw [(hT 1 ⟨zero_le_one, le_rfl⟩).2, (hT 0 ⟨le_rfl, zero_le_one⟩).2, asympTemp2_apply,
      asympTemp2_apply]; ring
  have hint_eq : ∫ z in (0 : ℝ)..1, ρ₂_0 z = ∫ z in (0 : ℝ)..1, 1 / asympTemp2 TInt' σ0 Φ0 z :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le zero_le_one] at hz; rw [(hρ z hz).2, (hT z hz).2]
  rw [hout, hin, hTdiff, hint_eq] at hmom; linarith

/-- Compatibility equation determining the leading-order mass flux $\Phi^{(0)}$. -/
theorem asymp_flux_compatibility
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    asympFluxLHS TInt' Φ0 = asympFluxRHS TInt' σ0 Φ0 := by
  have h1 := asymp_pInt_first_order_eq_tube1 hexp
  have h2 := asymp_pInt_first_order_eq_tube2 hexp; rcases hexp with ⟨hT, hσ, hΦ0, _⟩
  have hc1 : IntervalIntegrable (fun z ↦ 1 / asympTemp1 TInt' σ0 Φ0 z) volume 0 1 :=
    (continuousOn_const.div (asympTemp1_continuous TInt' σ0 Φ0).continuousOn fun (z : ℝ)
      (hz : z ∈ Icc 0 1) ↦ (asympTemp1_pos hT hσ hΦ0 hz.2).ne').intervalIntegrable_of_Icc
      zero_le_one
  have hc2 : IntervalIntegrable (fun z ↦ 1 / asympTemp2 TInt' σ0 Φ0 z) volume 0 1 :=
    (continuousOn_const.div (asympTemp2_continuous TInt' σ0 Φ0).continuousOn fun (z : ℝ)
      (hz : z ∈ Icc 0 1) ↦ (asympTemp2_pos hT hσ hΦ0 hz.2).ne').intervalIntegrable_of_Icc
      zero_le_one
  rw [asympFluxLHS_apply, asympFluxRHS_apply, intervalIntegral.integral_sub hc2 hc1]; linarith

/-- Asymptotic efficiency invariance: along any small-gravity asymptotic expansion family with
$\sigma' = \sqrt{g'}\,\sigma_0$, the dimensionless heat exchanger efficiency converges to
`asympEfficiencyRatio σ0 Φ0` as $g' \to 0^+$. -/
theorem tendsto_dimlessEfficiency_asymp
    (hexp : IsAsympExpansionFamily TInt' σ0 S T₁_0 T₂_0 p₁_0 p₂_0 ρ₁_0 ρ₂_0
      T₁_1 T₂_1 p₁_1 p₂_1 ρ₁_1 pInt0 pInt1 Φ0 Φ1) :
    Tendsto (fun g' ↦ dimlessEfficiency (asympParams TInt' σ0 g') (S g'))
      (𝓝[>] 0) (𝓝 (asympEfficiencyRatio σ0 Φ0)) := by
  have hT_eq := asymp_T_zero_order_eq hexp
  rcases hexp with ⟨hT, hσ, hΦ0, _, _, _, hΦ, hpt, g₀, hg₀, _, M, _, hsol⟩
  have hΦ_lim := tendsto_nhdsGT_ext hΦ
  have hInt_lim : Tendsto (fun g ↦ ∫ z in (0 : ℝ)..1, ((S g).T₁ z - (S g).T₂ z))
      (𝓝[>] 0) (𝓝 (∫ z in (0 : ℝ)..1, (T₁_0 z - T₂_0 z))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * max M 0)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg; rw [uIoc_of_le zero_le_one]
      exact (((hsol g hg).2.1.sub (hsol g hg).2.2.1).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
      refine Eventually.of_forall fun z hz ↦ ?_; rw [uIoc_of_le zero_le_one] at hz
      have hbd := (hsol g hg).2.2.2.2.2.2.2 z (Ioc_subset_Icc_self hz); rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hbd.2.2.2.2.1, hbd.2.2.2.2.2, le_max_left M 0])
    · refine Eventually.of_forall fun z hz ↦ ?_; rw [uIoc_of_le zero_le_one] at hz
      exact (tendsto_nhdsGT_ext (hpt z (Ioc_subset_Icc_self hz)).1).sub
        (tendsto_nhdsGT_ext (hpt z (Ioc_subset_Icc_self hz)).2.1)
  have hInt_val : ∫ z in (0 : ℝ)..1, (T₁_0 z - T₂_0 z) = asympTempDiff TInt' σ0 Φ0 := by
    have hden : 1 + (2 / 7 : ℝ) * σ0 / Φ0 ≠ 0 := by positivity
    rw [show ∫ z in (0 : ℝ)..1, (T₁_0 z - T₂_0 z) =
        ∫ _ in (0 : ℝ)..1, asympTempDiff TInt' σ0 Φ0 from
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [uIcc_of_le zero_le_one] at hz
        rw [(hT_eq z hz).1, (hT_eq z hz).2, asympTemp1_sub_asympTemp2 TInt' σ0 Φ0 hden z],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [hInt_val] at hInt_lim
  have hratio := (((tendsto_const_nhds (x := σ0)).div hΦ_lim hΦ0.ne').mul hInt_lim).div
    (tendsto_const_nhds.sub (nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)) :
      Tendsto (fun g ↦ (7 / 2 : ℝ) * (TInt' - 1) - g)
        (𝓝[>] 0) (𝓝 ((7 / 2 : ℝ) * (TInt' - 1) - 0))) (by linarith)
  have hlim_eq : ((σ0 / Φ0) * asympTempDiff TInt' σ0 Φ0) / ((7 / 2 : ℝ) * (TInt' - 1) - 0) =
      asympEfficiencyRatio σ0 Φ0 := by
    have hden : 1 + (2 / 7 : ℝ) * σ0 / Φ0 ≠ 0 := by positivity
    rw [asympTempDiff_apply, asympEfficiencyRatio_apply]
    field_simp [hden, (by linarith : TInt' - 1 ≠ 0), hΦ0.ne']; ring
  rw [hlim_eq] at hratio
  refine hratio.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hg₀] with g hg
  have hsq_pos := Real.sqrt_pos.mpr hg.1
  have hΦ_pos := (isDimlessSolution_iff.mp (hsol g hg).1).1.1
  rw [dimlessEfficiency_apply, dimlessHeatExchangeRate_apply, dimlessZeroHeatPower_apply,
    asympParams_TInt', asympParams_g', asympParams_σ', intervalIntegral.integral_const_mul]
  simp only [Pi.div_apply]; field_simp [hsq_pos.ne', hΦ_pos.ne']

end HierarchyTheorems

end ExpansionHierarchy

end Papers.arxiv_2605_15409
