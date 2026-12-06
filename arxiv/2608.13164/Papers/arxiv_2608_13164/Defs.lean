module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Problem Statement and Non-Dimensionalization of MCV Heat Conduction

This module formalizes the physical problem statement and dimensionless scaling of Mátyás Szücs and
Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`, Section II `probstatprep` and Section IV):

* Physical scales (`thermalDiffusivity`, `diffusiveTimeScale`), non-dimensional variables and
  fields (`dimlessPos`, `dimlessTime`, `dimlessTemp`, `dimlessFlux`), dimensionless relaxation time
  `dimlessTau` (`\hat{τ}`), Biot number `biotNumber` (`Bi`), and the sample-size-independent
  identity expressing `\hat{τ} Bi^2` as the ratio of `\tau` to the boundary heat-transfer time
  scale `(λ / α)^2 / a`.
* Classical solution predicates `SolvesDimensionalMCV` and `SolvesDimensionlessMCV` for the
  one-dimensional Maxwell--Cattaneo--Vernotte initial-boundary value problem with adiabatic left
  boundary (`x = 0`) and convective heat-transfer right boundary (`x = X`), together with their
  exact chain-rule equivalence `solvesDimensionalMCV_iff_dimensionless`.

## Main declarations

* `Papers.arxiv_2608_13164.thermalDiffusivity`, `diffusiveTimeScale`, `dimlessPos`, `dimlessTime`,
  `dimlessTemp`, `dimlessFlux`, `dimlessTau`, `biotNumber`
* `Papers.arxiv_2608_13164.dimlessTau_mul_biotNumber_sq`
* `Papers.arxiv_2608_13164.SolvesDimensionalMCV`, `SolvesDimensionlessMCV`,
  `solvesDimensionalMCV_iff_dimensionless`

## Source correspondence

* `mcv-dual.tex`, Section II (`probstatprep`), eqs. `eq:bal-e`–`ftk` (lines 505–587)
* `mcv-dual.tex`, Section IV (lines 1593–1595)

## Formalization Notes

None in the definitions and scaling identities of this module.
-/

public section

namespace Papers.arxiv_2608_13164

open Set

/-! ### Dimensionless scaling and initial-boundary value problem -/

/-- Thermal diffusivity `a = λ / (ρ c)` (`mcv-dual.tex`, line 564). -/
@[nolint defsWithUnderscore]
noncomputable def thermalDiffusivity (ρ c lam : ℝ) : ℝ :=
  lam / (ρ * c)

@[simp]
theorem thermalDiffusivity_apply (ρ c lam : ℝ) :
    thermalDiffusivity ρ c lam = lam / (ρ * c) := by
  rfl

/-- Diffusive characteristic time scale `t_diff = X^2 / a` (`mcv-dual.tex`, lines 558, 1944). -/
@[nolint defsWithUnderscore]
noncomputable def diffusiveTimeScale (ρ c lam X : ℝ) : ℝ :=
  X ^ 2 / thermalDiffusivity ρ c lam

@[simp]
theorem diffusiveTimeScale_apply (ρ c lam X : ℝ) :
    diffusiveTimeScale ρ c lam X = X ^ 2 / thermalDiffusivity ρ c lam := by
  rfl

/-- Dimensionless spatial coordinate `\hat{x} = x / X` (`mcv-dual.tex`, eq. `nondim`). -/
@[nolint defsWithUnderscore]
noncomputable def dimlessPos (X x : ℝ) : ℝ :=
  x / X

@[simp]
theorem dimlessPos_apply (X x : ℝ) : dimlessPos X x = x / X := by
  rfl

/-- Dimensionless time `\hat{t} = t / (X^2 / a)` (`mcv-dual.tex`, eq. `nondim`). -/
@[nolint defsWithUnderscore]
noncomputable def dimlessTime (ρ c lam X t : ℝ) : ℝ :=
  t / diffusiveTimeScale ρ c lam X

@[simp]
theorem dimlessTime_apply (ρ c lam X t : ℝ) :
    dimlessTime ρ c lam X t = t / diffusiveTimeScale ρ c lam X := by
  rfl

/-- Dimensionless temperature excess `ϑ = (T - T_∞) / Θ_u` (`mcv-dual.tex`, eq. `nondim`). -/
@[nolint defsWithUnderscore]
noncomputable def dimlessTemp (T_inf Θ_u T_val : ℝ) : ℝ :=
  (T_val - T_inf) / Θ_u

@[simp]
theorem dimlessTemp_apply (T_inf Θ_u T_val : ℝ) :
    dimlessTemp T_inf Θ_u T_val = (T_val - T_inf) / Θ_u := by
  rfl

/-- Dimensionless heat current density `χ = q / (λ Θ_u / X)` (`mcv-dual.tex`, eq. `nondim`). -/
@[nolint defsWithUnderscore]
noncomputable def dimlessFlux (lam X Θ_u q_val : ℝ) : ℝ :=
  q_val / (lam * (Θ_u / X))

@[simp]
theorem dimlessFlux_apply (lam X Θ_u q_val : ℝ) :
    dimlessFlux lam X Θ_u q_val = q_val / (lam * (Θ_u / X)) := by
  rfl

/-- Dimensionless relaxation time `\hat{τ} = τ / (X^2 / a)` (`mcv-dual.tex`, lines 581–584). -/
@[nolint defsWithUnderscore]
noncomputable def dimlessTau (ρ c τ lam X : ℝ) : ℝ :=
  τ / diffusiveTimeScale ρ c lam X

@[simp]
theorem dimlessTau_apply (ρ c τ lam X : ℝ) :
    dimlessTau ρ c τ lam X = τ / diffusiveTimeScale ρ c lam X := by
  rfl

/-- Biot number `Bi = X / (λ / α)` (`mcv-dual.tex`, line 586). -/
@[nolint defsWithUnderscore]
noncomputable def biotNumber (lam α X : ℝ) : ℝ :=
  X / (lam / α)

@[simp]
theorem biotNumber_apply (lam α X : ℝ) : biotNumber lam α X = X / (lam / α) := by
  rfl

/-- Positivity of thermal diffusivity for positive material parameters. -/
theorem thermalDiffusivity_pos {ρ c lam : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam) :
    0 < thermalDiffusivity ρ c lam :=
  div_pos hlam (mul_pos hρ hc)

/-- Positivity of the diffusive characteristic time scale. -/
theorem diffusiveTimeScale_pos {ρ c lam X : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam)
    (hX : 0 < X) : 0 < diffusiveTimeScale ρ c lam X :=
  div_pos (sq_pos_of_pos hX) (thermalDiffusivity_pos hρ hc hlam)

/-- Positivity of the dimensionless relaxation time `\hat{τ} > 0` (`mcv-dual.tex`, line 584). -/
theorem dimlessTau_pos {ρ c τ lam X : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hτ : 0 < τ)
    (hlam : 0 < lam) (hX : 0 < X) : 0 < dimlessTau ρ c τ lam X :=
  div_pos hτ (diffusiveTimeScale_pos hρ hc hlam hX)

/-- Positivity of the Biot number `Bi > 0` (`mcv-dual.tex`, line 586). -/
theorem biotNumber_pos {lam α X : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hX : 0 < X) :
    0 < biotNumber lam α X :=
  div_pos hX (div_pos hlam hα)

/-- Sample-size-independent representation of `\hat{τ} Bi^2` as the ratio of the relaxation time
`τ` to the boundary heat-transfer time scale `(λ / α)^2 / a`
(`mcv-dual.tex`, Section IV, lines 1593–1595). -/
theorem dimlessTau_mul_biotNumber_sq {ρ c τ lam α X : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (hlam : lam ≠ 0) (hα : α ≠ 0) (hX : X ≠ 0) :
    dimlessTau ρ c τ lam X * (biotNumber lam α X) ^ 2 =
      τ / ((lam / α) ^ 2 / thermalDiffusivity ρ c lam) := by
  simp only [dimlessTau_apply, biotNumber_apply, diffusiveTimeScale_apply,
    thermalDiffusivity_apply]
  field_simp

/-- Classical solution predicate for the dimensional MCV initial-boundary value problem on
`t ∈ [0, ∞)` and `x ∈ [0, X]` (`mcv-dual.tex`, eqs. `eq:bal-e`–`eq:IC-q`, lines 518–550). -/
@[nolint defsWithUnderscore]
def SolvesDimensionalMCV (ρ c τ lam α X T_inf : ℝ) (T₀ q₀ : ℝ → ℝ)
    (T q : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) X,
    DifferentiableWithinAt ℝ (fun s ↦ T s x) (Ici 0) t ∧
    DifferentiableWithinAt ℝ (fun s ↦ q s x) (Ici 0) t ∧
    DifferentiableWithinAt ℝ (fun y ↦ T t y) (Icc 0 X) x ∧
    DifferentiableWithinAt ℝ (fun y ↦ q t y) (Icc 0 X) x ∧
    ρ * c * derivWithin (fun s ↦ T s x) (Ici 0) t =
      -derivWithin (fun y ↦ q t y) (Icc 0 X) x ∧
    τ * derivWithin (fun s ↦ q s x) (Ici 0) t + q t x =
      -lam * derivWithin (fun y ↦ T t y) (Icc 0 X) x) ∧
  (∀ t ∈ Ici (0 : ℝ), q t 0 = 0 ∧ q t X = α * (T t X - T_inf)) ∧
  (∀ x ∈ Icc (0 : ℝ) X, T 0 x = T₀ x ∧ q 0 x = q₀ x)

@[simp]
theorem solvesDimensionalMCV_iff (ρ c τ lam α X T_inf : ℝ) (T₀ q₀ : ℝ → ℝ)
    (T q : ℝ → ℝ → ℝ) :
    SolvesDimensionalMCV ρ c τ lam α X T_inf T₀ q₀ T q ↔
      (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) X,
        DifferentiableWithinAt ℝ (fun s ↦ T s x) (Ici 0) t ∧
        DifferentiableWithinAt ℝ (fun s ↦ q s x) (Ici 0) t ∧
        DifferentiableWithinAt ℝ (fun y ↦ T t y) (Icc 0 X) x ∧
        DifferentiableWithinAt ℝ (fun y ↦ q t y) (Icc 0 X) x ∧
        ρ * c * derivWithin (fun s ↦ T s x) (Ici 0) t =
          -derivWithin (fun y ↦ q t y) (Icc 0 X) x ∧
        τ * derivWithin (fun s ↦ q s x) (Ici 0) t + q t x =
          -lam * derivWithin (fun y ↦ T t y) (Icc 0 X) x) ∧
      (∀ t ∈ Ici (0 : ℝ), q t 0 = 0 ∧ q t X = α * (T t X - T_inf)) ∧
      (∀ x ∈ Icc (0 : ℝ) X, T 0 x = T₀ x ∧ q 0 x = q₀ x) :=
  Iff.rfl

/-- Classical solution predicate for the dimensionless MCV initial-boundary value problem on
`\hat{t} ∈ [0, ∞)` and `\hat{x} ∈ [0, 1]` (`mcv-dual.tex`, eqs. `eq:MCV-nondim-1`–`ftk`,
lines 570–580), polymorphic over `𝕜` (`ℝ` or `ℂ`) so it applies both to physical real fields and
complex eigenmodes. -/
@[nolint defsWithUnderscore]
def SolvesDimensionlessMCV {𝕜 : Type*} [RCLike 𝕜] (τHat Bi : ℝ) (ϑ₀ χ₀ : ℝ → 𝕜)
    (ϑ χ : ℝ → ℝ → 𝕜) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun s ↦ ϑ s x) (Ici 0) t ∧
    DifferentiableWithinAt ℝ (fun s ↦ χ s x) (Ici 0) t ∧
    DifferentiableWithinAt ℝ (fun y ↦ ϑ t y) (Icc 0 1) x ∧
    DifferentiableWithinAt ℝ (fun y ↦ χ t y) (Icc 0 1) x ∧
    derivWithin (fun s ↦ ϑ s x) (Ici 0) t =
      -derivWithin (fun y ↦ χ t y) (Icc 0 1) x ∧
    (τHat : 𝕜) * derivWithin (fun s ↦ χ s x) (Ici 0) t + χ t x =
      -derivWithin (fun y ↦ ϑ t y) (Icc 0 1) x) ∧
  (∀ t ∈ Ici (0 : ℝ), χ t 0 = 0 ∧ χ t 1 = (Bi : 𝕜) * ϑ t 1) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ϑ 0 x = ϑ₀ x ∧ χ 0 x = χ₀ x)

@[simp]
theorem solvesDimensionlessMCV_iff {𝕜 : Type*} [RCLike 𝕜] (τHat Bi : ℝ) (ϑ₀ χ₀ : ℝ → 𝕜)
    (ϑ χ : ℝ → ℝ → 𝕜) :
    SolvesDimensionlessMCV τHat Bi ϑ₀ χ₀ ϑ χ ↔
      (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
        DifferentiableWithinAt ℝ (fun s ↦ ϑ s x) (Ici 0) t ∧
        DifferentiableWithinAt ℝ (fun s ↦ χ s x) (Ici 0) t ∧
        DifferentiableWithinAt ℝ (fun y ↦ ϑ t y) (Icc 0 1) x ∧
        DifferentiableWithinAt ℝ (fun y ↦ χ t y) (Icc 0 1) x ∧
        derivWithin (fun s ↦ ϑ s x) (Ici 0) t =
          -derivWithin (fun y ↦ χ t y) (Icc 0 1) x ∧
        (τHat : 𝕜) * derivWithin (fun s ↦ χ s x) (Ici 0) t + χ t x =
          -derivWithin (fun y ↦ ϑ t y) (Icc 0 1) x) ∧
      (∀ t ∈ Ici (0 : ℝ), χ t 0 = 0 ∧ χ t 1 = (Bi : 𝕜) * ϑ t 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ϑ 0 x = ϑ₀ x ∧ χ 0 x = χ₀ x) :=
  Iff.rfl

private theorem derivWithin_Ici_comp_mul {f : ℝ → ℝ} {k t : ℝ} (hk : 0 < k) (ht : t ∈ Ici (0 : ℝ))
    (hf : DifferentiableWithinAt ℝ f (Ici 0) (t * k)) :
    DifferentiableWithinAt ℝ (fun s ↦ f (s * k)) (Ici 0) t ∧
      derivWithin (fun s ↦ f (s * k)) (Ici 0) t = derivWithin f (Ici 0) (t * k) * k := by
  have hmaps : MapsTo (fun s : ℝ ↦ s * k) (Ici 0) (Ici 0) := fun s hs ↦
    mul_nonneg hs hk.le
  have hmul : HasDerivWithinAt (fun s : ℝ ↦ s * k) k (Ici 0) t := by
    simpa using (hasDerivAt_id t).mul_const k |>.hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun s ↦ f (s * k)) (derivWithin f (Ici 0) (t * k) * k)
      (Ici 0) t := hf.hasDerivWithinAt.comp t hmul hmaps
  exact ⟨hcomp.differentiableWithinAt, hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)⟩

private theorem derivWithin_Icc_comp_mul {f : ℝ → ℝ} {X x : ℝ} (hX : 0 < X)
    (hx : x ∈ Icc (0 : ℝ) 1) (hf : DifferentiableWithinAt ℝ f (Icc 0 X) (x * X)) :
    DifferentiableWithinAt ℝ (fun y ↦ f (y * X)) (Icc 0 1) x ∧
      derivWithin (fun y ↦ f (y * X)) (Icc 0 1) x = derivWithin f (Icc 0 X) (x * X) * X := by
  have hmaps : MapsTo (fun y : ℝ ↦ y * X) (Icc 0 1) (Icc 0 X) := fun y hy ↦
    ⟨mul_nonneg hy.1 hX.le, by nlinarith [hy.2]⟩
  have hmul : HasDerivWithinAt (fun y : ℝ ↦ y * X) X (Icc 0 1) x := by
    simpa using (hasDerivAt_id x).mul_const X |>.hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun y ↦ f (y * X)) (derivWithin f (Icc 0 X) (x * X) * X)
      (Icc 0 1) x := hf.hasDerivWithinAt.comp x hmul hmaps
  exact ⟨hcomp.differentiableWithinAt, hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩

private theorem derivWithin_Ici_affine {f : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hf : DifferentiableWithinAt ℝ f (Ici 0) t) :
    DifferentiableWithinAt ℝ (fun s ↦ (f s - a) / b) (Ici 0) t ∧
      derivWithin (fun s ↦ (f s - a) / b) (Ici 0) t = derivWithin f (Ici 0) t / b := by
  have h : HasDerivWithinAt (fun s ↦ (f s - a) / b) (derivWithin f (Ici 0) t / b) (Ici 0) t :=
    (hf.hasDerivWithinAt.sub_const a).div_const b
  exact ⟨h.differentiableWithinAt, h.derivWithin (uniqueDiffOn_Ici 0 t ht)⟩

private theorem derivWithin_Icc_affine {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) x) :
    DifferentiableWithinAt ℝ (fun y ↦ (f y - a) / b) (Icc 0 1) x ∧
      derivWithin (fun y ↦ (f y - a) / b) (Icc 0 1) x = derivWithin f (Icc 0 1) x / b := by
  have h : HasDerivWithinAt (fun y ↦ (f y - a) / b) (derivWithin f (Icc 0 1) x / b) (Icc 0 1) x :=
    (hf.hasDerivWithinAt.sub_const a).div_const b
  exact ⟨h.differentiableWithinAt, h.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩

/-- Exact equivalence between the dimensional MCV initial-boundary value problem and its
dimensionless counterpart under the scaling (`nondim`) (`mcv-dual.tex`, lines 553–586). -/
theorem solvesDimensionalMCV_iff_dimensionless {ρ c τ lam α X T_inf Θ_u : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hlam : 0 < lam) (hα : α ≠ 0) (hX : 0 < X)
    (hΘ : Θ_u ≠ 0) (T₀ q₀ : ℝ → ℝ) (T q : ℝ → ℝ → ℝ) :
    SolvesDimensionalMCV ρ c τ lam α X T_inf T₀ q₀ T q ↔
      SolvesDimensionlessMCV (dimlessTau ρ c τ lam X) (biotNumber lam α X)
        (fun x ↦ dimlessTemp T_inf Θ_u (T₀ (x * X)))
        (fun x ↦ dimlessFlux lam X Θ_u (q₀ (x * X)))
        (fun t x ↦ dimlessTemp T_inf Θ_u (T (t * diffusiveTimeScale ρ c lam X) (x * X)))
        (fun t x ↦ dimlessFlux lam X Θ_u (q (t * diffusiveTimeScale ρ c lam X) (x * X))) := by
  have htd : 0 < diffusiveTimeScale ρ c lam X := diffusiveTimeScale_pos hρ hc hlam hX
  have hqscale : lam * (Θ_u / X) ≠ 0 := mul_ne_zero hlam.ne' (div_ne_zero hΘ hX.ne')
  constructor
  · rintro ⟨hpde, hbc, hic⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht x hx
      set td := diffusiveTimeScale ρ c lam X with htd_def
      have ht' : t * td ∈ Ici (0 : ℝ) := mul_nonneg ht htd.le
      have hx' : x * X ∈ Icc (0 : ℝ) X := ⟨mul_nonneg hx.1 hX.le, by nlinarith [hx.2]⟩
      obtain ⟨hdTt, hdqt, hdTx, hdqx, hbal, hmcv⟩ := hpde _ ht' _ hx'
      obtain ⟨hdTt1, heqTt1⟩ := derivWithin_Ici_comp_mul htd ht hdTt
      obtain ⟨hdTt2, heqTt2⟩ := derivWithin_Ici_affine (a := T_inf) (b := Θ_u) ht hdTt1
      obtain ⟨hdqt1, heqqt1⟩ := derivWithin_Ici_comp_mul htd ht hdqt
      obtain ⟨hdqt2, heqqt2⟩ := derivWithin_Ici_affine (a := 0) (b := lam * (Θ_u / X)) ht hdqt1
      obtain ⟨hdTx1, heqTx1⟩ := derivWithin_Icc_comp_mul hX hx hdTx
      obtain ⟨hdTx2, heqTx2⟩ := derivWithin_Icc_affine (a := T_inf) (b := Θ_u) hx hdTx1
      obtain ⟨hdqx1, heqqx1⟩ := derivWithin_Icc_comp_mul hX hx hdqx
      obtain ⟨hdqx2, heqqx2⟩ := derivWithin_Icc_affine (a := 0) (b := lam * (Θ_u / X)) hx hdqx1
      simp only [sub_zero] at hdqt2 heqqt2 hdqx2 heqqx2
      refine ⟨hdTt2, hdqt2, hdTx2, hdqx2, ?_, ?_⟩
      · simp only [dimlessTemp_apply, dimlessFlux_apply]
        rw [heqTt2, heqTt1, heqqx2, heqqx1]
        set dTt := derivWithin (fun s ↦ T s (x * X)) (Ici 0) (t * td)
        set dqx := derivWithin (fun y ↦ q (t * td) y) (Icc 0 X) (x * X)
        have htd_val : td = X ^ 2 / (lam / (ρ * c)) := by
          rw [htd_def, diffusiveTimeScale_apply, thermalDiffusivity_apply]
        rw [htd_val]
        have hρ' := hρ.ne'
        have hc' := hc.ne'
        have hlam' := hlam.ne'
        have hX' := hX.ne'
        field_simp
        linear_combination hbal
      · simp only [dimlessTemp_apply, dimlessFlux_apply, dimlessTau_apply, RCLike.ofReal_real_eq_id,
          id_eq, ← htd_def]
        rw [heqqt2, heqqt1, heqTx2, heqTx1]
        set dqt := derivWithin (fun s ↦ q s (x * X)) (Ici 0) (t * td)
        set dTx := derivWithin (fun y ↦ T (t * td) y) (Icc 0 X) (x * X)
        set qv := q (t * td) (x * X)
        have htd' := htd.ne'
        have hlam' := hlam.ne'
        have hX' := hX.ne'
        field_simp
        linear_combination hmcv
    · intro t ht
      obtain ⟨hbc0, hbcX⟩ := hbc (t * diffusiveTimeScale ρ c lam X) (mul_nonneg ht htd.le)
      simp only [dimlessFlux_apply, dimlessTemp_apply, biotNumber_apply, zero_mul, one_mul, hbc0,
        zero_div, RCLike.ofReal_real_eq_id, id_eq, true_and]
      rw [hbcX]
      have hlam' := hlam.ne'
      have hX' := hX.ne'
      field_simp
    · intro x hx
      obtain ⟨hicT, hicq⟩ := hic (x * X) ⟨mul_nonneg hx.1 hX.le, by nlinarith [hx.2]⟩
      simp [hicT, hicq]
  · rintro ⟨hpde, hbc, hic⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht x hx
      set tHat := t / diffusiveTimeScale ρ c lam X
      set xHat := x / X
      have htHat : tHat ∈ Ici (0 : ℝ) := div_nonneg ht htd.le
      have hxHat : xHat ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 hX.le, (div_le_one hX).mpr hx.2⟩
      obtain ⟨hdϑt, hdχt, hdϑx, hdχx, hbal, hmcv⟩ := hpde tHat htHat xHat hxHat
      have hT_eq : ∀ s, T s x =
          dimlessTemp T_inf Θ_u (T ((s / diffusiveTimeScale ρ c lam X) *
            diffusiveTimeScale ρ c lam X) (xHat * X)) * Θ_u + T_inf := by
        intro s
        simp only [dimlessTemp_apply, xHat, div_mul_cancel₀ _ htd.ne', div_mul_cancel₀ _ hX.ne',
          div_mul_cancel₀ _ hΘ, sub_add_cancel]
      have hq_eq : ∀ s, q s x =
          dimlessFlux lam X Θ_u (q ((s / diffusiveTimeScale ρ c lam X) *
            diffusiveTimeScale ρ c lam X) (xHat * X)) * (lam * (Θ_u / X)) := by
        intro s
        simp only [dimlessFlux_apply, xHat, div_mul_cancel₀ _ htd.ne', div_mul_cancel₀ _ hX.ne',
          div_mul_cancel₀ _ hqscale]
      have hTx_eq : ∀ y, T t y =
          dimlessTemp T_inf Θ_u (T (tHat * diffusiveTimeScale ρ c lam X) ((y / X) * X)) *
            Θ_u + T_inf := by
        intro y
        simp only [dimlessTemp_apply, tHat, div_mul_cancel₀ _ htd.ne', div_mul_cancel₀ _ hX.ne',
          div_mul_cancel₀ _ hΘ, sub_add_cancel]
      have hqx_eq : ∀ y, q t y =
          dimlessFlux lam X Θ_u (q (tHat * diffusiveTimeScale ρ c lam X) ((y / X) * X)) *
            (lam * (Θ_u / X)) := by
        intro y
        simp only [dimlessFlux_apply, tHat, div_mul_cancel₀ _ htd.ne', div_mul_cancel₀ _ hX.ne',
          div_mul_cancel₀ _ hqscale]
      have hmaps_t : MapsTo (fun s : ℝ ↦ s / diffusiveTimeScale ρ c lam X) (Ici 0) (Ici 0) :=
        fun s hs ↦ div_nonneg hs htd.le
      have hmaps_x : MapsTo (fun y : ℝ ↦ y / X) (Icc 0 X) (Icc 0 1) :=
        fun y hy ↦ ⟨div_nonneg hy.1 hX.le, (div_le_one hX).mpr hy.2⟩
      have hdiv_t : HasDerivWithinAt (fun s : ℝ ↦ s / diffusiveTimeScale ρ c lam X)
          (1 / diffusiveTimeScale ρ c lam X) (Ici 0) t := by
        simpa [one_div] using
          (hasDerivAt_id t).div_const (diffusiveTimeScale ρ c lam X) |>.hasDerivWithinAt
      have hdiv_x : HasDerivWithinAt (fun y : ℝ ↦ y / X) (1 / X) (Icc 0 X) x := by
        simpa [one_div] using (hasDerivAt_id x).div_const X |>.hasDerivWithinAt
      have hd1 : HasDerivWithinAt (fun s ↦ T s x)
          ((derivWithin (fun s ↦ dimlessTemp T_inf Θ_u
            (T (s * diffusiveTimeScale ρ c lam X) (xHat * X))) (Ici 0) tHat *
            (1 / diffusiveTimeScale ρ c lam X)) * Θ_u) (Ici 0) t := by
        have hc1 := (hdϑt.hasDerivWithinAt.comp t hdiv_t hmaps_t).mul_const Θ_u |>.add_const T_inf
        exact hc1.congr (fun s _ ↦ hT_eq s) (hT_eq t)
      have hd2 : HasDerivWithinAt (fun s ↦ q s x)
          ((derivWithin (fun s ↦ dimlessFlux lam X Θ_u
            (q (s * diffusiveTimeScale ρ c lam X) (xHat * X))) (Ici 0) tHat *
            (1 / diffusiveTimeScale ρ c lam X)) * (lam * (Θ_u / X))) (Ici 0) t := by
        have hc2 := (hdχt.hasDerivWithinAt.comp t hdiv_t hmaps_t).mul_const (lam * (Θ_u / X))
        exact hc2.congr (fun s _ ↦ hq_eq s) (hq_eq t)
      have hd3 : HasDerivWithinAt (fun y ↦ T t y)
          ((derivWithin (fun y ↦ dimlessTemp T_inf Θ_u
            (T (tHat * diffusiveTimeScale ρ c lam X) (y * X))) (Icc 0 1) xHat *
            (1 / X)) * Θ_u) (Icc 0 X) x := by
        have hc3 := (hdϑx.hasDerivWithinAt.comp x hdiv_x hmaps_x).mul_const Θ_u |>.add_const T_inf
        exact hc3.congr (fun y _ ↦ hTx_eq y) (hTx_eq x)
      have hd4 : HasDerivWithinAt (fun y ↦ q t y)
          ((derivWithin (fun y ↦ dimlessFlux lam X Θ_u
            (q (tHat * diffusiveTimeScale ρ c lam X) (y * X))) (Icc 0 1) xHat *
            (1 / X)) * (lam * (Θ_u / X))) (Icc 0 X) x := by
        have hc4 := (hdχx.hasDerivWithinAt.comp x hdiv_x hmaps_x).mul_const (lam * (Θ_u / X))
        exact hc4.congr (fun y _ ↦ hqx_eq y) (hqx_eq x)
      refine ⟨hd1.differentiableWithinAt, hd2.differentiableWithinAt,
        hd3.differentiableWithinAt, hd4.differentiableWithinAt, ?_, ?_⟩
      · rw [hd1.derivWithin (uniqueDiffOn_Ici 0 t ht),
          hd4.derivWithin (uniqueDiffOn_Icc hX x hx), hbal]
        set dχ := derivWithin (fun y ↦ dimlessFlux lam X Θ_u
          (q (tHat * diffusiveTimeScale ρ c lam X) (y * X))) (Icc 0 1) xHat
        simp only [diffusiveTimeScale_apply, thermalDiffusivity_apply]
        have hρ' := hρ.ne'
        have hc' := hc.ne'
        have hlam' := hlam.ne'
        have hX' := hX.ne'
        field_simp
      · rw [hd2.derivWithin (uniqueDiffOn_Ici 0 t ht),
          hd3.derivWithin (uniqueDiffOn_Icc hX x hx)]
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hmcv
        have hqval : q t x = dimlessFlux lam X Θ_u
            (q (tHat * diffusiveTimeScale ρ c lam X) (xHat * X)) * (lam * (Θ_u / X)) := by
          simpa [tHat, div_mul_cancel₀ _ htd.ne'] using hq_eq t
        rw [hqval]
        set dχ := derivWithin (fun s ↦ dimlessFlux lam X Θ_u
          (q (s * diffusiveTimeScale ρ c lam X) (xHat * X))) (Ici 0) tHat
        set dϑ := derivWithin (fun y ↦ dimlessTemp T_inf Θ_u
          (T (tHat * diffusiveTimeScale ρ c lam X) (y * X))) (Icc 0 1) xHat
        set χv := dimlessFlux lam X Θ_u (q (tHat * diffusiveTimeScale ρ c lam X) (xHat * X))
        have hmcv' : dimlessTau ρ c τ lam X * dχ + χv = -dϑ := hmcv
        simp only [dimlessTau_apply] at hmcv'
        have htd' := htd.ne'
        have hX' := hX.ne'
        field_simp at hmcv' ⊢
        linarith
    · intro t ht
      obtain ⟨hbc0, hbc1⟩ := hbc (t / diffusiveTimeScale ρ c lam X) (div_nonneg ht htd.le)
      simp only [dimlessFlux_apply, dimlessTemp_apply, biotNumber_apply,
        div_mul_cancel₀ _ htd.ne', zero_mul, one_mul, RCLike.ofReal_real_eq_id, id_eq] at hbc0 hbc1
      refine ⟨(div_eq_zero_iff.mp hbc0).resolve_right hqscale, ?_⟩
      have hlam' := hlam.ne'
      have hX' := hX.ne'
      field_simp at hbc1 ⊢
      linarith
    · intro x hx
      obtain ⟨hicT, hicq⟩ := hic (x / X) ⟨div_nonneg hx.1 hX.le, (div_le_one hX).mpr hx.2⟩
      simp only [dimlessTemp_apply, dimlessFlux_apply, zero_mul, div_mul_cancel₀ _ hX.ne']
        at hicT hicq
      have hT0 : T 0 x - T_inf = T₀ x - T_inf :=
        (div_left_inj₀ hΘ).mp hicT
      exact ⟨by linarith, (div_left_inj₀ hqscale).mp hicq⟩

end Papers.arxiv_2608_13164

end
