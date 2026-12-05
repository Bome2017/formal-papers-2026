module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, "Teleported free energy
   simulations", arXiv:2610.40428 (v1), https://arxiv.org/abs/2610.40428v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Teleported Free Energy Simulations: Exactly Solvable Two-Basin Model

Formalization of the exactly solvable two-basin model from
`paper.tex` (lines 141–170) and `Supplemental.pdf` Section S2:

1. **Hamiltonian, partition function, free energy, and basin weights** (`eq:toy`, S2):
   `twoBasinH`, `twoBasinZ`, `twoBasinFreeEnergy`, `twoBasinFreeEnergyDiff`, `twoBasinPiR`,
   `twoBasinPiL`, `hasDerivAt_twoBasinPiR`, `hasDerivAt_twoBasinFreeEnergy`.
2. **Pure-escort (`u = 0`) moments and floor saturation** (`eq:toyescort`, Eq. S1):
   `twoBasinEscortFirstMoment_eq`, `twoBasinEscortSecondMoment_eq`,
   `twoBasinEscortRelVariance_eq_sinh_sq`, `twoBasinEscortRelVariance_eq_chiSq`,
   `twoBasinEscortDissipation_eq_klDiv`.
3. **Perfect teleportation kernel, zero dissipation, and minimal jump activity** (`eq:toykernel`,
   `eq:toyresult`, `eq:toyn`): `twoBasinPerfectRate`, `twoBasinFlux_eq_deriv_piR`,
   `twoBasinPerfect_masterEq`, `twoBasinPerfect_genDerivH`,
   `twoBasinPerfect_trajectoryWork_eq_freeEnergyDiff`, `twoBasinPerfect_meanJumps_eq_tvDist`.
4. **Imperfect rate-rescaled teleportation kernel `c * a_λ`** (line 169 & Eq. S2):
   `twoBasinScaled_genDerivH`, `twoBasinCumRateG`, `twoBasinCumRateH`,
   `twoBasinScaled_trajectoryWorks`, `twoBasinScaled_jarzynski`.

## Main declarations

* `Papers.arxiv_2610_40428.twoBasinH`, `Papers.arxiv_2610_40428.twoBasinZ`,
  `Papers.arxiv_2610_40428.twoBasinFreeEnergy`,
  `Papers.arxiv_2610_40428.twoBasinFreeEnergyDiff`, `Papers.arxiv_2610_40428.twoBasinPiR`,
  `Papers.arxiv_2610_40428.twoBasinPiL`, `Papers.arxiv_2610_40428.hasDerivAt_twoBasinPiR`,
  `Papers.arxiv_2610_40428.hasDerivAt_twoBasinFreeEnergy`.
* `Papers.arxiv_2610_40428.twoBasinEscortFirstMoment_eq`,
  `Papers.arxiv_2610_40428.twoBasinEscortSecondMoment_eq`,
  `Papers.arxiv_2610_40428.twoBasinEscortRelVariance_eq_sinh_sq`,
  `Papers.arxiv_2610_40428.twoBasinEscortRelVariance_eq_chiSq`,
  `Papers.arxiv_2610_40428.twoBasinEscortDissipation_eq_klDiv`.
* `Papers.arxiv_2610_40428.twoBasinPerfectRate`,
  `Papers.arxiv_2610_40428.twoBasinFlux_eq_deriv_piR`,
  `Papers.arxiv_2610_40428.twoBasinPerfect_masterEq`,
  `Papers.arxiv_2610_40428.twoBasinPerfect_genDerivH`,
  `Papers.arxiv_2610_40428.twoBasinPerfect_trajectoryWork_eq_freeEnergyDiff`,
  `Papers.arxiv_2610_40428.twoBasinPerfect_meanJumps_eq_tvDist`.
* `Papers.arxiv_2610_40428.twoBasinScaled_genDerivH`,
  `Papers.arxiv_2610_40428.twoBasinCumRateG`, `Papers.arxiv_2610_40428.twoBasinCumRateH`,
  `Papers.arxiv_2610_40428.twoBasinScaled_trajectoryWorks`,
  `Papers.arxiv_2610_40428.twoBasinScaled_jarzynski`.

## Source correspondence

* Source: `paper.tex` (`arXiv:2610.40428v1`, lines 141–170) and
  `Supplemental.pdf` Section S2 (`Eqs. S1–S2`).
* `eq:toy`: `twoBasinH`, `twoBasinZ`, `twoBasinPiR`, `twoBasinPiL`.
* `eq:toyescort` / `Eq. S1`: `twoBasinEscortFirstMoment_eq`, `twoBasinEscortSecondMoment_eq`,
  `twoBasinEscortRelVariance_eq_sinh_sq`, `twoBasinEscortRelVariance_eq_chiSq`,
  `twoBasinEscortDissipation_eq_klDiv`.
* `eq:toykernel`: `twoBasinPerfectRate`, `twoBasinFlux_eq_deriv_piR`, `twoBasinPerfect_masterEq`.
* `eq:toyresult`: `twoBasinPerfect_genDerivH`, `twoBasinPerfect_trajectoryWork_eq_freeEnergyDiff`.
* `eq:toyn`: `twoBasinPerfect_meanJumps_eq_tvDist`.
* `Eq. S2`: `twoBasinScaled_genDerivH`, `twoBasinScaled_trajectoryWorks`,
  `twoBasinScaled_jarzynski`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_40428

open Filter MeasureTheory Set

private theorem inv_one_add_exp_neg (x : ℝ) :
    (1 + Real.exp (-x))⁻¹ = Real.exp x / (1 + Real.exp x) := by
  rw [Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero _
  have hd1 : 1 + Real.exp x ≠ 0 := by positivity
  have hd2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp; ring

private theorem two_div_one_add_exp_neg (x : ℝ) :
    2 / (1 + Real.exp (-x)) = 2 * Real.exp x / (1 + Real.exp x) := by
  rw [div_eq_mul_one_div, one_div, inv_one_add_exp_neg]; ring

private theorem exp_neg_div_one_add_exp_neg (x : ℝ) :
    Real.exp (-x) / (1 + Real.exp (-x)) = 1 / (1 + Real.exp x) := by
  rw [Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero _
  have hd1 : 1 + Real.exp x ≠ 0 := by positivity
  have hd2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp; ring

/-! ### 1. Two-Basin Hamiltonian, Partition Function, Free Energy, and Basin Weights -/

/-- Two-basin Hamiltonian `H_λ(c) = H₀ + (1 - λ) Δ 1_R(c)` (`eq:toy`; `false = L`, `true = R`). -/
def twoBasinH (H₀ Δ lam : ℝ) (inR : Bool) : ℝ := H₀ + if inR then (1 - lam) * Δ else 0

@[simp] theorem twoBasinH_false (H₀ Δ lam : ℝ) : twoBasinH H₀ Δ lam false = H₀ := by
  simp [twoBasinH]
@[simp] theorem twoBasinH_true (H₀ Δ lam : ℝ) : twoBasinH H₀ Δ lam true = H₀ + (1 - lam) * Δ := by
  simp [twoBasinH]

/-- Two-basin partition function `Z(λ) = Z₀ (1 + exp(-β (1 - λ) Δ))` (`eq:toy`, S2). -/
def twoBasinZ (Z₀ β Δ lam : ℝ) : ℝ := Z₀ * (1 + Real.exp (-β * (1 - lam) * Δ))

theorem twoBasinZ_pos {Z₀ : ℝ} (hZ₀ : 0 < Z₀) (β Δ lam : ℝ) : 0 < twoBasinZ Z₀ β Δ lam := by
  unfold twoBasinZ; positivity

/-- Summing `Z₀ * exp(-β H_λ(c))` over `L` and `R` gives `exp(-β H₀) * Z(λ)`. -/
theorem twoBasinZ_eq_basin_sum (Z₀ H₀ β Δ lam : ℝ) :
    Real.exp (-β * H₀) * twoBasinZ Z₀ β Δ lam =
      Z₀ * Real.exp (-β * twoBasinH H₀ Δ lam false) +
        Z₀ * Real.exp (-β * twoBasinH H₀ Δ lam true) := by
  simp only [twoBasinZ, twoBasinH_false, twoBasinH_true]
  have h1 : -β * (H₀ + (1 - lam) * Δ) = -β * H₀ + -β * (1 - lam) * Δ := by ring
  rw [h1, Real.exp_add]; ring

/-- Set-integral derivation of `twoBasinZ` on disjoint measurable basins `L, R` with equal
baseline Boltzmann integral `Z₀ = ∫ z in L, exp(-β H₀ z) = ∫ z in R, exp(-β H₀ z)`. -/
theorem twoBasinZ_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L R : Set Ω} (hL : MeasurableSet L) (hR : MeasurableSet R) (hdisj : Disjoint L R)
    {H₀ : Ω → ℝ} {Z₀ β Δ lam : ℝ}
    (hintL : IntegrableOn (fun z => Real.exp (-β * H₀ z)) L μ)
    (hintR : IntegrableOn (fun z => Real.exp (-β * H₀ z)) R μ)
    (hZL : ∫ z in L, Real.exp (-β * H₀ z) ∂μ = Z₀)
    (hZR : ∫ z in R, Real.exp (-β * H₀ z) ∂μ = Z₀) [DecidablePred (· ∈ R)] :
    ∫ z in L ∪ R, Real.exp (-β * (H₀ z + if z ∈ R then (1 - lam) * Δ else 0)) ∂μ =
      twoBasinZ Z₀ β Δ lam := by
  have heqL : EqOn (fun z => Real.exp (-β * H₀ z))
      (fun z => Real.exp (-β * (H₀ z + if z ∈ R then (1 - lam) * Δ else 0))) L := fun z hz => by
    simp [disjoint_left.mp hdisj hz]
  have heqR : EqOn (fun z => Real.exp (-β * H₀ z) * Real.exp (-β * (1 - lam) * Δ))
      (fun z => Real.exp (-β * (H₀ z + if z ∈ R then (1 - lam) * Δ else 0))) R := fun z hz => by
    simp only [hz, ↓reduceIte, ← Real.exp_add]; congr 1; ring
  rw [setIntegral_union hdisj hR (hintL.congr_fun heqL hL)
      (IntegrableOn.congr_fun (hintR.mul_const _) heqR hR),
    ← setIntegral_congr_fun hL heqL, ← setIntegral_congr_fun hR heqR,
    MeasureTheory.integral_mul_const, hZL, hZR]
  unfold twoBasinZ; ring

/-- Two-basin equilibrium free energy `F(λ) = -β⁻¹ ln Z(λ)` (`eq:toy`, S2). -/
def twoBasinFreeEnergy (Z₀ β Δ lam : ℝ) : ℝ := -β⁻¹ * Real.log (twoBasinZ Z₀ β Δ lam)

/-- Equilibrium free energy difference `ΔF = F(1) - F(0)` between `λ = 0` and `λ = 1`. -/
def twoBasinFreeEnergyDiff (β Δ : ℝ) : ℝ :=
  twoBasinFreeEnergy 1 β Δ 1 - twoBasinFreeEnergy 1 β Δ 0

theorem twoBasinFreeEnergy_sub_eq_diff {Z₀ : ℝ} (hZ₀ : 0 < Z₀) (β Δ : ℝ) :
    twoBasinFreeEnergy Z₀ β Δ 1 - twoBasinFreeEnergy Z₀ β Δ 0 = twoBasinFreeEnergyDiff β Δ := by
  simp only [twoBasinFreeEnergy, twoBasinFreeEnergyDiff, twoBasinZ, sub_self, sub_zero, one_mul]
  rw [Real.log_mul hZ₀.ne' (by positivity), Real.log_mul hZ₀.ne' (by positivity)]; ring

theorem twoBasinFreeEnergyDiff_eq (β Δ : ℝ) :
    twoBasinFreeEnergyDiff β Δ = -β⁻¹ * Real.log (2 / (1 + Real.exp (-β * Δ))) := by
  simp only [twoBasinFreeEnergyDiff, twoBasinFreeEnergy, twoBasinZ, sub_self, mul_zero, zero_mul,
    Real.exp_zero, one_add_one_eq_two, sub_zero, one_mul, mul_one]
  rw [Real.log_div (by positivity) (by positivity)]; ring

theorem exp_neg_mul_twoBasinFreeEnergyDiff (β Δ : ℝ) :
    Real.exp (-β * twoBasinFreeEnergyDiff β Δ) = 2 / (1 + Real.exp (-β * Δ)) := by
  by_cases hβ : β = 0
  · subst hβ; simp [twoBasinFreeEnergyDiff_eq]; norm_num
  · rw [twoBasinFreeEnergyDiff_eq]
    have h1 : -β * (-β⁻¹ * Real.log (2 / (1 + Real.exp (-β * Δ)))) =
        Real.log (2 / (1 + Real.exp (-β * Δ))) := by
      calc -β * (-β⁻¹ * Real.log (2 / (1 + Real.exp (-β * Δ))))
          = (β * β⁻¹) * Real.log (2 / (1 + Real.exp (-β * Δ))) := by ring
        _ = Real.log (2 / (1 + Real.exp (-β * Δ))) := by rw [mul_inv_cancel₀ hβ, one_mul]
    rw [h1, Real.exp_log (by positivity)]

/-- Equilibrium probability weight `π_R(λ) = 1 / (1 + exp(β (1 - λ) Δ))` of basin `R` (`eq:toy`). -/
def twoBasinPiR (β Δ lam : ℝ) : ℝ := 1 / (1 + Real.exp (β * (1 - lam) * Δ))

/-- Equilibrium probability weight `π_L(λ) = 1 - π_R(λ)` of basin `L` (S2). -/
def twoBasinPiL (β Δ lam : ℝ) : ℝ := 1 - twoBasinPiR β Δ lam

theorem twoBasinPiL_eq (β Δ lam : ℝ) :
    twoBasinPiL β Δ lam =
      Real.exp (β * (1 - lam) * Δ) / (1 + Real.exp (β * (1 - lam) * Δ)) := by
  unfold twoBasinPiL twoBasinPiR
  have hden : 1 + Real.exp (β * (1 - lam) * Δ) ≠ 0 := by positivity
  field_simp; ring

theorem twoBasinPiR_pos (β Δ lam : ℝ) : 0 < twoBasinPiR β Δ lam := by unfold twoBasinPiR; positivity
theorem twoBasinPiL_pos (β Δ lam : ℝ) : 0 < twoBasinPiL β Δ lam := by
  rw [twoBasinPiL_eq]; positivity
theorem twoBasinPiL_add_twoBasinPiR (β Δ lam : ℝ) :
    twoBasinPiL β Δ lam + twoBasinPiR β Δ lam = 1 := by unfold twoBasinPiL; ring
theorem twoBasinPiR_zero (β Δ : ℝ) : twoBasinPiR β Δ 0 = 1 / (1 + Real.exp (β * Δ)) := by
  simp [twoBasinPiR]
theorem twoBasinPiL_zero (β Δ : ℝ) :
    twoBasinPiL β Δ 0 = Real.exp (β * Δ) / (1 + Real.exp (β * Δ)) := by simp [twoBasinPiL_eq]
@[simp] theorem twoBasinPiR_one_eq_half (β Δ : ℝ) : twoBasinPiR β Δ 1 = 1 / 2 := by
  simp only [twoBasinPiR, sub_self, mul_zero, zero_mul, Real.exp_zero]; norm_num
@[simp] theorem twoBasinPiL_one_eq_half (β Δ : ℝ) : twoBasinPiL β Δ 1 = 1 / 2 := by
  simp only [twoBasinPiL, twoBasinPiR_one_eq_half]; norm_num

theorem twoBasinPiR_eq_boltzmann {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (β Δ lam : ℝ) :
    twoBasinPiR β Δ lam = Z₀ * Real.exp (-β * (1 - lam) * Δ) / twoBasinZ Z₀ β Δ lam := by
  unfold twoBasinPiR twoBasinZ
  have harg : -β * (1 - lam) * Δ = -(β * (1 - lam) * Δ) := by ring
  rw [harg, mul_div_mul_left _ _ hZ₀, exp_neg_div_one_add_exp_neg]

theorem twoBasinPiL_eq_boltzmann {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (β Δ lam : ℝ) :
    twoBasinPiL β Δ lam = Z₀ / twoBasinZ Z₀ β Δ lam := by
  rw [twoBasinPiL_eq]; unfold twoBasinZ
  have harg : -β * (1 - lam) * Δ = -(β * (1 - lam) * Δ) := by ring
  rw [harg, div_mul_eq_div_div, div_self hZ₀, one_div, inv_one_add_exp_neg]

private theorem continuous_twoBasinPiR (β Δ : ℝ) : Continuous (twoBasinPiR β Δ) := by
  unfold twoBasinPiR
  exact continuous_const.div
    (continuous_const.add (Real.continuous_exp.comp (by fun_prop))) (fun _ => by positivity)

private theorem continuous_twoBasinPiL (β Δ : ℝ) : Continuous (twoBasinPiL β Δ) :=
  continuous_const.sub (continuous_twoBasinPiR β Δ)

/-- `dπ_R / dλ = β Δ π_L(λ) π_R(λ)` (`paper.tex` line 162, S2). -/
theorem hasDerivAt_twoBasinPiR (β Δ lam : ℝ) :
    HasDerivAt (twoBasinPiR β Δ) (β * Δ * twoBasinPiL β Δ lam * twoBasinPiR β Δ lam) lam := by
  have hlin : HasDerivAt (fun s => β * (1 - s) * Δ) (-β * Δ) lam :=
    (((hasDerivAt_id lam).const_sub 1).const_mul β |>.mul_const Δ).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s => 1 + Real.exp (β * (1 - s) * Δ))
      (Real.exp (β * (1 - lam) * Δ) * (-β * Δ)) lam := (hlin.exp).const_add 1
  have hinv :=
    (hexp.inv (by positivity : 1 + Real.exp (β * (1 - lam) * Δ) ≠ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => one_div _)
  refine hinv.congr_deriv ?_
  rw [twoBasinPiL_eq, twoBasinPiR]
  have hden : 1 + Real.exp (β * (1 - lam) * Δ) ≠ 0 := by positivity
  field_simp

/-- `dπ_L / dλ = -β Δ π_L(λ) π_R(λ)`. -/
theorem hasDerivAt_twoBasinPiL (β Δ lam : ℝ) :
    HasDerivAt (twoBasinPiL β Δ) (-(β * Δ * twoBasinPiL β Δ lam * twoBasinPiR β Δ lam)) lam :=
  ((hasDerivAt_twoBasinPiR β Δ lam).const_sub 1).congr_deriv (by ring)

/-- `dF / dλ = -Δ π_R(λ)` (Supplement S2). -/
theorem hasDerivAt_twoBasinFreeEnergy {Z₀ β : ℝ} (hZ₀ : 0 < Z₀) (hβ : β ≠ 0) (Δ lam : ℝ) :
    HasDerivAt (twoBasinFreeEnergy Z₀ β Δ) (-Δ * twoBasinPiR β Δ lam) lam := by
  have hlin : HasDerivAt (fun s => -β * (1 - s) * Δ) (β * Δ) lam :=
    (((hasDerivAt_id lam).const_sub 1).const_mul (-β) |>.mul_const Δ).congr_deriv (by ring)
  have hz : HasDerivAt (twoBasinZ Z₀ β Δ)
      (Z₀ * (Real.exp (-β * (1 - lam) * Δ) * (β * Δ))) lam := ((hlin.exp).const_add 1).const_mul Z₀
  have hfe := ((Real.hasDerivAt_log (twoBasinZ_pos hZ₀ β Δ lam).ne').comp lam hz).const_mul (-β⁻¹)
  refine hfe.congr_deriv ?_
  rw [twoBasinPiR_eq_boltzmann hZ₀.ne' β Δ lam]
  calc -β⁻¹ * ((twoBasinZ Z₀ β Δ lam)⁻¹ * (Z₀ * (Real.exp (-β * (1 - lam) * Δ) * (β * Δ))))
      = -(β * β⁻¹) * Δ * (Z₀ * Real.exp (-β * (1 - lam) * Δ) / twoBasinZ Z₀ β Δ lam) := by ring
    _ = -Δ * (Z₀ * Real.exp (-β * (1 - lam) * Δ) / twoBasinZ Z₀ β Δ lam) := by
          rw [mul_inv_cancel₀ hβ]; ring

/-! ### 2. Pure-Escort (`u = 0`) Moments and Floor Saturation (`eq:toyescort`, Eq. S1) -/

/-- Pure-escort (`u = 0`) trajectory work: `0` in basin `L`, `-Δ` in basin `R`. -/
def twoBasinEscortWork (Δ : ℝ) (inR : Bool) : ℝ := if inR then -Δ else 0

/-- Mean work `⟨W⟩` under `u = 0` (S2). -/
def twoBasinEscortMeanWork (β Δ : ℝ) : ℝ :=
  twoBasinPiL β Δ 0 * twoBasinEscortWork Δ false + twoBasinPiR β Δ 0 * twoBasinEscortWork Δ true

/-- First exponential work moment `⟨exp(-β W)⟩` under `u = 0` (Eq. S1). -/
def twoBasinEscortFirstMoment (β Δ : ℝ) : ℝ :=
  twoBasinPiL β Δ 0 * Real.exp (-β * twoBasinEscortWork Δ false) +
    twoBasinPiR β Δ 0 * Real.exp (-β * twoBasinEscortWork Δ true)

/-- Second exponential work moment `⟨exp(-2 β W)⟩` under `u = 0` (Eq. S1). -/
def twoBasinEscortSecondMoment (β Δ : ℝ) : ℝ :=
  twoBasinPiL β Δ 0 * Real.exp (-2 * β * twoBasinEscortWork Δ false) +
    twoBasinPiR β Δ 0 * Real.exp (-2 * β * twoBasinEscortWork Δ true)

/-- Relative variance `Var[exp(-β W)] / ⟨exp(-β W)⟩²` under `u = 0`. -/
def twoBasinEscortRelVariance (β Δ : ℝ) : ℝ :=
  (twoBasinEscortSecondMoment β Δ - (twoBasinEscortFirstMoment β Δ) ^ 2) /
    (twoBasinEscortFirstMoment β Δ) ^ 2

/-- `⟨exp(-β W)⟩ = 2 exp(β Δ) / (1 + exp(β Δ))` (Eq. S1). -/
theorem twoBasinEscortFirstMoment_eq (β Δ : ℝ) :
    twoBasinEscortFirstMoment β Δ = 2 * Real.exp (β * Δ) / (1 + Real.exp (β * Δ)) := by
  simp only [twoBasinEscortFirstMoment, twoBasinEscortWork, Bool.false_eq_true, ↓reduceIte,
    mul_zero, Real.exp_zero, mul_one, twoBasinPiL_zero, twoBasinPiR_zero]
  have harg : -β * -Δ = β * Δ := by ring
  rw [harg]; ring

/-- Jarzynski identity for the pure escort: `⟨exp(-β W)⟩ = exp(-β ΔF)` (Eq. S1). -/
theorem twoBasinEscortFirstMoment_eq_exp_neg_freeEnergyDiff (β Δ : ℝ) :
    twoBasinEscortFirstMoment β Δ = Real.exp (-β * twoBasinFreeEnergyDiff β Δ) := by
  rw [twoBasinEscortFirstMoment_eq, exp_neg_mul_twoBasinFreeEnergyDiff]
  have harg : -β * Δ = -(β * Δ) := by ring
  rw [harg, two_div_one_add_exp_neg]

/-- `⟨exp(-2 β W)⟩ = exp(β Δ)` (Eq. S1). -/
theorem twoBasinEscortSecondMoment_eq (β Δ : ℝ) :
    twoBasinEscortSecondMoment β Δ = Real.exp (β * Δ) := by
  simp only [twoBasinEscortSecondMoment, twoBasinEscortWork, Bool.false_eq_true, ↓reduceIte,
    mul_zero, Real.exp_zero, mul_one, twoBasinPiL_zero, twoBasinPiR_zero]
  have harg : -2 * β * -Δ = β * Δ + β * Δ := by ring
  rw [harg, Real.exp_add]
  have hden : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
  field_simp

/-- Intermediate form `(1 + exp(β Δ))² / (4 exp(β Δ)) - 1` of the escort relative variance (S1). -/
theorem twoBasinEscortRelVariance_eq_ratio_sub_one (β Δ : ℝ) :
    twoBasinEscortRelVariance β Δ = (1 + Real.exp (β * Δ)) ^ 2 / (4 * Real.exp (β * Δ)) - 1 := by
  unfold twoBasinEscortRelVariance
  rw [twoBasinEscortFirstMoment_eq, twoBasinEscortSecondMoment_eq]
  have he : Real.exp (β * Δ) ≠ 0 := Real.exp_ne_zero _
  have hden : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
  field_simp; ring

/-- Pure-escort relative variance equals `sinh²(β Δ / 2)` (`eq:toyescort`, Eq. S1). -/
theorem twoBasinEscortRelVariance_eq_sinh_sq (β Δ : ℝ) :
    twoBasinEscortRelVariance β Δ = Real.sinh (β * Δ / 2) ^ 2 := by
  rw [twoBasinEscortRelVariance_eq_ratio_sub_one, Real.sinh_eq]
  have hsplit : β * Δ = β * Δ / 2 + β * Δ / 2 := by ring
  rw [hsplit, Real.exp_add, Real.exp_neg]
  have he : Real.exp (β * Δ / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp; ring_nf

/-- Two-basin equilibrium state probability `p_eq(c, λ)`. -/
def twoBasinStateProb (β Δ lam : ℝ) (inR : Bool) : ℝ :=
  if inR then twoBasinPiR β Δ lam else twoBasinPiL β Δ lam

/-- Pearson `χ²(p ‖ q)` divergence on two-basin distributions. -/
def twoBasinChiSq (p q : Bool → ℝ) : ℝ := (p false) ^ 2 / q false + (p true) ^ 2 / q true - 1

/-- Kullback–Leibler divergence `D_KL(p ‖ q)` on two-basin distributions. -/
def twoBasinKLDiv (p q : Bool → ℝ) : ℝ :=
  p false * Real.log (p false / q false) + p true * Real.log (p true / q true)

/-- The pure-escort relative variance saturates the `χ²(π^B ‖ π^A)` floor of `eq:floor` (S2). -/
theorem twoBasinEscortRelVariance_eq_chiSq (β Δ : ℝ) :
    twoBasinEscortRelVariance β Δ =
      (1 / 4 : ℝ) * ((twoBasinPiL β Δ 0)⁻¹ + (twoBasinPiR β Δ 0)⁻¹) - 1 ∧
      twoBasinChiSq (twoBasinStateProb β Δ 1) (twoBasinStateProb β Δ 0) =
        (1 / 4 : ℝ) * ((twoBasinPiL β Δ 0)⁻¹ + (twoBasinPiR β Δ 0)⁻¹) - 1 := by
  refine ⟨?_, ?_⟩
  · rw [twoBasinEscortRelVariance_eq_ratio_sub_one, twoBasinPiL_zero, twoBasinPiR_zero]
    have he : Real.exp (β * Δ) ≠ 0 := Real.exp_ne_zero _
    have hden : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
    field_simp
  · simp only [twoBasinChiSq, twoBasinStateProb, Bool.false_eq_true, ↓reduceIte,
      twoBasinPiL_one_eq_half, twoBasinPiR_one_eq_half]; ring

/-- The pure-escort dissipated work saturates `β ⟨W⟩ - β ΔF = D_KL(π^A ‖ π^B)` (S2). -/
theorem twoBasinEscortDissipation_eq_klDiv {β : ℝ} (hβ : β ≠ 0) (Δ : ℝ) :
    β * twoBasinEscortMeanWork β Δ - β * twoBasinFreeEnergyDiff β Δ =
      twoBasinPiL β Δ 0 * Real.log (twoBasinPiL β Δ 0 / (1 / 2)) +
        twoBasinPiR β Δ 0 * Real.log (twoBasinPiR β Δ 0 / (1 / 2)) ∧
      twoBasinKLDiv (twoBasinStateProb β Δ 0) (twoBasinStateProb β Δ 1) =
        twoBasinPiL β Δ 0 * Real.log (twoBasinPiL β Δ 0 / (1 / 2)) +
          twoBasinPiR β Δ 0 * Real.log (twoBasinPiR β Δ 0 / (1 / 2)) := by
  refine ⟨?_, by simp [twoBasinKLDiv, twoBasinStateProb]⟩
  simp only [twoBasinEscortMeanWork, twoBasinEscortWork, Bool.false_eq_true, ↓reduceIte,
    mul_zero, zero_add]
  rw [twoBasinFreeEnergyDiff_eq]
  have hfe : β * (-β⁻¹ * Real.log (2 / (1 + Real.exp (-β * Δ)))) =
      -Real.log (2 / (1 + Real.exp (-β * Δ))) := by
    calc β * (-β⁻¹ * Real.log (2 / (1 + Real.exp (-β * Δ))))
        = -(β * β⁻¹) * Real.log (2 / (1 + Real.exp (-β * Δ))) := by ring
      _ = -Real.log (2 / (1 + Real.exp (-β * Δ))) := by rw [mul_inv_cancel₀ hβ]; ring
  have harg : -β * Δ = -(β * Δ) := by ring
  rw [hfe, harg, two_div_one_add_exp_neg, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
    twoBasinPiL_zero, twoBasinPiR_zero]
  have hLdiv : (Real.exp (β * Δ) / (1 + Real.exp (β * Δ))) / (1 / 2) =
      (2 * Real.exp (β * Δ)) / (1 + Real.exp (β * Δ)) := by ring
  have hRdiv : (1 / (1 + Real.exp (β * Δ))) / (1 / 2) = 2 / (1 + Real.exp (β * Δ)) := by ring
  rw [hLdiv, hRdiv, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_div (by positivity) (by positivity)]
  have he : Real.exp (β * Δ) ≠ 0 := Real.exp_ne_zero _
  have hden : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
  field_simp; ring

/-! ### 3. Perfect Teleportation Kernel, Zero Dissipation, and Minimal Activity -/

/-- Perfect two-basin teleportation jump rate `a_λ(c) = β Δ π_R(λ) 1_L(c)` (`eq:toykernel`). -/
def twoBasinPerfectRate (β Δ lam : ℝ) (inR : Bool) : ℝ :=
  if inR then 0 else β * Δ * twoBasinPiR β Δ lam

@[simp] theorem twoBasinPerfectRate_false (β Δ lam : ℝ) :
    twoBasinPerfectRate β Δ lam false = β * Δ * twoBasinPiR β Δ lam := rfl
@[simp] theorem twoBasinPerfectRate_true (β Δ lam : ℝ) :
    twoBasinPerfectRate β Δ lam true = 0 := rfl

/-- Jump generator `(J_λ p)(c)` for unidirectional `L → R` teleportation at rate `rateL`. -/
def twoBasinJumpOp (rateL : ℝ) (p : Bool → ℝ) (inR : Bool) : ℝ :=
  if inR then rateL * p false else -(rateL * p false)

/-- Inter-basin jump flux `a_λ π_L = β Δ π_L π_R = dπ_R / dλ` (`paper.tex` line 162). -/
theorem twoBasinFlux_eq_deriv_piR (β Δ lam : ℝ) :
    twoBasinPerfectRate β Δ lam false * twoBasinPiL β Δ lam =
      β * Δ * twoBasinPiL β Δ lam * twoBasinPiR β Δ lam := by
  simp only [twoBasinPerfectRate_false]; ring

/-- Master equation `∂_λ p_eq(c, λ) = (J_λ p_eq)(c)` for `c = false` (`L`) and `c = true`
(`R`) (`eq:perfect`, Supplement S2). -/
theorem twoBasinPerfect_masterEq (β Δ lam : ℝ) (inR : Bool) :
    HasDerivAt (fun s => twoBasinStateProb β Δ s inR)
      (twoBasinJumpOp (twoBasinPerfectRate β Δ lam false) (twoBasinStateProb β Δ lam) inR)
      lam := by
  cases inR
  · exact (hasDerivAt_twoBasinPiL β Δ lam).congr_deriv (by
      simp only [twoBasinJumpOp, twoBasinStateProb, twoBasinPerfectRate_false,
        Bool.false_eq_true, ↓reduceIte]; ring)
  · exact (hasDerivAt_twoBasinPiR β Δ lam).congr_deriv (by
      simp only [twoBasinJumpOp, twoBasinStateProb, twoBasinPerfectRate_false,
        Bool.false_eq_true, ↓reduceIte]; ring)

/-- Generalized work rate `(δH / δλ)(c, λ)` for rate-rescaled teleportation `c · a_λ` (`eq:dHdl`,
`Eq. S2`). -/
def twoBasinScaledGenDerivH (c β Δ lam : ℝ) (inR : Bool) : ℝ :=
  (if inR then -Δ else 0) +
    β⁻¹ * (if inR then c * β * Δ * twoBasinPiL β Δ lam else -(c * β * Δ * twoBasinPiR β Δ lam))

/-- `(δH / δλ)(L, λ) = -c Δ π_R(λ)` (`Eq. S2`). -/
theorem twoBasinScaled_genDerivH_false (c : ℝ) {β : ℝ} (hβ : β ≠ 0) (Δ lam : ℝ) :
    twoBasinScaledGenDerivH c β Δ lam false = -c * Δ * twoBasinPiR β Δ lam := by
  simp only [twoBasinScaledGenDerivH, Bool.false_eq_true, ↓reduceIte, zero_add]
  calc β⁻¹ * -(c * β * Δ * twoBasinPiR β Δ lam)
      = -(β⁻¹ * β) * c * Δ * twoBasinPiR β Δ lam := by ring
    _ = -c * Δ * twoBasinPiR β Δ lam := by rw [inv_mul_cancel₀ hβ]; ring

/-- `(δH / δλ)(R, λ) = -Δ + c Δ π_L(λ)` (`Eq. S2`). -/
theorem twoBasinScaled_genDerivH_true (c : ℝ) {β : ℝ} (hβ : β ≠ 0) (Δ lam : ℝ) :
    twoBasinScaledGenDerivH c β Δ lam true = -Δ + c * Δ * twoBasinPiL β Δ lam := by
  simp only [twoBasinScaledGenDerivH, ↓reduceIte]
  calc -Δ + β⁻¹ * (c * β * Δ * twoBasinPiL β Δ lam)
      = -Δ + (β⁻¹ * β) * c * Δ * twoBasinPiL β Δ lam := by ring
    _ = -Δ + c * Δ * twoBasinPiL β Δ lam := by rw [inv_mul_cancel₀ hβ]; ring

/-- Combined statement of `Eq. S2` for both basins `L` (`false`) and `R` (`true`). -/
theorem twoBasinScaled_genDerivH (c : ℝ) {β : ℝ} (hβ : β ≠ 0) (Δ lam : ℝ) :
    twoBasinScaledGenDerivH c β Δ lam false = -c * Δ * twoBasinPiR β Δ lam ∧
      twoBasinScaledGenDerivH c β Δ lam true = -Δ + c * Δ * twoBasinPiL β Δ lam :=
  ⟨twoBasinScaled_genDerivH_false c hβ Δ lam, twoBasinScaled_genDerivH_true c hβ Δ lam⟩

/-- Generalized work rate `(δH / δλ)(c, λ)` for the perfect kernel (`c = 1`). -/
def twoBasinPerfectGenDerivH (β Δ lam : ℝ) (inR : Bool) : ℝ :=
  twoBasinScaledGenDerivH 1 β Δ lam inR

/-- Zero-dissipation condition `(δH / δλ)(c, λ) = -Δ π_R(λ) = dF/dλ` for `c = L` and `c = R`
(`eq:toyresult`). -/
theorem twoBasinPerfect_genDerivH {β : ℝ} (hβ : β ≠ 0) (Δ lam : ℝ) (inR : Bool) :
    twoBasinPerfectGenDerivH β Δ lam inR = -Δ * twoBasinPiR β Δ lam := by
  cases inR
  · simp [twoBasinPerfectGenDerivH, twoBasinScaled_genDerivH_false 1 hβ]
  · simp only [twoBasinPerfectGenDerivH, twoBasinScaled_genDerivH_true 1 hβ, one_mul, twoBasinPiL]
    ring

/-- Every trajectory under the perfect kernel yields `W = ∫₀¹ (δH/δλ) dλ = ΔF` (`eq:toyresult`). -/
theorem twoBasinPerfect_trajectoryWork_eq_freeEnergyDiff {Z₀ β : ℝ} (hZ₀ : 0 < Z₀) (hβ : β ≠ 0)
    (Δ : ℝ) (traj : ℝ → Bool) :
    ∫ lam in (0 : ℝ)..1, twoBasinPerfectGenDerivH β Δ lam (traj lam) =
      twoBasinFreeEnergy Z₀ β Δ 1 - twoBasinFreeEnergy Z₀ β Δ 0 := by
  rw [intervalIntegral.integral_congr (fun lam _ => twoBasinPerfect_genDerivH hβ Δ lam (traj lam))]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun lam _ => hasDerivAt_twoBasinFreeEnergy hZ₀ hβ Δ lam)
    ((continuous_const.mul (continuous_twoBasinPiR β Δ)).intervalIntegrable 0 1)

/-- Total variation distance `d_TV(p, q) = (1/2) (|p(L) - q(L)| + |p(R) - q(R)|)`. -/
def twoBasinTVDist (p q : Bool → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (|p false - q false| + |p true - q true|)

/-- Mean number of inter-basin jumps `⟨n⟩ = ∫₀¹ a_λ(L) π_L(λ) dλ = π_R(1) - π_R(0)` (`eq:toyn`). -/
theorem twoBasinPerfect_meanJumps_eq_sub (β Δ : ℝ) :
    ∫ lam in (0 : ℝ)..1, twoBasinPerfectRate β Δ lam false * twoBasinPiL β Δ lam =
      twoBasinPiR β Δ 1 - twoBasinPiR β Δ 0 := by
  rw [intervalIntegral.integral_congr (fun lam _ => twoBasinFlux_eq_deriv_piR β Δ lam)]
  have hcont : Continuous (fun lam => β * Δ * twoBasinPiL β Δ lam * twoBasinPiR β Δ lam) :=
    ((continuous_const.mul (continuous_twoBasinPiL β Δ)).mul (continuous_twoBasinPiR β Δ))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun lam _ => hasDerivAt_twoBasinPiR β Δ lam) (hcont.intervalIntegrable 0 1)

/-- Minimal jump activity `⟨n⟩ = d_TV(π^A, π^B)` (`eq:toyn`) for `0 ≤ β` and `0 ≤ Δ`. -/
theorem twoBasinPerfect_meanJumps_eq_tvDist {β Δ : ℝ} (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ) :
    ∫ lam in (0 : ℝ)..1, twoBasinPerfectRate β Δ lam false * twoBasinPiL β Δ lam =
      (1 / 2 : ℝ) * (|twoBasinPiL β Δ 0 - twoBasinPiL β Δ 1| +
        |twoBasinPiR β Δ 0 - twoBasinPiR β Δ 1|) ∧
      twoBasinTVDist (twoBasinStateProb β Δ 0) (twoBasinStateProb β Δ 1) =
        (1 / 2 : ℝ) * (|twoBasinPiL β Δ 0 - twoBasinPiL β Δ 1| +
          |twoBasinPiR β Δ 0 - twoBasinPiR β Δ 1|) := by
  refine ⟨?_, by simp [twoBasinTVDist, twoBasinStateProb]⟩
  rw [twoBasinPerfect_meanJumps_eq_sub, twoBasinPiL, twoBasinPiL, twoBasinPiR_one_eq_half]
  have hexp : 1 ≤ Real.exp (β * Δ) := Real.one_le_exp (mul_nonneg hβ hΔ)
  have hpiR0 : twoBasinPiR β Δ 0 ≤ 1 / 2 := by
    rw [twoBasinPiR_zero, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have habs1 : |1 - twoBasinPiR β Δ 0 - (1 - 1 / 2)| = 1 / 2 - twoBasinPiR β Δ 0 := by
    have heq : 1 - twoBasinPiR β Δ 0 - (1 - 1 / 2) = 1 / 2 - twoBasinPiR β Δ 0 := by ring
    rw [heq, abs_of_nonneg (by linarith)]
  have habs2 : |twoBasinPiR β Δ 0 - 1 / 2| = 1 / 2 - twoBasinPiR β Δ 0 := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs1, habs2]; ring

/-! ### 4. Imperfect Rate-Rescaled Teleportation Kernel `c * a_λ` (Line 169 & Eq. S2) -/

/-- Cumulative jump rate `G(λ) = ∫₀^λ Δ π_R(s) ds = ln((1 + exp(-(1 - λ) Δ)) / (1 + exp(-Δ)))`
at `β = 1` (Supplement S2). -/
def twoBasinCumRateG (Δ lam : ℝ) : ℝ :=
  Real.log ((1 + Real.exp (-(1 - lam) * Δ)) / (1 + Real.exp (-Δ)))

/-- Cumulative backward rate `H(λ) = ∫_λ¹ Δ π_L(s) ds = ln((1 + exp((1 - λ) Δ)) / 2)` at `β = 1`
(Supplement S2). -/
def twoBasinCumRateH (Δ lam : ℝ) : ℝ :=
  Real.log ((1 + Real.exp ((1 - lam) * Δ)) / 2)

@[simp] theorem twoBasinCumRateG_zero (Δ : ℝ) : twoBasinCumRateG Δ 0 = 0 := by
  simp [twoBasinCumRateG, div_self (by positivity : 1 + Real.exp (-Δ) ≠ 0)]
@[simp] theorem twoBasinCumRateH_one (Δ : ℝ) : twoBasinCumRateH Δ 1 = 0 := by
  simp [twoBasinCumRateH]

private theorem continuous_twoBasinCumRateG (Δ : ℝ) : Continuous (twoBasinCumRateG Δ) := by
  unfold twoBasinCumRateG
  exact Continuous.log
    ((continuous_const.add (Real.continuous_exp.comp (by fun_prop))).div_const _)
    (fun _ => by positivity)

private theorem continuous_twoBasinCumRateH (Δ : ℝ) : Continuous (twoBasinCumRateH Δ) := by
  unfold twoBasinCumRateH
  exact Continuous.log
    ((continuous_const.add (Real.continuous_exp.comp (by fun_prop))).div_const 2)
    (fun _ => by positivity)

theorem hasDerivAt_twoBasinCumRateG (Δ lam : ℝ) :
    HasDerivAt (twoBasinCumRateG Δ) (Δ * twoBasinPiR 1 Δ lam) lam := by
  have hlin : HasDerivAt (fun s => -(1 - s) * Δ) Δ lam :=
    (((hasDerivAt_id lam).const_sub 1).neg.mul_const Δ).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s => (1 + Real.exp (-(1 - s) * Δ)) / (1 + Real.exp (-Δ)))
      ((Real.exp (-(1 - lam) * Δ) * Δ) / (1 + Real.exp (-Δ))) lam :=
    ((hlin.exp).const_add 1).div_const _
  have hlog := (Real.hasDerivAt_log (by positivity :
    ((1 + Real.exp (-(1 - lam) * Δ)) / (1 + Real.exp (-Δ))) ≠ 0)).comp lam hnum
  refine hlog.congr_deriv ?_
  unfold twoBasinPiR
  have harg : -(1 - lam) * Δ = -(1 * (1 - lam) * Δ) := by ring
  rw [harg]
  have hd : 1 + Real.exp (-Δ) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-(1 * (1 - lam) * Δ)) ≠ 0 := by positivity
  calc (((1 + Real.exp (-(1 * (1 - lam) * Δ))) / (1 + Real.exp (-Δ)))⁻¹ *
        (Real.exp (-(1 * (1 - lam) * Δ)) * Δ / (1 + Real.exp (-Δ))))
      = Δ * (Real.exp (-(1 * (1 - lam) * Δ)) / (1 + Real.exp (-(1 * (1 - lam) * Δ)))) := by
          field_simp
    _ = Δ * (1 / (1 + Real.exp (1 * (1 - lam) * Δ))) := by rw [exp_neg_div_one_add_exp_neg]

theorem hasDerivAt_twoBasinCumRateH (Δ lam : ℝ) :
    HasDerivAt (twoBasinCumRateH Δ) (-Δ * twoBasinPiL 1 Δ lam) lam := by
  have hlin : HasDerivAt (fun s => (1 - s) * Δ) (-Δ) lam :=
    (((hasDerivAt_id lam).const_sub 1).mul_const Δ).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s => (1 + Real.exp ((1 - s) * Δ)) / 2)
      ((Real.exp ((1 - lam) * Δ) * (-Δ)) / 2) lam := ((hlin.exp).const_add 1).div_const 2
  have hlog := (Real.hasDerivAt_log (by positivity :
    ((1 + Real.exp ((1 - lam) * Δ)) / 2) ≠ 0)).comp lam hnum
  refine hlog.congr_deriv ?_
  rw [twoBasinPiL_eq]
  have hden : 1 + Real.exp ((1 - lam) * Δ) ≠ 0 := by positivity
  simp only [one_mul]; field_simp

theorem integral_twoBasinCumRateG (Δ lam : ℝ) :
    ∫ s in (0 : ℝ)..lam, Δ * twoBasinPiR 1 Δ s = twoBasinCumRateG Δ lam := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_twoBasinCumRateG Δ s)
    ((continuous_const.mul (continuous_twoBasinPiR 1 Δ)).intervalIntegrable 0 lam)

theorem integral_twoBasinCumRateH (Δ lam : ℝ) :
    ∫ s in lam..1, Δ * twoBasinPiL 1 Δ s = twoBasinCumRateH Δ lam := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_twoBasinCumRateH Δ s)
    ((continuous_const.mul (continuous_twoBasinPiL 1 Δ)).intervalIntegrable lam 1)
  simp only [twoBasinCumRateH_one, zero_sub] at hftc
  have hneg : ∫ s in lam..1, Δ * twoBasinPiL 1 Δ s =
      -(∫ s in lam..1, -Δ * twoBasinPiL 1 Δ s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun s _ => by ring)
  rw [hneg, hftc, neg_neg]

/-- Trajectory work `W_R = -Δ + c H(0)` starting in `R` under rate `c · a_λ` (S2). -/
def twoBasinScaledWorkR (c Δ : ℝ) : ℝ := -Δ + c * twoBasinCumRateH Δ 0

/-- Trajectory work `W_{L,no} = -c G(1)` starting in `L` with no jump (S2). -/
def twoBasinScaledWorkLNoJump (c Δ : ℝ) : ℝ := -c * twoBasinCumRateG Δ 1

/-- Trajectory work `W_{L,jump}(s) = -c G(s) - Δ (1 - s) + c H(s)` jumping at `λ = s` (S2). -/
def twoBasinScaledWorkLJump (c Δ s : ℝ) : ℝ :=
  -c * twoBasinCumRateG Δ s - Δ * (1 - s) + c * twoBasinCumRateH Δ s

private theorem integral_twoBasinScaledGenDerivH_false (c Δ a b : ℝ) :
    ∫ lam in a..b, twoBasinScaledGenDerivH c 1 Δ lam false =
      -c * ∫ lam in a..b, Δ * twoBasinPiR 1 Δ lam := by
  have hcongr : ∀ lam ∈ uIcc a b,
      twoBasinScaledGenDerivH c 1 Δ lam false = -c * (Δ * twoBasinPiR 1 Δ lam) := fun lam _ => by
    rw [twoBasinScaled_genDerivH_false c one_ne_zero]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

private theorem integral_twoBasinScaledGenDerivH_true (c Δ a b : ℝ) :
    ∫ lam in a..b, twoBasinScaledGenDerivH c 1 Δ lam true =
      -Δ * (b - a) + c * ∫ lam in a..b, Δ * twoBasinPiL 1 Δ lam := by
  have hcongr : ∀ lam ∈ uIcc a b,
      twoBasinScaledGenDerivH c 1 Δ lam true = -Δ + c * (Δ * twoBasinPiL 1 Δ lam) := fun lam _ => by
    rw [twoBasinScaled_genDerivH_true c one_ne_zero]; ring
  have hcont : Continuous (fun lam => c * (Δ * twoBasinPiL 1 Δ lam)) :=
    continuous_const.mul (continuous_const.mul (continuous_twoBasinPiL 1 Δ))
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable a b),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]; ring

/-- Trajectory work identities for `R`-trajectories, non-jumping `L`-trajectories, and
`L`-trajectories jumping at `s` under `c · a_λ` (S2). -/
theorem twoBasinScaled_trajectoryWorks (c Δ s : ℝ) :
    (∫ lam in (0 : ℝ)..1, twoBasinScaledGenDerivH c 1 Δ lam true = twoBasinScaledWorkR c Δ) ∧
      (∫ lam in (0 : ℝ)..1, twoBasinScaledGenDerivH c 1 Δ lam false =
        twoBasinScaledWorkLNoJump c Δ) ∧
      ((∫ lam in (0 : ℝ)..s, twoBasinScaledGenDerivH c 1 Δ lam false) +
        (∫ lam in s..1, twoBasinScaledGenDerivH c 1 Δ lam true) =
        twoBasinScaledWorkLJump c Δ s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_twoBasinScaledGenDerivH_true, integral_twoBasinCumRateH]
    simp [twoBasinScaledWorkR]
  · rw [integral_twoBasinScaledGenDerivH_false, integral_twoBasinCumRateG]; rfl
  · rw [integral_twoBasinScaledGenDerivH_false, integral_twoBasinCumRateG,
      integral_twoBasinScaledGenDerivH_true, integral_twoBasinCumRateH]
    unfold twoBasinScaledWorkLJump; ring

/-- Jump-time probability normalization: `exp(-c G(1)) + ∫₀¹ c Δ π_R(s) exp(-c G(s)) ds = 1`. -/
theorem twoBasinScaled_jumpProb_sum_eq_one (c Δ : ℝ) :
    Real.exp (-c * twoBasinCumRateG Δ 1) +
      ∫ s in (0 : ℝ)..1, c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s) = 1 := by
  have hderiv : ∀ s, HasDerivAt (fun u => -Real.exp (-c * twoBasinCumRateG Δ u))
      (c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s)) s := fun s =>
    (((hasDerivAt_twoBasinCumRateG Δ s).const_mul (-c)).exp).neg.congr_deriv (by ring)
  have hcont : Continuous
      (fun s => c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s)) :=
    (continuous_const.mul (continuous_twoBasinPiR 1 Δ)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_twoBasinCumRateG Δ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 1)]
  simp only [twoBasinCumRateG_zero, mul_zero, Real.exp_zero]; ring

/-- Evaluation of the jump-time Jarzynski integral via FTC on `s ↦ exp(-c H(s))`. -/
theorem twoBasinScaled_jarzynski_integral_term (c Δ : ℝ) :
    ∫ s in (0 : ℝ)..1,
      c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s) *
        Real.exp (-twoBasinScaledWorkLJump c Δ s) =
      1 - Real.exp (-c * twoBasinCumRateH Δ 0) := by
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) 1,
      c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s) *
        Real.exp (-twoBasinScaledWorkLJump c Δ s) =
        c * Δ * twoBasinPiL 1 Δ s * Real.exp (-c * twoBasinCumRateH Δ s) := fun s _ => by
    unfold twoBasinScaledWorkLJump
    have hexp1 : Real.exp (-c * twoBasinCumRateG Δ s) *
        Real.exp (-(-c * twoBasinCumRateG Δ s - Δ * (1 - s) + c * twoBasinCumRateH Δ s)) =
        Real.exp ((1 - s) * Δ) * Real.exp (-c * twoBasinCumRateH Δ s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpi : twoBasinPiR 1 Δ s * Real.exp ((1 - s) * Δ) = twoBasinPiL 1 Δ s := by
      rw [twoBasinPiR, twoBasinPiL_eq]; simp only [one_mul]; ring
    calc c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s) *
          Real.exp (-(-c * twoBasinCumRateG Δ s - Δ * (1 - s) + c * twoBasinCumRateH Δ s))
        = c * Δ * twoBasinPiR 1 Δ s * (Real.exp (-c * twoBasinCumRateG Δ s) *
            Real.exp (-(-c * twoBasinCumRateG Δ s - Δ * (1 - s) + c * twoBasinCumRateH Δ s))) := by
          ring
      _ = c * Δ * (twoBasinPiR 1 Δ s * Real.exp ((1 - s) * Δ)) *
            Real.exp (-c * twoBasinCumRateH Δ s) := by
          rw [hexp1]; ring
      _ = c * Δ * twoBasinPiL 1 Δ s * Real.exp (-c * twoBasinCumRateH Δ s) := by
          rw [hpi]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s, HasDerivAt (fun u => Real.exp (-c * twoBasinCumRateH Δ u))
      (c * Δ * twoBasinPiL 1 Δ s * Real.exp (-c * twoBasinCumRateH Δ s)) s := fun s =>
    ((hasDerivAt_twoBasinCumRateH Δ s).const_mul (-c)).exp.congr_deriv (by ring)
  have hcont : Continuous
      (fun s => c * Δ * twoBasinPiL 1 Δ s * Real.exp (-c * twoBasinCumRateH Δ s)) :=
    (continuous_const.mul (continuous_twoBasinPiL 1 Δ)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_twoBasinCumRateH Δ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable 0 1)]
  simp only [twoBasinCumRateH_one, mul_zero, Real.exp_zero]

/-- Ensemble Jarzynski average `⟨exp(-W)⟩` under rate-rescaled teleportation `c · a_λ` at `β = 1`
(Supplement S2). -/
def twoBasinScaledJarzynskiAvg (c Δ : ℝ) : ℝ :=
  twoBasinPiR 1 Δ 0 * Real.exp (-twoBasinScaledWorkR c Δ) +
    twoBasinPiL 1 Δ 0 *
      (Real.exp (-c * twoBasinCumRateG Δ 1) * Real.exp (-twoBasinScaledWorkLNoJump c Δ) +
        ∫ s in (0 : ℝ)..1,
          c * Δ * twoBasinPiR 1 Δ s * Real.exp (-c * twoBasinCumRateG Δ s) *
            Real.exp (-twoBasinScaledWorkLJump c Δ s))

/-- Exact Jarzynski identity `⟨exp(-W)⟩ = 2 exp(Δ) / (1 + exp(Δ)) = exp(-ΔF)` for every rate
rescaling factor `c` (Supplement S2). -/
theorem twoBasinScaled_jarzynski (c Δ : ℝ) :
    twoBasinScaledJarzynskiAvg c Δ = 2 * Real.exp Δ / (1 + Real.exp Δ) ∧
      twoBasinScaledJarzynskiAvg c Δ = Real.exp (-twoBasinFreeEnergyDiff 1 Δ) := by
  have hmain : twoBasinScaledJarzynskiAvg c Δ = 2 * Real.exp Δ / (1 + Real.exp Δ) := by
    unfold twoBasinScaledJarzynskiAvg twoBasinScaledWorkR twoBasinScaledWorkLNoJump
    rw [twoBasinScaled_jarzynski_integral_term]
    have hno :
        Real.exp (-c * twoBasinCumRateG Δ 1) * Real.exp (-(-c * twoBasinCumRateG Δ 1)) = 1 := by
      rw [← Real.exp_add]; simp
    have hR : twoBasinPiR 1 Δ 0 * Real.exp (-(-Δ + c * twoBasinCumRateH Δ 0)) =
        twoBasinPiL 1 Δ 0 * Real.exp (-c * twoBasinCumRateH Δ 0) := by
      have hexp : Real.exp (-(-Δ + c * twoBasinCumRateH Δ 0)) =
          Real.exp Δ * Real.exp (-c * twoBasinCumRateH Δ 0) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, twoBasinPiR_zero, twoBasinPiL_zero]; simp only [one_mul]; ring
    rw [hno, hR, twoBasinPiL_zero]; simp only [one_mul]; ring
  refine ⟨hmain, ?_⟩
  have h1 := twoBasinEscortFirstMoment_eq 1 Δ
  simp only [one_mul] at h1
  rw [hmain, ← h1, twoBasinEscortFirstMoment_eq_exp_neg_freeEnergyDiff 1 Δ]; simp

end Papers.arxiv_2610_40428
