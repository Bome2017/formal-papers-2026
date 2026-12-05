module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pokou Nagacy, Berenger Akon Kpata, Nouffou
   Diarra, "Boundedness of the Hardy-Littlewood maximal operator on generalized fofana spaces",
   arXiv:2605.21670, https://arxiv.org/abs/2605.21670v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21670.Amalgam
public import Papers.arxiv_2605_21670.WeightClass

import TauCeti.MeasureTheory.Function.Lp.Complete

/-!
# Generalized Fofana Spaces, Banach Structure, Embeddings, and Ball Indicators

This module formalizes Section 2 (Definition 2.4 through Proposition 2.8) of Nagacy–Kpata–Diarra,
*Boundedness of the Hardy-Littlewood maximal operator on generalized Fofana spaces*
(arXiv:2605.21670): the continuous and discrete generalized Fofana seminorms `eContFofanaNorm`
and `eDiscFofanaNorm`, their two-sided equivalence, classical Fofana and generalized Morrey
specializations, the complex Banach space structure `GenFofanaSpace`, exponent monotonicity
embeddings (`eContFofanaNorm_mono_exponent_left`, `eContFofanaNorm_mono_exponent_right`,
`genFofanaSpace_mono_left`, `genFofanaSpace_mono_right`), and two-sided norm estimates for
characteristic functions of balls (`eContFofanaNorm_indicator_ball_equiv`).

## Main declarations

* `fofanaScaleWeight`, `fofanaDiscScaleWeight`: scale factors `φ(r)⁻¹ r ^ (d (-1/q - 1/p))` and
  `φ(r)⁻¹ r ^ (-d/q)`.
* `eContFofanaNorm`, `eDiscFofanaNorm`: continuous and discrete generalized Fofana extended
  seminorms on `EuclideanSpace ℝ (Fin d) → ε`.
* `eContFofanaNorm_equiv_eDiscFofanaNorm`, `eContFofanaNorm_powerFofanaWeight_eq`,
  `eContFofanaNorm_exponent_top_eq`: discrete norm equivalence, classical Fofana specialization,
  and generalized Morrey specialization.
* `GenFofanaSpace`, `DiscGenFofanaSpace`, `genFofanaSpace_eq_discGenFofanaSpace`,
  `GenFofanaSpace.instNormedAddCommGroup`, `GenFofanaSpace.instNormedSpace`,
  `GenFofanaSpace.instCompleteSpace`, `discGenFofanaEquiv`: generalized Fofana complex Banach
  space and equivalence with its discrete counterpart.
* `eContFofanaNorm_mono_exponent_left`, `genFofanaSpace_mono_left`,
  `eContFofanaNorm_mono_exponent_right`, `genFofanaSpace_mono_right`: monotonicity in `q` and `p`.
* `eContFofanaNorm_indicator_ball_equiv`, `indicator_ball_mem_genFofanaSpace`: two-sided norm
  comparison `1 / φ(r₀) ≈ ‖χ_{B(0, r₀)}‖_{(L^q, L^p)^φ}` and nontriviality.

## Source correspondence

Read against `arXiv:2605.21670`
(`Nagacy-Kpata-Diarra_manuscript-generalized-Fofana-spaces.tex`, `arXiv:2605.21670v1`):

* Definition 2.4 (lines 205–216): `fofanaScaleWeight`, `eContFofanaNorm`, `GenFofanaSpace`.
* Remark 2.5(1)–(5) (lines 217–228): `GenFofanaSpace`, `GenFofanaSpace.instNormedSpace`,
  `fofanaDiscScaleWeight`, `eDiscFofanaNorm`, `eContFofanaNorm_equiv_eDiscFofanaNorm`,
  `eContFofanaNorm_powerFofanaWeight_eq`, `eContFofanaNorm_exponent_top_eq`.
* Proposition 2.6 (lines 230–262): `GenFofanaSpace.instCompleteSpace`.
* Proposition 2.7(1)–(2) (`\label{prop 1}`, lines 266–291):
  `eContFofanaNorm_mono_exponent_left`, `genFofanaSpace_mono_left`,
  `eContFofanaNorm_mono_exponent_right`, `genFofanaSpace_mono_right`.
* Proposition 2.8 (lines 295–345): `eContFofanaNorm_indicator_ball_equiv`,
  `indicator_ball_mem_genFofanaSpace`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_21670

/-! ### 1. Scale Factors and Generalized Fofana Seminorms -/

section ScaleWeights

/-- Continuous generalized Fofana scale factor `ENNReal.ofReal ((φ r)⁻¹ * r ^ (d * (-1/q - 1/p)))`
(with the convention `1 / ∞ = 0` realized by `(·⁻¹).toReal`). -/
noncomputable def fofanaScaleWeight (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)))

/-- Discrete generalized Fofana scale factor `ENNReal.ofReal ((φ r)⁻¹ * r ^ (-d / q))`. -/
noncomputable def fofanaDiscScaleWeight (d : ℕ) (q : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((φ r)⁻¹ * r ^ (-(d : ℝ) * (q⁻¹).toReal))

theorem fofanaScaleWeight_def (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) :
    fofanaScaleWeight d q p φ r =
      ENNReal.ofReal ((φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal))) :=
  rfl

theorem fofanaDiscScaleWeight_def (d : ℕ) (q : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) :
    fofanaDiscScaleWeight d q φ r =
      ENNReal.ofReal ((φ r)⁻¹ * r ^ (-(d : ℝ) * (q⁻¹).toReal)) :=
  rfl

theorem fofanaScaleWeight_pos {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hφr : 0 < φ r) :
    0 < fofanaScaleWeight d q p φ r :=
  ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hφr) (Real.rpow_pos_of_pos hr _))

theorem fofanaScaleWeight_ne_zero {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hφr : 0 < φ r) :
    fofanaScaleWeight d q p φ r ≠ 0 :=
  (fofanaScaleWeight_pos hr hφr).ne'

theorem fofanaScaleWeight_ne_top (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) :
    fofanaScaleWeight d q p φ r ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem fofanaDiscScaleWeight_pos {d : ℕ} {q : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hφr : 0 < φ r) :
    0 < fofanaDiscScaleWeight d q φ r :=
  ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hφr) (Real.rpow_pos_of_pos hr _))

theorem fofanaDiscScaleWeight_ne_zero {d : ℕ} {q : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hφr : 0 < φ r) :
    fofanaDiscScaleWeight d q φ r ≠ 0 :=
  (fofanaDiscScaleWeight_pos hr hφr).ne'

theorem fofanaDiscScaleWeight_ne_top (d : ℕ) (q : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) :
    fofanaDiscScaleWeight d q φ r ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem fofanaScaleWeight_mul_rpow_eq_disc {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) :
    fofanaScaleWeight d q p φ r * ENNReal.ofReal (r ^ ((d : ℝ) * (p⁻¹).toReal)) =
      fofanaDiscScaleWeight d q φ r := by
  rw [fofanaScaleWeight_def, fofanaDiscScaleWeight_def,
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg hr.le _)]
  congr 1
  rw [mul_assoc, ← Real.rpow_add hr]
  congr 2
  ring

theorem fofanaDiscScaleWeight_mul_rpow_neg_eq {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) :
    fofanaDiscScaleWeight d q φ r * ENNReal.ofReal (r ^ (-(d : ℝ) * (p⁻¹).toReal)) =
      fofanaScaleWeight d q p φ r := by
  rw [fofanaDiscScaleWeight_def, fofanaScaleWeight_def,
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg hr.le _)]
  congr 1
  rw [mul_assoc, ← Real.rpow_add hr]
  congr 2
  ring

end ScaleWeights

section FofanaNorms

section ENormBasic

variable {d : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]

/-- The continuous generalized Fofana `ℝ≥0∞`-seminorm:
`eContFofanaNorm d q p φ f = ⨆ r > 0, (φ r)⁻¹ r ^ (d (-1/q - 1/p)) _r‖f‖_{q,p}`. -/
noncomputable def eContFofanaNorm (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ε) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f

/-- The discrete generalized Fofana `ℝ≥0∞`-seminorm:
`eDiscFofanaNorm d q p φ f = ⨆ r > 0, (φ r)⁻¹ r ^ (-d/q) _r\widetilde{‖f‖}_{q,p}`. -/
noncomputable def eDiscFofanaNorm (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ε) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f

theorem eContFofanaNorm_def (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eContFofanaNorm d q p φ f =
      ⨆ (r : ℝ) (_ : 0 < r), fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f :=
  rfl

theorem eDiscFofanaNorm_def (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscFofanaNorm d q p φ f =
      ⨆ (r : ℝ) (_ : 0 < r), fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f :=
  rfl

theorem le_eContFofanaNorm {q p : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f ≤ eContFofanaNorm d q p φ f :=
  le_iSup₂_of_le r hr le_rfl

theorem eContFofanaNorm_le_iff {q p : ℝ≥0∞} {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ε}
    {C : ℝ≥0∞} :
    eContFofanaNorm d q p φ f ≤ C ↔
      ∀ ⦃r : ℝ⦄, 0 < r → fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f ≤ C := by
  simp only [eContFofanaNorm_def, iSup_le_iff]

theorem le_eDiscFofanaNorm {q p : ℝ≥0∞} {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f ≤ eDiscFofanaNorm d q p φ f :=
  le_iSup₂_of_le r hr le_rfl

theorem eDiscFofanaNorm_le_iff {q p : ℝ≥0∞} {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ε}
    {C : ℝ≥0∞} :
    eDiscFofanaNorm d q p φ f ≤ C ↔
      ∀ ⦃r : ℝ⦄, 0 < r → fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f ≤ C := by
  simp only [eDiscFofanaNorm_def, iSup_le_iff]

theorem eContFofanaNorm_congr_ae {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ε} (hfg : f =ᵐ[volume] g) :
    eContFofanaNorm d q p φ f = eContFofanaNorm d q p φ g := by
  simp only [eContFofanaNorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by rw [eContAmalgamNorm_congr_ae hfg]

theorem eDiscFofanaNorm_congr_ae {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ε} (hfg : f =ᵐ[volume] g) :
    eDiscFofanaNorm d q p φ f = eDiscFofanaNorm d q p φ g := by
  simp only [eDiscFofanaNorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by rw [eDiscAmalgamNorm_congr_ae hfg]

@[simp]
theorem eContFofanaNorm_aeeqFun {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ε) (hf : AEStronglyMeasurable f volume) :
    eContFofanaNorm d q p φ (AEEqFun.mk f hf) = eContFofanaNorm d q p φ f :=
  eContFofanaNorm_congr_ae (AEEqFun.coeFn_mk f hf)

@[simp]
theorem eDiscFofanaNorm_aeeqFun {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ε) (hf : AEStronglyMeasurable f volume) :
    eDiscFofanaNorm d q p φ (AEEqFun.mk f hf) = eDiscFofanaNorm d q p φ f :=
  eDiscFofanaNorm_congr_ae (AEEqFun.coeFn_mk f hf)

end ENormBasic

section ContinuousENorm

variable {d : ℕ} {ε ε' : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace ε'] [ENorm ε']

theorem eContFofanaNorm_mono_enorm_ae {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eContFofanaNorm d q p φ f ≤ eContFofanaNorm d q p φ g :=
  eContFofanaNorm_le_iff.mpr fun _ hr ↦
    (mul_le_mul_right (eContAmalgamNorm_mono_enorm_ae hf h) _).trans (le_eContFofanaNorm hr g)

theorem eContFofanaNorm_mono_enorm {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eContFofanaNorm d q p φ f ≤ eContFofanaNorm d q p φ g :=
  eContFofanaNorm_mono_enorm_ae hf (ae_of_all volume h)

theorem eDiscFofanaNorm_mono_enorm_ae {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eDiscFofanaNorm d q p φ f ≤ eDiscFofanaNorm d q p φ g :=
  eDiscFofanaNorm_le_iff.mpr fun _ hr ↦
    (mul_le_mul_right (eDiscAmalgamNorm_mono_enorm_ae hf h) _).trans (le_eDiscFofanaNorm hr g)

theorem eDiscFofanaNorm_mono_enorm {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eDiscFofanaNorm d q p φ f ≤ eDiscFofanaNorm d q p φ g :=
  eDiscFofanaNorm_mono_enorm_ae hf (ae_of_all volume h)

@[simp]
theorem eContFofanaNorm_enorm {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ε) (hf : AEStronglyMeasurable f volume) :
    eContFofanaNorm d q p φ (fun x ↦ ‖f x‖ₑ) = eContFofanaNorm d q p φ f := by
  simp only [eContFofanaNorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by rw [eContAmalgamNorm_enorm f hf]

@[simp]
theorem eDiscFofanaNorm_enorm {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ε) (hf : AEStronglyMeasurable f volume) :
    eDiscFofanaNorm d q p φ (fun x ↦ ‖f x‖ₑ) = eDiscFofanaNorm d q p φ f := by
  simp only [eDiscFofanaNorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by rw [eDiscAmalgamNorm_enorm f hf]

end ContinuousENorm

section ENNRealScaleAndMeas

variable {d : ℕ}

theorem eContFofanaNorm_const_mul_ennreal {q p : ℝ≥0∞} {φ : ℝ → ℝ} (c : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEStronglyMeasurable f volume) :
    eContFofanaNorm d q p φ (fun x ↦ c * f x) = c * eContFofanaNorm d q p φ f := by
  simp only [eContFofanaNorm_def, eContAmalgamNorm_const_mul_ennreal c hf, ENNReal.mul_iSup]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by ring

theorem eContFofanaNorm_const_mul_ennreal_of_pos {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq : 0 < q) (hp : 0 < p) (c : ℝ≥0∞) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    eContFofanaNorm d q p φ (fun x ↦ c * f x) = c * eContFofanaNorm d q p φ f := by
  simp only [eContFofanaNorm_def, eContAmalgamNorm_const_mul_ennreal_of_pos hq hp c f,
    ENNReal.mul_iSup]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by ring

theorem eDiscFofanaNorm_const_mul_ennreal {q p : ℝ≥0∞} {φ : ℝ → ℝ} (c : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEStronglyMeasurable f volume) :
    eDiscFofanaNorm d q p φ (fun x ↦ c * f x) = c * eDiscFofanaNorm d q p φ f := by
  simp only [eDiscFofanaNorm_def, eDiscAmalgamNorm_const_mul_ennreal c hf, ENNReal.mul_iSup]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by ring

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]

theorem eContFofanaNorm_eq_top_of_not_aestronglyMeasurable {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hp : p ≠ 0) (hφ1 : 0 < φ 1) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : ¬ AEStronglyMeasurable f volume) :
    eContFofanaNorm d q p φ f = ∞ := by
  have hle := le_eContFofanaNorm (d := d) (q := q) (p := p) (φ := φ) one_pos f
  rw [eContAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp one_pos hf,
    ENNReal.mul_top (fofanaScaleWeight_ne_zero one_pos hφ1)] at hle
  exact top_le_iff.mp hle

theorem eDiscFofanaNorm_eq_top_of_not_aestronglyMeasurable {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hp : p ≠ 0) (hφ1 : 0 < φ 1) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : ¬ AEStronglyMeasurable f volume) :
    eDiscFofanaNorm d q p φ f = ∞ := by
  have hle := le_eDiscFofanaNorm (d := d) (q := q) (p := p) (φ := φ) one_pos f
  rw [eDiscAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp one_pos hf,
    ENNReal.mul_top (fofanaDiscScaleWeight_ne_zero one_pos hφ1)] at hle
  exact top_le_iff.mp hle

theorem aestronglyMeasurable_of_eContFofanaNorm_lt_top {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hp : p ≠ 0) (hφ1 : 0 < φ 1) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : eContFofanaNorm d q p φ f < ∞) :
    AEStronglyMeasurable f volume := by
  by_contra hnot
  exact hf.ne (eContFofanaNorm_eq_top_of_not_aestronglyMeasurable hp hφ1 hnot)

theorem aestronglyMeasurable_of_eDiscFofanaNorm_lt_top {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hp : p ≠ 0) (hφ1 : 0 < φ 1) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : eDiscFofanaNorm d q p φ f < ∞) :
    AEStronglyMeasurable f volume := by
  by_contra hnot
  exact hf.ne (eDiscFofanaNorm_eq_top_of_not_aestronglyMeasurable hp hφ1 hnot)

end ENNRealScaleAndMeas

section ESeminormedAddMonoid

variable {d : ℕ} {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

@[to_fun (attr := simp) eContFofanaNorm_fun_zero]
theorem eContFofanaNorm_zero {q p : ℝ≥0∞} {φ : ℝ → ℝ} :
    eContFofanaNorm d q p φ (0 : EuclideanSpace ℝ (Fin d) → ε) = 0 := by
  simp [eContFofanaNorm_def]

@[to_fun (attr := simp) eDiscFofanaNorm_fun_zero]
theorem eDiscFofanaNorm_zero {q p : ℝ≥0∞} {φ : ℝ → ℝ} :
    eDiscFofanaNorm d q p φ (0 : EuclideanSpace ℝ (Fin d) → ε) = 0 := by
  simp [eDiscFofanaNorm_def]

variable [ContinuousAdd ε]

theorem eContFofanaNorm_add_le [TopologicalSpace.PseudoMetrizableSpace ε]
    {q p : ℝ≥0∞} {φ : ℝ → ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (f g : EuclideanSpace ℝ (Fin d) → ε) :
    eContFofanaNorm d q p φ (f + g) ≤ eContFofanaNorm d q p φ f + eContFofanaNorm d q p φ g := by
  refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  calc fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r (f + g)
      ≤ fofanaScaleWeight d q p φ r * (eContAmalgamNorm q p r f + eContAmalgamNorm q p r g) :=
        mul_le_mul_right (eContAmalgamNorm_add_le hq hp f g) _
    _ = fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f +
          fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r g := mul_add _ _ _
    _ ≤ eContFofanaNorm d q p φ f + eContFofanaNorm d q p φ g :=
        add_le_add (le_eContFofanaNorm hr f) (le_eContFofanaNorm hr g)

theorem eContFofanaNorm_add_le'_of_aestronglyMeasurable (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ε}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eContFofanaNorm d q p φ (f + g) ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
      (eContFofanaNorm d q p φ f + eContFofanaNorm d q p φ g) := by
  refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  calc fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r (f + g)
      ≤ fofanaScaleWeight d q p φ r * (ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (eContAmalgamNorm q p r f + eContAmalgamNorm q p r g)) :=
        mul_le_mul_right (eContAmalgamNorm_add_le'_of_aestronglyMeasurable q p hf hg) _
    _ = ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f +
            fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r g) := by ring
    _ ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (eContFofanaNorm d q p φ f + eContFofanaNorm d q p φ g) :=
        mul_le_mul_right (add_le_add (le_eContFofanaNorm hr f) (le_eContFofanaNorm hr g)) _

theorem eDiscFofanaNorm_add_le {q p : ℝ≥0∞} {φ : ℝ → ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (f g : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscFofanaNorm d q p φ (f + g) ≤ eDiscFofanaNorm d q p φ f + eDiscFofanaNorm d q p φ g := by
  refine eDiscFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  calc fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r (f + g)
      ≤ fofanaDiscScaleWeight d q φ r * (eDiscAmalgamNorm q p r f + eDiscAmalgamNorm q p r g) :=
        mul_le_mul_right (eDiscAmalgamNorm_add_le hq hp f g) _
    _ = fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f +
          fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r g := mul_add _ _ _
    _ ≤ eDiscFofanaNorm d q p φ f + eDiscFofanaNorm d q p φ g :=
        add_le_add (le_eDiscFofanaNorm hr f) (le_eDiscFofanaNorm hr g)

theorem eDiscFofanaNorm_add_le' (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscFofanaNorm d q p φ (f + g) ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
      (eDiscFofanaNorm d q p φ f + eDiscFofanaNorm d q p φ g) := by
  refine eDiscFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  calc fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r (f + g)
      ≤ fofanaDiscScaleWeight d q φ r * (ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (eDiscAmalgamNorm q p r f + eDiscAmalgamNorm q p r g)) :=
        mul_le_mul_right (eDiscAmalgamNorm_add_le' q p f g) _
    _ = ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f +
            fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r g) := by ring
    _ ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
          (eDiscFofanaNorm d q p φ f + eDiscFofanaNorm d q p φ g) :=
        mul_le_mul_right (add_le_add (le_eDiscFofanaNorm hr f) (le_eDiscFofanaNorm hr g)) _

end ESeminormedAddMonoid

section ENormedAddMonoid

variable {d : ℕ} {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]

theorem eDiscFofanaNorm_eq_zero_iff {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq : q ≠ 0) (hp : p ≠ 0) (hφ1 : 0 < φ 1) {f : EuclideanSpace ℝ (Fin d) → ε} :
    eDiscFofanaNorm d q p φ f = 0 ↔ f =ᵐ[volume] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [eDiscFofanaNorm_congr_ae h0, eDiscFofanaNorm_zero]⟩
  have hle := (le_eDiscFofanaNorm (d := d) (q := q) (p := p) (φ := φ) one_pos f).trans_eq h0
  rcases mul_eq_zero.mp (le_antisymm hle zero_le) with hsc | ham
  · exact False.elim (fofanaDiscScaleWeight_ne_zero one_pos hφ1 hsc)
  · exact (eDiscAmalgamNorm_eq_zero_iff hq hp one_pos).1 ham

theorem eContFofanaNorm_eq_zero_iff [TopologicalSpace.PseudoMetrizableSpace ε]
    {q p : ℝ≥0∞} {φ : ℝ → ℝ} (hq : q ≠ 0) (hp : p ≠ 0) (hφ1 : 0 < φ 1)
    {f : EuclideanSpace ℝ (Fin d) → ε} :
    eContFofanaNorm d q p φ f = 0 ↔ f =ᵐ[volume] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [eContFofanaNorm_congr_ae h0, eContFofanaNorm_zero]⟩
  have hle := (le_eContFofanaNorm (d := d) (q := q) (p := p) (φ := φ) one_pos f).trans_eq h0
  rcases mul_eq_zero.mp (le_antisymm hle zero_le) with hsc | ham
  · exact False.elim (fofanaScaleWeight_ne_zero one_pos hφ1 hsc)
  · exact (eContAmalgamNorm_eq_zero_iff hq hp one_pos).1 ham

end ENormedAddMonoid

section NormedGroup

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]

@[simp]
theorem eContFofanaNorm_neg {q p : ℝ≥0∞} {φ : ℝ → ℝ} (f : EuclideanSpace ℝ (Fin d) → F) :
    eContFofanaNorm d q p φ (-f) = eContFofanaNorm d q p φ f := by
  simp [eContFofanaNorm_def]

@[simp]
theorem eDiscFofanaNorm_neg {q p : ℝ≥0∞} {φ : ℝ → ℝ} (f : EuclideanSpace ℝ (Fin d) → F) :
    eDiscFofanaNorm d q p φ (-f) = eDiscFofanaNorm d q p φ f := by
  simp [eDiscFofanaNorm_def]

@[simp]
theorem eContFofanaNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] {q p : ℝ≥0∞} {φ : ℝ → ℝ} (c : 𝕜)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    eContFofanaNorm d q p φ (c • f) = ‖c‖ₑ * eContFofanaNorm d q p φ f := by
  simp only [eContFofanaNorm_def, eContAmalgamNorm_const_smul, ENNReal.mul_iSup]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by ring

@[simp]
theorem eDiscFofanaNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] {q p : ℝ≥0∞} {φ : ℝ → ℝ} (c : 𝕜)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    eDiscFofanaNorm d q p φ (c • f) = ‖c‖ₑ * eDiscFofanaNorm d q p φ f := by
  simp only [eDiscFofanaNorm_def, eDiscAmalgamNorm_const_smul, ENNReal.mul_iSup]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by ring

end NormedGroup

end FofanaNorms

/-! ### 2. Discrete Equivalence and Classical Specializations (Remark 2.5) -/

section EquivalenceAndSpecializations

/-- Equivalence between the continuous and discrete generalized Fofana seminorms (Remark 2.5(3)):
for `1 ≤ q, p ≤ ∞`, there exists `C > 0` (independent of `φ` and `f`) such that
`C⁻¹ * \widetilde{‖f‖}_{(L^q, L^p)^φ} ≤ ‖f‖_{(L^q, L^p)^φ} ≤ C * \widetilde{‖f‖}_{(L^q, L^p)^φ}`. -/
theorem eContFofanaNorm_equiv_eDiscFofanaNorm {d : ℕ} {q p : ℝ≥0∞}
    (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → ℝ) {ε : Type*} [TopologicalSpace ε]
      [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
      (f : EuclideanSpace ℝ (Fin d) → ε),
      ENNReal.ofReal C⁻¹ * eDiscFofanaNorm d q p φ f ≤ eContFofanaNorm d q p φ f ∧
        eContFofanaNorm d q p φ f ≤ ENNReal.ofReal C * eDiscFofanaNorm d q p φ f := by
  obtain ⟨C, hC_pos, hC⟩ := eContAmalgamNorm_equiv_eDiscAmalgamNorm (d := d) hq hp
  refine ⟨C, hC_pos, fun φ {ε} _ _ _ f ↦ ⟨?_, ?_⟩⟩
  · have hmul : ENNReal.ofReal C⁻¹ * eDiscFofanaNorm d q p φ f =
        ⨆ (r : ℝ) (_ : 0 < r),
          ENNReal.ofReal C⁻¹ * (fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f) := by
      simp only [eDiscFofanaNorm_def, ENNReal.mul_iSup]
    rw [hmul]
    refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    obtain ⟨hlo, _⟩ := hC hr f
    calc ENNReal.ofReal C⁻¹ * (fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f)
        = fofanaScaleWeight d q p φ r * (ENNReal.ofReal C⁻¹ *
            ENNReal.ofReal (r ^ ((d : ℝ) * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f) := by
          rw [← fofanaScaleWeight_mul_rpow_eq_disc hr]; ring
      _ ≤ fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f := by gcongr
      _ ≤ eContFofanaNorm d q p φ f := le_eContFofanaNorm hr f
  · refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
    obtain ⟨_, hhi⟩ := hC hr f
    calc fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r f
        ≤ fofanaScaleWeight d q p φ r * (ENNReal.ofReal C *
            ENNReal.ofReal (r ^ ((d : ℝ) * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f) := by gcongr
      _ = ENNReal.ofReal C * (fofanaDiscScaleWeight d q φ r * eDiscAmalgamNorm q p r f) := by
          rw [← fofanaScaleWeight_mul_rpow_eq_disc hr]; ring
      _ ≤ ENNReal.ofReal C * eDiscFofanaNorm d q p φ f := by gcongr; exact le_eDiscFofanaNorm hr f

/-- Specialization to classical Fofana spaces (Remark 2.5(4)): when `φ = powerFofanaWeight d α`,
`‖f‖_{(L^q, L^p)^φ} = ⨆ r > 0, r ^ (d * (1/α - 1/q - 1/p)) _r‖f‖_{q, p}`. -/
theorem eContFofanaNorm_powerFofanaWeight_eq {d : ℕ} (q p α : ℝ≥0∞)
    {ε : Type*} [TopologicalSpace ε] [ENorm ε] (f : EuclideanSpace ℝ (Fin d) → ε) :
    eContFofanaNorm d q p (powerFofanaWeight d α) f =
      ⨆ (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ ((d : ℝ) * ((α⁻¹).toReal - (q⁻¹).toReal - (p⁻¹).toReal))) *
          eContAmalgamNorm q p r f := by
  simp only [eContFofanaNorm_def]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  congr 2
  rw [fofanaScaleWeight_def, powerFofanaWeight_apply, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  have hexp : -(-(d : ℝ) * (α⁻¹).toReal) + (d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal) =
      (d : ℝ) * ((α⁻¹).toReal - (q⁻¹).toReal - (p⁻¹).toReal) := by ring
  rw [hexp]

/-- Specialization to Nakai's generalized Morrey spaces (Remark 2.5(5)): at `p = ∞`, for every
`AEStronglyMeasurable` function `f`,
`‖f‖_{(L^q, L^∞)^φ} = ⨆ r > 0, (φ r)⁻¹ r ^ (-d/q) ⨆ y, ‖f χ_{B(y, r)}‖_q`. -/
theorem eContFofanaNorm_exponent_top_eq {d : ℕ} (q : ℝ≥0∞) (φ : ℝ → ℝ)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    eContFofanaNorm d q ∞ φ f =
      ⨆ (r : ℝ) (_ : 0 < r),
        fofanaDiscScaleWeight d q φ r *
          ⨆ y : EuclideanSpace ℝ (Fin d), eLpNorm f q (volume.restrict (Metric.ball y r)) := by
  simp only [eContFofanaNorm_def, eContAmalgamNorm_exponent_top_eq_iSup hf]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  congr 1
  rw [fofanaScaleWeight_def, fofanaDiscScaleWeight_def]
  simp

end EquivalenceAndSpecializations

/-! ### 3. Generalized Fofana Banach Space (Definition 2.4, Remark 2.5, Proposition 2.6) -/

section BanachSpace

/-- The continuous generalized Fofana space `(L^q, L^p)^φ(ℝ^d)` as a complex vector submodule of
`EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
noncomputable def GenFofanaSpace (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) :
    Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) where
  carrier := {f | eContFofanaNorm d q p φ f < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eContFofanaNorm_congr_ae AEEqFun.coeFn_zero, eContFofanaNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [eContFofanaNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eContFofanaNorm_add_le'_of_aestronglyMeasurable d q p φ f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.LpAddConst_lt_top q) (ENNReal.LpAddConst_lt_top p)) (ENNReal.add_lt_top.2 ⟨hf, hg⟩))
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    rw [eContFofanaNorm_congr_ae (AEEqFun.coeFn_smul c f), eContFofanaNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

/-- The discrete generalized Fofana space `(L^q, ℓ^p)^φ(ℝ^d)` as a complex vector submodule of
`EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
noncomputable def DiscGenFofanaSpace (d : ℕ) (q p : ℝ≥0∞) (φ : ℝ → ℝ) :
    Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) where
  carrier := {f | eDiscFofanaNorm d q p φ f < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eDiscFofanaNorm_congr_ae AEEqFun.coeFn_zero, eDiscFofanaNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [eDiscFofanaNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eDiscFofanaNorm_add_le' d q p φ f g).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.LpAddConst_lt_top q) (ENNReal.LpAddConst_lt_top p)) (ENNReal.add_lt_top.2 ⟨hf, hg⟩))
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    rw [eDiscFofanaNorm_congr_ae (AEEqFun.coeFn_smul c f), eDiscFofanaNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

@[simp]
theorem mem_genFofanaSpace_iff {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ} :
    f ∈ GenFofanaSpace d q p φ ↔ eContFofanaNorm d q p φ f < ∞ :=
  Iff.rfl

@[simp]
theorem mem_discGenFofanaSpace_iff {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ} :
    f ∈ DiscGenFofanaSpace d q p φ ↔ eDiscFofanaNorm d q p φ f < ∞ :=
  Iff.rfl

/-- For `1 ≤ q, p ≤ ∞`, the continuous and discrete generalized Fofana spaces coincide as
complex submodules of `EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
theorem genFofanaSpace_eq_discGenFofanaSpace {d : ℕ} {q p : ℝ≥0∞} (φ : ℝ → ℝ)
    (hq : 1 ≤ q) (hp : 1 ≤ p) :
    GenFofanaSpace d q p φ = DiscGenFofanaSpace d q p φ := by
  obtain ⟨C, hC_pos, hC⟩ := eContFofanaNorm_equiv_eDiscFofanaNorm (d := d) hq hp
  ext f
  simp only [mem_genFofanaSpace_iff, mem_discGenFofanaSpace_iff]
  obtain ⟨hlo, hhi⟩ := hC φ (f : EuclideanSpace ℝ (Fin d) → ℂ)
  refine ⟨fun hf ↦ ?_, fun hf ↦ hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩
  have hprod : ENNReal.ofReal C⁻¹ * eDiscFofanaNorm d q p φ f < ∞ := hlo.trans_lt hf
  rcases ENNReal.mul_lt_top_iff.mp hprod with ⟨_, h⟩ | h0 | h0
  · exact h
  · exact False.elim ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hC_pos)).ne' h0)
  · simp [h0]

namespace GenFofanaSpace

variable {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}

noncomputable instance instCoeFun :
    CoeFun (GenFofanaSpace d q p φ) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨fun f ↦ ((f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) : EuclideanSpace ℝ (Fin d) → ℂ)⟩

@[ext high]
theorem ext {f g : GenFofanaSpace d q p φ}
    (h : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g) : f = g :=
  Subtype.ext (AEEqFun.ext h)

theorem aestronglyMeasurable (f : GenFofanaSpace d q p φ) :
    AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin d) → ℂ) volume :=
  f.val.aestronglyMeasurable

theorem eContFofanaNorm_lt_top (f : GenFofanaSpace d q p φ) : eContFofanaNorm d q p φ f < ∞ :=
  f.2

theorem eContFofanaNorm_ne_top (f : GenFofanaSpace d q p φ) : eContFofanaNorm d q p φ f ≠ ∞ :=
  f.2.ne

noncomputable instance instNorm : Norm (GenFofanaSpace d q p φ) :=
  ⟨fun f ↦ (eContFofanaNorm d q p φ f).toReal⟩

noncomputable instance instNNNorm : NNNorm (GenFofanaSpace d q p φ) :=
  ⟨fun f ↦ .mk ‖f‖ ENNReal.toReal_nonneg⟩

noncomputable instance instDist : Dist (GenFofanaSpace d q p φ) :=
  ⟨fun f g ↦ ‖-f + g‖⟩

noncomputable instance instEDist : EDist (GenFofanaSpace d q p φ) :=
  ⟨fun f g ↦ eContFofanaNorm d q p φ (-⇑f + ⇑g)⟩

theorem norm_def (f : GenFofanaSpace d q p φ) : ‖f‖ = (eContFofanaNorm d q p φ f).toReal := rfl

theorem nnnorm_def (f : GenFofanaSpace d q p φ) : ‖f‖₊ = (eContFofanaNorm d q p φ f).toNNReal := rfl

theorem enorm_def (f : GenFofanaSpace d q p φ) : ‖f‖ₑ = eContFofanaNorm d q p φ f :=
  ENNReal.coe_toNNReal (eContFofanaNorm_ne_top f)

theorem dist_def (f g : GenFofanaSpace d q p φ) :
    dist f g = (eContFofanaNorm d q p φ (⇑f - ⇑g)).toReal := by
  have h_ae : (⇑(↑(-f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) =ᵐ[volume] -(⇑f) + ⇑g := by
    rw [Submodule.coe_add, Submodule.coe_neg]
    exact (AEEqFun.coeFn_add _ _).trans ((AEEqFun.coeFn_neg _).add ae_eq_rfl)
  change (eContFofanaNorm d q p φ (⇑(↑(-f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal = _
  rw [eContFofanaNorm_congr_ae h_ae, ← eContFofanaNorm_neg]
  congr 2; ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; abel

theorem edist_def (f g : GenFofanaSpace d q p φ) :
    edist f g = eContFofanaNorm d q p φ (⇑f - ⇑g) := by
  change eContFofanaNorm d q p φ (-⇑f + ⇑g) = _; rw [← eContFofanaNorm_neg]; congr 1; abel

protected theorem edist_dist (f g : GenFofanaSpace d q p φ) :
    edist f g = ENNReal.ofReal (dist f g) := by
  rw [edist_def, dist_def]
  change eContFofanaNorm d q p φ (⇑(f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) -
      ⇑(g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) = _
  rw [eContFofanaNorm_congr_ae (AEEqFun.coeFn_sub (f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)
      (g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)).symm, ← Submodule.coe_sub,
    ENNReal.ofReal_toReal (eContFofanaNorm_ne_top (f - g))]

noncomputable instance instNormedAddCommGroup [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)]
    [hφ1 : Fact (0 < φ 1)] : NormedAddCommGroup (GenFofanaSpace d q p φ) :=
  fast_instance% { AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        change (eContFofanaNorm d q p φ
          (⇑(↑(0 : GenFofanaSpace d q p φ) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal = 0
        rw [Submodule.coe_zero, eContFofanaNorm_congr_ae AEEqFun.coeFn_zero,
          eContFofanaNorm_zero, ENNReal.toReal_zero]
      neg' := fun f ↦ by
        change (eContFofanaNorm d q p φ
          (⇑(↑(-f) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal =
          (eContFofanaNorm d q p φ f).toReal
        rw [Submodule.coe_neg, eContFofanaNorm_congr_ae (AEEqFun.coeFn_neg _),
          eContFofanaNorm_neg]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def,
          ← ENNReal.toReal_add (eContFofanaNorm_ne_top f) (eContFofanaNorm_ne_top g)]
        refine ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨eContFofanaNorm_ne_top f, eContFofanaNorm_ne_top g⟩) ?_
        change eContFofanaNorm d q p φ
          (⇑(↑(f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≤ _
        rw [Submodule.coe_add, eContFofanaNorm_congr_ae (AEEqFun.coeFn_add _ _)]
        exact eContFofanaNorm_add_le hq.out hp.out f g
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
        exact ext (((eContFofanaNorm_eq_zero_iff (zero_lt_one.trans_le hq.out).ne'
          (zero_lt_one.trans_le hp.out).ne' hφ1.out).1
          (hf.resolve_right (eContFofanaNorm_ne_top f))).trans (by
            change 0 =ᵐ[volume]
              ⇑(↑(0 : GenFofanaSpace d q p φ) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)
            rw [Submodule.coe_zero]; exact AEEqFun.coeFn_zero.symm)) }
    with dist_eq := fun _ _ ↦ rfl, edist := edist, edist_dist := GenFofanaSpace.edist_dist }

noncomputable instance instIsBoundedSMul [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < φ 1)] :
    IsBoundedSMul ℂ (GenFofanaSpace d q p φ) :=
  IsBoundedSMul.of_eNorm_smul_le fun c f ↦ by
    rw [enorm_def, enorm_def]
    change eContFofanaNorm d q p φ (⇑(↑(c • f) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≤
      ‖c‖ₑ * eContFofanaNorm d q p φ f
    rw [Submodule.coe_smul, eContFofanaNorm_congr_ae (AEEqFun.coeFn_smul c _),
      eContFofanaNorm_const_smul]

noncomputable instance instNormedSpace [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < φ 1)] :
    NormedSpace ℂ (GenFofanaSpace d q p φ) where
  norm_smul_le c f := _root_.norm_smul_le c f

private lemma eContAmalgamNorm_liminf_le {q p : ℝ≥0∞} {r : ℝ} (hp : 1 ≤ p)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEStronglyMeasurable g volume)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) {n : ℕ} {C : ℝ≥0∞}
    (hbound : ∀ᶠ m in atTop, eContAmalgamNorm q p r (f n - f m) ≤ C) :
    eContAmalgamNorm q p r (f n - g) ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let a : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun m y ↦ eLpNorm (f n - f m) q (volume.restrict (Metric.ball y r))
  let c : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ eLpNorm (f n - g) q (volume.restrict (Metric.ball y r))
  have hfatou : ∀ y, c y ≤ atTop.liminf (fun m ↦ a m y) := fun y ↦
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m ↦ ((hf n).sub (hf m)).restrict)
      (f n - g) ((hf n).sub hg).restrict
      ((ae_restrict_of_ae hlim).mono fun _ hx ↦ tendsto_const_nhds.sub hx)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eContAmalgamNorm_exponent_top_eq_iSup ((hf n).sub hg)]
    refine iSup_le fun y ↦ ?_
    refine ((hfatou y).trans (liminf_le_liminf (.of_forall fun m ↦ ?_))).trans
      (liminf_le_of_frequently_le' hbound.frequently)
    rw [eContAmalgamNorm_exponent_top_eq_iSup ((hf n).sub (hf m))]
    exact le_iSup (a m) y
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eContAmalgamNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (measurable_eLpNorm_restrict_ball ((hf n).sub hg)).aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have hpow_lim : ∀ y, c y ^ p.toReal ≤ atTop.liminf (fun m ↦ a m y ^ p.toReal) := fun y ↦ by
      rw [show atTop.liminf (fun m ↦ a m y ^ p.toReal) = atTop.liminf (fun m ↦ a m y) ^ p.toReal
        from (OrderIso.liminf_apply (ENNReal.orderIsoRpow p.toReal hp_pos) ?_ ?_ ?_ ?_).symm] <;>
        first | exact ENNReal.rpow_le_rpow (hfatou y) hp_pos.le | isBoundedDefault
    have hm_eq : ∀ m, ∫⁻ y, a m y ^ p.toReal ∂volume =
        eContAmalgamNorm q p r (f n - f m) ^ p.toReal := fun m ↦ by
      have hm := congrArg (· ^ p.toReal)
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (f := fun y ↦ eLpNorm (f n - f m) q (volume.restrict (Metric.ball y r)))
          (μ := volume) hp0 hp_top
          (measurable_eLpNorm_restrict_ball ((hf n).sub (hf m))).aestronglyMeasurable)
      simp only [eNorm_eq_self] at hm
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ← eContAmalgamNorm_def, eq_comm] at hm
    have hint_le : ∫⁻ y, c y ^ p.toReal ∂volume ≤ C ^ p.toReal := calc
      ∫⁻ y, c y ^ p.toReal ∂volume ≤ ∫⁻ y, atTop.liminf (fun m ↦ a m y ^ p.toReal) ∂volume :=
          lintegral_mono hpow_lim
      _ ≤ atTop.liminf (fun m ↦ ∫⁻ y, a m y ^ p.toReal ∂volume) :=
          lintegral_liminf_le' fun m ↦
            (measurable_eLpNorm_restrict_ball (q := q) (r := r)
              ((hf n).sub (hf m))).aemeasurable.pow_const p.toReal
      _ = atTop.liminf (fun m ↦ eContAmalgamNorm q p r (f n - f m) ^ p.toReal) := by
          simp_rw [hm_eq]
      _ ≤ C ^ p.toReal := liminf_le_of_frequently_le'
          (hbound.frequently.mono fun m hm ↦ ENNReal.rpow_le_rpow hm hp_pos.le)
    calc (∫⁻ y, c y ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤ (C ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hint_le (one_div_nonneg.mpr hp_pos.le)
      _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Completeness of `(L^q, L^p)^φ(ℝ^d)` for `1 ≤ q, p ≤ ∞` and `0 < φ 1` (in particular for every
`φ ∈ 𝒢_{q,p}`, Proposition 2.6). -/
noncomputable instance instCompleteSpace [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)]
    [hφ1 : Fact (0 < φ 1)] : CompleteSpace (GenFofanaSpace d q p φ) := by
  let B : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ n
  have hB_pos : ∀ n, 0 < B n := fun n ↦ pow_pos (by norm_num) n
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun f hf ↦ ?_
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  let b : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hb_eq : ∀ n, ENNReal.ofReal (B n) = b n := fun n ↦ by
    rw [show B n = ((2 : ℝ)⁻¹) ^ n by simp [B, one_div],
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num [b]
  have h_cau : ∀ N n m, N ≤ n → N ≤ m → eContFofanaNorm d q p φ (⇑(f n) - ⇑(f m)) ≤ b N :=
    fun N n m hn hm ↦ by
      have hdist := hf N n m hn hm
      rw [dist_def] at hdist
      have hne : eContFofanaNorm d q p φ (⇑(f n) - ⇑(f m)) ≠ ∞ := by
        change eContFofanaNorm d q p φ (⇑(↑(f n) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) -
            ⇑(↑(f m) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≠ ∞
        rw [eContFofanaNorm_congr_ae (AEEqFun.coeFn_sub
            (↑(f n) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) ↑(f m)).symm, ← Submodule.coe_sub]
        exact eContFofanaNorm_ne_top (f n - f m)
      have hlt := (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr hdist
      rw [hb_eq N] at hlt
      exact hlt.le
  have h_amalg1 : ∀ N n m, N ≤ n → N ≤ m →
      eDiscAmalgamNorm q p 1 (⇑(f n) - ⇑(f m)) ≤
        ((d : ℝ≥0∞) + 1) ^ (2 * d) * (fofanaScaleWeight d q p φ 1)⁻¹ * b N := by
    intro N n m hn hm
    have h1 := mul_eDiscAmalgamNorm_le_eContAmalgamNorm (d := d) hq.out hp.out one_pos
      (⇑(f n) - ⇑(f m))
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    have h2 := (le_eContFofanaNorm (d := d) (q := q) (p := p) (φ := φ) one_pos
      (⇑(f n) - ⇑(f m))).trans (h_cau N n m hn hm)
    have hsc0 : fofanaScaleWeight d q p φ 1 ≠ 0 := fofanaScaleWeight_ne_zero one_pos hφ1.out
    have hsc_top : fofanaScaleWeight d q p φ 1 ≠ ∞ := fofanaScaleWeight_ne_top d q p φ 1
    have h3 : eContAmalgamNorm q p 1 (⇑(f n) - ⇑(f m)) ≤
        (fofanaScaleWeight d q p φ 1)⁻¹ * b N := by
      rw [← ENNReal.mul_le_mul_iff_left hsc0 hsc_top,
        mul_right_comm, ENNReal.inv_mul_cancel hsc0 hsc_top, one_mul]
      rwa [mul_comm]
    calc eDiscAmalgamNorm q p 1 (⇑(f n) - ⇑(f m))
        ≤ ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContAmalgamNorm q p 1 (⇑(f n) - ⇑(f m)) := h1
      _ ≤ ((d : ℝ≥0∞) + 1) ^ (2 * d) * ((fofanaScaleWeight d q p φ 1)⁻¹ * b N) := by gcongr
      _ = ((d : ℝ≥0∞) + 1) ^ (2 * d) * (fofanaScaleWeight d q p φ 1)⁻¹ * b N := by ring
  let C₁ : ℝ≥0∞ := ((d : ℝ≥0∞) + 1) ^ (2 * d) * (fofanaScaleWeight d q p φ 1)⁻¹
  have hC₁_top : C₁ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top d, ENNReal.one_ne_top⟩))
    (ENNReal.inv_ne_top.mpr (fofanaScaleWeight_ne_zero one_pos hφ1.out))
  have hb_sum_top : ∑' n : ℕ, C₁ * b n ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC₁_top
      (by simp [b, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two])
  have hjump : ∀ k n,
      eLpNorm (fun x ↦ edist (f n x) (f (n + 1) x)) q (volume.restrict (amalgamCube 1 k)) ≤
        C₁ * b n := fun k n ↦ by
    rw [show eLpNorm (fun x ↦ edist (f n x) (f (n + 1) x)) q (volume.restrict (amalgamCube 1 k)) =
        eLpNorm (⇑(f n) - ⇑(f (n + 1))) q (volume.restrict (amalgamCube 1 k)) from by
      simpa only [eDist_eq_eNorm_sub, Pi.sub_apply] using eLpNorm_eNorm (⇑(f n) - ⇑(f (n + 1)))
        ((f n).val.aestronglyMeasurable.sub (f (n + 1)).val.aestronglyMeasurable).restrict]
    simpa only [eNorm_eq_self] using (eNorm_le_eLpNorm_count (fun m ↦
      eLpNorm (⇑(f n) - ⇑(f (n + 1))) q (volume.restrict (amalgamCube 1 m))) k hp0).trans
      (h_amalg1 n n (n + 1) le_rfl (Nat.le_succ n))
  have hae_tsum : ∀ᵐ x ∂volume, ∑' n : ℕ, edist (f n x) (f (n + 1) x) < ∞ := by
    have hres : ∀ᵐ x ∂(volume.restrict (⋃ k : Fin d → ℤ, amalgamCube 1 k)),
        ∑' n : ℕ, edist (f n x) (f (n + 1) x) < ∞ :=
      (ae_restrict_iUnion_iff _ _).2 fun k ↦ TauCeti.ae_tsum_edist_lt_top_of_eLpNorm_le hq.out
        (fun n ↦ (f n).val.aestronglyMeasurable.restrict) hb_sum_top (hjump k)
    rwa [iUnion_amalgamCube_eq_univ one_pos, Measure.restrict_univ] at hres
  obtain ⟨g, hg_meas, hg_lim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ (f n).val.aestronglyMeasurable) (hae_tsum.mono fun _ hx ↦ cauchySeq_tendsto_of_complete
      (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ ↦ le_rfl) hx.ne))
  have htail : ∀ N n, N ≤ n → eContFofanaNorm d q p φ (⇑(f n) - g) ≤ b N := fun N n hn ↦ by
    refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
    by_cases hsc_zero : fofanaScaleWeight d q p φ r = 0
    · simp [hsc_zero]
    · have hsc_top : fofanaScaleWeight d q p φ r ≠ ∞ := fofanaScaleWeight_ne_top d q p φ r
      have h_amalg_r : ∀ m, N ≤ m →
          eContAmalgamNorm q p r (⇑(f n) - ⇑(f m)) ≤ (fofanaScaleWeight d q p φ r)⁻¹ * b N := by
        intro m hm
        rw [← ENNReal.mul_le_mul_iff_left hsc_zero hsc_top,
          mul_right_comm, ENNReal.inv_mul_cancel hsc_zero hsc_top, one_mul]
        have hstep := (le_eContFofanaNorm hr (⇑(f n) - ⇑(f m))).trans (h_cau N n m hn hm)
        rwa [mul_comm]
      have hlim_r := eContAmalgamNorm_liminf_le hp.out
        (fun m ↦ (f m).val.aestronglyMeasurable) hg_meas.aestronglyMeasurable hg_lim
        (eventually_atTop.2 ⟨N, h_amalg_r⟩)
      calc fofanaScaleWeight d q p φ r * eContAmalgamNorm q p r (⇑(f n) - g)
          ≤ fofanaScaleWeight d q p φ r * ((fofanaScaleWeight d q p φ r)⁻¹ * b N) :=
            mul_le_mul_right hlim_r _
        _ = b N := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hsc_zero hsc_top, one_mul]
  have hg_mem : AEEqFun.mk g hg_meas.aestronglyMeasurable ∈ GenFofanaSpace d q p φ := by
    rw [mem_genFofanaSpace_iff, eContFofanaNorm_aeeqFun,
      show g = ⇑(f 0) + (g - ⇑(f 0)) by abel]
    refine (eContFofanaNorm_add_le hq.out hp.out _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨eContFofanaNorm_lt_top (f 0), ?_⟩)
    rw [show g - ⇑(f 0) = -(⇑(f 0) - g) by abel, eContFofanaNorm_neg]
    exact (htail 0 0 le_rfl).trans_lt (by dsimp [b]; simp)
  refine ⟨⟨AEEqFun.mk g hg_meas.aestronglyMeasurable, hg_mem⟩,
    Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_def, eContFofanaNorm_congr_ae
    (EventuallyEq.rfl.sub (AEEqFun.coeFn_mk g hg_meas.aestronglyMeasurable))]
  have h1 := htail N n hn
  rw [← hb_eq N] at h1
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    ENNReal.ofReal_ne_top).2 h1).trans_eq (ENNReal.toReal_ofReal (hB_pos N).le) |>.trans_lt hN

end GenFofanaSpace

end BanachSpace

/-! ### 4. Exponent Monotonicity Embeddings (Proposition 2.7) -/

section ExponentEmbeddings

/-- Inner-exponent monotonicity for the continuous generalized Fofana seminorm
(Proposition 2.7(1)): for `1 ≤ q₁ ≤ q₂ ≤ ∞` and `1 ≤ p ≤ ∞`,
`‖f‖_{(L^{q₁}, L^p)^φ} ≤ 3 ^ d * (d + 1) ^ (2d) * ‖f‖_{(L^{q₂}, L^p)^φ}`. -/
theorem eContFofanaNorm_mono_exponent_left {d : ℕ} {q₁ q₂ p : ℝ≥0∞} (φ : ℝ → ℝ)
    (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (hp : 1 ≤ p)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eContFofanaNorm d q₁ p φ f ≤
      (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContFofanaNorm d q₂ p φ f := by
  refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  have ham := eContAmalgamNorm_mono_exponent_left (d := d) hq₁ hq hp hr f
  have hsc (q : ℝ≥0∞) :
      fofanaScaleWeight d q p φ r =
        ENNReal.ofReal (φ r)⁻¹ *
          ENNReal.ofReal (r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal))) := by
    rw [fofanaScaleWeight_def, ENNReal.ofReal_mul' (Real.rpow_nonneg hr.le _)]
  calc fofanaScaleWeight d q₁ p φ r * eContAmalgamNorm q₁ p r f
      = ENNReal.ofReal (φ r)⁻¹ *
          (ENNReal.ofReal (r ^ ((d : ℝ) * (-(q₁⁻¹).toReal - (p⁻¹).toReal))) *
            eContAmalgamNorm q₁ p r f) := by rw [hsc q₁, mul_assoc]
    _ ≤ ENNReal.ofReal (φ r)⁻¹ * ((3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) *
          (ENNReal.ofReal (r ^ ((d : ℝ) * (-(q₂⁻¹).toReal - (p⁻¹).toReal))) *
            eContAmalgamNorm q₂ p r f)) := by gcongr
    _ = (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) *
          (fofanaScaleWeight d q₂ p φ r * eContAmalgamNorm q₂ p r f) := by
        rw [hsc q₂]; ring
    _ ≤ (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContFofanaNorm d q₂ p φ f := by
        gcongr; exact le_eContFofanaNorm hr f

/-- Submodule inclusion `(L^{q₂}, L^p)^φ(ℝ^d) ≤ (L^{q₁}, L^p)^φ(ℝ^d)` for `1 ≤ q₁ ≤ q₂ ≤ ∞` and
`1 ≤ p ≤ ∞` (Proposition 2.7(1)). -/
theorem genFofanaSpace_mono_left {d : ℕ} {q₁ q₂ p : ℝ≥0∞} (φ : ℝ → ℝ)
    (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (hp : 1 ≤ p) :
    GenFofanaSpace d q₂ p φ ≤ GenFofanaSpace d q₁ p φ := fun f hf ↦ by
  rw [mem_genFofanaSpace_iff] at hf ⊢
  exact (eContFofanaNorm_mono_exponent_left φ hq₁ hq hp f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.pow_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.natCast_lt_top d, ENNReal.one_lt_top⟩))) hf)

/-- Outer-exponent monotonicity for the continuous generalized Fofana seminorm
(Proposition 2.7(2)): for `1 ≤ q ≤ ∞` and `1 ≤ p₁ ≤ p₂ ≤ ∞`,
`‖f‖_{(L^q, L^{p₂})^φ} ≤ 3 ^ d * (d + 1) ^ (2d) * ‖f‖_{(L^q, L^{p₁})^φ}`. -/
theorem eContFofanaNorm_mono_exponent_right {d : ℕ} {q p₁ p₂ : ℝ≥0∞} (φ : ℝ → ℝ)
    (hq : 1 ≤ q) (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eContFofanaNorm d q p₂ φ f ≤
      (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContFofanaNorm d q p₁ φ f := by
  refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  have ham := eContAmalgamNorm_mono_exponent_right (d := d) hq hp₁ hp hr f
  have hsc (p : ℝ≥0∞) :
      fofanaScaleWeight d q p φ r =
        fofanaDiscScaleWeight d q φ r * ENNReal.ofReal (r ^ (-((d : ℝ) * (p⁻¹).toReal))) := by
    rw [← fofanaDiscScaleWeight_mul_rpow_neg_eq hr]; ring_nf
  calc fofanaScaleWeight d q p₂ φ r * eContAmalgamNorm q p₂ r f
      = fofanaDiscScaleWeight d q φ r *
          (ENNReal.ofReal (r ^ (-((d : ℝ) * (p₂⁻¹).toReal))) *
            eContAmalgamNorm q p₂ r f) := by rw [hsc p₂, mul_assoc]
    _ ≤ fofanaDiscScaleWeight d q φ r * ((3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) *
          (ENNReal.ofReal (r ^ (-((d : ℝ) * (p₁⁻¹).toReal))) *
            eContAmalgamNorm q p₁ r f)) := by gcongr
    _ = (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) *
          (fofanaScaleWeight d q p₁ φ r * eContAmalgamNorm q p₁ r f) := by
        rw [hsc p₁]; ring
    _ ≤ (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContFofanaNorm d q p₁ φ f := by
        gcongr; exact le_eContFofanaNorm hr f

/-- Submodule inclusion `(L^q, L^{p₁})^φ(ℝ^d) ≤ (L^q, L^{p₂})^φ(ℝ^d)` for `1 ≤ q ≤ ∞` and
`1 ≤ p₁ ≤ p₂ ≤ ∞` (Proposition 2.7(2)). -/
theorem genFofanaSpace_mono_right {d : ℕ} {q p₁ p₂ : ℝ≥0∞} (φ : ℝ → ℝ)
    (hq : 1 ≤ q) (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    GenFofanaSpace d q p₁ φ ≤ GenFofanaSpace d q p₂ φ := fun f hf ↦ by
  rw [mem_genFofanaSpace_iff] at hf ⊢
  exact (eContFofanaNorm_mono_exponent_right φ hq hp₁ hp f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.pow_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.natCast_lt_top d, ENNReal.one_lt_top⟩))) hf)

end ExponentEmbeddings

/-! ### 5. Norm of Characteristic Functions of Balls (Proposition 2.8) -/

section BallIndicators

private lemma volume_ball_zero_euclidean (d : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (r ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : ∀ s : ℝ, 0 < s → Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) s = Set.univ :=
      fun s hs ↦ Set.eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0, Metric.mem_ball, dist_self]; exact hs
    simp [huniv r hr, huniv 1 one_pos]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [(volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_ball
      (0 : EuclideanSpace ℝ (Fin d)) hr.le, finrank_euclideanSpace_fin, mul_comm]

private lemma eLpNorm_indicator_ball_le_min (d : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) :
    eLpNorm ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ)))
        q (volume.restrict (Metric.ball y r)) ≤
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)).indicator
        (fun _ ↦ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (q⁻¹).toReal) *
          ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal))) y := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)
  · rw [Set.indicator_of_mem hy]
    have hvol_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ ∩ Metric.ball y r) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ENNReal.ofReal ((min r₀ r) ^ d) := by
      rcases le_total r₀ r with hle | hle
      · rw [min_eq_left hle]
        exact (measure_mono Set.inter_subset_left).trans_eq (volume_ball_zero_euclidean d hr₀)
      · rw [min_eq_right hle]
        calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ ∩ Metric.ball y r)
            ≤ volume (Metric.ball y r) := measure_mono Set.inter_subset_right
          _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
              (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_ball_center y r
          _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (r ^ d) :=
              volume_ball_zero_euclidean d hr
    rcases eq_or_ne q ∞ with rfl | hq_top
    · simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, mul_zero,
        Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      rw [eLpNorm_exponent_top
          ((aestronglyMeasurable_const.indicator measurableSet_ball).restrict),
        eLpNormEssSup_eq_essSup_eNorm]
      exact essSup_le_of_ae_le _ (.of_forall fun x ↦ by
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ <;> simp [hx])
    · have hq_pos : 0 < (q⁻¹).toReal := by
        rw [ENNReal.toReal_inv]; exact inv_pos.mpr (ENNReal.toReal_pos hq0 hq_top)
      rw [eLpNorm_indicator_const
          (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))).nullMeasurableSet hq0 hq_top,
        Measure.restrict_apply (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))),
        one_div, ← ENNReal.toReal_inv]
      simp only [eNorm_one, one_mul]
      calc (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ ∩ Metric.ball y r)) ^
              (q⁻¹).toReal
          ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
              ENNReal.ofReal ((min r₀ r) ^ d)) ^ (q⁻¹).toReal :=
            ENNReal.rpow_le_rpow hvol_le hq_pos.le
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (q⁻¹).toReal *
              ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (lt_min hr₀ hr).le d) hq_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul (lt_min hr₀ hr).le]
  · rw [Set.indicator_of_notMem hy]
    have hdisj : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀) (Metric.ball y r) := by
      rw [Set.disjoint_left]
      intro x hx0 hxy
      apply hy
      rw [Metric.mem_ball] at hx0 hxy ⊢
      linarith [dist_triangle y x 0, dist_comm y x]
    have hae : ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))) =ᵐ[
        volume.restrict (Metric.ball y r)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx)]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]

private lemma eContAmalgamNorm_indicator_ball_le (d : ℕ) {q p : ℝ≥0∞} (hq : 1 ≤ q) (hp : 1 ≤ p)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    eContAmalgamNorm q p r
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((q⁻¹).toReal + (p⁻¹).toReal) *
        ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) *
          (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let M : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (q⁻¹).toReal *
    ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal))
  have hmeas : AEStronglyMeasurable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))) volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  calc eContAmalgamNorm q p r
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ)))
      ≤ eLpNorm ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)).indicator (fun _ ↦ M))
          p volume :=
        eLpNorm_mono_eNorm (measurable_eLpNorm_restrict_ball hmeas).aestronglyMeasurable fun y ↦ by
          simpa only [eNorm_eq_self] using eLpNorm_indicator_ball_le_min d hq hr₀ hr y
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((q⁻¹).toReal + (p⁻¹).toReal) *
          ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) *
            (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal)) := by
        rcases eq_or_ne p ∞ with rfl | hp_top
        · simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero, mul_zero,
            Real.rpow_zero, mul_one, M]
          rw [eLpNorm_exponent_top (aestronglyMeasurable_const.indicator measurableSet_ball),
            eLpNormEssSup_eq_essSup_eNorm]
          refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun y ↦ by
            by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀) <;>
              simp [hy])) ?_
          have hpos_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)) ≠ 0 :=
            (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 (add_pos hr hr₀)).ne'
          have hae_eq :
              (fun y ↦ ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)).indicator
                (fun _ ↦ M) y‖ₑ) =ᵐ[
                  volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀))]
                fun _ ↦ M :=
            (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by simp [hy]
          calc M = essSup (fun _ ↦ M)
                  (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀))) :=
                (essSup_const M (fun h0 ↦ hpos_ball (by
                  rw [← Measure.restrict_apply_univ, h0]; rfl))).symm
            _ = essSup (fun y ↦ ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)).indicator
                  (fun _ ↦ M) y‖ₑ)
                  (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀))) :=
                essSup_congr_ae hae_eq.symm
            _ ≤ essSup (fun y ↦ ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + r₀)).indicator
                  (fun _ ↦ M) y‖ₑ) volume :=
                essSup_mono_measure Measure.restrict_le_self.absolutelyContinuous
        · have hp_pos : 0 < (p⁻¹).toReal := by
            rw [ENNReal.toReal_inv]; exact inv_pos.mpr (ENNReal.toReal_pos hp0 hp_top)
          rw [eLpNorm_indicator_const
              (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))).nullMeasurableSet
              hp0 hp_top,
            one_div, ← ENNReal.toReal_inv, volume_ball_zero_euclidean d (add_pos hr hr₀),
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (add_pos hr hr₀).le d) hp_pos.le,
            ← Real.rpow_natCast, ← Real.rpow_mul (add_pos hr hr₀).le, eNorm_eq_self]
          have hvol_ne0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
            (measure_ball_pos volume 0 one_pos).ne'
          have hvol_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ :=
            measure_ball_lt_top.ne
          rw [ENNReal.rpow_add _ _ hvol_ne0 hvol_top,
            ENNReal.ofReal_mul (Real.rpow_nonneg (lt_min hr₀ hr).le _)]
          dsimp [M]
          ring

/-- Two-sided norm estimate for characteristic functions of balls (Proposition 2.8): for
`1 ≤ q ≤ p ≤ ∞` and `φ ∈ 𝒢_{q,p}`, there exist constants `0 < c ≤ C` independent of `r₀ > 0`
such that `c / φ(r₀) ≤ ‖χ_{B(0, r₀)}‖_{(L^q, L^p)^φ} ≤ C / φ(r₀)`. -/
theorem eContFofanaNorm_indicator_ball_equiv {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hφ : IsFofanaWeight d q p φ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {r₀ : ℝ}, 0 < r₀ →
      ENNReal.ofReal (c * (φ r₀)⁻¹) ≤
        eContFofanaNorm d q p φ
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))) ∧
      eContFofanaNorm d q p φ
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))) ≤
        ENNReal.ofReal (C * (φ r₀)⁻¹) := by
  have hp : 1 ≤ p := hq.trans hqp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  obtain ⟨C₁, hC₁_pos, hdec⟩ := hφ.exists_almostDecreasing
  obtain ⟨C₂, hC₂_pos, hinc⟩ := hφ.exists_almostIncreasing
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let K_mono : ℝ := (3 : ℝ) ^ d * ((d : ℝ) + 1) ^ (2 * d)
  have hK_mono_pos : 0 < K_mono := by positivity
  let c : ℝ := K_mono⁻¹ * V₁ ^ ((q⁻¹).toReal)
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr hK_mono_pos) (Real.rpow_pos_of_pos hV₁_pos _)
  let V_qp : ℝ := V₁ ^ ((q⁻¹).toReal + (p⁻¹).toReal)
  let K_up : ℝ := V_qp * (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * max C₁ C₂
  have hK_up_pos : 0 < K_up := by positivity
  refine ⟨c, K_up, hc_pos, hK_up_pos, fun {r₀} hr₀ ↦ ⟨?_, ?_⟩⟩
  · -- Lower bound via `p ≤ ∞` (Proposition 2.7(2)) and `r = r₀`.
    let χ : EuclideanSpace ℝ (Fin d) → ℂ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))
    have hχ_meas : AEStronglyMeasurable χ volume :=
      aestronglyMeasurable_const.indicator measurableSet_ball
    have h_top_ge : ENNReal.ofReal (V₁ ^ ((q⁻¹).toReal) * (φ r₀)⁻¹) ≤
        eContFofanaNorm d q ∞ φ χ := by
      rw [eContFofanaNorm_exponent_top_eq q φ hχ_meas]
      refine le_iSup₂_of_le r₀ hr₀ ?_
      have hball0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((q⁻¹).toReal) *
          ENNReal.ofReal (r₀ ^ ((d : ℝ) * (q⁻¹).toReal)) ≤
          ⨆ y : EuclideanSpace ℝ (Fin d), eLpNorm χ q (volume.restrict (Metric.ball y r₀)) := by
        refine le_iSup_of_le 0 ?_
        rcases eq_or_ne q ∞ with rfl | hq_top
        · simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, mul_zero,
            Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          rw [eLpNorm_exponent_top hχ_meas.restrict, eLpNormEssSup_eq_essSup_eNorm]
          have hne0 : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀) ≠ 0 :=
            fun h0 ↦ (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 hr₀).ne'
              (by rw [← Measure.restrict_apply_univ, h0]; rfl)
          have hae1 : (fun x ↦ ‖χ x‖ₑ) =ᵐ[
              volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)] fun _ ↦ 1 :=
            (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by simp [χ, hx]
          calc (1 : ℝ≥0∞) = essSup (fun _ ↦ (1 : ℝ≥0∞))
                  (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)) :=
                (essSup_const (1 : ℝ≥0∞) hne0).symm
            _ ≤ essSup (fun x ↦ ‖χ x‖ₑ)
                  (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)) :=
                (essSup_congr_ae hae1.symm).le
        · have hq_pos : 0 < (q⁻¹).toReal := by
            rw [ENNReal.toReal_inv]; exact inv_pos.mpr (ENNReal.toReal_pos hq0 hq_top)
          rw [eLpNorm_indicator_const
              (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))).nullMeasurableSet
              hq0 hq_top,
            Measure.restrict_apply (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))),
            Set.inter_self, volume_ball_zero_euclidean d hr₀, one_div, ← ENNReal.toReal_inv,
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr₀.le d) hq_pos.le,
            ← Real.rpow_natCast, ← Real.rpow_mul hr₀.le]
          simp [mul_comm]
      have hV_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((q⁻¹).toReal) =
          ENNReal.ofReal (V₁ ^ ((q⁻¹).toReal)) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      have hr0_cancel : ENNReal.ofReal (r₀ ^ (-(d : ℝ) * (q⁻¹).toReal)) *
          ENNReal.ofReal (r₀ ^ ((d : ℝ) * (q⁻¹).toReal)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le _), ← Real.rpow_add hr₀,
          neg_mul, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      calc ENNReal.ofReal (V₁ ^ ((q⁻¹).toReal) * (φ r₀)⁻¹)
          = fofanaDiscScaleWeight d q φ r₀ *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ ((q⁻¹).toReal) *
                ENNReal.ofReal (r₀ ^ ((d : ℝ) * (q⁻¹).toReal))) := by
            rw [hV_eq, fofanaDiscScaleWeight_def,
              ENNReal.ofReal_mul (Real.rpow_nonneg hV₁_pos.le _),
              ENNReal.ofReal_mul (inv_nonneg.mpr (hφ.pos hr₀).le),
              mul_assoc (ENNReal.ofReal (φ r₀)⁻¹),
              mul_left_comm (ENNReal.ofReal (r₀ ^ (-(d : ℝ) * (q⁻¹).toReal)))
                (ENNReal.ofReal (V₁ ^ ((q⁻¹).toReal))),
              hr0_cancel, mul_one, mul_comm]
        _ ≤ fofanaDiscScaleWeight d q φ r₀ *
              ⨆ y : EuclideanSpace ℝ (Fin d), eLpNorm χ q (volume.restrict (Metric.ball y r₀)) :=
            mul_le_mul_right hball0 _
    have hmono := eContFofanaNorm_mono_exponent_right (d := d) φ hq hp le_top χ
    have hK_eq : (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) = ENNReal.ofReal K_mono := by
      dsimp [K_mono]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
      norm_num
    rw [hK_eq] at hmono
    calc ENNReal.ofReal (c * (φ r₀)⁻¹)
        = ENNReal.ofReal K_mono⁻¹ * ENNReal.ofReal (V₁ ^ ((q⁻¹).toReal) * (φ r₀)⁻¹) := by
          dsimp [c]
          rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hK_mono_pos.le)]
      _ ≤ ENNReal.ofReal K_mono⁻¹ * eContFofanaNorm d q ∞ φ χ := by gcongr
      _ ≤ ENNReal.ofReal K_mono⁻¹ * (ENNReal.ofReal K_mono * eContFofanaNorm d q p φ χ) := by gcongr
      _ = eContFofanaNorm d q p φ χ := by
          rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hK_mono_pos,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_mono_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
  · -- Upper bound splitting `r ≥ r₀` (Step 1) and `r ≤ r₀` (Step 2).
    refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
    have hV_qp : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^
        ((q⁻¹).toReal + (p⁻¹).toReal) = ENNReal.ofReal V_qp := by
      dsimp [V_qp]
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
    have h_amalg := (eContAmalgamNorm_indicator_ball_le d hq hp hr₀ hr).trans_eq (by rw [hV_qp])
    have hφr0 : 0 < φ r₀ := hφ.pos hr₀
    have hφr : 0 < φ r := hφ.pos hr
    rcases le_total r₀ r with hle | hle
    · -- First step: `r₀ ≤ r`
      have hmin : min r₀ r = r₀ := min_eq_left hle
      have hsum : r + r₀ ≤ 2 * r := by linarith
      have hinc_step : (φ r)⁻¹ ≤ C₂ * (r / r₀) ^ ((d : ℝ) * (q⁻¹).toReal) * (φ r₀)⁻¹ := by
        have hi := hinc hr₀ hle
        rw [Real.div_rpow hr.le hr₀.le]
        have hr0_pow_pos : 0 < r₀ ^ ((d : ℝ) * (q⁻¹).toReal) := Real.rpow_pos_of_pos hr₀ _
        have hmul : φ r₀ * r₀ ^ ((d : ℝ) * (q⁻¹).toReal) ≤
            φ r * (C₂ * r ^ ((d : ℝ) * (q⁻¹).toReal)) := by linarith [hi]
        have h1 : (φ r)⁻¹ * r₀ ^ ((d : ℝ) * (q⁻¹).toReal) ≤
            C₂ * r ^ ((d : ℝ) * (q⁻¹).toReal) * (φ r₀)⁻¹ := by
          rw [inv_mul_le_iff₀ hφr, ← mul_assoc, le_mul_inv_iff₀ hφr0]
          linarith [hmul]
        calc (φ r)⁻¹ = ((φ r)⁻¹ * r₀ ^ ((d : ℝ) * (q⁻¹).toReal)) *
              (r₀ ^ ((d : ℝ) * (q⁻¹).toReal))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hr0_pow_pos.ne', mul_one]
          _ ≤ (C₂ * r ^ ((d : ℝ) * (q⁻¹).toReal) * (φ r₀)⁻¹) *
                (r₀ ^ ((d : ℝ) * (q⁻¹).toReal))⁻¹ := by gcongr
          _ = C₂ * (r ^ ((d : ℝ) * (q⁻¹).toReal) / r₀ ^ ((d : ℝ) * (q⁻¹).toReal)) * (φ r₀)⁻¹ := by
              rw [div_eq_mul_inv]; ring
      have hreal_bd : (φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
          (V_qp * ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) * (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal))) ≤
          K_up * (φ r₀)⁻¹ := by
        rw [hmin]
        have hsum_pow : (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal) ≤
            (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * r ^ ((d : ℝ) * (p⁻¹).toReal) := by
          rw [← Real.mul_rpow zero_le_two hr.le]
          exact Real.rpow_le_rpow (add_nonneg hr.le hr₀.le) hsum (by positivity)
        have hcancel : (r / r₀) ^ ((d : ℝ) * (q⁻¹).toReal) *
            r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
            (r₀ ^ ((d : ℝ) * (q⁻¹).toReal) * r ^ ((d : ℝ) * (p⁻¹).toReal)) = 1 := by
          rw [Real.div_rpow hr.le hr₀.le, div_eq_mul_inv]
          have hr0_ne : r₀ ^ ((d : ℝ) * (q⁻¹).toReal) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
          calc r ^ ((d : ℝ) * (q⁻¹).toReal) * (r₀ ^ ((d : ℝ) * (q⁻¹).toReal))⁻¹ *
                r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                (r₀ ^ ((d : ℝ) * (q⁻¹).toReal) * r ^ ((d : ℝ) * (p⁻¹).toReal))
              = ((r₀ ^ ((d : ℝ) * (q⁻¹).toReal))⁻¹ * r₀ ^ ((d : ℝ) * (q⁻¹).toReal)) *
                  (r ^ ((d : ℝ) * (q⁻¹).toReal) *
                    r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                    r ^ ((d : ℝ) * (p⁻¹).toReal)) := by ring
            _ = 1 * 1 := by
                rw [inv_mul_cancel₀ hr0_ne, ← Real.rpow_add hr, ← Real.rpow_add hr]
                congr 1
                have hexp : (d : ℝ) * (q⁻¹).toReal +
                    (d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal) +
                    (d : ℝ) * (p⁻¹).toReal = 0 := by ring
                rw [hexp, Real.rpow_zero]
            _ = 1 := one_mul 1
        calc (φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
              (V_qp * (r₀ ^ ((d : ℝ) * (q⁻¹).toReal) * (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal)))
            ≤ (C₂ * (r / r₀) ^ ((d : ℝ) * (q⁻¹).toReal) * (φ r₀)⁻¹) *
                r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                (V_qp * (r₀ ^ ((d : ℝ) * (q⁻¹).toReal) *
                  ((2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * r ^ ((d : ℝ) * (p⁻¹).toReal)))) := by
              gcongr
          _ = V_qp * (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * C₂ * (φ r₀)⁻¹ *
                ((r / r₀) ^ ((d : ℝ) * (q⁻¹).toReal) *
                  r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                  (r₀ ^ ((d : ℝ) * (q⁻¹).toReal) * r ^ ((d : ℝ) * (p⁻¹).toReal))) := by ring
          _ = V_qp * (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * C₂ * (φ r₀)⁻¹ := by
              rw [hcancel, mul_one]
          _ ≤ K_up * (φ r₀)⁻¹ := by
              dsimp [K_up]; gcongr; exact le_max_right C₁ C₂
      calc fofanaScaleWeight d q p φ r *
              eContAmalgamNorm q p r
                ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ)))
          ≤ fofanaScaleWeight d q p φ r *
              (ENNReal.ofReal V_qp *
                ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) *
                  (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal))) := by gcongr
        _ = ENNReal.ofReal ((φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
              (V_qp * ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) *
                (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal)))) := by
            rw [fofanaScaleWeight_def, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (K_up * (φ r₀)⁻¹) := ENNReal.ofReal_le_ofReal hreal_bd
    · -- Second step: `r ≤ r₀`
      have hmin : min r₀ r = r := min_eq_right hle
      have hsum : r + r₀ ≤ 2 * r₀ := by linarith
      have hdec_step : (φ r)⁻¹ ≤ C₁ * (r / r₀) ^ ((d : ℝ) * (p⁻¹).toReal) * (φ r₀)⁻¹ := by
        have hd := hdec hr hle
        rw [Real.div_rpow hr.le hr₀.le]
        have hr0_pow_pos : 0 < r₀ ^ ((d : ℝ) * (p⁻¹).toReal) := Real.rpow_pos_of_pos hr₀ _
        have hmul : φ r₀ * r₀ ^ ((d : ℝ) * (p⁻¹).toReal) ≤
            φ r * (C₁ * r ^ ((d : ℝ) * (p⁻¹).toReal)) := by linarith [hd]
        have h1 : (φ r)⁻¹ * r₀ ^ ((d : ℝ) * (p⁻¹).toReal) ≤
            C₁ * r ^ ((d : ℝ) * (p⁻¹).toReal) * (φ r₀)⁻¹ := by
          rw [inv_mul_le_iff₀ hφr, ← mul_assoc, le_mul_inv_iff₀ hφr0]
          linarith [hmul]
        calc (φ r)⁻¹ = ((φ r)⁻¹ * r₀ ^ ((d : ℝ) * (p⁻¹).toReal)) *
              (r₀ ^ ((d : ℝ) * (p⁻¹).toReal))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hr0_pow_pos.ne', mul_one]
          _ ≤ (C₁ * r ^ ((d : ℝ) * (p⁻¹).toReal) * (φ r₀)⁻¹) *
                (r₀ ^ ((d : ℝ) * (p⁻¹).toReal))⁻¹ := by gcongr
          _ = C₁ * (r ^ ((d : ℝ) * (p⁻¹).toReal) / r₀ ^ ((d : ℝ) * (p⁻¹).toReal)) * (φ r₀)⁻¹ := by
              rw [div_eq_mul_inv]; ring
      have hreal_bd : (φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
          (V_qp * ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) * (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal))) ≤
          K_up * (φ r₀)⁻¹ := by
        rw [hmin]
        have hsum_pow : (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal) ≤
            (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * r₀ ^ ((d : ℝ) * (p⁻¹).toReal) := by
          rw [← Real.mul_rpow zero_le_two hr₀.le]
          exact Real.rpow_le_rpow (add_nonneg hr.le hr₀.le) hsum (by positivity)
        have hcancel : (r / r₀) ^ ((d : ℝ) * (p⁻¹).toReal) *
            r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
            (r ^ ((d : ℝ) * (q⁻¹).toReal) * r₀ ^ ((d : ℝ) * (p⁻¹).toReal)) = 1 := by
          rw [Real.div_rpow hr.le hr₀.le, div_eq_mul_inv]
          have hr0_ne : r₀ ^ ((d : ℝ) * (p⁻¹).toReal) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
          calc r ^ ((d : ℝ) * (p⁻¹).toReal) * (r₀ ^ ((d : ℝ) * (p⁻¹).toReal))⁻¹ *
                r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                (r ^ ((d : ℝ) * (q⁻¹).toReal) * r₀ ^ ((d : ℝ) * (p⁻¹).toReal))
              = ((r₀ ^ ((d : ℝ) * (p⁻¹).toReal))⁻¹ * r₀ ^ ((d : ℝ) * (p⁻¹).toReal)) *
                  (r ^ ((d : ℝ) * (p⁻¹).toReal) *
                    r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                    r ^ ((d : ℝ) * (q⁻¹).toReal)) := by ring
            _ = 1 * 1 := by
                rw [inv_mul_cancel₀ hr0_ne, ← Real.rpow_add hr, ← Real.rpow_add hr]
                congr 1
                have hexp : (d : ℝ) * (p⁻¹).toReal +
                    (d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal) +
                    (d : ℝ) * (q⁻¹).toReal = 0 := by ring
                rw [hexp, Real.rpow_zero]
            _ = 1 := one_mul 1
        calc (φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
              (V_qp * (r ^ ((d : ℝ) * (q⁻¹).toReal) * (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal)))
            ≤ (C₁ * (r / r₀) ^ ((d : ℝ) * (p⁻¹).toReal) * (φ r₀)⁻¹) *
                r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                (V_qp * (r ^ ((d : ℝ) * (q⁻¹).toReal) *
                  ((2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * r₀ ^ ((d : ℝ) * (p⁻¹).toReal)))) := by
              gcongr
          _ = V_qp * (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * C₁ * (φ r₀)⁻¹ *
                ((r / r₀) ^ ((d : ℝ) * (p⁻¹).toReal) *
                  r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
                  (r ^ ((d : ℝ) * (q⁻¹).toReal) * r₀ ^ ((d : ℝ) * (p⁻¹).toReal))) := by ring
          _ = V_qp * (2 : ℝ) ^ ((d : ℝ) * (p⁻¹).toReal) * C₁ * (φ r₀)⁻¹ := by
              rw [hcancel, mul_one]
          _ ≤ K_up * (φ r₀)⁻¹ := by
              dsimp [K_up]; gcongr; exact le_max_left C₁ C₂
      calc fofanaScaleWeight d q p φ r *
              eContAmalgamNorm q p r
                ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ)))
          ≤ fofanaScaleWeight d q p φ r *
              (ENNReal.ofReal V_qp *
                ENNReal.ofReal ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) *
                  (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal))) := by gcongr
        _ = ENNReal.ofReal ((φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
              (V_qp * ((min r₀ r) ^ ((d : ℝ) * (q⁻¹).toReal) *
                (r + r₀) ^ ((d : ℝ) * (p⁻¹).toReal)))) := by
            rw [fofanaScaleWeight_def, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (K_up * (φ r₀)⁻¹) := ENNReal.ofReal_le_ofReal hreal_bd

/-- Every ball indicator `χ_{B(0, r₀)}` (`r₀ > 0`) belongs to `GenFofanaSpace d q p φ` when
`1 ≤ q ≤ p ≤ ∞` and `φ ∈ 𝒢_{q,p}` (Proposition 2.8). -/
theorem indicator_ball_mem_genFofanaSpace {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hφ : IsFofanaWeight d q p φ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    AEEqFun.mk ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ)))
        (aestronglyMeasurable_const.indicator measurableSet_ball) ∈
      GenFofanaSpace d q p φ := by
  obtain ⟨_, _, _, _, hbd⟩ := eContFofanaNorm_indicator_ball_equiv hq hqp hφ
  rw [mem_genFofanaSpace_iff, eContFofanaNorm_aeeqFun]
  exact (hbd hr₀).2.trans_lt ENNReal.ofReal_lt_top

/-- The generalized Fofana norm of `χ_{B(0, r₀)}` (`r₀ > 0`) is strictly positive whenever
`1 ≤ q ≤ p ≤ ∞` and `φ ∈ 𝒢_{q,p}` (Proposition 2.8). -/
theorem eContFofanaNorm_indicator_ball_pos {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hφ : IsFofanaWeight d q p φ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    0 < eContFofanaNorm d q p φ
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀).indicator (fun _ ↦ (1 : ℂ))) := by
  obtain ⟨c, _, hc, _, hbd⟩ := eContFofanaNorm_indicator_ball_equiv hq hqp hφ
  exact (ENNReal.ofReal_pos.mpr (mul_pos hc (inv_pos.mpr (hφ.pos hr₀)))).trans_le (hbd hr₀).1

end BallIndicators

end Papers.arxiv_2605_21670
