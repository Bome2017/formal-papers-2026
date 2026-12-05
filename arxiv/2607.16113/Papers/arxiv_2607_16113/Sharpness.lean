module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16113.Defs
public import Papers.arxiv_2607_16113.Invariance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Necessary Conditions and Sharpness Examples for Quadratic Restriction in `ℝ^5`

Stationary-phase box lower bounds and Knopp–Strichartz / Knapp-type scaling counterexamples
establishing the necessary conditions on `(p, q)` and sharpness at `q = 4` for the codimension-two
quadratic Fourier extension operators in Jennifer Duncan and Ana Vargas,
*Sharp $L^4$ restriction estimates for surfaces of codimension two in $\mathbb{R}^5$*
(`arXiv:2607.16113v1`).

## Main declarations

* `Papers.«arxiv-2607.16113».freqBox`, `Papers.«arxiv-2607.16113».spaceBox`: coordinate boxes in
  frequency space `ℝ³` and physical space `ℝ⁵`.
* `Papers.«arxiv-2607.16113».eLpNorm_freqBox_indicator`,
  `Papers.«arxiv-2607.16113».le_eLpNorm_quadExtensionOp_freqBox_indicator`: `L^p([0, 1]³)` norm
  and stationary-phase `L^q(ℝ⁵)` lower bound for box indicators.
* `Papers.«arxiv-2607.16113».necessary_condition_CM`,
  `Papers.«arxiv-2607.16113».sharpness_linearCM_at_four`: necessary condition
  `3 / p + 7 / q ≤ 3` (`\eqref{nec}`) and `p ≥ 12 / 5` at `q = 4` via `χ_{[0, ε]³}`.
* `Papers.«arxiv-2607.16113».necessary_condition_DR1_cubic`,
  `Papers.«arxiv-2607.16113».sharpness_linearDR1_cubic_at_four`: necessary condition
  `4 / q + 3 / (2 * p) ≤ 3 / 2` and `p ≥ 3` at `q = 4` for `(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)` via
  `χ_{[0, ε] × [0, ε^{1/2}] × [0, 1]}`.
* `Papers.«arxiv-2607.16113».necessary_condition_DR1_diag`,
  `Papers.«arxiv-2607.16113».sharpness_linearDR1_diag_at_four`: necessary condition
  `5 / q + 2 / p ≤ 2` and `p ≥ 8 / 3` at `q = 4` for `(ξ₁ ξ₂, ξ₁² + s ξ₃²)` via
  `χ_{[0, ε] × [0, 1] × [0, ε]}`.

## Source correspondence

From `L4-estimates_archiv_submission.tex`:
* `\eqref{nec}` (`L261–266`): `necessary_condition_CM`, `sharpness_linearCM_at_four`.
* Remark after Theorem `\ref{linearDR1}`, item 1 (`L316–319`): `necessary_condition_DR1_cubic`,
  `sharpness_linearDR1_cubic_at_four`.
* Remark after Theorem `\ref{linearDR1}`, item 2 (`L320–323`): `necessary_condition_DR1_diag`,
  `sharpness_linearDR1_diag_at_four`.

-/

public section

namespace Papers.arxiv_2607_16113

open MeasureTheory
open scoped ENNReal Real

noncomputable section

section BoxGeometry

/-- The closed coordinate box `[0, a₁] × [0, a₂] × [0, a₃]` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def freqBox (a₁ a₂ a₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | ξ 0 ∈ Set.Icc 0 a₁ ∧ ξ 1 ∈ Set.Icc 0 a₂ ∧ ξ 2 ∈ Set.Icc 0 a₃}

theorem freqBox_def (a₁ a₂ a₃ : ℝ) :
    freqBox a₁ a₂ a₃ = {ξ | ξ 0 ∈ Set.Icc 0 a₁ ∧ ξ 1 ∈ Set.Icc 0 a₂ ∧ ξ 2 ∈ Set.Icc 0 a₃} :=
  rfl

@[simp, grind =]
theorem mem_freqBox {a₁ a₂ a₃ : ℝ} {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ freqBox a₁ a₂ a₃ ↔ ξ 0 ∈ Set.Icc 0 a₁ ∧ ξ 1 ∈ Set.Icc 0 a₂ ∧ ξ 2 ∈ Set.Icc 0 a₃ :=
  Iff.rfl

/-- The closed coordinate box `[0, b₁] × ⋯ × [0, b₅]` in `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] def spaceBox (b₁ b₂ b₃ b₄ b₅ : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | x 0 ∈ Set.Icc 0 b₁ ∧ x 1 ∈ Set.Icc 0 b₂ ∧ x 2 ∈ Set.Icc 0 b₃ ∧
    x 3 ∈ Set.Icc 0 b₄ ∧ x 4 ∈ Set.Icc 0 b₅}

theorem spaceBox_def (b₁ b₂ b₃ b₄ b₅ : ℝ) :
    spaceBox b₁ b₂ b₃ b₄ b₅ =
      {x | x 0 ∈ Set.Icc 0 b₁ ∧ x 1 ∈ Set.Icc 0 b₂ ∧ x 2 ∈ Set.Icc 0 b₃ ∧
        x 3 ∈ Set.Icc 0 b₄ ∧ x 4 ∈ Set.Icc 0 b₅} :=
  rfl

@[simp, grind =]
theorem mem_spaceBox {b₁ b₂ b₃ b₄ b₅ : ℝ} {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ spaceBox b₁ b₂ b₃ b₄ b₅ ↔
      x 0 ∈ Set.Icc 0 b₁ ∧ x 1 ∈ Set.Icc 0 b₂ ∧ x 2 ∈ Set.Icc 0 b₃ ∧
      x 3 ∈ Set.Icc 0 b₄ ∧ x 4 ∈ Set.Icc 0 b₅ :=
  Iff.rfl

private lemma volume_preimage_ofLp_pi {n : ℕ} (I : Fin n → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' Set.univ.pi I) =
      ∏ i : Fin n, volume (I i) := by
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi hI).nullMeasurableSet, volume_pi, Measure.pi_pi]

private lemma freqBox_eq_preimage (a₁ a₂ a₃ : ℝ) :
    freqBox a₁ a₂ a₃ = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      Set.univ.pi ![Set.Icc 0 a₁, Set.Icc 0 a₂, Set.Icc 0 a₃] := by
  ext ξ
  simp only [mem_freqBox, Set.mem_preimage, Set.mem_univ_pi]
  constructor
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2⟩

private lemma spaceBox_eq_preimage (b₁ b₂ b₃ b₄ b₅ : ℝ) :
    spaceBox b₁ b₂ b₃ b₄ b₅ = (WithLp.ofLp : EuclideanSpace ℝ (Fin 5) → Fin 5 → ℝ) ⁻¹'
      Set.univ.pi ![Set.Icc 0 b₁, Set.Icc 0 b₂, Set.Icc 0 b₃, Set.Icc 0 b₄, Set.Icc 0 b₅] := by
  ext x
  simp only [mem_spaceBox, Set.mem_preimage, Set.mem_univ_pi]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- `freqBox a₁ a₂ a₃` is Borel measurable. -/
@[measurability]
theorem measurableSet_freqBox (a₁ a₂ a₃ : ℝ) : MeasurableSet (freqBox a₁ a₂ a₃) := by
  rw [freqBox_eq_preimage]
  refine (MeasurableSet.univ_pi fun i ↦ ?_).preimage (PiLp.continuous_ofLp 2 _).measurable
  fin_cases i <;> exact measurableSet_Icc

/-- `spaceBox b₁ b₂ b₃ b₄ b₅` is Borel measurable. -/
@[measurability]
theorem measurableSet_spaceBox (b₁ b₂ b₃ b₄ b₅ : ℝ) :
    MeasurableSet (spaceBox b₁ b₂ b₃ b₄ b₅) := by
  rw [spaceBox_eq_preimage]
  refine (MeasurableSet.univ_pi fun i ↦ ?_).preimage (PiLp.continuous_ofLp 2 _).measurable
  fin_cases i <;> exact measurableSet_Icc

/-- When `0 ≤ aᵢ ≤ 1`, `freqBox a₁ a₂ a₃` is contained in `unitCube = [0, 1]³`. -/
theorem freqBox_subset_unitCube {a₁ a₂ a₃ : ℝ} (ha₁' : a₁ ≤ 1) (ha₂' : a₂ ≤ 1) (ha₃' : a₃ ≤ 1) :
    freqBox a₁ a₂ a₃ ⊆ unitCube := by
  intro ξ hξ i
  rcases mem_freqBox.mp hξ with ⟨h0, h1, h2⟩
  fin_cases i
  · exact ⟨h0.1, h0.2.trans ha₁'⟩
  · exact ⟨h1.1, h1.2.trans ha₂'⟩
  · exact ⟨h2.1, h2.2.trans ha₃'⟩

/-- The Lebesgue volume of `freqBox a₁ a₂ a₃` for `0 ≤ aᵢ`. -/
theorem volume_freqBox {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    volume (freqBox a₁ a₂ a₃) = ENNReal.ofReal (a₁ * a₂ * a₃) := by
  rw [freqBox_eq_preimage,
    volume_preimage_ofLp_pi _ (fun i ↦ by fin_cases i <;> exact measurableSet_Icc),
    Fin.prod_univ_three]
  change volume (Set.Icc 0 a₁) * volume (Set.Icc 0 a₂) * volume (Set.Icc 0 a₃) = _
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul ha₁, ← ENNReal.ofReal_mul (mul_nonneg ha₁ ha₂)]

/-- The `volume.restrict unitCube`-measure of `freqBox a₁ a₂ a₃` when `0 ≤ aᵢ ≤ 1`. -/
theorem volume_restrict_unitCube_freqBox {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁' : a₁ ≤ 1) (ha₂' : a₂ ≤ 1) (ha₃' : a₃ ≤ 1) :
    volume.restrict unitCube (freqBox a₁ a₂ a₃) = ENNReal.ofReal (a₁ * a₂ * a₃) := by
  rw [Measure.restrict_apply (measurableSet_freqBox a₁ a₂ a₃),
    Set.inter_eq_left.mpr (freqBox_subset_unitCube ha₁' ha₂' ha₃'),
    volume_freqBox ha₁ ha₂]

/-- The Lebesgue volume of `spaceBox b₁ b₂ b₃ b₄ b₅` for `0 ≤ bᵢ`. -/
theorem volume_spaceBox {b₁ b₂ b₃ b₄ b₅ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hb₄ : 0 ≤ b₄) :
    volume (spaceBox b₁ b₂ b₃ b₄ b₅) = ENNReal.ofReal (b₁ * b₂ * b₃ * b₄ * b₅) := by
  rw [spaceBox_eq_preimage,
    volume_preimage_ofLp_pi _ (fun i ↦ by fin_cases i <;> exact measurableSet_Icc),
    Fin.prod_univ_five]
  change volume (Set.Icc 0 b₁) * volume (Set.Icc 0 b₂) * volume (Set.Icc 0 b₃) *
    volume (Set.Icc 0 b₄) * volume (Set.Icc 0 b₅) = _
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul hb₁, ← ENNReal.ofReal_mul (mul_nonneg hb₁ hb₂),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb₁ hb₂) hb₃),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hb₁ hb₂) hb₃) hb₄)]

/-- The indicator of `freqBox a₁ a₂ a₃` belongs to `L^p(unitCube)` for all `p : ℝ≥0∞`. -/
theorem memLp_freqBox_indicator (p : ℝ≥0∞) {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₁' : a₁ ≤ 1) (ha₂' : a₂ ≤ 1) (ha₃' : a₃ ≤ 1) :
    MemLp ((freqBox a₁ a₂ a₃).indicator (fun _ ↦ (1 : ℂ))) p (volume.restrict unitCube) := by
  refine memLp_indicator_const p (measurableSet_freqBox a₁ a₂ a₃).nullMeasurableSet (1 : ℂ)
    (Or.inr ?_)
  rw [volume_restrict_unitCube_freqBox ha₁ ha₂ ha₁' ha₂' ha₃']
  exact ENNReal.ofReal_ne_top

end BoxGeometry

section StationaryPhaseBox

/-- If `|θ| ≤ π / 3`, then `Re(exp(i θ)) = cos θ ≥ 1 / 2`. -/
theorem re_exp_I_mul_ge_half_of_abs_le {θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ (Complex.exp (Complex.I * (θ : ℂ))).re := by
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ

/-- Exact `L^p(unitCube)` norm of the indicator of `freqBox a₁ a₂ a₃` for `0 < p` and
`0 < aᵢ ≤ 1`. -/
theorem eLpNorm_freqBox_indicator {p : ℝ} (hp : 0 < p) {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₁' : a₁ ≤ 1) (ha₂' : a₂ ≤ 1) (ha₃' : a₃ ≤ 1) :
    eLpNorm ((freqBox a₁ a₂ a₃).indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal p)
      (volume.restrict unitCube) = ENNReal.ofReal ((a₁ * a₂ * a₃) ^ (1 / p)) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_indicator_const (measurableSet_freqBox a₁ a₂ a₃).nullMeasurableSet hp_ne
      ENNReal.ofReal_ne_top,
    volume_restrict_unitCube_freqBox ha₁.le ha₂.le ha₁' ha₂' ha₃',
    ENNReal.toReal_ofReal hp.le, eNorm_one, one_mul,
    ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos ha₁ ha₂) ha₃)]

/-- Pointwise stationary-phase lower bound for `quadExtensionOp` on `spaceBox b₁ b₂ b₃ b₄ b₅`. -/
theorem le_norm_quadExtensionOp_freqBox_indicator {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {a₁ a₂ a₃ b₁ b₂ b₃ b₄ b₅ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁' : a₁ ≤ 1) (ha₂' : a₂ ≤ 1) (ha₃' : a₃ ≤ 1)
    (hphase : ∀ ξ ∈ freqBox a₁ a₂ a₃, ∀ x ∈ spaceBox b₁ b₂ b₃ b₄ b₅,
      |inner ℝ x (quadSurfaceMap A B ξ)| ≤ Real.pi / 3)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ spaceBox b₁ b₂ b₃ b₄ b₅) :
    (1 / 2 : ℝ) * (a₁ * a₂ * a₃) ≤
      ‖quadExtensionOp A B unitCube ((freqBox a₁ a₂ a₃).indicator (fun _ ↦ (1 : ℂ))) x‖ := by
  let R := freqBox a₁ a₂ a₃
  have hR_meas : MeasurableSet R := measurableSet_freqBox a₁ a₂ a₃
  have hR_sub : R ⊆ unitCube := freqBox_subset_unitCube ha₁' ha₂' ha₃'
  let φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦
    Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ))
  have hφ_cont : Continuous φ :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner (continuous_quadSurfaceMap A B))))
  have hR_fin : volume R < ⊤ := by
    rw [volume_freqBox ha₁.le ha₂.le]; exact ENNReal.ofReal_lt_top
  have hφ_int : IntegrableOn φ R := by
    refine ((integrableOn_const (C := (1 : ℂ)) hR_fin.ne).bdd_mul (c := 1)
      hφ_cont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)).congr
      (ae_of_all _ fun ξ ↦ mul_one (φ ξ))
    simp [φ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hop : quadExtensionOp A B unitCube (R.indicator (fun _ ↦ (1 : ℂ))) x = ∫ ξ in R, φ ξ := by
    rw [quadExtensionOp_def]
    have hind : (fun ξ ↦ φ ξ * R.indicator (fun _ ↦ (1 : ℂ)) ξ) = R.indicator φ := by
      ext ξ; by_cases hξ : ξ ∈ R <;> simp [φ, hξ]
    rw [hind, setIntegral_indicator hR_meas, Set.inter_eq_right.mpr hR_sub]
  rw [hop]
  have hre_int : (∫ ξ in R, φ ξ).re = ∫ ξ in R, (φ ξ).re := (integral_re hφ_int).symm
  have hconst_int : ∫ _ in R, (1 / 2 : ℝ) = (1 / 2 : ℝ) * (a₁ * a₂ * a₃) := by
    rw [setIntegral_const, Measure.real, volume_freqBox ha₁.le ha₂.le,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg ha₁.le ha₂.le) ha₃.le), smul_eq_mul, mul_comm]
  calc (1 / 2 : ℝ) * (a₁ * a₂ * a₃)
      = ∫ _ in R, (1 / 2 : ℝ) := hconst_int.symm
    _ ≤ ∫ ξ in R, (φ ξ).re := by
        refine setIntegral_mono_on (integrableOn_const hR_fin.ne) hφ_int.re hR_meas fun ξ hξ ↦ ?_
        exact re_exp_I_mul_ge_half_of_abs_le (hphase ξ hξ x hx)
    _ = (∫ ξ in R, φ ξ).re := hre_int.symm
    _ ≤ ‖∫ ξ in R, φ ξ‖ := Complex.re_le_norm _

/-- `L^q(ℝ⁵)` stationary-phase lower bound for `quadExtensionOp` applied to a box indicator. -/
theorem le_eLpNorm_quadExtensionOp_freqBox_indicator {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {q a₁ a₂ a₃ b₁ b₂ b₃ b₄ b₅ : ℝ} (hq : 0 < q)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₁' : a₁ ≤ 1) (ha₂' : a₂ ≤ 1) (ha₃' : a₃ ≤ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄) (hb₅ : 0 < b₅)
    (hphase : ∀ ξ ∈ freqBox a₁ a₂ a₃, ∀ x ∈ spaceBox b₁ b₂ b₃ b₄ b₅,
      |inner ℝ x (quadSurfaceMap A B ξ)| ≤ Real.pi / 3) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (a₁ * a₂ * a₃) * (b₁ * b₂ * b₃ * b₄ * b₅) ^ (1 / q)) ≤
      eLpNorm (quadExtensionOp A B unitCube ((freqBox a₁ a₂ a₃).indicator (fun _ ↦ (1 : ℂ))))
        (ENNReal.ofReal q) volume := by
  let R := freqBox a₁ a₂ a₃
  let Bbox := spaceBox b₁ b₂ b₃ b₄ b₅
  let c : ℝ := (1 / 2 : ℝ) * (a₁ * a₂ * a₃)
  have hc_pos : 0 < c := by positivity
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hb_prod_pos : 0 < b₁ * b₂ * b₃ * b₄ * b₅ := by positivity
  let g : EuclideanSpace ℝ (Fin 5) → ℝ := Bbox.indicator (fun _ ↦ c)
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_const.indicator (measurableSet_spaceBox b₁ b₂ b₃ b₄ b₅))
  have hdom : ∀ x : EuclideanSpace ℝ (Fin 5),
      ‖g x‖ₑ ≤ ‖quadExtensionOp A B unitCube (R.indicator (fun _ ↦ (1 : ℂ))) x‖ₑ := by
    intro x
    by_cases hx : x ∈ Bbox
    · simp only [g, Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, abs_of_pos hc_pos]
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (le_norm_quadExtensionOp_freqBox_indicator ha₁ ha₂ ha₃ ha₁' ha₂' ha₃' hphase hx)
    · simp [g, Set.indicator_of_notMem hx]
  calc ENNReal.ofReal (c * (b₁ * b₂ * b₃ * b₄ * b₅) ^ (1 / q))
      = ENNReal.ofReal c * (volume Bbox) ^ (1 / (ENNReal.ofReal q).toReal) := by
        rw [volume_spaceBox hb₁.le hb₂.le hb₃.le hb₄.le, ENNReal.toReal_ofReal hq.le,
          ENNReal.ofReal_rpow_of_pos hb_prod_pos,
          ENNReal.ofReal_mul hc_pos.le]
    _ = eLpNorm g (ENNReal.ofReal q) volume := by
        rw [eLpNorm_indicator_const (measurableSet_spaceBox b₁ b₂ b₃ b₄ b₅).nullMeasurableSet
          hq_ne ENNReal.ofReal_ne_top, Real.eNorm_eq_ofReal_abs, abs_of_pos hc_pos]
    _ ≤ eLpNorm (quadExtensionOp A B unitCube (R.indicator (fun _ ↦ (1 : ℂ))))
          (ENNReal.ofReal q) volume :=
        eLpNorm_mono_eNorm hg_meas hdom

end StationaryPhaseBox

section ScalingExtraction

private lemma rpow_le_of_mul_rpow_le {c₀ C α β ε₀ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε₀ → c₀ * ε ^ β ≤ C * ε ^ α) :
    α ≤ β := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < α - β := sub_pos.mpr hlt
  let ε : ℝ := min (ε₀ / 2) ((c₀ / (2 * C)) ^ (1 / (α - β)))
  have hε_pos : 0 < ε := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε_le : ε ≤ (c₀ / (2 * C)) ^ (1 / (α - β)) := min_le_right _ _
  have hpow_le : ε ^ (α - β) ≤ c₀ / (2 * C) := by
    calc ε ^ (α - β) ≤ ((c₀ / (2 * C)) ^ (1 / (α - β))) ^ (α - β) :=
          Real.rpow_le_rpow hε_pos.le hε_le hdiff.le
      _ = c₀ / (2 * C) := by
          rw [one_div]; exact Real.rpow_inv_rpow (by positivity) hdiff.ne'
  have h1 : c₀ * ε ^ β ≤ (C * ε ^ (α - β)) * ε ^ β := by
    calc c₀ * ε ^ β ≤ C * ε ^ α := h ε hε_pos hε_lt
      _ = C * (ε ^ β * ε ^ (α - β)) := by rw [← Real.rpow_add hε_pos]; ring_nf
      _ = (C * ε ^ (α - β)) * ε ^ β := by ring
  have hβ_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε_pos β
  have h2 : c₀ ≤ C * ε ^ (α - β) := le_of_mul_le_mul_right h1 hβ_pos
  have h3 : C * ε ^ (α - β) ≤ c₀ / 2 := by
    calc C * ε ^ (α - β) ≤ C * (c₀ / (2 * C)) := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = c₀ / 2 := by field_simp
  linarith

private lemma box_scaling_criterion {A B : Matrix (Fin 3) (Fin 3) ℝ} {p q α β cB : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hcB : 0 < cB)
    (hhold : HoldsQuadRestriction A B unitCube (ENNReal.ofReal p) (ENNReal.ofReal q))
    (a₁ a₂ a₃ b₁ b₂ b₃ b₄ b₅ : ℝ → ℝ)
    (ha₁ : ∀ ε, 0 < ε → ε < 1 → 0 < a₁ ε ∧ a₁ ε ≤ 1)
    (ha₂ : ∀ ε, 0 < ε → ε < 1 → 0 < a₂ ε ∧ a₂ ε ≤ 1)
    (ha₃ : ∀ ε, 0 < ε → ε < 1 → 0 < a₃ ε ∧ a₃ ε ≤ 1)
    (hb : ∀ ε, 0 < ε → ε < 1 →
      0 < b₁ ε ∧ 0 < b₂ ε ∧ 0 < b₃ ε ∧ 0 < b₄ ε ∧ 0 < b₅ ε)
    (hvolA : ∀ ε, 0 < ε → ε < 1 → a₁ ε * a₂ ε * a₃ ε = ε ^ α)
    (hvolB : ∀ ε, 0 < ε → ε < 1 → b₁ ε * b₂ ε * b₃ ε * b₄ ε * b₅ ε = cB * ε ^ (-β))
    (hphase : ∀ ε, 0 < ε → ε < 1 →
      ∀ ξ ∈ freqBox (a₁ ε) (a₂ ε) (a₃ ε), ∀ x ∈ spaceBox (b₁ ε) (b₂ ε) (b₃ ε) (b₄ ε) (b₅ ε),
        |inner ℝ x (quadSurfaceMap A B ξ)| ≤ Real.pi / 3) :
    β / q + α / p ≤ α := by
  obtain ⟨C, hC, hbound⟩ := (holdsQuadRestriction_def A B unitCube _ _).mp hhold
  have hexp : α / p ≤ α - β / q := by
    refine rpow_le_of_mul_rpow_le (c₀ := (1 / 2 : ℝ) * cB ^ (1 / q)) (C := C)
      (ε₀ := 1) (by positivity) hC zero_lt_one fun ε hε0 hε1 ↦ ?_
    obtain ⟨ha₁0, ha₁1⟩ := ha₁ ε hε0 hε1
    obtain ⟨ha₂0, ha₂1⟩ := ha₂ ε hε0 hε1
    obtain ⟨ha₃0, ha₃1⟩ := ha₃ ε hε0 hε1
    obtain ⟨hb₁0, hb₂0, hb₃0, hb₄0, hb₅0⟩ := hb ε hε0 hε1
    let f : EuclideanSpace ℝ (Fin 3) → ℂ :=
      (freqBox (a₁ ε) (a₂ ε) (a₃ ε)).indicator (fun _ ↦ (1 : ℂ))
    have hf_mem : MemLp f (ENNReal.ofReal p) (volume.restrict unitCube) :=
      memLp_freqBox_indicator _ ha₁0.le ha₂0.le ha₁1 ha₂1 ha₃1
    have hlow := le_eLpNorm_quadExtensionOp_freqBox_indicator hq ha₁0 ha₂0 ha₃0 ha₁1 ha₂1 ha₃1
      hb₁0 hb₂0 hb₃0 hb₄0 hb₅0 (hphase ε hε0 hε1)
    have hup := hbound f hf_mem
    rw [eLpNorm_freqBox_indicator hp ha₁0 ha₂0 ha₃0 ha₁1 ha₂1 ha₃1] at hup
    have hcomb := hlow.trans hup
    rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
    rw [hvolA ε hε0 hε1, hvolB ε hε0 hε1, ← Real.rpow_mul hε0.le,
      Real.mul_rpow hcB.le (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le] at hcomb
    have hlhs : (1 / 2 : ℝ) * ε ^ α * (cB ^ (1 / q) * ε ^ (-β * (1 / q))) =
        ((1 / 2 : ℝ) * cB ^ (1 / q)) * ε ^ (α - β / q) := by
      have hpow : ε ^ α * ε ^ (-β * (1 / q)) = ε ^ (α - β / q) := by
        rw [← Real.rpow_add hε0]; congr 1; ring
      calc (1 / 2 : ℝ) * ε ^ α * (cB ^ (1 / q) * ε ^ (-β * (1 / q)))
          = ((1 / 2 : ℝ) * cB ^ (1 / q)) * (ε ^ α * ε ^ (-β * (1 / q))) := by ring
        _ = ((1 / 2 : ℝ) * cB ^ (1 / q)) * ε ^ (α - β / q) := by rw [hpow]
    have hrhs : C * ε ^ (α * (1 / p)) = C * ε ^ (α / p) := by
      congr 2; ring
    linarith
  linarith

end ScalingExtraction

section NecessaryConditions

private lemma abs_mul_le_of_bounds {u v a b c : ℝ}
    (hu0 : 0 ≤ u) (hua : u ≤ a) (hv0 : 0 ≤ v) (hvb : v ≤ b) (hab : a * b = c) :
    |u * v| ≤ c := by
  rw [abs_mul, abs_of_nonneg hu0, abs_of_nonneg hv0, ← hab]
  exact mul_le_mul hua hvb hv0 (hu0.trans hua)

private lemma abs_mul_abs_le_of_bounds {u v a b c : ℝ}
    (hu0 : 0 ≤ u) (hua : u ≤ a) (hvb : |v| ≤ b) (hab : a * b = c) :
    |u * v| ≤ c := by
  rw [abs_mul, abs_of_nonneg hu0, ← hab]
  exact mul_le_mul hua hvb (abs_nonneg v) (hu0.trans hua)

private lemma abs_inner_quadSurfaceMap_le (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (ξ : EuclideanSpace ℝ (Fin 3)) {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h0 : |x 0 * ξ 0| ≤ c₀) (h1 : |x 1 * ξ 1| ≤ c₁) (h2 : |x 2 * ξ 2| ≤ c₂)
    (h3 : |x 3 * quadForm A ξ| ≤ c₃) (h4 : |x 4 * quadForm B ξ| ≤ c₄) :
    |inner ℝ x (quadSurfaceMap A B ξ)| ≤ c₀ + c₁ + c₂ + c₃ + c₄ := by
  rw [inner_quadSurfaceMap]
  calc |x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 + x 3 * quadForm A ξ + x 4 * quadForm B ξ|
      ≤ |x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 + x 3 * quadForm A ξ| + |x 4 * quadForm B ξ| :=
        abs_add_le _ _
    _ ≤ |x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2| + |x 3 * quadForm A ξ| + |x 4 * quadForm B ξ| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |x 0 * ξ 0 + x 1 * ξ 1| + |x 2 * ξ 2| +
          |x 3 * quadForm A ξ| + |x 4 * quadForm B ξ| := by gcongr; exact abs_add_le _ _
    _ ≤ |x 0 * ξ 0| + |x 1 * ξ 1| + |x 2 * ξ 2| +
          |x 3 * quadForm A ξ| + |x 4 * quadForm B ξ| := by gcongr; exact abs_add_le _ _
    _ ≤ c₀ + c₁ + c₂ + c₃ + c₄ := by linarith

private lemma abs_quadForm_le_sum_abs (A : Matrix (Fin 3) (Fin 3) ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 ≤ ε) (hcoord : ∀ i : Fin 3, |ξ i| ≤ ε) :
    |quadForm A ξ| ≤ (∑ i : Fin 3, ∑ j : Fin 3, |A i j|) * ε ^ 2 := by
  rw [quadForm_eq_sum]
  calc |∑ i : Fin 3, ∑ j : Fin 3, A i j * ξ i * ξ j|
      ≤ ∑ i : Fin 3, |∑ j : Fin 3, A i j * ξ i * ξ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |A i j * ξ i * ξ j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |A i j| * ε ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |ξ i| * |ξ j| ≤ ε * ε := mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) hε
          _ = ε ^ 2 := by ring
    _ = (∑ i : Fin 3, ∑ j : Fin 3, |A i j|) * ε ^ 2 := by simp [Finset.sum_mul]

/-- Necessary condition `\eqref{nec}` (`L261–266`): if `R_S^*(p → q)` holds on `[0, 1]³` for a
quadratic surface `(A, B)` in `ℝ⁵`, then `3 / p + 7 / q ≤ 3`, witnessed by `f = χ_{[0, ε]³}`. -/
theorem necessary_condition_CM {A B : Matrix (Fin 3) (Fin 3) ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hhold : HoldsQuadRestriction A B unitCube (ENNReal.ofReal p) (ENNReal.ofReal q)) :
    3 / p + 7 / q ≤ 3 := by
  let MA : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |A i j|
  let MB : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |B i j|
  have hMA : 0 ≤ MA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMB : 0 ≤ MB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := (Real.pi / 3) / (3 + MA + MB)
  have hδ : 0 < δ := div_pos (by linarith [Real.pi_pos]) (by linarith)
  have hres := box_scaling_criterion (α := 3) (β := 7) hp hq (pow_pos hδ 5) hhold
    (fun ε ↦ ε) (fun ε ↦ ε) (fun ε ↦ ε)
    (fun ε ↦ δ * ε⁻¹) (fun ε ↦ δ * ε⁻¹) (fun ε ↦ δ * ε⁻¹)
    (fun ε ↦ δ * ε ^ (-(2 : ℝ))) (fun ε ↦ δ * ε ^ (-(2 : ℝ)))
    (fun ε hε0 hε1 ↦ ⟨hε0, hε1.le⟩)
    (fun ε hε0 hε1 ↦ ⟨hε0, hε1.le⟩)
    (fun ε hε0 hε1 ↦ ⟨hε0, hε1.le⟩)
    (fun ε hε0 _ ↦ ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩)
    (fun ε _ _ ↦ by norm_cast; ring)
    (fun ε hε0 _ ↦ by
      have h1 : ε⁻¹ * ε⁻¹ * ε⁻¹ * ε ^ (-(2 : ℝ)) * ε ^ (-(2 : ℝ)) = ε ^ (-(7 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hε0, ← Real.rpow_add hε0, ← Real.rpow_add hε0,
          ← Real.rpow_add hε0]
        congr 1; norm_num
      calc δ * ε⁻¹ * (δ * ε⁻¹) * (δ * ε⁻¹) * (δ * ε ^ (-(2 : ℝ))) * (δ * ε ^ (-(2 : ℝ)))
          = δ ^ 5 * (ε⁻¹ * ε⁻¹ * ε⁻¹ * ε ^ (-(2 : ℝ)) * ε ^ (-(2 : ℝ))) := by ring
        _ = δ ^ 5 * ε ^ (-(7 : ℝ)) := by rw [h1])
    (fun ε hε0 _ ξ hξ x hx ↦ by
      rcases mem_freqBox.mp hξ with ⟨hξ0, hξ1, hξ2⟩
      rcases mem_spaceBox.mp hx with ⟨hx0, hx1, hx2, hx3, hx4⟩
      have hc0 : |ξ 0| ≤ ε := by rw [abs_of_nonneg hξ0.1]; exact hξ0.2
      have hc1 : |ξ 1| ≤ ε := by rw [abs_of_nonneg hξ1.1]; exact hξ1.2
      have hc2 : |ξ 2| ≤ ε := by rw [abs_of_nonneg hξ2.1]; exact hξ2.2
      have hcoord (i : Fin 3) : |ξ i| ≤ ε := by fin_cases i <;> assumption
      have hε2 : δ * ε ^ (-(2 : ℝ)) * (MA * ε ^ 2) = δ * MA := by
        have h : ε ^ (-(2 : ℝ)) * ε ^ 2 = 1 := by
          rw [Real.rpow_neg hε0.le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne')]
        calc δ * ε ^ (-(2 : ℝ)) * (MA * ε ^ 2) = δ * MA * (ε ^ (-(2 : ℝ)) * ε ^ 2) := by ring
          _ = δ * MA := by rw [h, mul_one]
      have hε2B : δ * ε ^ (-(2 : ℝ)) * (MB * ε ^ 2) = δ * MB := by
        have h : ε ^ (-(2 : ℝ)) * ε ^ 2 = 1 := by
          rw [Real.rpow_neg hε0.le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne')]
        calc δ * ε ^ (-(2 : ℝ)) * (MB * ε ^ 2) = δ * MB * (ε ^ (-(2 : ℝ)) * ε ^ 2) := by ring
          _ = δ * MB := by rw [h, mul_one]
      refine (abs_inner_quadSurfaceMap_le A B x ξ
        (abs_mul_le_of_bounds hx0.1 hx0.2 hξ0.1 hξ0.2 (by field_simp))
        (abs_mul_le_of_bounds hx1.1 hx1.2 hξ1.1 hξ1.2 (by field_simp))
        (abs_mul_le_of_bounds hx2.1 hx2.2 hξ2.1 hξ2.2 (by field_simp))
        (abs_mul_abs_le_of_bounds hx3.1 hx3.2
          (abs_quadForm_le_sum_abs A hε0.le hcoord) hε2)
        (abs_mul_abs_le_of_bounds hx4.1 hx4.2
          (abs_quadForm_le_sum_abs B hε0.le hcoord) hε2B)).trans_eq ?_
      calc δ + δ + δ + δ * MA + δ * MB = δ * (3 + MA + MB) := by ring
        _ = Real.pi / 3 := by dsimp [δ]; field_simp)
  linarith

/-- Sharpness of Theorem `\ref{linearCM}` at `q = 4`: `R_S^*(p → 4)` implies `12 / 5 ≤ p`. -/
theorem sharpness_linearCM_at_four {A B : Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ}
    (hp : 0 < p) (hhold : HoldsQuadRestriction A B unitCube (ENNReal.ofReal p) 4) :
    12 / 5 ≤ p := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4] at hhold
  have hnec := necessary_condition_CM hp (by norm_num : (0 : ℝ) < 4) hhold
  have hdiv : 3 / p ≤ 5 / 4 := by linarith
  rw [div_le_iff₀ hp] at hdiv
  linarith

/-- Necessary condition for the first `(D) + (R₁)` normal form `(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)`
(Remark item 1, `L316–319`): `4 / q + 3 / (2 * p) ≤ 3 / 2`, witnessed by
`f = χ_{[0, ε] × [0, ε^{1/2}] × [0, 1]}`. -/
theorem necessary_condition_DR1_cubic {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hhold : HoldsQuadRestriction dr1CubicMatA dr1CubicMatB unitCube
      (ENNReal.ofReal p) (ENNReal.ofReal q)) :
    4 / q + 3 / (2 * p) ≤ 3 / 2 := by
  let δ : ℝ := Real.pi / 18
  have hδ : 0 < δ := by dsimp [δ]; linarith [Real.pi_pos]
  have hres := box_scaling_criterion (α := 3 / 2) (β := 4) hp hq (pow_pos hδ 5) hhold
    (fun ε ↦ ε) (fun ε ↦ ε ^ (1 / 2 : ℝ)) (fun _ ↦ 1)
    (fun ε ↦ δ * ε⁻¹) (fun ε ↦ δ * ε ^ (-(1 / 2 : ℝ))) (fun _ ↦ δ)
    (fun ε ↦ δ * ε ^ (-(3 / 2 : ℝ))) (fun ε ↦ δ * ε⁻¹)
    (fun ε hε0 hε1 ↦ ⟨hε0, hε1.le⟩)
    (fun ε hε0 hε1 ↦ ⟨Real.rpow_pos_of_pos hε0 _, Real.rpow_le_one hε0.le hε1.le (by norm_num)⟩)
    (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩)
    (fun ε hε0 _ ↦ ⟨by positivity, by positivity, hδ, by positivity, by positivity⟩)
    (fun ε hε0 _ ↦ by
      calc ε * ε ^ (1 / 2 : ℝ) * 1 = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := by simp
        _ = ε ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hε0]; norm_num)
    (fun ε hε0 _ ↦ by
      have h1 : ε⁻¹ * ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(3 / 2 : ℝ)) * ε⁻¹ = ε ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hε0, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
        congr 1; norm_num
      calc δ * ε⁻¹ * (δ * ε ^ (-(1 / 2 : ℝ))) * δ * (δ * ε ^ (-(3 / 2 : ℝ))) * (δ * ε⁻¹)
          = δ ^ 5 * (ε⁻¹ * ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(3 / 2 : ℝ)) * ε⁻¹) := by ring
        _ = δ ^ 5 * ε ^ (-(4 : ℝ)) := by rw [h1])
    (fun ε hε0 _ ξ hξ x hx ↦ by
      rcases mem_freqBox.mp hξ with ⟨hξ0, hξ1, hξ2⟩
      rcases mem_spaceBox.mp hx with ⟨hx0, hx1, hx2, hx3, hx4⟩
      have hqA_nonneg : 0 ≤ quadForm dr1CubicMatA ξ := by
        rw [quadForm_dr1CubicMatA]; exact mul_nonneg hξ0.1 hξ1.1
      have hqA_le : quadForm dr1CubicMatA ξ ≤ ε ^ (3 / 2 : ℝ) := by
        rw [quadForm_dr1CubicMatA]
        calc ξ 0 * ξ 1 ≤ ε * ε ^ (1 / 2 : ℝ) := mul_le_mul hξ0.2 hξ1.2 hξ1.1 hε0.le
          _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) := by simp
          _ = ε ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hε0]; norm_num
      have hqB_nonneg : 0 ≤ quadForm dr1CubicMatB ξ := by
        rw [quadForm_dr1CubicMatB]; exact add_nonneg (mul_nonneg hξ0.1 hξ2.1) (sq_nonneg _)
      have hqB_le : quadForm dr1CubicMatB ξ ≤ 2 * ε := by
        rw [quadForm_dr1CubicMatB]
        have hsq : ξ 1 ^ 2 ≤ ε := by
          calc ξ 1 ^ 2 ≤ (ε ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hξ1.1 hξ1.2 2
            _ = ε ^ ((1 / 2 : ℝ) * 2) := by rw [← Real.rpow_mul_natCast hε0.le]; norm_num
            _ = ε := by norm_num
        calc ξ 0 * ξ 2 + ξ 1 ^ 2 ≤ ε * 1 + ε :=
              add_le_add (mul_le_mul hξ0.2 hξ2.2 hξ2.1 hε0.le) hsq
          _ = 2 * ε := by ring
      have hc1 : δ * ε ^ (-(1 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ) = δ := by
        rw [mul_assoc, ← Real.rpow_add hε0]; norm_num
      have hc3 : δ * ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ) = δ := by
        rw [mul_assoc, ← Real.rpow_add hε0]; norm_num
      refine (abs_inner_quadSurfaceMap_le dr1CubicMatA dr1CubicMatB x ξ
        (abs_mul_le_of_bounds hx0.1 hx0.2 hξ0.1 hξ0.2 (by field_simp))
        (abs_mul_le_of_bounds hx1.1 hx1.2 hξ1.1 hξ1.2 hc1)
        (abs_mul_le_of_bounds hx2.1 hx2.2 hξ2.1 hξ2.2 (mul_one δ))
        (abs_mul_le_of_bounds hx3.1 hx3.2 hqA_nonneg hqA_le hc3)
        (abs_mul_le_of_bounds hx4.1 hx4.2 hqB_nonneg hqB_le
          (show δ * ε⁻¹ * (2 * ε) = 2 * δ by field_simp))).trans_eq ?_
      dsimp [δ]; ring)
  rw [div_div] at hres
  exact hres

/-- Sharpness of Theorem `\ref{linearDR1}`(1) at `q = 4`: `R_S^*(p → 4)` for
`(ξ₁ ξ₂, ξ₁ ξ₃ + ξ₂²)` implies `3 ≤ p`. -/
theorem sharpness_linearDR1_cubic_at_four {p : ℝ} (hp : 0 < p)
    (hhold : HoldsQuadRestriction dr1CubicMatA dr1CubicMatB unitCube (ENNReal.ofReal p) 4) :
    3 ≤ p := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4] at hhold
  have hnec := necessary_condition_DR1_cubic hp (by norm_num : (0 : ℝ) < 4) hhold
  have hdiv : 3 / (2 * p) ≤ 1 / 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at hdiv
  linarith

/-- Necessary condition for the second `(D) + (R₁)` normal form `(ξ₁ ξ₂, ξ₁² + s ξ₃²)`
(Remark item 2, `L320–323`): `5 / q + 2 / p ≤ 2`, witnessed by
`f = χ_{[0, ε] × [0, 1] × [0, ε]}`. -/
theorem necessary_condition_DR1_diag (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hhold : HoldsQuadRestriction dr1DiagMatA (dr1DiagMatB s) unitCube
      (ENNReal.ofReal p) (ENNReal.ofReal q)) :
    5 / q + 2 / p ≤ 2 := by
  let δ : ℝ := (Real.pi / 3) / (5 + |s|)
  have hδ : 0 < δ := div_pos (by linarith [Real.pi_pos]) (by linarith [abs_nonneg s])
  have hres := box_scaling_criterion (α := 2) (β := 5) hp hq (pow_pos hδ 5) hhold
    (fun ε ↦ ε) (fun _ ↦ 1) (fun ε ↦ ε)
    (fun ε ↦ δ * ε⁻¹) (fun _ ↦ δ) (fun ε ↦ δ * ε⁻¹)
    (fun ε ↦ δ * ε⁻¹) (fun ε ↦ δ * ε ^ (-(2 : ℝ)))
    (fun ε hε0 hε1 ↦ ⟨hε0, hε1.le⟩)
    (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩)
    (fun ε hε0 hε1 ↦ ⟨hε0, hε1.le⟩)
    (fun ε hε0 _ ↦ ⟨by positivity, hδ, by positivity, by positivity, by positivity⟩)
    (fun _ _ _ ↦ by norm_cast; ring)
    (fun ε hε0 _ ↦ by
      have h1 : ε⁻¹ * ε⁻¹ * ε⁻¹ * ε ^ (-(2 : ℝ)) = ε ^ (-(5 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hε0, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
        congr 1; norm_num
      calc δ * ε⁻¹ * δ * (δ * ε⁻¹) * (δ * ε⁻¹) * (δ * ε ^ (-(2 : ℝ)))
          = δ ^ 5 * (ε⁻¹ * ε⁻¹ * ε⁻¹ * ε ^ (-(2 : ℝ))) := by ring
        _ = δ ^ 5 * ε ^ (-(5 : ℝ)) := by rw [h1])
    (fun ε hε0 _ ξ hξ x hx ↦ by
      rcases mem_freqBox.mp hξ with ⟨hξ0, hξ1, hξ2⟩
      rcases mem_spaceBox.mp hx with ⟨hx0, hx1, hx2, hx3, hx4⟩
      have hqA_nonneg : 0 ≤ quadForm dr1DiagMatA ξ := by
        rw [quadForm_dr1DiagMatA]; exact mul_nonneg hξ0.1 hξ1.1
      have hqA_le : quadForm dr1DiagMatA ξ ≤ ε := by
        rw [quadForm_dr1DiagMatA]
        calc ξ 0 * ξ 1 ≤ ε * 1 := mul_le_mul hξ0.2 hξ1.2 hξ1.1 hε0.le
          _ = ε := mul_one ε
      have hqB : |quadForm (dr1DiagMatB s) ξ| ≤ (1 + |s|) * ε ^ 2 := by
        rw [quadForm_dr1DiagMatB]
        have h0sq : ξ 0 ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hξ0.1 hξ0.2 2
        have h2sq : ξ 2 ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hξ2.1 hξ2.2 2
        calc |ξ 0 ^ 2 + s * ξ 2 ^ 2| ≤ |ξ 0 ^ 2| + |s * ξ 2 ^ 2| := abs_add_le _ _
          _ = ξ 0 ^ 2 + |s| * ξ 2 ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg (ξ 0)), abs_mul, abs_of_nonneg (sq_nonneg (ξ 2))]
          _ ≤ ε ^ 2 + |s| * ε ^ 2 := add_le_add h0sq (mul_le_mul_of_nonneg_left h2sq (abs_nonneg s))
          _ = (1 + |s|) * ε ^ 2 := by ring
      have hc4 : δ * ε ^ (-(2 : ℝ)) * ((1 + |s|) * ε ^ 2) = δ * (1 + |s|) := by
        have h : ε ^ (-(2 : ℝ)) * ε ^ 2 = 1 := by
          rw [Real.rpow_neg hε0.le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne')]
        calc δ * ε ^ (-(2 : ℝ)) * ((1 + |s|) * ε ^ 2) =
              δ * (1 + |s|) * (ε ^ (-(2 : ℝ)) * ε ^ 2) := by ring
          _ = δ * (1 + |s|) := by rw [h, mul_one]
      refine (abs_inner_quadSurfaceMap_le dr1DiagMatA (dr1DiagMatB s) x ξ
        (abs_mul_le_of_bounds hx0.1 hx0.2 hξ0.1 hξ0.2 (by field_simp))
        (abs_mul_le_of_bounds hx1.1 hx1.2 hξ1.1 hξ1.2 (mul_one δ))
        (abs_mul_le_of_bounds hx2.1 hx2.2 hξ2.1 hξ2.2 (by field_simp))
        (abs_mul_le_of_bounds hx3.1 hx3.2 hqA_nonneg hqA_le (by field_simp))
        (abs_mul_abs_le_of_bounds hx4.1 hx4.2 hqB hc4)).trans_eq ?_
      calc δ + δ + δ + δ + δ * (1 + |s|) = δ * (5 + |s|) := by ring
        _ = Real.pi / 3 := by dsimp [δ]; field_simp)
  linarith

/-- Sharpness of Theorem `\ref{linearDR1}`(2) at `q = 4`: `R_S^*(p → 4)` for
`(ξ₁ ξ₂, ξ₁² + s ξ₃²)` implies `8 / 3 ≤ p`. -/
theorem sharpness_linearDR1_diag_at_four (s : ℝ) {p : ℝ} (hp : 0 < p)
    (hhold : HoldsQuadRestriction dr1DiagMatA (dr1DiagMatB s) unitCube (ENNReal.ofReal p) 4) :
    8 / 3 ≤ p := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4] at hhold
  have hnec := necessary_condition_DR1_diag s hp (by norm_num : (0 : ℝ) < 4) hhold
  have hdiv : 2 / p ≤ 3 / 4 := by linarith
  rw [div_le_iff₀ hp] at hdiv
  linarith

end NecessaryConditions

section NonVacuityAndErrataExamples

private lemma not_areEquivQuadPairs_right_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hirr : IsIrreducibleQuadPair A B) : ¬ AreEquivQuadPairs A B A 0 := by
  intro heq
  have hirr' : IsIrreducibleQuadPair A 0 :=
    (areEquivQuadPairs_isIrreducibleQuadPair heq).mp hirr
  rw [isIrreducibleQuadPair_def, Fintype.linearIndependent_iff] at hirr'
  have h0 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 :=
    hirr'.1 ![0, 1] (by simp [Fin.sum_univ_two]) 1
  exact one_ne_zero h0

/-- Counterexample for Remark `\ref{basic}`(b) (`L355`) at `λ = 0`: `(cmDiagMatA 1, cmDiagMatB 1)`
is symmetric and irreducible, yet is not equivalent to `(cmDiagMatA 1, 0)`. -/
theorem not_areEquivQuadPairs_zero_right_witness :
    (cmDiagMatA 1).IsSymm ∧ (cmDiagMatB 1).IsSymm ∧
      IsIrreducibleQuadPair (cmDiagMatA 1) (cmDiagMatB 1) ∧
      ¬ AreEquivQuadPairs (cmDiagMatA 1) (cmDiagMatB 1) (cmDiagMatA 1)
        ((0 : ℝ) • cmDiagMatB 1) := by
  have hirr : IsIrreducibleQuadPair (cmDiagMatA 1) (cmDiagMatB 1) := by
    refine (isIrreducibleQuadPair_def _ _).mpr ⟨?_, fun x hAx hBx ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg
      have hg0 : g 0 • cmDiagMatA 1 + g 1 • cmDiagMatB 1 = 0 := by simpa [Fin.sum_univ_two] using hg
      rw [cmDiagMatA_def, cmDiagMatB_def] at hg0
      have hc0 : g 1 = 0 := by simpa using congrFun (congrFun hg0 0) 0
      have hc1 : g 0 = 0 := by simpa using congrFun (congrFun hg0 2) 2
      intro i; fin_cases i <;> assumption
    · rw [cmDiagMatA_def] at hAx; rw [cmDiagMatB_def] at hBx
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 2
  refine ⟨cmDiagMatA_isSymm 1, cmDiagMatB_isSymm 1, hirr, ?_⟩
  simpa using not_areEquivQuadPairs_right_zero hirr

private lemma satisfiesD_of_witness {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hw : ∀ w : Fin 3 → ℝ, w ≠ 0 →
      (Matrix.det (Matrix.of ![Matrix.mulVec A (Pi.single 0 1),
        Matrix.mulVec B (Pi.single 0 1), w]) ≠ 0) ∨
      (Matrix.det (Matrix.of ![Matrix.mulVec A (Pi.single 1 1),
        Matrix.mulVec B (Pi.single 1 1), w]) ≠ 0) ∨
      (Matrix.det (Matrix.of ![Matrix.mulVec A (Pi.single 2 1),
        Matrix.mulVec B (Pi.single 2 1), w]) ≠ 0) ∨
      (Matrix.det (Matrix.of ![Matrix.mulVec A ![1, 1, 0],
        Matrix.mulVec B ![1, 1, 0], w]) ≠ 0) ∨
      (Matrix.det (Matrix.of ![Matrix.mulVec A ![1, 0, 1],
        Matrix.mulVec B ![1, 0, 1], w]) ≠ 0) ∨
      (Matrix.det (Matrix.of ![Matrix.mulVec A ![0, 1, 1],
        Matrix.mulVec B ![0, 1, 1], w]) ≠ 0)) :
    SatisfiesD A B := by
  intro w hw0
  rcases hw w hw0 with h | h | h | h | h | h
  · exact ⟨Pi.single 0 1, h⟩
  · exact ⟨Pi.single 1 1, h⟩
  · exact ⟨Pi.single 2 1, h⟩
  · exact ⟨![1, 1, 0], h⟩
  · exact ⟨![1, 0, 1], h⟩
  · exact ⟨![0, 1, 1], h⟩

/-- Joint non-vacuity for the `(D) + (R₁)` cubic normal form `(dr1CubicMatA, dr1CubicMatB)`:
it is symmetric, irreducible, and satisfies both `(D)` and `(R₁)`. -/
theorem nonvacuous_dr1Cubic :
    dr1CubicMatA.IsSymm ∧ dr1CubicMatB.IsSymm ∧
      IsIrreducibleQuadPair dr1CubicMatA dr1CubicMatB ∧
      SatisfiesD dr1CubicMatA dr1CubicMatB ∧
      SatisfiesR 1 dr1CubicMatA dr1CubicMatB := by
  have hirr : IsIrreducibleQuadPair dr1CubicMatA dr1CubicMatB := by
    refine (isIrreducibleQuadPair_def _ _).mpr ⟨?_, fun x hAx hBx ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg
      have hg0 : g 0 • dr1CubicMatA + g 1 • dr1CubicMatB = 0 := by
        simpa [Fin.sum_univ_two] using hg
      rw [dr1CubicMatA_def, dr1CubicMatB_def] at hg0
      have hc0 : (1 / 2 : ℝ) * g 0 = 0 := by simpa using congrFun (congrFun hg0 0) 1
      have hc1 : (1 / 2 : ℝ) * g 1 = 0 := by simpa using congrFun (congrFun hg0 0) 2
      intro i; fin_cases i <;> dsimp <;> linarith
    · rw [dr1CubicMatA_def] at hAx; rw [dr1CubicMatB_def] at hBx
      have hx0 : (1 / 2 : ℝ) * x 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 0
      have hx1 : (1 / 2 : ℝ) * x 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 1
      have hxb : (1 / 2 : ℝ) * x 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 0
      ext i; fin_cases i <;> dsimp <;> linarith
  have hD : SatisfiesD dr1CubicMatA dr1CubicMatB := by
    refine satisfiesD_of_witness fun w hw0 ↦ ?_
    by_cases hw2 : w 2 ≠ 0
    · refine Or.inr (Or.inl ?_)
      have hdet : Matrix.det (Matrix.of ![Matrix.mulVec dr1CubicMatA (Pi.single 1 1),
          Matrix.mulVec dr1CubicMatB (Pi.single 1 1), w]) = (1 / 2 : ℝ) * w 2 := by
        rw [dr1CubicMatA_def, dr1CubicMatB_def]
        simp [Matrix.det_fin_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdet]
      exact mul_ne_zero (by norm_num) hw2
    · push Not at hw2
      by_cases hw1 : w 1 ≠ 0
      · by_cases hw0_eq : w 0 = 0
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          have hdet : Matrix.det (Matrix.of ![Matrix.mulVec dr1CubicMatA ![1, 1, 0],
              Matrix.mulVec dr1CubicMatB ![1, 1, 0], w]) = -(1 / 4 : ℝ) * w 1 := by
            rw [dr1CubicMatA_def, dr1CubicMatB_def]
            simp [Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw0_eq, hw2]
            norm_num
          rw [hdet]
          exact mul_ne_zero (by norm_num) hw1
        · refine Or.inl ?_
          have hdet0 : Matrix.det (Matrix.of ![Matrix.mulVec dr1CubicMatA (Pi.single 0 1),
              Matrix.mulVec dr1CubicMatB (Pi.single 0 1), w]) = (1 / 4 : ℝ) * w 0 := by
            rw [dr1CubicMatA_def, dr1CubicMatB_def]
            simp [Matrix.det_fin_three, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw2]
            norm_num
          rw [hdet0]
          exact mul_ne_zero (by norm_num) hw0_eq
      · push Not at hw1
        have hw0' : w 0 ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦ by fin_cases i <;> assumption)
        refine Or.inl ?_
        have hdet : Matrix.det (Matrix.of ![Matrix.mulVec dr1CubicMatA (Pi.single 0 1),
            Matrix.mulVec dr1CubicMatB (Pi.single 0 1), w]) = (1 / 4 : ℝ) * w 0 := by
          rw [dr1CubicMatA_def, dr1CubicMatB_def]
          simp [Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw2]
          norm_num
        rw [hdet]
        exact mul_ne_zero (by norm_num) hw0'
  have hR1 : SatisfiesR 1 dr1CubicMatA dr1CubicMatB := by
    rw [satisfiesR_iff_matrix]
    let E₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
    have hE₀ : LinearIndependent ℝ E₀.col := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      · simpa [E₀, Matrix.col] using congrFun hc 1
      · simpa [E₀, Matrix.col] using congrFun hc 2
    refine ⟨⟨E₀, hE₀, ⟨0, 1, ?_⟩, fun l₁ l₂ ↦ ?_⟩, fun E hli ↦ ?_⟩
    · have hmat : Matrix.transpose E₀ * ((0 : ℝ) • dr1CubicMatA + (1 : ℝ) • dr1CubicMatB) * E₀ =
          Matrix.diagonal ![1, 0] := by
        rw [dr1CubicMatA_def, dr1CubicMatB_def]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E₀, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hmat, Matrix.rank_diagonal]
      have hcard : Fintype.card {i : Fin 2 // ![(1 : ℝ), 0] i ≠ 0} = 1 := by
        rw [Fintype.card_subtype]
        have hflt : Finset.univ.filter (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ≠ 0) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hflt, Finset.card_singleton]
      exact hcard
    · have hmat : Matrix.transpose E₀ * (l₁ • dr1CubicMatA + l₂ • dr1CubicMatB) * E₀ =
          Matrix.diagonal ![l₂, 0] := by
        rw [dr1CubicMatA_def, dr1CubicMatB_def]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [E₀, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hmat, Matrix.rank_diagonal, Fintype.card_subtype]
      have hsub : (Finset.univ.filter (fun i : Fin 2 ↦ ![l₂, 0] i ≠ 0)) ⊆
          ({0} : Finset (Fin 2)) := by
        intro i hi; fin_cases i
        · simp
        · simp at hi
      exact (Finset.card_le_card hsub).trans (by simp)
    · by_contra hnot
      push Not at hnot
      have hr0 (l₁ l₂ : ℝ) :
          (Matrix.transpose E * (l₁ • dr1CubicMatA + l₂ • dr1CubicMatB) * E) = 0 := by
        have hlt : (Matrix.transpose E * (l₁ • dr1CubicMatA + l₂ • dr1CubicMatB) * E).rank = 0 := by
          have := hnot l₁ l₂; omega
        by_contra hne
        have ⟨i, j, hij⟩ : ∃ i j,
            (Matrix.transpose E * (l₁ • dr1CubicMatA + l₂ • dr1CubicMatB) * E) i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
        let M := Matrix.transpose E * (l₁ • dr1CubicMatA + l₂ • dr1CubicMatB) * E
        have hcol_ne : Matrix.mulVec M (Pi.single j 1) ≠ 0 := fun hz ↦ hij (by
          have := congrFun hz i
          simpa [M, Matrix.mulVec, dotProduct, Pi.single_apply] using this)
        have hmem : Matrix.mulVec M (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        have hpos : Module.finrank ℝ ↥(Submodule.span ℝ
            ({Matrix.mulVec M (Pi.single j 1)} : Set (Fin 2 → ℝ))) = 1 :=
          finrank_span_singleton hcol_ne
        have hle' := Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
        have hdim : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 0 := hlt
        omega
      have hA0 := hr0 1 0
      have hB0 := hr0 0 1
      simp only [one_smul, zero_smul, add_zero, zero_add] at hA0 hB0
      rw [dr1CubicMatA_def] at hA0
      rw [dr1CubicMatB_def] at hB0
      have hA00 := congrFun (congrFun hA0 0) 0
      have hA11 := congrFun (congrFun hA0 1) 1
      have hB00 := congrFun (congrFun hB0 0) 0
      have hB11 := congrFun (congrFun hB0 1) 1
      have hA01 := congrFun (congrFun hA0 0) 1
      have hB01 := congrFun (congrFun hB0 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA00 hA11 hB00 hB11 hA01 hB01
      ring_nf at hA00 hA11 hB00 hB11 hA01 hB01
      have hc0_prod : E 0 0 * E 1 0 = 0 := by linarith
      have hc1_prod : E 0 1 * E 1 1 = 0 := by linarith
      have hd0 : E 0 0 * E 2 0 + E 1 0 ^ 2 = 0 := by linarith
      have hd1 : E 0 1 * E 2 1 + E 1 1 ^ 2 = 0 := by linarith
      have hb01' : E 0 0 * E 2 1 + E 2 0 * E 0 1 + 2 * (E 1 0 * E 1 1) = 0 := by linarith
      have hdep2 (ha0 : E 0 0 = 0) (hb0 : E 1 0 = 0)
          (ha1 : E 0 1 = 0) (hb1 : E 1 1 = 0) : False := by
        have he2_dep : E 2 1 • E.col 0 - E 2 0 • E.col 1 = 0 := by
          ext i; fin_cases i <;> simp [Matrix.col, ha0, ha1, hb0, hb1]; ring
        have := Fintype.linearIndependent_iff.mp hli ![E 2 1, -E 2 0]
          (by simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using he2_dep)
        have hz1 : E 2 0 = 0 := by simpa using this 1
        exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, ha0, hb0, hz1])
      rcases mul_eq_zero.mp hc0_prod with h00 | h10 <;>
        rcases mul_eq_zero.mp hc1_prod with h01 | h11
      · have he10 : E 1 0 = 0 := by
          rw [h00, zero_mul, zero_add] at hd0; exact sq_eq_zero_iff.mp hd0
        have he11 : E 1 1 = 0 := by
          rw [h01, zero_mul, zero_add] at hd1; exact sq_eq_zero_iff.mp hd1
        exact hdep2 h00 he10 h01 he11
      · have he10 : E 1 0 = 0 := by
          rw [h00, zero_mul, zero_add] at hd0; exact sq_eq_zero_iff.mp hd0
        have hprod : E 2 0 * E 0 1 = 0 := by
          rw [h00, he10, h11] at hb01'; linarith
        rcases mul_eq_zero.mp hprod with hz20 | hz01
        · exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, h00, he10, hz20])
        · exact hdep2 h00 he10 hz01 h11
      · have he11 : E 1 1 = 0 := by
          rw [h01, zero_mul, zero_add] at hd1; exact sq_eq_zero_iff.mp hd1
        have hprod : E 0 0 * E 2 1 = 0 := by
          rw [h10, h01, he11] at hb01'; linarith
        rcases mul_eq_zero.mp hprod with hz00 | hz21
        · exact hdep2 hz00 h10 h01 he11
        · exact hli.ne_zero 1 (by ext i; fin_cases i <;> simp [Matrix.col, h01, he11, hz21])
      · have hprod0 : E 0 0 * E 2 0 = 0 := by
          rw [h10] at hd0; linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
        rcases mul_eq_zero.mp hprod0 with hz00 | hz20
        · have hprod : E 2 0 * E 0 1 = 0 := by
            rw [hz00, h10, h11] at hb01'; linarith
          rcases mul_eq_zero.mp hprod with hz20 | hz01
          · exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, hz00, h10, hz20])
          · exact hdep2 hz00 h10 hz01 h11
        · have hprod1 : E 0 0 * E 2 1 = 0 := by
            rw [hz20, h10, h11] at hb01'; linarith
          rcases mul_eq_zero.mp hprod1 with hz00 | hz21
          · exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, hz00, h10, hz20])
          · have hcomb : E 0 1 • E.col 0 - E 0 0 • E.col 1 = 0 := by
              ext i; fin_cases i <;> simp [Matrix.col, h10, h11, hz20, hz21]; ring
            have := Fintype.linearIndependent_iff.mp hli ![E 0 1, -E 0 0]
              (by simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using hcomb)
            have hz00' : E 0 0 = 0 := by simpa using this 1
            exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, hz00', h10, hz20])
  exact ⟨dr1CubicMatA_isSymm, dr1CubicMatB_isSymm, hirr, hD, hR1⟩

private lemma dr1Diag_satisfiesD {s : ℝ} (hs0 : s ≠ 0) :
    SatisfiesD dr1DiagMatA (dr1DiagMatB s) := by
  refine satisfiesD_of_witness fun w hw0 ↦ ?_
  by_cases hw2 : w 2 ≠ 0
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have hdet : Matrix.det (Matrix.of ![Matrix.mulVec dr1DiagMatA ![1, 1, 0],
        Matrix.mulVec (dr1DiagMatB s) ![1, 1, 0], w]) = -(1 / 2 : ℝ) * w 2 := by
      rw [dr1DiagMatA_def, dr1DiagMatB_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    rw [hdet]; exact mul_ne_zero (by norm_num) hw2
  · push Not at hw2
    by_cases hw1 : w 1 ≠ 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      have hdet : Matrix.det (Matrix.of ![Matrix.mulVec dr1DiagMatA ![0, 1, 1],
          Matrix.mulVec (dr1DiagMatB s) ![0, 1, 1], w]) = -(s / 2 : ℝ) * w 1 := by
        rw [dr1DiagMatA_def, dr1DiagMatB_def]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hw2, div_eq_mul_inv, mul_comm]
      rw [hdet]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hs0 (by norm_num))) hw1
    · push Not at hw1
      have hw0' : w 0 ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦ by fin_cases i <;> assumption)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      have hdet : Matrix.det (Matrix.of ![Matrix.mulVec dr1DiagMatA ![1, 0, 1],
          Matrix.mulVec (dr1DiagMatB s) ![1, 0, 1], w]) = (s / 2 : ℝ) * w 0 := by
        rw [dr1DiagMatA_def, dr1DiagMatB_def]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hw1, hw2, div_eq_mul_inv, mul_comm]
      rw [hdet]; exact mul_ne_zero (div_ne_zero hs0 (by norm_num)) hw0'

private lemma dr1Diag_satisfiesR1 {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hs0 : s ≠ 0) :
    SatisfiesR 1 dr1DiagMatA (dr1DiagMatB s) := by
  rw [satisfiesR_iff_matrix]
  let E₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
  have hE₀ : LinearIndependent ℝ E₀.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [E₀, Matrix.col] using congrFun hc 1
    · simpa [E₀, Matrix.col] using congrFun hc 2
  refine ⟨⟨E₀, hE₀, ⟨0, 1, ?_⟩, fun l₁ l₂ ↦ ?_⟩, fun E hli ↦ ?_⟩
  · have hmat : Matrix.transpose E₀ * ((0 : ℝ) • dr1DiagMatA + (1 : ℝ) • dr1DiagMatB s) * E₀ =
        Matrix.diagonal ![0, s] := by
      rw [dr1DiagMatA_def, dr1DiagMatB_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E₀, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hmat, Matrix.rank_diagonal, Fintype.card_subtype]
    have hflt : Finset.univ.filter (fun i : Fin 2 ↦ ![0, s] i ≠ 0) = {1} := by
      ext i; fin_cases i <;> simp [hs0]
    rw [hflt, Finset.card_singleton]
  · have hmat : Matrix.transpose E₀ * (l₁ • dr1DiagMatA + l₂ • dr1DiagMatB s) * E₀ =
        Matrix.diagonal ![0, l₂ * s] := by
      rw [dr1DiagMatA_def, dr1DiagMatB_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E₀, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hmat, Matrix.rank_diagonal, Fintype.card_subtype]
    have hsub : (Finset.univ.filter (fun i : Fin 2 ↦ ![0, l₂ * s] i ≠ 0)) ⊆
        ({1} : Finset (Fin 2)) := by
      intro i hi; fin_cases i
      · simp at hi
      · simp
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_contra hnot
    push Not at hnot
    have hr0 (l₁ l₂ : ℝ) :
        (Matrix.transpose E * (l₁ • dr1DiagMatA + l₂ • dr1DiagMatB s) * E) = 0 := by
      have hlt : (Matrix.transpose E * (l₁ • dr1DiagMatA + l₂ • dr1DiagMatB s) * E).rank = 0 := by
        have := hnot l₁ l₂; omega
      by_contra hne
      have ⟨i, j, hij⟩ : ∃ i j,
          (Matrix.transpose E * (l₁ • dr1DiagMatA + l₂ • dr1DiagMatB s) * E) i j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
      let M := Matrix.transpose E * (l₁ • dr1DiagMatA + l₂ • dr1DiagMatB s) * E
      have hcol_ne : Matrix.mulVec M (Pi.single j 1) ≠ 0 := fun hz ↦ hij (by
        have := congrFun hz i
        simpa [M, Matrix.mulVec, dotProduct, Pi.single_apply] using this)
      have hmem : Matrix.mulVec M (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
        ⟨Pi.single j 1, rfl⟩
      have hrange : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hlt
      exact hcol_ne (by simpa [hrange] using hmem)
    have hA0 := hr0 1 0; have hB0 := hr0 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add] at hA0 hB0
    rw [dr1DiagMatA_def] at hA0
    rw [dr1DiagMatB_def] at hB0
    have hA00 := congrFun (congrFun hA0 0) 0
    have hA11 := congrFun (congrFun hA0 1) 1
    have hA01 := congrFun (congrFun hA0 0) 1
    have hB00 := congrFun (congrFun hB0 0) 0
    have hB11 := congrFun (congrFun hB0 1) 1
    have hB01 := congrFun (congrFun hB0 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at hA00 hA11 hA01 hB00 hB11 hB01
    ring_nf at hA00 hA11 hA01 hB00 hB11 hB01
    have ha0 : E 0 0 * E 1 0 = 0 := by linarith only [hA00]
    have ha1 : E 0 1 * E 1 1 = 0 := by linarith only [hA11]
    have hb0 : E 0 0 ^ 2 + s * E 2 0 ^ 2 = 0 := by linarith only [hB00]
    have hb1 : E 0 1 ^ 2 + s * E 2 1 ^ 2 = 0 := by linarith only [hB11]
    have ha01 : E 0 0 * E 1 1 + E 1 0 * E 0 1 = 0 := by linarith only [hA01]
    have hb01 : E 0 0 * E 0 1 + s * E 2 0 * E 2 1 = 0 := by linarith only [hB01]
    rcases mul_eq_zero.mp ha0 with h00 | h10 <;>
      rcases mul_eq_zero.mp ha1 with h01 | h11
    · have h20 : E 2 0 = 0 := by rcases hs with rfl | rfl <;> nlinarith only [hb0, h00]
      have h21 : E 2 1 = 0 := by rcases hs with rfl | rfl <;> nlinarith only [hb1, h01]
      have hcomb : E 1 1 • E.col 0 - E 1 0 • E.col 1 = 0 := by
        ext i; fin_cases i <;> simp [Matrix.col, h00, h01, h20, h21]; ring
      have := Fintype.linearIndependent_iff.mp hli ![E 1 1, -E 1 0]
        (by simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using hcomb)
      have hz0 : E 1 0 = 0 := by simpa using this 1
      exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, h00, hz0, h20])
    · have h20 : E 2 0 = 0 := by rcases hs with rfl | rfl <;> nlinarith only [hb0, h00]
      have hprod : E 1 0 * E 0 1 = 0 := by rw [h00, h11] at ha01; linarith only [ha01]
      rcases mul_eq_zero.mp hprod with hz10 | hz01
      · exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, h00, hz10, h20])
      · have h21 : E 2 1 = 0 := by rcases hs with rfl | rfl <;> nlinarith only [hb1, hz01]
        exact hli.ne_zero 1 (by ext i; fin_cases i <;> simp [Matrix.col, hz01, h11, h21])
    · have h21 : E 2 1 = 0 := by rcases hs with rfl | rfl <;> nlinarith only [hb1, h01]
      have hprod : E 0 0 * E 1 1 = 0 := by rw [h10, h01] at ha01; linarith only [ha01]
      rcases mul_eq_zero.mp hprod with hz00 | hz11
      · have h20 : E 2 0 = 0 := by rcases hs with rfl | rfl <;> nlinarith only [hb0, hz00]
        exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, hz00, h10, h20])
      · exact hli.ne_zero 1 (by ext i; fin_cases i <;> simp [Matrix.col, h01, hz11, h21])
    · rcases hs with rfl | rfl
      · have hb_prod : E 0 0 ^ 2 * E 2 1 ^ 2 = E 0 1 ^ 2 * E 2 0 ^ 2 := by
          have h1 : (-1 : ℝ) * E 2 0 ^ 2 = -E 0 0 ^ 2 := by linarith only [hb0]
          have h2 : (-1 : ℝ) * E 2 1 ^ 2 = -E 0 1 ^ 2 := by linarith only [hb1]
          calc E 0 0 ^ 2 * E 2 1 ^ 2 = -(-E 0 0 ^ 2) * E 2 1 ^ 2 := by ring
            _ = -((-1 : ℝ) * E 2 0 ^ 2) * E 2 1 ^ 2 := by rw [h1]
            _ = -((-1 : ℝ) * E 2 1 ^ 2) * E 2 0 ^ 2 := by ring
            _ = -(-E 0 1 ^ 2) * E 2 0 ^ 2 := by rw [h2]
            _ = E 0 1 ^ 2 * E 2 0 ^ 2 := by ring
        have hprod_eq : E 0 0 * E 0 1 = E 2 0 * E 2 1 := by linarith only [hb01]
        have h01sq : E 0 1 ^ 2 = E 2 1 ^ 2 := by linarith only [hb1]
        have hsq0 : (E 0 0 * E 2 1 - E 0 1 * E 2 0) ^ 2 = 0 := by
          calc (E 0 0 * E 2 1 - E 0 1 * E 2 0) ^ 2
              = E 0 0 ^ 2 * E 2 1 ^ 2 + E 0 1 ^ 2 * E 2 0 ^ 2 -
                  2 * (E 0 0 * E 0 1) * (E 2 0 * E 2 1) := by ring
            _ = E 2 1 ^ 2 * E 2 0 ^ 2 + E 2 1 ^ 2 * E 2 0 ^ 2 -
                  2 * (E 2 0 * E 2 1) * (E 2 0 * E 2 1) := by rw [hb_prod, h01sq, hprod_eq]
            _ = 0 := by ring
        have hzero_cross : E 0 0 * E 2 1 - E 0 1 * E 2 0 = 0 := sq_eq_zero_iff.mp hsq0
        have he_dep : E 2 1 • E.col 0 - E 2 0 • E.col 1 = 0 := by
          ext i; fin_cases i <;> simp [Matrix.col, h10, h11]
          all_goals linarith only [hzero_cross]
        have := Fintype.linearIndependent_iff.mp hli ![E 2 1, -E 2 0]
          (by simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using he_dep)
        have hz0 : E 2 0 = 0 := by simpa using this 1
        have h00' : E 0 0 = 0 := by nlinarith only [hb0, hz0]
        exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, h00', h10, hz0])
      · have h00' : E 0 0 = 0 := by nlinarith only [hb0]
        have hz0 : E 2 0 = 0 := by nlinarith only [hb0]
        exact hli.ne_zero 0 (by ext i; fin_cases i <;> simp [Matrix.col, h00', h10, hz0])

/-- Joint non-vacuity for the `(D) + (R₁)` diagonal normal forms `(dr1DiagMatA, dr1DiagMatB s)`
(`s ∈ {-1, 1}`): symmetric, irreducible, and satisfying `(D)` and `(R₁)`. -/
theorem nonvacuous_dr1Diag {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    dr1DiagMatA.IsSymm ∧ (dr1DiagMatB s).IsSymm ∧
      IsIrreducibleQuadPair dr1DiagMatA (dr1DiagMatB s) ∧
      SatisfiesD dr1DiagMatA (dr1DiagMatB s) ∧
      SatisfiesR 1 dr1DiagMatA (dr1DiagMatB s) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hirr : IsIrreducibleQuadPair dr1DiagMatA (dr1DiagMatB s) := by
    refine (isIrreducibleQuadPair_def _ _).mpr ⟨?_, fun x hAx hBx ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg
      have hg0 : g 0 • dr1DiagMatA + g 1 • dr1DiagMatB s = 0 := by
        simpa [Fin.sum_univ_two] using hg
      rw [dr1DiagMatA_def, dr1DiagMatB_def] at hg0
      have hc0 : (1 / 2 : ℝ) * g 0 = 0 := by simpa using congrFun (congrFun hg0 0) 1
      have hc1 : g 1 = 0 := by simpa using congrFun (congrFun hg0 0) 0
      intro i; fin_cases i <;> dsimp <;> linarith
    · rw [dr1DiagMatA_def] at hAx; rw [dr1DiagMatB_def] at hBx
      have hx0 : x 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 0
      have hx1 : (1 / 2 : ℝ) * x 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hAx 0
      have hx2 : s * x 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBx 2
      ext i; fin_cases i
      · exact hx0
      · dsimp; linarith
      · exact (mul_eq_zero.mp hx2).resolve_left hs0
  exact ⟨dr1DiagMatA_isSymm, dr1DiagMatB_isSymm s, hirr,
    dr1Diag_satisfiesD hs0, dr1Diag_satisfiesR1 hs hs0⟩

private lemma satisfiesCM_of_lower_annulus {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hlow : ∀ (γ : ℝ), 0 < γ → γ < 2 / 3 →
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1},
        (ENNReal.ofReal |(y 0 • A + y 1 • B).det|) ^ (-γ) < ⊤) :
    SatisfiesCM A B :=
  (satisfiesCM_iff_annulus A B).mpr hlow

private lemma lintegral_Ioo_pos_rpow_neg_lt_top (R : ℝ) (hR : 0 < R) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    ∫⁻ x in Set.Ioo (0 : ℝ) R, (ENNReal.ofReal |x|) ^ (-γ) < ⊤ := by
  classical
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (R * (2 : ℝ)⁻¹ ^ (n + 1)) (R * (2 : ℝ)⁻¹ ^ n)
  have hcov : Set.Ioo (0 : ℝ) R ⊆ ⋃ n : ℕ, I n := by
    intro x hx
    have hxR0 : 0 < x / R := div_pos hx.1 hR
    have hxR1 : x / R < 1 := (div_lt_one hR).mpr hx.2
    have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k ≤ x / R := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht (x / R) hxR0
      have hk0 := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk0
      exact ⟨k, hk0.le⟩
    let k := Nat.find hex
    have hk_le : (2 : ℝ)⁻¹ ^ k ≤ x / R := Nat.find_spec hex
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0, pow_zero] at hk_le; linarith
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    rw [hn_eq] at hk_le
    have hn_gt : x / R < (2 : ℝ)⁻¹ ^ n :=
      lt_of_not_ge (Nat.find_min hex (by omega : n < k))
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · have := (mul_le_mul_iff_of_pos_left hR).mpr hk_le
      rwa [mul_div_cancel₀ _ hR.ne'] at this
    · have := (mul_lt_mul_iff_of_pos_left hR).mpr hn_gt
      rw [mul_div_cancel₀ _ hR.ne'] at this
      exact this.le
  let c₀ : ℝ≥0∞ := (ENNReal.ofReal (R * (2 : ℝ)⁻¹)) ^ (1 - γ)
  let r : ℝ≥0∞ := (ENNReal.ofReal (2 : ℝ)⁻¹) ^ (1 - γ)
  have hIn (n : ℕ) : ∫⁻ x in I n, (ENNReal.ofReal |x|) ^ (-γ) ≤ c₀ * r ^ n := by
    have hlow_pos : 0 < R * (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have hle : ∫⁻ x in I n, (ENNReal.ofReal |x|) ^ (-γ) ≤
        (ENNReal.ofReal (R * (2 : ℝ)⁻¹ ^ (n + 1))) ^ (-γ) * volume (I n) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hlow_pos hx.1
      rw [abs_of_pos hx_pos, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.1) hγ0.le)
    have hvol : volume (I n) = ENNReal.ofReal (R * (2 : ℝ)⁻¹ ^ (n + 1)) := by
      rw [Real.volume_Icc]
      congr 1; rw [pow_succ]; ring
    rw [hvol] at hle
    refine hle.trans_eq ?_
    set a : ℝ≥0∞ := ENNReal.ofReal (R * (2 : ℝ)⁻¹ ^ (n + 1))
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hlow_pos).ne'
    have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpow : a ^ (-γ) * a = a ^ (1 - γ) := by
      conv_lhs => rhs; rw [← ENNReal.rpow_one a]
      rw [← ENNReal.rpow_add _ _ ha0 hat]
      congr 1; ring
    rw [hpow]
    have ha_split : a = ENNReal.ofReal (R * (2 : ℝ)⁻¹) * (ENNReal.ofReal (2 : ℝ)⁻¹) ^ n := by
      dsimp only [a]
      rw [pow_succ', ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
    rw [ha_split, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1 - γ),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (n : ℝ), ENNReal.rpow_mul,
      ENNReal.rpow_natCast]
  have hr_lt : r < 1 := by
    dsimp only [r]
    have h12 : ENNReal.ofReal (2 : ℝ)⁻¹ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
    simpa [ENNReal.one_rpow] using (ENNReal.rpow_lt_rpow_iff (by linarith : 0 < 1 - γ)).mpr h12
  have hc₀_lt : c₀ < ⊤ :=
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top).lt_top
  calc ∫⁻ x in Set.Ioo (0 : ℝ) R, (ENNReal.ofReal |x|) ^ (-γ)
      ≤ ∫⁻ x in ⋃ n : ℕ, I n, (ENNReal.ofReal |x|) ^ (-γ) := lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ x in I n, (ENNReal.ofReal |x|) ^ (-γ) := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, c₀ * r ^ n := tsum_le_tsum hIn
    _ = c₀ * ∑' n : ℕ, r ^ n := ENNReal.tsum_mul_left
    _ = c₀ * (1 - r)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top hc₀_lt (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt))

private lemma lintegral_Ioo_rpow_neg_lt_top (R : ℝ) (hR : 0 < R) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    ∫⁻ x in Set.Ioo (-R) R, (ENNReal.ofReal |x|) ^ (-γ) < ⊤ := by
  have hpos := lintegral_Ioo_pos_rpow_neg_lt_top R hR hγ0 hγ1
  have hneg : ∫⁻ x in Set.Ioo (-R) 0, (ENNReal.ofReal |x|) ^ (-γ) < ⊤ := by
    have hpre : Set.Ioo (-R) 0 = Neg.neg ⁻¹' Set.Ioo 0 R := by
      ext x; simp
    rw [hpre]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ ↦ (ENNReal.ofReal |t|) ^ (-γ))
      (Set.Ioo 0 R)
    change ∫⁻ a in Neg.neg ⁻¹' Set.Ioo 0 R, (ENNReal.ofReal |(-a)|) ^ (-γ) = _ at hmp
    simp only [abs_neg] at hmp
    exact hmp.trans_lt hpos
  have hsub : Set.Ioo (-R) R ⊆ (Set.Ioo (-R) 0 ∪ ({0} : Set ℝ)) ∪ Set.Ioo 0 R := by
    intro x hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hx.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, hx.2⟩
  have hzero : ∫⁻ x in ({0} : Set ℝ), (ENNReal.ofReal |x|) ^ (-γ) = 0 :=
    setLIntegral_measure_zero _ _ (by simp)
  calc ∫⁻ x in Set.Ioo (-R) R, (ENNReal.ofReal |x|) ^ (-γ)
      ≤ ∫⁻ x in (Set.Ioo (-R) 0 ∪ ({0} : Set ℝ)) ∪ Set.Ioo 0 R,
          (ENNReal.ofReal |x|) ^ (-γ) := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Set.Ioo (-R) 0, (ENNReal.ofReal |x|) ^ (-γ)) +
          (∫⁻ x in ({0} : Set ℝ), (ENNReal.ofReal |x|) ^ (-γ)) +
          ∫⁻ x in Set.Ioo 0 R, (ENNReal.ofReal |x|) ^ (-γ) :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ = (∫⁻ x in Set.Ioo (-R) 0, (ENNReal.ofReal |x|) ^ (-γ)) +
          ∫⁻ x in Set.Ioo 0 R, (ENNReal.ofReal |x|) ^ (-γ) := by rw [hzero, add_zero]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hneg, hpos⟩

private lemma lintegral_Ioo_abs_add_le_Ioo_two (c : ℝ) (hc : |c| ≤ 1) (γ : ℝ) :
    ∫⁻ x in Set.Ioo (-(1 : ℝ)) 1, (ENNReal.ofReal |x + c|) ^ (-γ) ≤
      ∫⁻ t in Set.Ioo (-(2 : ℝ)) 2, (ENNReal.ofReal |t|) ^ (-γ) := by
  have hsub : Set.Ioo (-(1 : ℝ)) 1 ⊆
      MeasurableEquiv.addRight c ⁻¹' Set.Ioo (-(2 : ℝ)) 2 := by
    intro x hx
    obtain ⟨hc1, hc2⟩ := abs_le.mp hc
    simp only [Set.mem_preimage, MeasurableEquiv.coe_addRight, Set.mem_Ioo]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc ∫⁻ x in Set.Ioo (-(1 : ℝ)) 1, (ENNReal.ofReal |x + c|) ^ (-γ)
      ≤ ∫⁻ x in MeasurableEquiv.addRight c ⁻¹' Set.Ioo (-(2 : ℝ)) 2,
          (ENNReal.ofReal |MeasurableEquiv.addRight c x|) ^ (-γ) := by
        simpa only [MeasurableEquiv.coe_addRight] using lintegral_mono_set hsub
    _ = ∫⁻ t in Set.Ioo (-(2 : ℝ)) 2, (ENNReal.ofReal |t|) ^ (-γ) :=
        (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.addRight c).measurableEmbedding
          (fun t : ℝ ↦ (ENNReal.ofReal |t|) ^ (-γ)) (Set.Ioo (-(2 : ℝ)) 2)

private lemma lintegral_prod_Ioo_abs_add_mul_rpow_neg_lt_top (c : ℝ) (hc : |c| ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∫⁻ p in Set.Ioo (-(1 : ℝ)) 1 ×ˢ Set.Ioo (-(1 : ℝ)) 1,
      (ENNReal.ofReal |p.1 + c * p.2|) ^ (-γ) < ⊤ := by
  let I1 : Set ℝ := Set.Ioo (-(1 : ℝ)) 1
  let M : ℝ≥0∞ := ∫⁻ t in Set.Ioo (-(2 : ℝ)) 2, (ENNReal.ofReal |t|) ^ (-γ)
  have hM : M < ⊤ := lintegral_Ioo_rpow_neg_lt_top 2 (by norm_num) hγ0 hγ1
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ (ENNReal.ofReal |q.2 + c * q.1|) ^ (-γ)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_abs.comp
        (continuous_snd.add (continuous_const.mul continuous_fst))).measurable)).pow_const _
  have hswap : ∫⁻ p in I1 ×ˢ I1, (ENNReal.ofReal |p.1 + c * p.2|) ^ (-γ) =
      ∫⁻ q in I1 ×ˢ I1, (ENNReal.ofReal |q.2 + c * q.1|) ^ (-γ) := by
    have hpre : I1 ×ˢ I1 = Prod.swap ⁻¹' (I1 ×ˢ I1) := by
      ext ⟨x, y⟩; simp
    conv_lhs => rw [hpre]
    rw [Measure.volume_eq_prod]
    have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setLIntegral_comp_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (fun q : ℝ × ℝ ↦ (ENNReal.ofReal |q.2 + c * q.1|) ^ (-γ)) (I1 ×ˢ I1)
    change ∫⁻ a in Prod.swap ⁻¹' (I1 ×ˢ I1),
      (ENNReal.ofReal |a.swap.2 + c * a.swap.1|) ^ (-γ) ∂volume.prod volume = _ at hmp
    simpa only [Prod.fst_swap, Prod.snd_swap] using hmp
  rw [hswap, Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ z ∈ I1,
      ∫⁻ x in I1, (ENNReal.ofReal |x + c * z|) ^ (-γ) ≤ M := by
    intro z hz
    have hcz : |c * z| ≤ 1 := by
      rw [abs_mul]
      have hz1 : |z| ≤ 1 := (abs_lt.mpr hz).le
      nlinarith [abs_nonneg c, abs_nonneg z]
    exact lintegral_Ioo_abs_add_le_Ioo_two (c * z) hcz γ
  calc ∫⁻ z in I1, ∫⁻ x in I1, (ENNReal.ofReal |x + c * z|) ^ (-γ)
      ≤ ∫⁻ _z in I1, M := setLIntegral_mono' measurableSet_Ioo hinner
    _ = M * volume I1 := setLIntegral_const I1 M
    _ < ⊤ := ENNReal.mul_lt_top hM (by simp [I1, Real.volume_Ioo])

private lemma lintegral_prod_Ioo_snd_rpow_neg_lt_top {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∫⁻ p in Set.Ioo (-(1 : ℝ)) 1 ×ˢ Set.Ioo (-(1 : ℝ)) 1,
      (ENNReal.ofReal |p.2|) ^ (-γ) < ⊤ := by
  let I1 : Set ℝ := Set.Ioo (-(1 : ℝ)) 1
  have h1 : ∫⁻ p in I1 ×ˢ I1, (ENNReal.ofReal |p.1|) ^ (-γ) < ⊤ := by
    simpa using lintegral_prod_Ioo_abs_add_mul_rpow_neg_lt_top 0 (by norm_num) hγ0 hγ1
  have hpre : I1 ×ˢ I1 = Prod.swap ⁻¹' (I1 ×ˢ I1) := by
    ext ⟨x, y⟩; simp
  rw [hpre, Measure.volume_eq_prod]
  have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setLIntegral_comp_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × ℝ ↦ (ENNReal.ofReal |q.1|) ^ (-γ)) (I1 ×ˢ I1)
  change ∫⁻ a in Prod.swap ⁻¹' (I1 ×ˢ I1),
    (ENNReal.ofReal |a.swap.1|) ^ (-γ) ∂volume.prod volume = _ at hmp
  simpa only [Prod.fst_swap] using hmp.trans_lt h1

private lemma lintegral_annulus_rpow_neg_le_of_mul_le
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (g : ℝ × ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) {γ : ℝ} (hγ0 : 0 < γ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1})
    (hbound : ∀ y ∈ S, κ * |g (y 0, y 1)| ≤ |f y|)
    (hg_fin : ∫⁻ p in Set.Ioo (-(1 : ℝ)) 1 ×ˢ Set.Ioo (-(1 : ℝ)) 1,
      (ENNReal.ofReal |g p|) ^ (-γ) < ⊤) :
    ∫⁻ y in S, (ENNReal.ofReal |f y|) ^ (-γ) < ⊤ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  let Q : Set (ℝ × ℝ) := Set.Ioo (-(1 : ℝ)) 1 ×ˢ Set.Ioo (-(1 : ℝ)) 1
  have hSQ : S ⊆ e ⁻¹' Q := by
    intro y hy
    obtain ⟨_, h2⟩ := hS_sub hy
    have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 + |y 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hlt1 : |y 0| ^ 2 + |y 1| ^ 2 < 1 := by
      have : ‖y‖ ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y]) h2
      linarith
    have hy0 : |y 0| < 1 := by nlinarith [abs_nonneg (y 0), sq_nonneg |y 1|]
    have hy1 : |y 1| < 1 := by nlinarith [abs_nonneg (y 1), sq_nonneg |y 0|]
    exact ⟨abs_lt.mp hy0, abs_lt.mp hy1⟩
  let C : ℝ≥0∞ := (ENNReal.ofReal κ) ^ (-γ)
  have hC0 : C ≠ 0 := by
    dsimp only [C]
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_zero.mpr
      (ENNReal.rpow_ne_top_of_nonneg hγ0.le ENNReal.ofReal_ne_top)
  have hC : C < ⊤ := by
    dsimp only [C]
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_lt_top.mpr
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hκ) ENNReal.ofReal_ne_top)
  have he_eq (y : EuclideanSpace ℝ (Fin 2)) : e y = (y 0, y 1) := by
    ext <;> simp [e]
  have hmono : ∫⁻ y in S, (ENNReal.ofReal |f y|) ^ (-γ) ≤
      ∫⁻ y in e ⁻¹' Q, C * (ENNReal.ofReal |g (e y)|) ^ (-γ) := by
    refine (setLIntegral_mono' hS_meas fun y hy ↦ ?_).trans (lintegral_mono_set hSQ)
    rw [he_eq]
    by_cases hg0 : g (y 0, y 1) = 0
    · simp [hg0, ENNReal.zero_rpow_of_neg (by linarith : -γ < 0), ENNReal.mul_top hC0]
    · have hle1 : (ENNReal.ofReal |f y|) ^ (-γ) ≤
          (ENNReal.ofReal (κ * |g (y 0, y 1)|)) ^ (-γ) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound y hy)) hγ0.le)
      refine hle1.trans_eq ?_
      rw [ENNReal.ofReal_mul hκ.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  have hpull : ∫⁻ y in e ⁻¹' Q, C * (ENNReal.ofReal |g (e y)|) ^ (-γ) =
      C * ∫⁻ p in Q, (ENNReal.ofReal |g p|) ^ (-γ) := by
    have hmp := he.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ C * (ENNReal.ofReal |g p|) ^ (-γ)) Q
    exact hmp.trans (lintegral_const_mul' C _ hC.ne)
  calc ∫⁻ y in S, (ENNReal.ofReal |f y|) ^ (-γ)
      ≤ ∫⁻ y in e ⁻¹' Q, C * (ENNReal.ofReal |g (e y)|) ^ (-γ) := hmono
    _ = C * ∫⁻ p in Q, (ENNReal.ofReal |g p|) ^ (-γ) := hpull
    _ < ⊤ := ENNReal.mul_lt_top hC hg_fin

/-- Joint non-vacuity for the symmetric `(CM)` diagonal normal forms
`(cmDiagMatA s₁, cmDiagMatB s₂)` (`s₁, s₂ ∈ {-1, 1}`): symmetric and satisfying `(CM)`. -/
theorem nonvacuous_cmDiag {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ))
    (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ)) :
    (cmDiagMatA s₁).IsSymm ∧ (cmDiagMatB s₂).IsSymm ∧
      SatisfiesCM (cmDiagMatA s₁) (cmDiagMatB s₂) := by
  refine ⟨cmDiagMatA_isSymm s₁, cmDiagMatB_isSymm s₂,
    satisfiesCM_of_lower_annulus fun γ hγ0 hγ1 ↦ ?_⟩
  have hγ1' : γ < 1 := by linarith
  have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1}
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    A ∩ {y | 1 / 12 ≤ |y 1| ∧ 1 / 12 ≤ |y 0 + s₂ * y 1|}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    A ∩ {y | 1 / 12 ≤ |y 0| ∧ 1 / 12 ≤ |y 0 + s₂ * y 1|}
  let S₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
    A ∩ {y | 1 / 12 ≤ |y 0| ∧ 1 / 12 ≤ |y 1|}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hS₁_meas : MeasurableSet S₁ := hA_meas.inter
    ((isClosed_le continuous_const
        (continuous_abs.comp (EuclideanSpace.proj 1).continuous)).measurableSet.inter
      (isClosed_le continuous_const (continuous_abs.comp
        ((EuclideanSpace.proj 0).continuous.add
          (continuous_const.mul (EuclideanSpace.proj 1).continuous)))).measurableSet)
  have hS₂_meas : MeasurableSet S₂ := hA_meas.inter
    ((isClosed_le continuous_const
        (continuous_abs.comp (EuclideanSpace.proj 0).continuous)).measurableSet.inter
      (isClosed_le continuous_const (continuous_abs.comp
        ((EuclideanSpace.proj 0).continuous.add
          (continuous_const.mul (EuclideanSpace.proj 1).continuous)))).measurableSet)
  have hS₃_meas : MeasurableSet S₃ := hA_meas.inter
    ((isClosed_le continuous_const
        (continuous_abs.comp (EuclideanSpace.proj 0).continuous)).measurableSet.inter
      (isClosed_le continuous_const
        (continuous_abs.comp (EuclideanSpace.proj 1).continuous)).measurableSet)
  have hcov : A ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    intro y hy
    have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 + |y 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hnorm_gt : (1 / 4 : ℝ) < |y 0| ^ 2 + |y 1| ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 < ‖y‖ ^ 2 := sq_lt_sq' (by linarith [hy.1]) hy.1
      linarith
    by_cases h0 : 1 / 12 ≤ |y 0|
    · by_cases h1 : 1 / 12 ≤ |y 1|
      · exact Or.inr ⟨hy, h0, h1⟩
      · push Not at h1
        have h01 : 1 / 12 ≤ |y 0 + s₂ * y 1| := by
          by_contra hlt; push Not at hlt
          have htri : |y 0| ≤ |y 0 + s₂ * y 1| + |y 1| := by
            have h1' : |s₂ * y 1| = |y 1| := by rw [abs_mul, hs₂_abs, one_mul]
            have := abs_add_le (y 0 + s₂ * y 1) (-(s₂ * y 1))
            simpa [abs_neg, h1'] using this
          nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
        exact Or.inl (Or.inr ⟨hy, h0, h01⟩)
    · push Not at h0
      have h1 : 1 / 12 ≤ |y 1| := by
        by_contra hlt; push Not at hlt
        nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      have h01 : 1 / 12 ≤ |y 0 + s₂ * y 1| := by
        by_contra hlt; push Not at hlt
        have htri : |y 1| ≤ |y 0 + s₂ * y 1| + |y 0| := by
          have h1' : |s₂ * y 1| = |y 1| := by rw [abs_mul, hs₂_abs, one_mul]
          have := abs_add_le (y 0 + s₂ * y 1) (-y 0)
          simpa [abs_neg, h1'] using this
        nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      exact Or.inl (Or.inl ⟨hy, h1, h01⟩)
  have hdet (y : EuclideanSpace ℝ (Fin 2)) :
      |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det| =
        |y 0| * |y 1| * |y 0 + s₂ * y 1| := by
    have hd : (y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det =
        s₁ * y 0 * y 1 * (y 0 + s₂ * y 1) := by
      rw [cmDiagMatA_def, cmDiagMatB_def]
      simp [Matrix.det_fin_three]; ring
    rw [hd, abs_mul, abs_mul, abs_mul, hs₁_abs, one_mul]
  have h1_fin :
      ∫⁻ y in S₁,
        (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ) < ⊤ := by
    refine lintegral_annulus_rpow_neg_le_of_mul_le (fun p : ℝ × ℝ ↦ p.1) (κ := 1 / 144)
      (by norm_num) hγ0 hS₁_meas (fun _ hy ↦ hy.1) (fun y hy ↦ ?_) ?_
    · rw [hdet]
      have h1 : (1 / 144 : ℝ) ≤ |y 1| * |y 0 + s₂ * y 1| := by nlinarith [hy.2.1, hy.2.2]
      calc (1 / 144 : ℝ) * |y 0| ≤ |y 1| * |y 0 + s₂ * y 1| * |y 0| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |y 0| * |y 1| * |y 0 + s₂ * y 1| := by ring
    · simpa using lintegral_prod_Ioo_abs_add_mul_rpow_neg_lt_top 0 (by norm_num) hγ0 hγ1'
  have h2_fin :
      ∫⁻ y in S₂,
        (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ) < ⊤ := by
    refine lintegral_annulus_rpow_neg_le_of_mul_le (fun p : ℝ × ℝ ↦ p.2) (κ := 1 / 144)
      (by norm_num) hγ0 hS₂_meas (fun _ hy ↦ hy.1) (fun y hy ↦ ?_)
      (lintegral_prod_Ioo_snd_rpow_neg_lt_top hγ0 hγ1')
    rw [hdet]
    have h1 : (1 / 144 : ℝ) ≤ |y 0| * |y 0 + s₂ * y 1| := by nlinarith [hy.2.1, hy.2.2]
    calc (1 / 144 : ℝ) * |y 1| ≤ |y 0| * |y 0 + s₂ * y 1| * |y 1| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |y 0| * |y 1| * |y 0 + s₂ * y 1| := by ring
  have h3_fin :
      ∫⁻ y in S₃,
        (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ) < ⊤ := by
    refine lintegral_annulus_rpow_neg_le_of_mul_le (fun p : ℝ × ℝ ↦ p.1 + s₂ * p.2) (κ := 1 / 144)
      (by norm_num) hγ0 hS₃_meas (fun _ hy ↦ hy.1) (fun y hy ↦ ?_) ?_
    · rw [hdet]
      have h1 : (1 / 144 : ℝ) ≤ |y 0| * |y 1| := by nlinarith [hy.2.1, hy.2.2]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    · exact lintegral_prod_Ioo_abs_add_mul_rpow_neg_lt_top s₂ (by rw [hs₂_abs]) hγ0 hγ1'
  calc ∫⁻ y in A, (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ)
      ≤ ∫⁻ y in (S₁ ∪ S₂) ∪ S₃,
          (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ) :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ y in S₁,
            (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ)) +
          (∫⁻ y in S₂,
            (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ)) +
          ∫⁻ y in S₃,
            (ENNReal.ofReal |(y 0 • cmDiagMatA s₁ + y 1 • cmDiagMatB s₂).det|) ^ (-γ) :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1_fin, h2_fin⟩, h3_fin⟩

/-- Joint non-vacuity for the symmetric `(CM)` cross normal form `(cmCrossMatA, cmCrossMatB)`:
symmetric and satisfying `(CM)`. -/
theorem nonvacuous_cmCross :
    cmCrossMatA.IsSymm ∧ cmCrossMatB.IsSymm ∧ SatisfiesCM cmCrossMatA cmCrossMatB := by
  refine ⟨cmCrossMatA_isSymm, cmCrossMatB_isSymm, satisfiesCM_of_lower_annulus fun γ hγ0 hγ1 ↦ ?_⟩
  have hγ1' : γ < 1 := by linarith
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  refine lintegral_annulus_rpow_neg_le_of_mul_le (fun p : ℝ × ℝ ↦ p.2) (κ := 1 / 16)
    (by norm_num) hγ0 hA_meas (fun _ hy ↦ hy) (fun y hy ↦ ?_)
    (lintegral_prod_Ioo_snd_rpow_neg_lt_top hγ0 hγ1')
  have hd : (y 0 • cmCrossMatA + y 1 • cmCrossMatB).det =
      -y 1 * (y 1 ^ 2 + (y 0 / 2) ^ 2) := by
    rw [cmCrossMatA_def, cmCrossMatB_def]
    simp [Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hd, abs_mul, abs_neg]
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_gt : (1 / 4 : ℝ) < y 0 ^ 2 + y 1 ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 < ‖y‖ ^ 2 := sq_lt_sq' (by linarith [hy.1]) hy.1
    linarith
  have hquad : 1 / 16 ≤ y 1 ^ 2 + (y 0 / 2) ^ 2 := by nlinarith
  rw [abs_of_nonneg (by positivity : 0 ≤ y 1 ^ 2 + (y 0 / 2) ^ 2)]
  nlinarith [abs_nonneg (y 1)]

end NonVacuityAndErrataExamples

end

end Papers.arxiv_2607_16113
