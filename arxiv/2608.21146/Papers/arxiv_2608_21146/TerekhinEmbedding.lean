module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_21146.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# $L^p(0, P)$ Moduli of Continuity and Terekhin's Embedding

This module develops the $L^p(0, P)$ integral norm and modulus of continuity $\omega(f; \delta)_p$
for $P$-periodic functions, and proves Terekhin's Besov-to-Wiener $p$-variation embedding `(4.1)`
(`p > 1`) via Steklov averages on dyadic scales, under standard Lean axioms.

## Main declarations

- `eLpNormOn`, `lpNormOn`, `eLpModulus`, `lpModulus`: extended and real $L^p(0, P)$ seminorms and
  integral moduli of continuity $\omega(f; \delta)_p$, with interval-integral agreement, periodicity
  invariance, monotonicity, triangle inequality, and the half-period identity
  $\omega(f; P)_p = \omega(f; P/2)_p$.
- `steklovAvg`, `steklovAvg_def`, `terekhinConst`, `terekhinConst_def`, `terekhinConst_pos`:
  Steklov average $S_\delta f$ and the explicit $p$-dependent constant in Terekhin's theorem.
- `ePVariationOn_le_terekhin_lintegral`, `hasFinitePVariationOn_of_terekhin_integrableOn`,
  `pVariationSeminorm_le_terekhin_integral`, `exists_pVariationSeminorm_le_terekhin`:
  Terekhin's theorem `(4.1)`.

## Source correspondence

Corresponds to `main__6_.tex`, Section 4:
- $L^p(0, P)$ norm and modulus $\omega(f; \delta)_p$: `eLpNormOn`, `lpNormOn`, `eLpModulus`,
  `lpModulus`.
- Terekhin's theorem `(4.1)`: `ePVariationOn_le_terekhin_lintegral`,
  `hasFinitePVariationOn_of_terekhin_integrableOn`, `pVariationSeminorm_le_terekhin_integral`,
  `exists_pVariationSeminorm_le_terekhin`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_21146

/-! ### $L^p(0, P)$ norm and modulus of continuity -/

section LpModulus

section Defs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended $L^p(0, P)$ norm of `f : ℝ → E`, defined via `MeasureTheory.eLpNorm` on
`volume.restrict (Set.Ioc 0 P)`. -/
@[expose] noncomputable def eLpNormOn (p : ℝ) (f : ℝ → E) (P : ℝ) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P))

/-- Explicit unfolding of `eLpNormOn`. -/
theorem eLpNormOn_def (p : ℝ) (f : ℝ → E) (P : ℝ) :
    eLpNormOn p f P =
      MeasureTheory.eLpNorm f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P)) :=
  rfl

/-- Real $L^p(0, P)$ norm `(eLpNormOn p f P).toReal`. -/
@[expose] noncomputable def lpNormOn (p : ℝ) (f : ℝ → E) (P : ℝ) : ℝ :=
  (eLpNormOn p f P).toReal

/-- Explicit unfolding of `lpNormOn`. -/
theorem lpNormOn_def (p : ℝ) (f : ℝ → E) (P : ℝ) :
    lpNormOn p f P = (eLpNormOn p f P).toReal := rfl

/-- `lpNormOn` is always nonnegative. -/
theorem lpNormOn_nonneg (p : ℝ) (f : ℝ → E) (P : ℝ) : 0 ≤ lpNormOn p f P :=
  ENNReal.toReal_nonneg

/-- Extended $L^p(0, P)$ modulus of continuity `⨆ h ∈ Set.Ioc 0 δ, ‖f(· + h) - f‖_{L^p(0, P)}`. -/
@[expose] noncomputable def eLpModulus (p : ℝ) (f : ℝ → E) (P δ : ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : h ∈ Set.Ioc 0 δ), eLpNormOn p (fun x ↦ f (x + h) - f x) P

/-- Explicit unfolding of `eLpModulus`. -/
theorem eLpModulus_def (p : ℝ) (f : ℝ → E) (P δ : ℝ) :
    eLpModulus p f P δ =
      ⨆ (h : ℝ) (_ : h ∈ Set.Ioc 0 δ), eLpNormOn p (fun x ↦ f (x + h) - f x) P := rfl

/-- Real $L^p(0, P)$ modulus of continuity `(eLpModulus p f P δ).toReal`. -/
@[expose] noncomputable def lpModulus (p : ℝ) (f : ℝ → E) (P δ : ℝ) : ℝ :=
  (eLpModulus p f P δ).toReal

/-- Explicit unfolding of `lpModulus`. -/
theorem lpModulus_def (p : ℝ) (f : ℝ → E) (P δ : ℝ) :
    lpModulus p f P δ = (eLpModulus p f P δ).toReal := rfl

/-- `lpModulus` is always nonnegative. -/
theorem lpModulus_nonneg (p : ℝ) (f : ℝ → E) (P δ : ℝ) : 0 ≤ lpModulus p f P δ :=
  ENNReal.toReal_nonneg

/-- Monotonicity of `eLpModulus` in the step parameter `δ`. -/
theorem eLpModulus_mono (p : ℝ) (f : ℝ → E) (P : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    eLpModulus p f P δ₁ ≤ eLpModulus p f P δ₂ := by
  rw [eLpModulus_def, eLpModulus_def]
  exact iSup₂_le fun h hh ↦ le_iSup₂ (f := fun h (_ : h ∈ Set.Ioc 0 δ₂) ↦
    eLpNormOn p (fun x ↦ f (x + h) - f x) P) h ⟨hh.1, hh.2.trans hδ⟩

/-- Monotonicity of `eLpModulus p f P` as a function of `δ`. -/
theorem monotone_eLpModulus (p : ℝ) (f : ℝ → E) (P : ℝ) : Monotone (eLpModulus p f P) :=
  fun _ _ h ↦ eLpModulus_mono p f P h

/-- Elementary bound `eLpNormOn p (f(· + h) - f) P ≤ eLpModulus p f P δ` for `h ∈ Set.Ioc 0 δ`. -/
theorem eLpNormOn_sub_le_eLpModulus {p : ℝ} {f : ℝ → E} {P δ h : ℝ} (hh : h ∈ Set.Ioc 0 δ) :
    eLpNormOn p (fun x ↦ f (x + h) - f x) P ≤ eLpModulus p f P δ :=
  le_iSup₂ (f := fun h (_ : h ∈ Set.Ioc 0 δ) ↦
    eLpNormOn p (fun x ↦ f (x + h) - f x) P) h hh

end Defs

section NormAndPeriodicity

variable {E : Type*} [NormedAddCommGroup E]

/-- Any function continuous on `[0, P]` belongs to `L^p` on `(0, P]` (`0 ≤ P`). -/
theorem continuousOn_memLp_Ioc {f : ℝ → E} {p P : ℝ} (hf : ContinuousOn f (Set.Icc 0 P))
    (_hP : 0 ≤ P) :
    MemLp f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc 0 P)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc 0 P)) :=
    (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  exact MemLp.of_bound hmeas C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hC x (Set.Ioc_subset_Icc_self hx))

/-- Any continuous function `f : ℝ → E` belongs to `L^p` on `(0, P]`. -/
theorem continuous_memLp_Ioc {f : ℝ → E} (hf : Continuous f) (p : ℝ) {P : ℝ} :
    MemLp f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P)) := by
  rcases le_total 0 P with hP | hP
  · exact continuousOn_memLp_Ioc hf.continuousOn hP
  · rw [Set.Ioc_eq_empty (not_lt.mpr hP), Measure.restrict_empty]
    simp [MemLp]

/-- For `MemLp f (ofReal p) (volume.restrict (Ioc 0 P))` (`0 ≤ P`, `0 < p`), `eLpNormOn` equals
`ENNReal.ofReal ((∫ x in 0..P, ‖f x‖ ^ p) ^ (1 / p))`. -/
theorem eLpNormOn_eq_ofReal_integral_rpow {f : ℝ → E} {p P : ℝ} (hp : 0 < p) (hP : 0 ≤ P)
    (hf : MemLp f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P))) :
    eLpNormOn p f P = ENNReal.ofReal ((∫ x in (0 : ℝ)..P, ‖f x‖ ^ p) ^ (1 / p)) := by
  have hp1 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNormOn_def, hf.eLpNorm_eq_integral_rpow_norm hp1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← one_div, intervalIntegral.integral_of_le hP]

/-- Real $L^p(0, P)$ norm agreement with `(∫ x in 0..P, ‖f x‖ ^ p) ^ (1 / p)` under `MemLp`. -/
theorem lpNormOn_eq_integral_rpow {f : ℝ → E} {p P : ℝ} (hp : 0 < p) (hP : 0 ≤ P)
    (hf : MemLp f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P))) :
    lpNormOn p f P = (∫ x in (0 : ℝ)..P, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [lpNormOn_def, eLpNormOn_eq_ofReal_integral_rpow hp hP hf, ENNReal.toReal_ofReal]
  refine Real.rpow_nonneg ?_ _
  rw [intervalIntegral.integral_of_le hP]
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- For `Continuous f`, `0 < p`, and `0 ≤ P`, `eLpNormOn` agrees with the interval integral. -/
theorem eLpNormOn_eq_ofReal_integral_rpow_of_continuous {f : ℝ → E} (hf : Continuous f)
    {p P : ℝ} (hp : 0 < p) (hP : 0 ≤ P) :
    eLpNormOn p f P = ENNReal.ofReal ((∫ x in (0 : ℝ)..P, ‖f x‖ ^ p) ^ (1 / p)) :=
  eLpNormOn_eq_ofReal_integral_rpow hp hP (continuous_memLp_Ioc hf p)

/-- For `Continuous f`, `0 < p`, and `0 ≤ P`, `lpNormOn` agrees with the interval integral. -/
theorem lpNormOn_eq_integral_rpow_of_continuous {f : ℝ → E} (hf : Continuous f)
    {p P : ℝ} (hp : 0 < p) (hP : 0 ≤ P) :
    lpNormOn p f P = (∫ x in (0 : ℝ)..P, ‖f x‖ ^ p) ^ (1 / p) :=
  lpNormOn_eq_integral_rpow hp hP (continuous_memLp_Ioc hf p)

/-- For `Continuous f`, `0 < p`, and `0 ≤ P`, `lpNormOn p f P ^ p = ∫ x in 0..P, ‖f x‖ ^ p`. -/
theorem lpNormOn_rpow_eq_integral_of_continuous {f : ℝ → E} (hf : Continuous f)
    {p P : ℝ} (hp : 0 < p) (hP : 0 ≤ P) :
    lpNormOn p f P ^ p = ∫ x in (0 : ℝ)..P, ‖f x‖ ^ p := by
  rw [lpNormOn_eq_integral_rpow_of_continuous hf hp hP, ← Real.rpow_mul,
    one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [intervalIntegral.integral_of_le hP]
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- For `Continuous f` on `ℝ`, `eLpModulus p f P δ < ⊤` for all `p, P, δ`. -/
theorem eLpModulus_lt_top_of_continuous {f : ℝ → E} (hf : Continuous f) (p P δ : ℝ) :
    eLpModulus p f P δ < ⊤ := by
  rw [eLpModulus_def]
  rcases le_or_gt P 0 with hP | hP
  · simp [eLpNormOn_def, Set.Ioc_eq_empty (not_lt.mpr hP)]
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [Set.Ioc_eq_empty (not_lt.mpr hδ)]
  rcases le_or_gt p 0 with hp | hp
  · have hp0 : ENNReal.ofReal p = 0 := ENNReal.ofReal_of_nonpos hp
    have hle : (⨆ (h : ℝ) (_ : h ∈ Set.Ioc 0 δ), eLpNormOn p (fun x ↦ f (x + h) - f x) P) ≤ 0 := by
      refine iSup₂_le fun h _ ↦ ?_
      have hm : AEStronglyMeasurable (fun x ↦ f (x + h) - f x)
          (MeasureTheory.volume.restrict (Set.Ioc 0 P)) :=
        (by fun_prop : Continuous fun x ↦ f (x + h) - f x).aestronglyMeasurable
      rw [eLpNormOn_def, hp0, eLpNorm_exponent_zero hm]
    exact hle.trans_lt ENNReal.zero_lt_top
  · obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := P + δ)).exists_bound_of_continuousOn hf.continuousOn
    have hbound : (⨆ (h : ℝ) (_ : h ∈ Set.Ioc 0 δ), eLpNormOn p (fun x ↦ f (x + h) - f x) P) ≤
        ENNReal.ofReal (2 * C) * (MeasureTheory.volume (Set.Ioc 0 P)) ^ (1 / p) := by
      refine iSup₂_le fun h hh ↦ ?_
      have hmeas : AEStronglyMeasurable (fun x ↦ f (x + h) - f x)
          (MeasureTheory.volume.restrict (Set.Ioc 0 P)) :=
        (by fun_prop : Continuous fun x ↦ f (x + h) - f x).aestronglyMeasurable
      have hle_const : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc 0 P)),
          ‖f (x + h) - f x‖ ≤ 2 * C := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
        have hx1 : x + h ∈ Set.Icc 0 (P + δ) := ⟨by linarith [hx.1, hh.1], by linarith [hx.2, hh.2]⟩
        have hx2 : x ∈ Set.Icc 0 (P + δ) := ⟨hx.1.le, by linarith [hx.2]⟩
        calc ‖f (x + h) - f x‖ ≤ ‖f (x + h)‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hC _ hx1) (hC _ hx2)
          _ = 2 * C := (two_mul C).symm
      have hle_e := eLpNorm_le_of_ae_bound hmeas hle_const (p := ENNReal.ofReal p)
      simpa [eLpNormOn_def, ENNReal.toReal_ofReal hp.le, one_div, mul_comm] using hle_e
    refine lt_of_le_of_lt hbound ?_
    rw [Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hp.le) ENNReal.ofReal_ne_top)

/-- Real `lpModulus` is monotone in `δ` for continuous `f`. -/
theorem lpModulus_mono_of_continuous {f : ℝ → E} (hf : Continuous f) (p P : ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : lpModulus p f P δ₁ ≤ lpModulus p f P δ₂ :=
  ENNReal.toReal_mono (eLpModulus_lt_top_of_continuous hf p P δ₂).ne
    (eLpModulus_mono p f P hδ)

/-- For `Continuous f` and `h ∈ Set.Ioc 0 δ`, `lpNormOn p (f(· + h) - f) P ≤ lpModulus p f P δ`. -/
theorem lpNormOn_sub_le_lpModulus_of_continuous {f : ℝ → E} (hf : Continuous f)
    {p P δ h : ℝ} (hh : h ∈ Set.Ioc 0 δ) :
    lpNormOn p (fun x ↦ f (x + h) - f x) P ≤ lpModulus p f P δ :=
  ENNReal.toReal_mono (eLpModulus_lt_top_of_continuous hf p P δ).ne
    (eLpNormOn_sub_le_eLpModulus hh)

/-- Translation invariance of `eLpNormOn` for any `P`-periodic function `f : ℝ → E`. -/
theorem eLpNormOn_add_right {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P) (p h : ℝ) :
    eLpNormOn p (fun x ↦ f (x + h)) P = eLpNormOn p f P := by
  rcases le_or_gt P 0 with hP | hP
  · simp [eLpNormOn_def, Set.Ioc_eq_empty (not_lt.mpr hP)]
  have : Fact (0 < P) := ⟨hP⟩
  let q := ENNReal.ofReal p
  have hsub : Measure.map (Subtype.val : Set.Ioc (0 : ℝ) (0 + P) → ℝ)
      (Measure.comap Subtype.val MeasureTheory.volume) =
      MeasureTheory.volume.restrict (Set.Ioc 0 (0 + P)) := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioc).map_comap, Subtype.range_coe]
  have h1 : ∀ g : ℝ → E,
      MeasureTheory.eLpNorm g q (MeasureTheory.volume.restrict (Set.Ioc 0 P)) =
        MeasureTheory.eLpNorm (g ∘ Subtype.val : Set.Ioc (0 : ℝ) (0 + P) → E) q
          (Measure.comap Subtype.val MeasureTheory.volume) := fun g ↦ by
    conv_lhs => rw [← zero_add P, ← hsub]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioc).eLpNorm_map_measure
  have h2 : ∀ g : Set.Ioc (0 : ℝ) (0 + P) → E,
      MeasureTheory.eLpNorm g q (Measure.comap Subtype.val MeasureTheory.volume) =
        MeasureTheory.eLpNorm (g ∘ AddCircle.measurableEquivIoc P 0) q
          (MeasureTheory.volume : Measure (AddCircle P)) := fun g ↦ by
    have hmp : Measure.map (AddCircle.measurableEquivIoc P 0)
        (MeasureTheory.volume : Measure (AddCircle P)) =
        Measure.comap Subtype.val MeasureTheory.volume :=
      (AddCircle.measurePreserving_equivIoc P (a := 0)).map_eq
    rw [← hmp]
    exact (AddCircle.measurableEquivIoc P 0).measurableEmbedding.eLpNorm_map_measure
  have h3 : MeasureTheory.eLpNorm (hf.lift : AddCircle P → E) q MeasureTheory.volume =
      MeasureTheory.eLpNorm (fun z : AddCircle P ↦ hf.lift (z + (h : AddCircle P))) q
        MeasureTheory.volume := by
    let e := MeasurableEquiv.addRight (h : AddCircle P)
    have hmp : Measure.map e (MeasureTheory.volume : Measure (AddCircle P)) =
        MeasureTheory.volume :=
      (measurePreserving_add_right (MeasureTheory.volume : Measure (AddCircle P)) h).map_eq
    conv_lhs => rw [← hmp, e.measurableEmbedding.eLpNorm_map_measure]
    rfl
  have hlhs : (fun x ↦ f (x + h)) ∘ Subtype.val ∘ AddCircle.measurableEquivIoc P 0 =
      fun z : AddCircle P ↦ hf.lift (z + (h : AddCircle P)) := by
    ext z
    change f ((AddCircle.equivIoc P 0 z : ℝ) + h) = hf.lift (z + (h : AddCircle P))
    rw [← hf.lift_coe ((AddCircle.equivIoc P 0 z : ℝ) + h), AddCircle.coe_add,
      AddCircle.coe_equivIoc]
  have hrhs : f ∘ Subtype.val ∘ AddCircle.measurableEquivIoc P 0 = hf.lift := by
    ext z
    change f (AddCircle.equivIoc P 0 z : ℝ) = hf.lift z
    rw [← hf.lift_coe (AddCircle.equivIoc P 0 z : ℝ), AddCircle.coe_equivIoc]
  rw [eLpNormOn_def, eLpNormOn_def, h1, h1, h2, h2]
  change MeasureTheory.eLpNorm
      ((fun x ↦ f (x + h)) ∘ Subtype.val ∘ AddCircle.measurableEquivIoc P 0)
      q MeasureTheory.volume =
    MeasureTheory.eLpNorm (f ∘ Subtype.val ∘ AddCircle.measurableEquivIoc P 0) q
      MeasureTheory.volume
  rw [hlhs, hrhs, h3]

/-- Translation invariance of `lpNormOn` for any `P`-periodic function `f : ℝ → E`. -/
theorem lpNormOn_add_right {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P) (p h : ℝ) :
    lpNormOn p (fun x ↦ f (x + h)) P = lpNormOn p f P := by
  rw [lpNormOn_def, lpNormOn_def, eLpNormOn_add_right hf p h]

/-- Extended triangle inequality `eLpModulus p f P δ ≤ 2 * eLpNormOn p f P` (`1 ≤ p`,
`P`-periodic `f`). -/
theorem eLpModulus_le_two_mul_eLpNormOn {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P)
    {p : ℝ} (hp : 1 ≤ p) (δ : ℝ) :
    eLpModulus p f P δ ≤ 2 * eLpNormOn p f P := by
  rw [eLpModulus_def]
  refine iSup₂_le fun h _ ↦ ?_
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  calc eLpNormOn p (fun x ↦ f (x + h) - f x) P
      ≤ eLpNormOn p (fun x ↦ f (x + h)) P + eLpNormOn p f P := by
        simpa [eLpNormOn_def, Pi.sub_def] using
          MeasureTheory.eLpNorm_sub_le (f := fun x ↦ f (x + h)) (g := f) hp1
    _ = eLpNormOn p f P + eLpNormOn p f P := by rw [eLpNormOn_add_right hf p h]
    _ = 2 * eLpNormOn p f P := (two_mul _).symm

/-- Real triangle inequality `lpModulus p f P δ ≤ 2 * lpNormOn p f P` (`1 ≤ p`, `P`-periodic `f`
with `MemLp`). -/
theorem lpModulus_le_two_mul_lpNormOn {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P)
    {p : ℝ} (hp : 1 ≤ p)
    (hmem : MemLp f (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc 0 P))) (δ : ℝ) :
    lpModulus p f P δ ≤ 2 * lpNormOn p f P := by
  have htop : 2 * eLpNormOn p f P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hmem.ne
  have hle := ENNReal.toReal_mono htop (eLpModulus_le_two_mul_eLpNormOn hf hp δ)
  simpa [lpModulus_def, lpNormOn_def, ENNReal.toReal_mul] using hle

/-- Real triangle inequality `lpModulus p f P δ ≤ 2 * lpNormOn p f P` (`1 ≤ p`, `P`-periodic
continuous `f`). -/
theorem lpModulus_le_two_mul_lpNormOn_of_continuous {f : ℝ → E} (hf_cont : Continuous f)
    {P : ℝ} (hf_per : Function.Periodic f P) {p : ℝ} (hp : 1 ≤ p) (δ : ℝ) :
    lpModulus p f P δ ≤ 2 * lpNormOn p f P :=
  lpModulus_le_two_mul_lpNormOn hf_per hp (continuous_memLp_Ioc hf_cont p) δ

/-- Periodicity identity for extended $L^p$ modulus: `eLpModulus p f P P = eLpModulus p f P (P / 2)`
for every `P`-periodic function `f : ℝ → E`. -/
theorem eLpModulus_self_eq_half {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P) (p : ℝ) :
    eLpModulus p f P P = eLpModulus p f P (P / 2) := by
  rcases le_or_gt P 0 with hP | hP
  · have hP2 : P / 2 ≤ 0 := by linarith
    simp [eLpModulus_def, Set.Ioc_eq_empty (not_lt.mpr hP),
      Set.Ioc_eq_empty (not_lt.mpr hP2)]
  refine le_antisymm ?_ (eLpModulus_mono p f P (by linarith))
  rw [eLpModulus_def]
  refine iSup₂_le fun h hh ↦ ?_
  rcases le_or_gt h (P / 2) with hh_half | hh_half
  · exact eLpNormOn_sub_le_eLpModulus ⟨hh.1, hh_half⟩
  · rcases eq_or_lt_of_le hh.2 with hh_eq | _hh_lt
    · have hzero : (fun x ↦ f (x + h) - f x) = 0 := by
        ext x; simp [hh_eq, hf x]
      rw [hzero, eLpNormOn_def, eLpNorm_zero]
      exact zero_le
    · let h' : ℝ := P - h
      have hh' : h' ∈ Set.Ioc 0 (P / 2) := ⟨by linarith, by linarith⟩
      let g : ℝ → E := fun x ↦ f (x + h') - f x
      have hg_per : Function.Periodic g P := fun x ↦ by
        dsimp only [g]
        rw [show x + P + h' = (x + h') + P by ring, hf (x + h'), hf x]
      have hfun : (fun x ↦ f (x + h) - f x) = -fun x ↦ g (x + (-h')) := by
        ext x
        dsimp only [Pi.neg_apply, g]
        have hx : x + (-h') + h' = x := by ring
        have hxh : x + h = (x + (-h')) + P := by dsimp [h']; ring
        rw [hx, hxh, hf (x + (-h'))]
        abel
      calc eLpNormOn p (fun x ↦ f (x + h) - f x) P
          = eLpNormOn p (fun x ↦ g (x + (-h'))) P := by
            rw [hfun, eLpNormOn_def, eLpNormOn_def, eLpNorm_neg]
        _ = eLpNormOn p g P := eLpNormOn_add_right hg_per p (-h')
        _ ≤ eLpModulus p f P (P / 2) := eLpNormOn_sub_le_eLpModulus hh'

/-- Periodicity identity for real $L^p$ modulus: `lpModulus p f P P = lpModulus p f P (P / 2)`
for every `P`-periodic function `f : ℝ → E`. -/
theorem lpModulus_self_eq_half {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P) (p : ℝ) :
    lpModulus p f P P = lpModulus p f P (P / 2) := by
  rw [lpModulus_def, lpModulus_def, eLpModulus_self_eq_half hf p]

end NormAndPeriodicity

end LpModulus

/-! ### Steklov averages and Terekhin's theorem -/

section Terekhin

/-- Steklov average `S_δ f(x) = δ⁻¹ • ∫ s in 0..δ, f (x + s)` of step `δ`. -/
@[expose] noncomputable def steklovAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (δ x : ℝ) : E :=
  (1 / δ) • ∫ s in (0 : ℝ)..δ, f (x + s)

/-- Explicit unfolding of `steklovAvg`. -/
theorem steklovAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (δ x : ℝ) :
    steklovAvg f δ x = (1 / δ) • ∫ s in (0 : ℝ)..δ, f (x + s) := rfl

/-- Explicit $p$-dependent constant appearing in the Steklov-average proof of Terekhin's
embedding. -/
@[expose] noncomputable def terekhinConst (p : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) * (2 : ℝ) ^ (1 + 1 / p)

/-- Explicit unfolding of `terekhinConst`. -/
theorem terekhinConst_def (p : ℝ) :
    terekhinConst p =
      (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) * (2 : ℝ) ^ (1 + 1 / p) := rfl

/-- `terekhinConst p` is strictly positive for all `p : ℝ`. -/
theorem terekhinConst_pos (p : ℝ) : 0 < terekhinConst p := by
  rw [terekhinConst_def]; positivity

private noncomputable def dyadicStep (P : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ)) * P

private lemma dyadicStep_pos {P : ℝ} (hP : 0 < P) (m : ℕ) : 0 < dyadicStep P m := by
  dsimp only [dyadicStep]; positivity

private lemma dyadicStep_zero (P : ℝ) : dyadicStep P 0 = P := by
  simp [dyadicStep]

private lemma dyadicStep_succ (P : ℝ) (m : ℕ) :
    dyadicStep P m = 2 * dyadicStep P (m + 1) := by
  dsimp only [dyadicStep]
  have h : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
    ring
  rw [h]; ring

private lemma dyadicStep_antitone {P : ℝ} (hP : 0 ≤ P) : Antitone (dyadicStep P) := by
  intro m n hmn
  dsimp only [dyadicStep]
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hP

private lemma dyadicStep_le_self {P : ℝ} (hP : 0 ≤ P) (m : ℕ) : dyadicStep P m ≤ P :=
  (dyadicStep_antitone hP (Nat.zero_le m)).trans_eq (dyadicStep_zero P)

private lemma tendsto_dyadicStep (P : ℝ) : Tendsto (dyadicStep P) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (-(m : ℤ))) * P) atTop (𝓝 (0 * P)) := by
    refine Tendsto.mul_const P ?_
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  rw [zero_mul] at hpow
  exact hpow

private lemma exists_dyadicStep_between {P d : ℝ} (hd0 : 0 < d) (hdP : d ≤ P) :
    ∃ m : ℕ, dyadicStep P (m + 1) < d ∧ d ≤ dyadicStep P m := by
  have hex : ∃ m : ℕ, dyadicStep P (m + 1) < d := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_dyadicStep P).eventually (gt_mem_nhds hd0))
    exact ⟨M, hM (M + 1) (Nat.le_succ M)⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hnat : Nat.find hex with _ | k
  · simpa [dyadicStep_zero] using hdP
  · exact not_lt.mp (Nat.find_min hex (hnat ▸ Nat.lt_succ_self k))

private lemma tendsto_steklovAvg_dyadic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) {P : ℝ} (hP : 0 < P) (x : ℝ) :
    Tendsto (fun m ↦ steklovAvg f (dyadicStep P m) x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hcont⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_dyadicStep P).eventually (gt_mem_nhds hη))
  refine ⟨M, fun m hm ↦ ?_⟩
  let r := dyadicStep P m
  have hr_pos : 0 < r := dyadicStep_pos hP m
  have hconst : (1 / r) • ∫ _s in (0 : ℝ)..r, f x = f x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, one_div_mul_cancel hr_pos.ne',
      one_smul]
  have hdiff : steklovAvg f r x - f x = (1 / r) • ∫ s in (0 : ℝ)..r, (f (x + s) - f x) := by
    conv_lhs => rw [steklovAvg_def, ← hconst]
    rw [← smul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s ↦ f (x + s)).intervalIntegrable 0 r)
      (continuous_const.intervalIntegrable 0 r)]
  have hnorm : ‖steklovAvg f r x - f x‖ ≤ ε / 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hr_pos.le)]
    have hint1 : ‖∫ s in (0 : ℝ)..r, (f (x + s) - f x)‖ ≤
        ∫ s in (0 : ℝ)..r, ‖f (x + s) - f x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr_pos.le
    have hint2 : ∫ s in (0 : ℝ)..r, ‖f (x + s) - f x‖ ≤ ∫ _s in (0 : ℝ)..r, ε / 2 := by
      refine intervalIntegral.integral_mono_on hr_pos.le
        ((by fun_prop : Continuous fun s ↦ ‖f (x + s) - f x‖).intervalIntegrable 0 r)
        (continuous_const.intervalIntegrable 0 r) fun s hs ↦ ?_
      have hdist : dist (x + s) x < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (hM m hm)
      exact (dist_eq_norm (f (x + s)) (f x) ▸ hcont hdist).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint2
    calc (1 / r) * ‖∫ s in (0 : ℝ)..r, (f (x + s) - f x)‖
        ≤ (1 / r) * (r * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (hint1.trans hint2) (one_div_nonneg.mpr hr_pos.le)
      _ = ε / 2 := by field_simp [hr_pos.ne']
  rw [dist_eq_norm]
  exact hnorm.trans_lt (half_lt_self hε)

private lemma norm_intervalIntegral_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p) :
    ‖∫ t in a..b, g t‖ ^ p ≤ (b - a) ^ (p - 1) * ∫ t in a..b, ‖g t‖ ^ p := by
  rcases eq_or_lt_of_le hab with rfl | _hab_lt
  · simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hmeas : AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    hg.aestronglyMeasurable
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hcomp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := g) (μ := MeasureTheory.volume.restrict (Set.Ioc a b)) hp1 hmeas
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hbd : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), ‖g x‖ ≤ C :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hC x (Set.Ioc_subset_Icc_self hx)
  have hg1 : MemLp g 1 (MeasureTheory.volume.restrict (Set.Ioc a b)) := MemLp.of_bound hmeas C hbd
  have hgp : MemLp g (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
    MemLp.of_bound hmeas C hbd
  rw [hg1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top,
    hgp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    at hcomp
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, div_one, ENNReal.toReal_ofReal hp0.le,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc] at hcomp
  have hint_pos : 0 ≤ ∫ t in a..b, ‖g t‖ ^ p := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) h1p,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_pos _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hint_pos _)
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _))] at hcomp
  have h1 : ‖∫ t in a..b, g t‖ ≤ (∫ t in a..b, ‖g t‖ ^ p) ^ p⁻¹ * (b - a) ^ (1 - 1 / p) :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans hcomp
  have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hint_pos _) (Real.rpow_nonneg (sub_nonneg.mpr hab) _),
    ← Real.rpow_mul hint_pos, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
    ← Real.rpow_mul (sub_nonneg.mpr hab), sub_mul, one_mul, one_div_mul_cancel hp0.ne',
    mul_comm] at hpow
  exact hpow

private lemma steklovAvg_sub_steklovAvg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) {δ : ℝ} (x y : ℝ) :
    steklovAvg f δ y - steklovAvg f δ x =
      (1 / δ) • ∫ t in x..y, (f (t + δ) - f t) := by
  rw [steklovAvg_def, steklovAvg_def, ← smul_sub]
  congr 1
  have h1 : ∫ s in (0 : ℝ)..δ, f (y + s) = ∫ t in y..y + δ, f t := by simp
  have h2 : ∫ s in (0 : ℝ)..δ, f (x + s) = ∫ t in x..x + δ, f t := by simp
  have h3 : ∫ t in x + δ..y + δ, f t = ∫ t in x..y, f (t + δ) := by simp
  have ha : (∫ t in x..y, f t) + (∫ t in y..y + δ, f t) = ∫ t in x..y + δ, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable x y) (hf.intervalIntegrable y (y + δ))
  have hb : (∫ t in x..x + δ, f t) + (∫ t in x + δ..y + δ, f t) = ∫ t in x..y + δ, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable x (x + δ)) (hf.intervalIntegrable (x + δ) (y + δ))
  have hsub : (∫ t in y..y + δ, f t) - ∫ t in x..x + δ, f t =
      (∫ t in x + δ..y + δ, f t) - ∫ t in x..y, f t :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ha.trans hb.symm, add_comm])
  rw [h1, h2, hsub, h3, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ f (t + δ)).intervalIntegrable x y)
    (hf.intervalIntegrable x y)]

private lemma steklovAvg_succ_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) {P : ℝ} (k : ℕ) (x : ℝ) :
    steklovAvg f (dyadicStep P (k + 1)) x - steklovAvg f (dyadicStep P k) x =
      -((1 / (2 * dyadicStep P (k + 1))) •
        ∫ t in x..x + dyadicStep P (k + 1), (f (t + dyadicStep P (k + 1)) - f t)) := by
  let d := dyadicStep P (k + 1)
  rw [steklovAvg_def, steklovAvg_def, dyadicStep_succ P k]
  have hsplit : ∫ s in (0 : ℝ)..2 * d, f (x + s) =
      (∫ s in (0 : ℝ)..d, f (x + s)) + ∫ s in d..2 * d, f (x + s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun s ↦ f (x + s)).intervalIntegrable 0 d)
      ((by fun_prop : Continuous fun s ↦ f (x + s)).intervalIntegrable d (2 * d))).symm
  have hshift : ∫ s in d..2 * d, f (x + s) = ∫ s in (0 : ℝ)..d, f (x + s + d) := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun s ↦ f (x + s)) d (a := 0) (b := d)
    simpa [zero_add, two_mul, add_assoc] using hcomp.symm
  have htrans : ∫ s in (0 : ℝ)..d, (f (x + s + d) - f (x + s)) =
      ∫ t in x..x + d, (f (t + d) - f t) := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun t ↦ f (t + d) - f t) x
      (a := 0) (b := d)
    simpa [zero_add, add_assoc] using hcomp
  have h1 : (1 / d) • ∫ s in (0 : ℝ)..d, f (x + s) =
      (1 / (2 * d)) • ((2 : ℝ) • ∫ s in (0 : ℝ)..d, f (x + s)) := by
    rw [smul_smul]; congr 1; ring
  rw [hsplit, hshift, h1, ← smul_sub, ← smul_neg, ← htrans]
  congr 1
  rw [two_smul, add_sub_add_left_eq_sub, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s ↦ f (x + s + d)).intervalIntegrable 0 d)
    ((by fun_prop : Continuous fun s ↦ f (x + s)).intervalIntegrable 0 d)]
  abel

private lemma sum_setIntegral_Ioc_le_of_pairwiseDisjoint
    {S : Finset ℕ} {I : ℕ → Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hg_nonneg : ∀ t, 0 ≤ g t) (hg_int : IntegrableOn g (Set.Ioc A B))
    (hI_sub : ∀ i ∈ S, I i ⊆ Set.Ioc A B) (hI_meas : ∀ i ∈ S, MeasurableSet (I i))
    (hI_disj : (S : Set ℕ).PairwiseDisjoint I) :
    ∑ i ∈ S, ∫ t in I i, g t ≤ ∫ t in Set.Ioc A B, g t := by
  rw [← MeasureTheory.integral_biUnion_finset S hI_meas hI_disj
    fun i hi ↦ hg_int.mono_set (hI_sub i hi)]
  exact MeasureTheory.setIntegral_mono_set hg_int (Eventually.of_forall hg_nonneg)
    (Eventually.of_forall fun _ hx ↦ Set.iUnion₂_subset hI_sub hx)

private lemma integral_two_mul_period_eq {g : ℝ → ℝ} {P : ℝ} (hg_per : Function.Periodic g P)
    (hP : 0 ≤ P) (hg_int : IntervalIntegrable g MeasureTheory.volume 0 P) :
    ∫ t in (0 : ℝ)..2 * P, g t = 2 * ∫ t in (0 : ℝ)..P, g t := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · simp
  have hg_int2 : IntervalIntegrable g MeasureTheory.volume P (2 * P) :=
    hg_per.intervalIntegrable₀ hP_pos.ne' hg_int P (2 * P)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_int hg_int2]
  have hshift : ∫ t in P..2 * P, g t = ∫ t in (0 : ℝ)..P, g t := by
    simpa [zero_add, two_mul] using hg_per.intervalIntegral_add_eq P 0
  rw [hshift, two_mul]

private lemma lp_sum_le_sum_lp {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : κ → ι → ℝ) (ha : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ a k i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, (∑ k ∈ t, a k i) ^ p) ^ (1 / p) ≤
      ∑ k ∈ t, (∑ i ∈ s, a k i ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction t using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
  | insert k t hkt ih =>
    simp only [Finset.sum_insert hkt]
    have h1 : ∀ i ∈ s, 0 ≤ a k i := fun i hi ↦ ha k (Finset.mem_insert_self k t) i hi
    have h2 : ∀ i ∈ s, 0 ≤ ∑ j ∈ t, a j i := fun i hi ↦
      Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj) i hi
    exact (Real.Lp_add_le_of_nonneg s hp h1 h2).trans
      (add_le_add le_rfl (ih fun j hj i hi ↦ ha j (Finset.mem_insert_of_mem hj) i hi))

private lemma dyadic_lintegral_step_le {E : Type*} [NormedAddCommGroup E]
    {p P : ℝ} (hp : 1 < p) (hP : 0 < P) (f : ℝ → E) (m0 : ℕ) (hm0 : 1 ≤ m0) :
    ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) * eLpModulus p f P (dyadicStep P m0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
        ∫⁻ t in Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1)),
          ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd_pos : 0 < dyadicStep P m0 := dyadicStep_pos hP m0
  have hm0_eq : m0 = (m0 - 1) + 1 := (Nat.sub_add_cancel hm0).symm
  have hd_prev : dyadicStep P (m0 - 1) = 2 * dyadicStep P m0 := by
    simpa [hm0_eq.symm] using dyadicStep_succ P (m0 - 1)
  have hlen : MeasureTheory.volume (Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1))) =
      ENNReal.ofReal (dyadicStep P m0) := by
    rw [Real.volume_Ioc, hd_prev, two_mul, add_sub_cancel_right]
  have hconst_le : ∀ t ∈ Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1)),
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)) *
          eLpModulus p f P (dyadicStep P m0) ≤
        ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
    intro t ht
    have ht_pos : 0 < t := hd_pos.trans ht.1
    have hpow_le : (2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1) ≤
        t ^ (-1 / p) / t := by
      have hrhs : t ^ (-1 / p) / t = t ^ (-1 / p - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos, sub_eq_add_neg]
      have hexp : -1 / p - 1 ≤ 0 := by
        have h1p : 0 < 1 / p := one_div_pos.mpr hp0
        rw [neg_div]; linarith
      have hmono : (2 * dyadicStep P m0) ^ (-1 / p - 1) ≤ t ^ (-1 / p - 1) :=
        Real.rpow_le_rpow_of_nonpos ht_pos (hd_prev ▸ ht.2) hexp
      rw [hrhs]
      calc (2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)
          = (2 : ℝ) ^ (-1 / p - 1) * dyadicStep P m0 ^ (-1 / p - 1) := by ring_nf
        _ = (2 * dyadicStep P m0) ^ (-1 / p - 1) :=
            (Real.mul_rpow (by norm_num) hd_pos.le).symm
        _ ≤ t ^ (-1 / p - 1) := hmono
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hpow_le)
      (eLpModulus_mono p f P ht.1.le) zero_le zero_le
  have hlint_ge :
      ENNReal.ofReal (dyadicStep P m0) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)) *
            eLpModulus p f P (dyadicStep P m0)) ≤
        ∫⁻ t in Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1)),
          ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
    calc ENNReal.ofReal (dyadicStep P m0) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)) *
              eLpModulus p f P (dyadicStep P m0))
        = ∫⁻ _t in Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1)),
            ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)) *
              eLpModulus p f P (dyadicStep P m0) := by
          rw [setLIntegral_const, hlen, mul_comm]
      _ ≤ ∫⁻ t in Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1)),
            ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hconst_le)
  have hcomb :
      ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          (ENNReal.ofReal (dyadicStep P m0) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1))) =
        ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc (2 : ℝ) ^ (1 + 1 / p) *
            (dyadicStep P m0 * ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)))
        = ((2 : ℝ) ^ (1 + 1 / p) * (2 : ℝ) ^ (-(1 + 1 / p))) *
            (dyadicStep P m0 ^ (1 : ℝ) * dyadicStep P m0 ^ (-1 / p - 1)) := by
          rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ ((1 + 1 / p) + -(1 + 1 / p)) *
            dyadicStep P m0 ^ (1 + (-1 / p - 1)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add hd_pos]
      _ = dyadicStep P m0 ^ (-1 / p) := by simp
  calc ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) * eLpModulus p f P (dyadicStep P m0)
      = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          (ENNReal.ofReal (dyadicStep P m0) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1))) *
          eLpModulus p f P (dyadicStep P m0) := by rw [hcomb]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          (ENNReal.ofReal (dyadicStep P m0) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / p)) * dyadicStep P m0 ^ (-1 / p - 1)) *
              eLpModulus p f P (dyadicStep P m0))) := by ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          ∫⁻ t in Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1)),
            ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t :=
        mul_le_mul_of_nonneg_left hlint_ge zero_le

private lemma sum_dyadic_step_modulus_le_lintegral {E : Type*} [NormedAddCommGroup E]
    {p P : ℝ} (hp : 1 < p) (hP : 0 < P) (f : ℝ → E) (K : ℕ) :
    ∑ m0 ∈ Finset.Icc 1 (K + 1),
        ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) * eLpModulus p f P (dyadicStep P m0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
        ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
  let I : ℕ → Set ℝ := fun m0 ↦ Set.Ioc (dyadicStep P m0) (dyadicStep P (m0 - 1))
  have hI_disj : (Finset.Icc 1 (K + 1) : Set ℕ).PairwiseDisjoint I := by
    intro m1 _hm1 m2 _hm2 hmne
    rcases lt_or_gt_of_ne hmne with hlt | hlt
    · have hle : dyadicStep P (m2 - 1) ≤ dyadicStep P m1 := dyadicStep_antitone hP.le (by omega)
      exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge (ht2.2.trans hle) ht1.1
    · have hle : dyadicStep P (m1 - 1) ≤ dyadicStep P m2 := dyadicStep_antitone hP.le (by omega)
      exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge (ht1.2.trans hle) ht2.1
  have hI_sub : ∀ m0 ∈ Finset.Icc 1 (K + 1), I m0 ⊆ Set.Ioc 0 P := fun m0 _ ↦
    Set.Ioc_subset_Ioc (dyadicStep_pos hP m0).le (dyadicStep_le_self hP.le (m0 - 1))
  calc ∑ m0 ∈ Finset.Icc 1 (K + 1),
          ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) * eLpModulus p f P (dyadicStep P m0)
      ≤ ∑ m0 ∈ Finset.Icc 1 (K + 1), ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          ∫⁻ t in I m0, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t :=
        Finset.sum_le_sum fun m0 hm0 ↦ dyadic_lintegral_step_le hp hP f m0 (Finset.mem_Icc.mp hm0).1
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          ∑ m0 ∈ Finset.Icc 1 (K + 1),
            ∫⁻ t in I m0, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t :=
        (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          ∫⁻ t in ⋃ m0 ∈ Finset.Icc 1 (K + 1), I m0,
            ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
        rw [← lintegral_biUnion_finset hI_disj (fun _ _ ↦ measurableSet_Ioc)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.lintegral_mono' (Measure.restrict_mono (Set.iUnion₂_subset hI_sub) le_rfl)
            le_rfl) zero_le

private lemma steklovAvg_diag_lp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E} (hf_cont : Continuous f)
    {n : ℕ} {u : ℕ → ℝ} (hu_strict : StrictMonoOn u (Set.Iic n))
    (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P) {m' : ℕ → ℕ}
    (hm'_le : ∀ i ∈ Finset.range n, u (i + 1) - u i ≤ dyadicStep P (m' i)) (k : ℕ) :
    (∑ i ∈ (Finset.range n).filter (fun i ↦ m' i = k),
        ‖steklovAvg f (dyadicStep P k) (u (i + 1)) -
            steklovAvg f (dyadicStep P k) (u i)‖ ^ p) ^ (1 / p) ≤
      dyadicStep P k ^ (-1 / p) * lpModulus p f P (dyadicStep P k) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  let S := (Finset.range n).filter fun i ↦ m' i = k
  let dk := dyadicStep P k
  have hdk : 0 < dk := dyadicStep_pos hP k
  have h2 : ∑ i ∈ S, ‖steklovAvg f dk (u (i + 1)) - steklovAvg f dk (u i)‖ ^ p ≤
      ∑ i ∈ S, dk⁻¹ * ∫ t in Set.Ioc (u i) (u (i + 1)), ‖f (t + dk) - f t‖ ^ p := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hle_u : u i ≤ u (i + 1) :=
      (hu_strict (Set.mem_Iic.mpr hi.1.le) (Set.mem_Iic.mpr hi.1) (Nat.lt_succ_self i)).le
    have hdu : u (i + 1) - u i ≤ dk := by
      dsimp only [dk]; rw [← hi.2]; exact hm'_le i (Finset.mem_range.mpr hi.1)
    rw [steklovAvg_sub_steklovAvg_eq hf_cont, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hdk.le),
      Real.mul_rpow (one_div_nonneg.mpr hdk.le) (norm_nonneg _),
      Real.div_rpow zero_le_one hdk.le, Real.one_rpow, one_div]
    have hnorm_int := norm_intervalIntegral_rpow_le
      (by fun_prop : Continuous fun t ↦ f (t + dk) - f t) hle_u hp1
    have hpow_du : (u (i + 1) - u i) ^ (p - 1) ≤ dk ^ (p - 1) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hle_u) hdu (sub_nonneg.mpr hp1)
    have hint_nn : 0 ≤ ∫ t in u i..u (i + 1), ‖f (t + dk) - f t‖ ^ p := by
      rw [intervalIntegral.integral_of_le hle_u]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    calc (dk ^ p)⁻¹ * ‖∫ t in u i..u (i + 1), (f (t + dk) - f t)‖ ^ p
        ≤ (dk ^ p)⁻¹ * ((u (i + 1) - u i) ^ (p - 1) *
            ∫ t in u i..u (i + 1), ‖f (t + dk) - f t‖ ^ p) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr (Real.rpow_nonneg hdk.le p))
      _ ≤ (dk ^ p)⁻¹ * (dk ^ (p - 1) * ∫ t in u i..u (i + 1), ‖f (t + dk) - f t‖ ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_du hint_nn)
            (inv_nonneg.mpr (Real.rpow_nonneg hdk.le p))
      _ = dk⁻¹ * ∫ t in Set.Ioc (u i) (u (i + 1)), ‖f (t + dk) - f t‖ ^ p := by
          rw [intervalIntegral.integral_of_le hle_u, ← mul_assoc]
          congr 1
          rw [← Real.rpow_neg hdk.le, ← Real.rpow_add hdk, show -p + (p - 1) = -1 by ring,
            Real.rpow_neg_one]
  have hdisj : (S : Set ℕ).PairwiseDisjoint fun i ↦ Set.Ioc (u i) (u (i + 1)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : u (i + 1) ≤ u j := by
        rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hlt) with heq | hlt'
        · rw [heq]
        · exact (hu_strict (Set.mem_Iic.mpr hi.1) (Set.mem_Iic.mpr hj.1.le) hlt').le
      exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge (ht1.2.trans hle) ht2.1
    · have hle : u (j + 1) ≤ u i := by
        rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hlt) with heq | hlt'
        · rw [heq]
        · exact (hu_strict (Set.mem_Iic.mpr hj.1) (Set.mem_Iic.mpr hi.1.le) hlt').le
      exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge (ht2.2.trans hle) ht1.1
  have hsub : ∀ i ∈ S, Set.Ioc (u i) (u (i + 1)) ⊆ Set.Ioc 0 P := fun i hi ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact Set.Ioc_subset_Ioc (hu_mem i (Set.mem_Iic.mpr hi.1.le)).1
      (hu_mem (i + 1) (Set.mem_Iic.mpr hi.1)).2
  have hg_cont : Continuous fun t ↦ ‖f (t + dk) - f t‖ ^ p :=
    (by fun_prop : Continuous fun t ↦ f (t + dk) - f t).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hsum_int := sum_setIntegral_Ioc_le_of_pairwiseDisjoint
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hsub (fun _ _ ↦ measurableSet_Ioc) hdisj
  rw [← Finset.mul_sum] at h2
  have hpow_le : ∑ i ∈ S, ‖steklovAvg f dk (u (i + 1)) - steklovAvg f dk (u i)‖ ^ p ≤
      dk⁻¹ * lpModulus p f P dk ^ p :=
    calc ∑ i ∈ S, ‖steklovAvg f dk (u (i + 1)) - steklovAvg f dk (u i)‖ ^ p
        ≤ dk⁻¹ * ∑ i ∈ S, ∫ t in Set.Ioc (u i) (u (i + 1)), ‖f (t + dk) - f t‖ ^ p := h2
      _ ≤ dk⁻¹ * ∫ t in Set.Ioc 0 P, ‖f (t + dk) - f t‖ ^ p :=
          mul_le_mul_of_nonneg_left hsum_int (inv_nonneg.mpr hdk.le)
      _ = dk⁻¹ * lpNormOn p (fun t ↦ f (t + dk) - f t) P ^ p := by
          rw [← intervalIntegral.integral_of_le hP.le, lpNormOn_rpow_eq_integral_of_continuous
            (by fun_prop : Continuous fun t ↦ f (t + dk) - f t) hp0 hP.le]
      _ ≤ dk⁻¹ * lpModulus p f P dk ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (lpNormOn_nonneg _ _ _)
            (lpNormOn_sub_le_lpModulus_of_continuous hf_cont ⟨hdk, le_rfl⟩) hp0.le)
            (inv_nonneg.mpr hdk.le)
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    hpow_le (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (inv_nonneg.mpr hdk.le) (Real.rpow_nonneg (lpModulus_nonneg _ _ _ _) _),
    ← Real.rpow_neg_one, ← Real.rpow_mul hdk.le, neg_one_mul, show -(1 / p) = -1 / p by ring,
    ← Real.rpow_mul (lpModulus_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
    Real.rpow_one] at hrpow
  exact hrpow

private lemma steklovAvg_succ_sub_lp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    {S : Finset ℕ} {a : ℕ → ℝ} {k : ℕ}
    (ha_mem : ∀ i ∈ S, a i ∈ Set.Icc 0 P)
    (ha_disj : (S : Set ℕ).PairwiseDisjoint
      fun i ↦ Set.Ioc (a i) (a i + dyadicStep P (k + 1))) :
    (∑ i ∈ S, ‖steklovAvg f (dyadicStep P (k + 1)) (a i) -
        steklovAvg f (dyadicStep P k) (a i)‖ ^ p) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p - 1) *
        (dyadicStep P (k + 1) ^ (-1 / p) * lpModulus p f P (dyadicStep P (k + 1))) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  let dk1 := dyadicStep P (k + 1)
  have hdk1 : 0 < dk1 := dyadicStep_pos hP (k + 1)
  have hdk1_le : dk1 ≤ P := dyadicStep_le_self hP.le (k + 1)
  have h2 : ∑ i ∈ S, ‖steklovAvg f dk1 (a i) - steklovAvg f (dyadicStep P k) (a i)‖ ^ p ≤
      ∑ i ∈ S, (2 : ℝ) ^ (-p) * dk1⁻¹ *
        ∫ t in Set.Ioc (a i) (a i + dk1), ‖f (t + dk1) - f t‖ ^ p := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [steklovAvg_succ_sub_eq hf_cont, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * dk1)),
      Real.mul_rpow (by positivity) (norm_nonneg _), one_div, Real.inv_rpow (by positivity)]
    have hnorm_int := norm_intervalIntegral_rpow_le (a := a i) (b := a i + dk1)
      (by fun_prop : Continuous fun t ↦ f (t + dk1) - f t)
      (le_add_of_nonneg_right hdk1.le) hp1
    rw [add_sub_cancel_left] at hnorm_int
    calc ((2 * dk1) ^ p)⁻¹ * ‖∫ t in a i..a i + dk1, (f (t + dk1) - f t)‖ ^ p
        ≤ ((2 * dk1) ^ p)⁻¹ * (dk1 ^ (p - 1) *
            ∫ t in a i..a i + dk1, ‖f (t + dk1) - f t‖ ^ p) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = (2 : ℝ) ^ (-p) * dk1⁻¹ *
            ∫ t in Set.Ioc (a i) (a i + dk1), ‖f (t + dk1) - f t‖ ^ p := by
          rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hdk1.le),
            Real.mul_rpow (by norm_num) hdk1.le, mul_inv, ← mul_assoc]
          congr 1
          rw [← Real.rpow_neg (by norm_num), mul_assoc]
          congr 1
          rw [← Real.rpow_neg hdk1.le, ← Real.rpow_add hdk1, show -p + (p - 1) = -1 by ring,
            Real.rpow_neg_one]
  have hsub : ∀ i ∈ S, Set.Ioc (a i) (a i + dk1) ⊆ Set.Ioc 0 (2 * P) := fun i hi ↦
    Set.Ioc_subset_Ioc (ha_mem i hi).1 (by linarith [(ha_mem i hi).2, hdk1_le])
  have hg_cont : Continuous fun t ↦ ‖f (t + dk1) - f t‖ ^ p :=
    (by fun_prop : Continuous fun t ↦ f (t + dk1) - f t).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hg_per : Function.Periodic (fun t ↦ ‖f (t + dk1) - f t‖ ^ p) P := fun t ↦ by
    dsimp only; rw [show t + P + dk1 = (t + dk1) + P by ring, hf_per (t + dk1), hf_per t]
  have hsum_int := sum_setIntegral_Ioc_le_of_pairwiseDisjoint
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hsub (fun _ _ ↦ measurableSet_Ioc) ha_disj
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * P),
    integral_two_mul_period_eq hg_per hP.le (hg_cont.intervalIntegrable 0 P),
    ← lpNormOn_rpow_eq_integral_of_continuous
      (by fun_prop : Continuous fun t ↦ f (t + dk1) - f t) hp0 hP.le]
    at hsum_int
  rw [← Finset.mul_sum] at h2
  have hpow_le : ∑ i ∈ S, ‖steklovAvg f dk1 (a i) - steklovAvg f (dyadicStep P k) (a i)‖ ^ p ≤
      (2 : ℝ) ^ (1 - p) * dk1⁻¹ * lpModulus p f P dk1 ^ p :=
    calc ∑ i ∈ S, ‖steklovAvg f dk1 (a i) - steklovAvg f (dyadicStep P k) (a i)‖ ^ p
        ≤ (2 : ℝ) ^ (-p) * dk1⁻¹ *
            ∑ i ∈ S, ∫ t in Set.Ioc (a i) (a i + dk1), ‖f (t + dk1) - f t‖ ^ p := h2
      _ ≤ (2 : ℝ) ^ (-p) * dk1⁻¹ * (2 * lpNormOn p (fun t ↦ f (t + dk1) - f t) P ^ p) :=
          mul_le_mul_of_nonneg_left hsum_int (by positivity)
      _ ≤ (2 : ℝ) ^ (-p) * dk1⁻¹ * (2 * lpModulus p f P dk1 ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (lpNormOn_nonneg _ _ _)
            (lpNormOn_sub_le_lpModulus_of_continuous hf_cont ⟨hdk1, le_rfl⟩) hp0.le) zero_le_two)
            (by positivity)
      _ = (2 : ℝ) ^ (1 - p) * dk1⁻¹ * lpModulus p f P dk1 ^ p := by
          have h2eq : (2 : ℝ) ^ (-p) * 2 = (2 : ℝ) ^ (1 - p) := by
            conv_rhs => rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
            ring
          calc (2 : ℝ) ^ (-p) * dk1⁻¹ * (2 * lpModulus p f P dk1 ^ p)
              = ((2 : ℝ) ^ (-p) * 2) * dk1⁻¹ * lpModulus p f P dk1 ^ p := by ring
            _ = (2 : ℝ) ^ (1 - p) * dk1⁻¹ * lpModulus p f P dk1 ^ p := by rw [h2eq]
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    hpow_le (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpModulus_nonneg _ _ _ _) _),
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hdk1.le),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    sub_mul, one_mul, mul_one_div_cancel hp0.ne',
    ← Real.rpow_neg_one, ← Real.rpow_mul hdk1.le, neg_one_mul, show -(1 / p) = -1 / p by ring,
    ← Real.rpow_mul (lpModulus_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
    Real.rpow_one, mul_assoc] at hrpow
  exact hrpow

private lemma steklovAvg_telescoping_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {P : ℝ} (x y : ℝ) {m0 K : ℕ} (hm0K : m0 ≤ K) :
    ‖steklovAvg f (dyadicStep P (K + 1)) y - steklovAvg f (dyadicStep P (K + 1)) x‖ ≤
      ‖steklovAvg f (dyadicStep P m0) y - steklovAvg f (dyadicStep P m0) x‖ +
        (∑ k ∈ Finset.Ico m0 (K + 1),
            ‖steklovAvg f (dyadicStep P (k + 1)) x - steklovAvg f (dyadicStep P k) x‖ +
          ∑ k ∈ Finset.Ico m0 (K + 1),
            ‖steklovAvg f (dyadicStep P (k + 1)) y - steklovAvg f (dyadicStep P k) y‖) := by
  let Sx : ℕ → E := fun k ↦ steklovAvg f (dyadicStep P k) x
  let Sy : ℕ → E := fun k ↦ steklovAvg f (dyadicStep P k) y
  have hsy := Finset.sum_Ico_eq_sub (f := fun k ↦ Sy (k + 1) - Sy k) (hm0K.trans (Nat.le_succ K))
  have hsx := Finset.sum_Ico_eq_sub (f := fun k ↦ Sx (k + 1) - Sx k) (hm0K.trans (Nat.le_succ K))
  rw [Finset.sum_range_sub (f := Sy), Finset.sum_range_sub (f := Sy)] at hsy
  rw [Finset.sum_range_sub (f := Sx), Finset.sum_range_sub (f := Sx)] at hsx
  have htel : Sy (K + 1) - Sx (K + 1) = (Sy m0 - Sx m0) +
      (∑ k ∈ Finset.Ico m0 (K + 1), (Sy (k + 1) - Sy k) -
        ∑ k ∈ Finset.Ico m0 (K + 1), (Sx (k + 1) - Sx k)) := by
    rw [hsy, hsx]; abel
  change ‖Sy (K + 1) - Sx (K + 1)‖ ≤ _
  rw [htel]
  calc ‖(Sy m0 - Sx m0) +
          (∑ k ∈ Finset.Ico m0 (K + 1), (Sy (k + 1) - Sy k) -
            ∑ k ∈ Finset.Ico m0 (K + 1), (Sx (k + 1) - Sx k))‖
      ≤ ‖Sy m0 - Sx m0‖ +
          (‖∑ k ∈ Finset.Ico m0 (K + 1), (Sy (k + 1) - Sy k)‖ +
            ‖∑ k ∈ Finset.Ico m0 (K + 1), (Sx (k + 1) - Sx k)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ ‖Sy m0 - Sx m0‖ +
          (∑ k ∈ Finset.Ico m0 (K + 1), ‖Sx (k + 1) - Sx k‖ +
            ∑ k ∈ Finset.Ico m0 (K + 1), ‖Sy (k + 1) - Sy k‖) := by
        linarith [norm_sum_le (Finset.Ico m0 (K + 1)) (fun k ↦ Sy (k + 1) - Sy k),
          norm_sum_le (Finset.Ico m0 (K + 1)) (fun k ↦ Sx (k + 1) - Sx k)]

private lemma steklovAvg_filter_succ_sub_lp_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P) {n : ℕ} {u : ℕ → ℝ}
    (hu_strict : StrictMonoOn u (Set.Iic n)) (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P)
    {m' : ℕ → ℕ} (hm'_lt : ∀ i ∈ Finset.range n, dyadicStep P (m' i + 1) < u (i + 1) - u i)
    (k : ℕ) :
    (∑ i ∈ Finset.range n, (if m' i ≤ k then ‖steklovAvg f (dyadicStep P (k + 1)) (u i) -
          steklovAvg f (dyadicStep P k) (u i)‖ else 0) ^ p) ^ (1 / p) ≤
        (2 : ℝ) ^ (1 / p - 1) *
          (dyadicStep P (k + 1) ^ (-1 / p) * lpModulus p f P (dyadicStep P (k + 1))) ∧
      (∑ i ∈ Finset.range n, (if m' i ≤ k then
            ‖steklovAvg f (dyadicStep P (k + 1)) (u (i + 1)) -
              steklovAvg f (dyadicStep P k) (u (i + 1))‖ else 0) ^ p) ^ (1 / p) ≤
        (2 : ℝ) ^ (1 / p - 1) *
          (dyadicStep P (k + 1) ^ (-1 / p) * lpModulus p f P (dyadicStep P (k + 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let S := (Finset.range n).filter fun i ↦ m' i ≤ k
  have hstep : ∀ i ∈ S, ∀ j ∈ S, i < j →
      u i + dyadicStep P (k + 1) ≤ u j ∧
        u (i + 1) + dyadicStep P (k + 1) ≤ u (j + 1) := by
    intro i hi j hj hlt
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    have hgap_i := (dyadicStep_antitone hP.le (Nat.add_le_add_right hi.2 1)).trans_lt
      (hm'_lt i (Finset.mem_range.mpr hi.1))
    have hgap_j := (dyadicStep_antitone hP.le (Nat.add_le_add_right hj.2 1)).trans_lt
      (hm'_lt j (Finset.mem_range.mpr hj.1))
    have hle : u (i + 1) ≤ u j := hu_strict.monotoneOn
      (Set.mem_Iic.mpr hi.1) (Set.mem_Iic.mpr hj.1.le) (Nat.add_one_le_iff.mpr hlt)
    exact ⟨by linarith, by linarith⟩
  have hbound : ∀ {a : ℕ → ℝ}, (∀ i ∈ S, a i ∈ Set.Icc 0 P) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → a i + dyadicStep P (k + 1) ≤ a j) →
      (∑ i ∈ Finset.range n, (if m' i ≤ k then
            ‖steklovAvg f (dyadicStep P (k + 1)) (a i) -
              steklovAvg f (dyadicStep P k) (a i)‖ else 0) ^ p) ^ (1 / p) ≤
        (2 : ℝ) ^ (1 / p - 1) *
          (dyadicStep P (k + 1) ^ (-1 / p) * lpModulus p f P (dyadicStep P (k + 1))) := by
    intro a ha_mem ha_step
    have h1 : ∑ i ∈ Finset.range n, (if m' i ≤ k then
            ‖steklovAvg f (dyadicStep P (k + 1)) (a i) -
              steklovAvg f (dyadicStep P k) (a i)‖ else 0) ^ p =
        ∑ i ∈ S, ‖steklovAvg f (dyadicStep P (k + 1)) (a i) -
          steklovAvg f (dyadicStep P k) (a i)‖ ^ p := by
      simp only [S, apply_ite (· ^ p), Real.zero_rpow hp0.ne', Finset.sum_filter]
    rw [h1]
    refine steklovAvg_succ_sub_lp_bound hp hP hf_cont hf_per ha_mem fun i hi j hj hij ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.disjoint_left.mpr fun _ ht1 ht2 ↦
        not_lt_of_ge (ht1.2.trans (ha_step i hi j hj hlt)) ht2.1
    · exact Set.disjoint_left.mpr fun _ ht1 ht2 ↦
        not_lt_of_ge (ht2.2.trans (ha_step j hj i hi hlt)) ht1.1
  exact ⟨hbound (fun i hi ↦ hu_mem i (Set.mem_Iic.mpr
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le))
      (fun i hi j hj hlt ↦ (hstep i hi j hj hlt).1),
    hbound (fun i hi ↦ hu_mem (i + 1) (Set.mem_Iic.mpr
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)))
      (fun i hi j hj hlt ↦ (hstep i hi j hj hlt).2)⟩

private lemma terekhin_chain_steklov_real_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    {n : ℕ} {u : ℕ → ℝ} (hu_strict : StrictMonoOn u (Set.Iic n))
    (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P) {m' : ℕ → ℕ} {M K : ℕ}
    (hm'_lt : ∀ i ∈ Finset.range n, dyadicStep P (m' i + 1) < u (i + 1) - u i)
    (hm'_le : ∀ i ∈ Finset.range n, u (i + 1) - u i ≤ dyadicStep P (m' i))
    (hm'_le_M : ∀ i ∈ Finset.range n, m' i ≤ M) (hMK : M ≤ K) :
    (∑ i ∈ Finset.range n, ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
        steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ^ p) ^ (1 / p) ≤
      (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) * ∑ m0 ∈ Finset.Icc 1 (K + 1),
        dyadicStep P m0 ^ (-1 / p) * lpModulus p f P (dyadicStep P m0) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  let Φ : ℕ → ℝ := fun m0 ↦ dyadicStep P m0 ^ (-1 / p) * lpModulus p f P (dyadicStep P m0)
  have hΦ_nn : ∀ m0, 0 ≤ Φ m0 := fun m0 ↦
    mul_nonneg (Real.rpow_nonneg (dyadicStep_pos hP m0).le _) (lpModulus_nonneg _ _ _ _)
  let A : ℕ → ℕ → ℝ := fun k i ↦
    if m' i = k then ‖steklovAvg f (dyadicStep P k) (u (i + 1)) -
      steklovAvg f (dyadicStep P k) (u i)‖ else 0
  let B : ℕ → ℕ → ℝ := fun k i ↦
    if m' i ≤ k then ‖steklovAvg f (dyadicStep P (k + 1)) (u i) -
      steklovAvg f (dyadicStep P k) (u i)‖ else 0
  let C : ℕ → ℕ → ℝ := fun k i ↦
    if m' i ≤ k then ‖steklovAvg f (dyadicStep P (k + 1)) (u (i + 1)) -
      steklovAvg f (dyadicStep P k) (u (i + 1))‖ else 0
  have hpt : ∀ i ∈ Finset.range n,
      ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
          steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ≤
        ∑ k ∈ Finset.range (K + 1), A k i +
          (∑ k ∈ Finset.range (K + 1), B k i + ∑ k ∈ Finset.range (K + 1), C k i) := by
    intro i hi
    have hmiK : m' i ≤ K := (hm'_le_M i hi).trans hMK
    have hA_eq : ∑ k ∈ Finset.range (K + 1), A k i =
        ‖steklovAvg f (dyadicStep P (m' i)) (u (i + 1)) -
          steklovAvg f (dyadicStep P (m' i)) (u i)‖ := by
      rw [Finset.sum_eq_single (m' i)]
      · simp [A]
      · intro k _ hkne; simp [A, hkne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmiK)) hnot
    have hfilter_eq : ∀ g : ℕ → ℝ,
        ∑ k ∈ Finset.range (K + 1), (if m' i ≤ k then g k else 0) =
          ∑ k ∈ Finset.Ico (m' i) (K + 1), g k := fun g ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hA_eq, show ∑ k ∈ Finset.range (K + 1), B k i = _ from hfilter_eq _,
      show ∑ k ∈ Finset.range (K + 1), C k i = _ from hfilter_eq _]
    exact steklovAvg_telescoping_le f (u i) (u (i + 1)) hmiK
  have hA_nn : ∀ k ∈ Finset.range (K + 1), ∀ i ∈ Finset.range n, 0 ≤ A k i := by
    intro k _ i _; dsimp only [A]; split_ifs <;> positivity
  have hB_nn : ∀ k ∈ Finset.range (K + 1), ∀ i ∈ Finset.range n, 0 ≤ B k i := by
    intro k _ i _; dsimp only [B]; split_ifs <;> positivity
  have hC_nn : ∀ k ∈ Finset.range (K + 1), ∀ i ∈ Finset.range n, 0 ≤ C k i := by
    intro k _ i _; dsimp only [C]; split_ifs <;> positivity
  have hsum_A : ∀ k ∈ Finset.range (K + 1),
      (∑ i ∈ Finset.range n, A k i ^ p) ^ (1 / p) ≤ Φ k := fun k _ ↦ by
    have h1 : ∑ i ∈ Finset.range n, A k i ^ p =
        ∑ i ∈ (Finset.range n).filter (fun i ↦ m' i = k),
          ‖steklovAvg f (dyadicStep P k) (u (i + 1)) -
              steklovAvg f (dyadicStep P k) (u i)‖ ^ p := by
      simp only [A, apply_ite (· ^ p), Real.zero_rpow hp0.ne', Finset.sum_filter]
    rw [h1]
    exact steklovAvg_diag_lp_bound hp hP hf_cont hu_strict hu_mem hm'_le k
  have hsum_B : ∀ k ∈ Finset.range (K + 1),
      (∑ i ∈ Finset.range n, B k i ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * Φ (k + 1) :=
    fun k _ ↦ (steklovAvg_filter_succ_sub_lp_bound hp hP hf_cont hf_per
      hu_strict hu_mem hm'_lt k).1
  have hsum_C : ∀ k ∈ Finset.range (K + 1),
      (∑ i ∈ Finset.range n, C k i ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * Φ (k + 1) :=
    fun k _ ↦ (steklovAvg_filter_succ_sub_lp_bound hp hP hf_cont hf_per
      hu_strict hu_mem hm'_lt k).2
  have hMink_top :
      (∑ i ∈ Finset.range n, ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
          steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ^ p) ^ (1 / p) ≤
        ∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, A k i ^ p) ^ (1 / p) +
          (∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, B k i ^ p) ^ (1 / p) +
            ∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, C k i ^ p) ^ (1 / p)) := by
    have h1 := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt i hi) hp0.le)
      (one_div_nonneg.mpr hp0.le)
    have h2 := Real.Lp_add_le_of_nonneg (Finset.range n) hp1
      (fun i hi ↦ Finset.sum_nonneg fun k hk ↦ hA_nn k hk i hi)
      (fun i hi ↦ add_nonneg (Finset.sum_nonneg fun k hk ↦ hB_nn k hk i hi)
        (Finset.sum_nonneg fun k hk ↦ hC_nn k hk i hi))
    have h3 := Real.Lp_add_le_of_nonneg (Finset.range n) hp1
      (fun i hi ↦ Finset.sum_nonneg fun k hk ↦ hB_nn k hk i hi)
      (fun i hi ↦ Finset.sum_nonneg fun k hk ↦ hC_nn k hk i hi)
    exact h1.trans (h2.trans (add_le_add
      (lp_sum_le_sum_lp (Finset.range n) (Finset.range (K + 1)) A hA_nn hp1)
      (h3.trans (add_le_add
        (lp_sum_le_sum_lp (Finset.range n) (Finset.range (K + 1)) B hB_nn hp1)
        (lp_sum_le_sum_lp (Finset.range n) (Finset.range (K + 1)) C hC_nn hp1)))))
  let SΦ := ∑ m0 ∈ Finset.Icc 1 (K + 1), Φ m0
  have h0_eq : Φ 0 = (2 : ℝ) ^ (-1 / p) * Φ 1 := by
    dsimp only [Φ]
    have hdp : dyadicStep P 0 = 2 * dyadicStep P 1 := dyadicStep_succ P 0
    have hhalf : P / 2 = dyadicStep P 1 := by linarith [dyadicStep_zero P]
    calc dyadicStep P 0 ^ (-1 / p) * lpModulus p f P (dyadicStep P 0)
        = (2 * dyadicStep P 1) ^ (-1 / p) * lpModulus p f P P := by
            nth_rw 1 [hdp]; rw [dyadicStep_zero]
      _ = (2 : ℝ) ^ (-1 / p) * dyadicStep P 1 ^ (-1 / p) * lpModulus p f P (P / 2) := by
          rw [Real.mul_rpow (by norm_num) (dyadicStep_pos hP 1).le,
            lpModulus_self_eq_half hf_per p]
      _ = (2 : ℝ) ^ (-1 / p) * Φ 1 := by rw [hhalf, mul_assoc]
  have hA_split : ∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, A k i ^ p) ^ (1 / p) ≤
      (1 + (2 : ℝ) ^ (-1 / p)) * SΦ := by
    have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    calc ∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, A k i ^ p) ^ (1 / p)
        ≤ ∑ k ∈ Finset.range (K + 1), Φ k := Finset.sum_le_sum hsum_A
      _ = Φ 0 + ∑ k ∈ Finset.Icc 1 K, Φ k := by rw [hrange, Finset.sum_insert (by simp)]
      _ ≤ (2 : ℝ) ^ (-1 / p) * SΦ + SΦ := by
          refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.le_succ K)) fun m0 _ _ ↦ hΦ_nn m0)
          rw [h0_eq]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun m0 _ ↦ hΦ_nn m0)
            (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 K⟩)) (by positivity)
      _ = (1 + (2 : ℝ) ^ (-1 / p)) * SΦ := by ring
  have hshift_Icc : ∑ k ∈ Finset.range (K + 1), Φ (k + 1) = SΦ := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' Φ 0 (K + 1) 1, zero_add]; rfl
  have hB_split : ∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, B k i ^ p) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p - 1) * SΦ :=
    (Finset.sum_le_sum hsum_B).trans_eq (by rw [← Finset.mul_sum, hshift_Icc])
  have hC_split : ∑ k ∈ Finset.range (K + 1), (∑ i ∈ Finset.range n, C k i ^ p) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p - 1) * SΦ :=
    (Finset.sum_le_sum hsum_C).trans_eq (by rw [← Finset.mul_sum, hshift_Icc])
  have h2p : (2 : ℝ) ^ (1 / p - 1) + (2 : ℝ) ^ (1 / p - 1) = (2 : ℝ) ^ (1 / p) := by
    rw [← two_mul, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
  calc (∑ i ∈ Finset.range n, ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
        steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ^ p) ^ (1 / p)
      ≤ (1 + (2 : ℝ) ^ (-1 / p)) * SΦ +
          ((2 : ℝ) ^ (1 / p - 1) * SΦ + (2 : ℝ) ^ (1 / p - 1) * SΦ) :=
        hMink_top.trans (add_le_add hA_split (add_le_add hB_split hC_split))
    _ = (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) * SΦ := by rw [← h2p]; ring

private lemma terekhin_chain_steklov_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    {n : ℕ} {u : ℕ → ℝ} (hu_strict : StrictMonoOn u (Set.Iic n))
    (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc 0 P) :
    (∑ i ∈ Finset.range n, ‖f (u (i + 1)) - f (u i)‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (terekhinConst p) *
        ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases Nat.eq_zero_or_pos n with rfl | _hn_pos
  · simp [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  have hscale : ∀ i ∈ Finset.range n,
      ∃ m : ℕ, dyadicStep P (m + 1) < u (i + 1) - u i ∧ u (i + 1) - u i ≤ dyadicStep P m := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt := hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)
    have hdP : u (i + 1) - u i ≤ P := by
      linarith [(hu_mem i (Set.mem_Iic.mpr hi.le)).1, (hu_mem (i + 1) (Set.mem_Iic.mpr hi)).2]
    exact exists_dyadicStep_between (sub_pos.mpr hlt) hdP
  choose m hm_lt hm_le using hscale
  let M : ℕ := (Finset.range n).sup fun i ↦ if hi : i ∈ Finset.range n then m i hi else 0
  let m' : ℕ → ℕ := fun i ↦ if hi : i ∈ Finset.range n then m i hi else 0
  have hm'_lt : ∀ i ∈ Finset.range n, dyadicStep P (m' i + 1) < u (i + 1) - u i := fun i hi ↦ by
    dsimp only [m']; split_ifs; exact hm_lt i hi
  have hm'_le : ∀ i ∈ Finset.range n, u (i + 1) - u i ≤ dyadicStep P (m' i) := fun i hi ↦ by
    dsimp only [m']; split_ifs; exact hm_le i hi
  have hm'_le_M : ∀ i ∈ Finset.range n, m' i ≤ M := fun i hi ↦
    Finset.le_sup (f := fun j ↦ if hj : j ∈ Finset.range n then m j hj else 0) hi
  let Φ : ℕ → ℝ := fun m0 ↦ dyadicStep P m0 ^ (-1 / p) * lpModulus p f P (dyadicStep P m0)
  have hΦ_nonneg : ∀ m0, 0 ≤ Φ m0 := fun m0 ↦
    mul_nonneg (Real.rpow_nonneg (dyadicStep_pos hP m0).le _) (lpModulus_nonneg _ _ _ _)
  have hK_bound : ∀ K : ℕ, M ≤ K →
      (∑ i ∈ Finset.range n, ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
          steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ^ p) ^ (1 / p) ≤
        (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) * ∑ m0 ∈ Finset.Icc 1 (K + 1), Φ m0 :=
    fun K hMK ↦ terekhin_chain_steklov_real_bound hp hP hf_cont hf_per hu_strict hu_mem
      hm'_lt hm'_le hm'_le_M hMK
  have hK_enn : ∀ K : ℕ, M ≤ K →
      (∑ i ∈ Finset.range n,
        ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
            steklovAvg f (dyadicStep P (K + 1)) (u i)‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (terekhinConst p) *
          ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
    intro K hMK
    have hreal := ENNReal.ofReal_le_ofReal (hK_bound K hMK)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n,
        ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
            steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have hlhs_eq :
        ENNReal.ofReal ((∑ i ∈ Finset.range n,
            ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
                steklovAvg f (dyadicStep P (K + 1)) (u i)‖ ^ p) ^ (1 / p)) =
          (∑ i ∈ Finset.range n,
            ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
                steklovAvg f (dyadicStep P (K + 1)) (u i)‖ₑ ^ p) ^ (1 / p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hsum_nn (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p]
      congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    have hrhs_eq :
        ENNReal.ofReal ((1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) *
            ∑ m0 ∈ Finset.Icc 1 (K + 1), Φ m0) =
          ENNReal.ofReal (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) *
            ∑ m0 ∈ Finset.Icc 1 (K + 1),
              ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) * eLpModulus p f P (dyadicStep P m0) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun m0 _ ↦ hΦ_nonneg m0]
      congr 1
      refine Finset.sum_congr rfl fun m0 _ ↦ ?_
      dsimp only [Φ]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicStep_pos hP m0).le _), lpModulus_def,
        ENNReal.ofReal_toReal (eLpModulus_lt_top_of_continuous hf_cont p P _).ne]
    rw [hlhs_eq, hrhs_eq] at hreal
    refine hreal.trans ?_
    calc ENNReal.ofReal (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) *
            ∑ m0 ∈ Finset.Icc 1 (K + 1),
              ENNReal.ofReal (dyadicStep P m0 ^ (-1 / p)) * eLpModulus p f P (dyadicStep P m0)
        ≤ ENNReal.ofReal (1 + (2 : ℝ) ^ (-1 / p) + (2 : ℝ) ^ (1 / p)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
              ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t) :=
          mul_le_mul_of_nonneg_left (sum_dyadic_step_modulus_le_lintegral hp hP f K) zero_le
      _ = ENNReal.ofReal (terekhinConst p) *
            ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), terekhinConst_def]
  have htend : Tendsto
      (fun K : ℕ ↦ (∑ i ∈ Finset.range n,
        ‖steklovAvg f (dyadicStep P (K + 1)) (u (i + 1)) -
            steklovAvg f (dyadicStep P (K + 1)) (u i)‖ₑ ^ p) ^ (1 / p))
      atTop (𝓝 ((∑ i ∈ Finset.range n, ‖f (u (i + 1)) - f (u i)‖ₑ ^ p) ^ (1 / p))) := by
    refine (tendsto_finsetSum _ fun i _ ↦ ?_).ennrpow_const (1 / p)
    have ht1 := (tendsto_steklovAvg_dyadic hf_cont hP (u (i + 1))).comp (tendsto_add_atTop_nat 1)
    have ht0 := (tendsto_steklovAvg_dyadic hf_cont hP (u i)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, eDist_eq_eNorm_sub] using (ht1.edist ht0).ennrpow_const p
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨M, hK_enn⟩)

/-- Terekhin's Besov-to-Wiener $p$-variation embedding in `ℝ≥0∞` (`lintegral`) form for
any continuous `P`-periodic function `f : ℝ → E` and `1 < p`. -/
theorem ePVariationOn_le_terekhin_lintegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P) :
    ePVariationOn p f (Set.Icc 0 P) ^ (1 / p) ≤
      ENNReal.ofReal (terekhinConst p) *
        ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [one_div]
  refine (ENNReal.rpow_inv_le_iff hp0).mpr ?_
  rw [ePVariationOn_eq_strictMonoOn hp0 f (Set.Icc 0 P)]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  have hchain := terekhin_chain_steklov_bound hp hP hf_cont hf_per hu_strict hu_mem
  have hpow := ENNReal.rpow_le_rpow hchain hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  simpa only [eDist_eq_eNorm_sub] using hpow

private lemma lintegral_terekhin_eq_ofReal_integral {E : Type*} [NormedAddCommGroup E]
    {p P : ℝ} (hP : 0 < P) {f : ℝ → E} (hf_cont : Continuous f)
    (hint : IntegrableOn (fun t ↦ t ^ (-1 / p) * lpModulus p f P t / t) (Set.Ioc 0 P)) :
    ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t =
      ENNReal.ofReal (∫ t in (0 : ℝ)..P, t ^ (-1 / p) * lpModulus p f P t / t) := by
  have hcongr : ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) / t) * eLpModulus p f P t =
      ∫⁻ t in Set.Ioc 0 P, ENNReal.ofReal (t ^ (-1 / p) * lpModulus p f P t / t) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have h1 : eLpModulus p f P t = ENNReal.ofReal (lpModulus p f P t) :=
      (ENNReal.ofReal_toReal (eLpModulus_lt_top_of_continuous hf_cont p P t).ne).symm
    rw [h1, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ht.1.le _) ht.1.le)]
    congr 1; ring
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 P)]
      (fun t ↦ t ^ (-1 / p) * lpModulus p f P t / t) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (lpModulus_nonneg _ _ _ _)) ht.1.le
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn, intervalIntegral.integral_of_le hP.le]

/-- Terekhin's finiteness criterion: if `f : ℝ → E` is continuous, `P`-periodic (`0 < P`),
`1 < p`, and `t ↦ t ^ (-1 / p) * lpModulus p f P t / t` is integrable on `(0, P]`, then `f` has
finite $p$-variation on `[0, P]`. -/
theorem hasFinitePVariationOn_of_terekhin_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    (hint : IntegrableOn (fun t ↦ t ^ (-1 / p) * lpModulus p f P t / t) (Set.Ioc 0 P)) :
    HasFinitePVariationOn p f (Set.Icc 0 P) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hle := ePVariationOn_le_terekhin_lintegral hp hP hf_cont hf_per
  rw [lintegral_terekhin_eq_ofReal_integral hP hf_cont hint] at hle
  have htop : ePVariationOn p f (Set.Icc 0 P) ^ (1 / p) < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le htop.ne
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  exact hasFinitePVariationOn_iff_lt_top.mpr hpow

/-- Quantitative real Besov-to-Wiener $p$-variation bound (`terekhinConst p` times the
integral of `t ^ (-1 / p) * lpModulus p f P t / t` over `0..P`). -/
theorem pVariationSeminorm_le_terekhin_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p P : ℝ} (hp : 1 < p) (hP : 0 < P) {f : ℝ → E}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    (hint : IntegrableOn (fun t ↦ t ^ (-1 / p) * lpModulus p f P t / t) (Set.Ioc 0 P)) :
    pVariationSeminorm p f (Set.Icc 0 P) ≤
      terekhinConst p * ∫ t in (0 : ℝ)..P, t ^ (-1 / p) * lpModulus p f P t / t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfin := hasFinitePVariationOn_of_terekhin_integrableOn hp hP hf_cont hf_per hint
  have hle := ePVariationOn_le_terekhin_lintegral hp hP hf_cont hf_per
  rw [lintegral_terekhin_eq_ofReal_integral hP hf_cont hint,
    ← ofReal_pVariationSeminorm hp0 hfin,
    ← ENNReal.ofReal_mul (terekhinConst_pos p).le] at hle
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..P, t ^ (-1 / p) * lpModulus p f P t / t := by
    rw [intervalIntegral.integral_of_le hP.le]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (lpModulus_nonneg _ _ _ _)) ht.1.le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (terekhinConst_pos p).le hint_nn)).mp hle

/-- Existential-constant form of Terekhin's Besov-to-Wiener embedding: for `1 < p`, there is
`C > 0` (independent of `P` and `f`) bounding `pVariationSeminorm p f (Set.Icc 0 P)` by
`C * ∫ t in 0..P, t ^ (-1 / p) * lpModulus p f P t / t`. -/
theorem exists_pVariationSeminorm_le_terekhin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ {P : ℝ}, 0 < P → ∀ {f : ℝ → E}, Continuous f → Function.Periodic f P →
      IntegrableOn (fun t ↦ t ^ (-1 / p) * lpModulus p f P t / t) (Set.Ioc 0 P) →
        HasFinitePVariationOn p f (Set.Icc 0 P) ∧
          pVariationSeminorm p f (Set.Icc 0 P) ≤
            C * ∫ t in (0 : ℝ)..P, t ^ (-1 / p) * lpModulus p f P t / t :=
  ⟨terekhinConst p, terekhinConst_pos p, fun {_} hP {_} hf_cont hf_per hint ↦
    ⟨hasFinitePVariationOn_of_terekhin_integrableOn hp hP hf_cont hf_per hint,
      pVariationSeminorm_le_terekhin_integral hp hP hf_cont hf_per hint⟩⟩

end Terekhin

end Papers.arxiv_2608_21146
