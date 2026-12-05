module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_15974.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Density

/-!
# Multi-Dimensional Median-of-Means Kernel Density Estimators and Hölder Bias

Defines block KDEs (`kdeBlock`), the continuous MoM-KDE (`momKDE`), the mass-normalized MoM-KDE
(`normalizedMomKDE`), Hölder kernels and densities (`IsHolderDensityKernel`, `IsHolderDensity`),
the tent kernel instantiation (`tentDensityKernel`), and the $O(h^\beta)$ smoothing bias bound
(`abs_integral_kdeBlock_sub_le`) for `arXiv:2610.15974v1` (Section 4).

## Main declarations

* `Papers.«arxiv-2610.15974».kdeBlock`, `Papers.«arxiv-2610.15974».momKDE`,
  `Papers.«arxiv-2610.15974».normalizedMomKDE`
* `Papers.«arxiv-2610.15974».IsHolderDensityKernel`, `Papers.«arxiv-2610.15974».IsHolderDensity`,
  `Papers.«arxiv-2610.15974».tentDensityKernel`
* `Papers.«arxiv-2610.15974».kdeSmoothedDensity`,
  `Papers.«arxiv-2610.15974».abs_integral_kdeBlock_sub_le`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 4
(`\label{sec:KDE}`, `\label{eq:KDEbias}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section KDEAndBias

/-- Parzen–Rosenblatt kernel density estimate on the `l`-th consecutive block of size `B` with
bandwidth `h` for an `ℝ^d`-valued sequence `X`:
`kdeBlock B h Ker X l x ω =`
`(B * h ^ d)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Ker (h⁻¹ • (x - X (l * B + j) ω))`. -/
noncomputable def kdeBlock {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ) (Ker : (Fin d → ℝ) → ℝ)
    (X : ℕ → Ω → (Fin d → ℝ)) (l : ℕ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  ((B : ℝ) * h ^ d)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Ker (h⁻¹ • (x - X (l * B + j) ω))

/-- Definitional equality for `Papers.«arxiv-2610.15974».kdeBlock`. -/
lemma kdeBlock_def {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ) (Ker : (Fin d → ℝ) → ℝ)
    (X : ℕ → Ω → (Fin d → ℝ)) :
    kdeBlock B h Ker X = fun l x ω ↦
      ((B : ℝ) * h ^ d)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Ker (h⁻¹ • (x - X (l * B + j) ω)) := rfl

@[simp, grind =]
lemma kdeBlock_apply {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ) (Ker : (Fin d → ℝ) → ℝ)
    (X : ℕ → Ω → (Fin d → ℝ)) (l : ℕ) (x : Fin d → ℝ) (ω : Ω) :
    kdeBlock B h Ker X l x ω =
      ((B : ℝ) * h ^ d)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Ker (h⁻¹ • (x - X (l * B + j) ω)) := rfl

/-- Pointwise nonnegativity of `kdeBlock` when `Ker ≥ 0` and `0 ≤ h`. -/
theorem kdeBlock_nonneg {Ω : Type*} {d : ℕ} {B : ℕ} {h : ℝ} {Ker : (Fin d → ℝ) → ℝ}
    (hKer : ∀ u, 0 ≤ Ker u) (hh : 0 ≤ h) (X : ℕ → Ω → (Fin d → ℝ))
    (l : ℕ) (x : Fin d → ℝ) (ω : Ω) :
    0 ≤ kdeBlock B h Ker X l x ω := by
  rw [kdeBlock_apply]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg B) (pow_nonneg hh d)))
    (Finset.sum_nonneg fun _ _ ↦ hKer _)

/-- Spatial continuity of `x ↦ kdeBlock B h Ker X l x ω` for continuous `Ker`. -/
@[fun_prop]
theorem continuous_kdeBlock {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : Continuous Ker) (X : ℕ → Ω → (Fin d → ℝ)) (l : ℕ) (ω : Ω) :
    Continuous (fun x ↦ kdeBlock B h Ker X l x ω) := by
  simp only [kdeBlock_apply]; fun_prop

/-- Spatial Borel measurability of `x ↦ kdeBlock B h Ker X l x ω` for measurable `Ker`. -/
theorem measurable_kdeBlock_space {Ω : Type*} {d : ℕ} (B : ℕ) (h : ℝ) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : Measurable Ker) (X : ℕ → Ω → (Fin d → ℝ)) (l : ℕ) (ω : Ω) :
    Measurable (fun x ↦ kdeBlock B h Ker X l x ω) := by
  simp only [kdeBlock_apply]
  exact measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦
    hKer.comp (by fun_prop : Continuous fun x : Fin d → ℝ ↦ h⁻¹ • (x - X (l * B + j) ω)).measurable

/-- Sample-space Borel measurability of `ω ↦ kdeBlock B h Ker X l x ω` for measurable `Ker` and `X`.
-/
theorem measurable_kdeBlock_sample {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ℕ) (h : ℝ)
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Measurable Ker)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ t, Measurable (X t)) (l : ℕ) (x : Fin d → ℝ) :
    Measurable (kdeBlock B h Ker X l x) := by
  simp only [kdeBlock_def]
  exact measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦
    hKer.comp (((by fun_prop : Continuous fun y : Fin d → ℝ ↦ h⁻¹ • (x - y)).measurable).comp
      (hX (l * B + j)))

private lemma integrable_comp_inv_smul_sub {d : ℕ} {Ker : (Fin d → ℝ) → ℝ}
    (hKer : Integrable Ker volume) {h : ℝ} (hh : 0 < h) (y : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ Ker (h⁻¹ • (x - y))) volume :=
  (hKer.comp_smul (inv_ne_zero hh.ne')).comp_sub_right y

private lemma integral_comp_inv_smul_sub {d : ℕ} (Ker : (Fin d → ℝ) → ℝ)
    {h : ℝ} (hh : 0 < h) (y : Fin d → ℝ) :
    ∫ x : Fin d → ℝ, Ker (h⁻¹ • (x - y)) = h ^ d * ∫ u : Fin d → ℝ, Ker u := by
  rw [integral_sub_right_eq_self (fun z : Fin d → ℝ ↦ Ker (h⁻¹ • z)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume Ker hh.le, Module.finrank_fin_fun ℝ,
    smul_eq_mul]

/-- Spatial Lebesgue integrability of `x ↦ kdeBlock B h Ker X l x ω` when `0 < h` and `Ker` is
Lebesgue integrable. -/
theorem integrable_kdeBlock {Ω : Type*} {d : ℕ} (B : ℕ) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Integrable Ker volume)
    (X : ℕ → Ω → (Fin d → ℝ)) (l : ℕ) (ω : Ω) :
    Integrable (fun x ↦ kdeBlock B h Ker X l x ω) volume := by
  simp only [kdeBlock_apply]
  exact (integrable_finsetSum _ fun j _ ↦
    integrable_comp_inv_smul_sub hKer hh (X (l * B + j) ω)).const_mul _

/-- Total spatial Lebesgue integral of `kdeBlock`: for `1 ≤ B`, `0 < h`, and integrable `Ker`,
`∫ x, kdeBlock B h Ker X l x ω = ∫ u, Ker u`. -/
theorem integral_kdeBlock {Ω : Type*} {d : ℕ} {B : ℕ} (hB : 1 ≤ B) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Integrable Ker volume)
    (X : ℕ → Ω → (Fin d → ℝ)) (l : ℕ) (ω : Ω) :
    ∫ x, kdeBlock B h Ker X l x ω = ∫ u, Ker u := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hhd_pos : 0 < h ^ d := pow_pos hh d
  simp only [kdeBlock_apply]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
    integrable_comp_inv_smul_sub hKer hh (X (l * B + j) ω)]
  have hterm : ∀ j ∈ Finset.Icc 1 B,
      (∫ x, Ker (h⁻¹ • (x - X (l * B + j) ω))) = h ^ d * ∫ u, Ker u :=
    fun j _ ↦ integral_comp_inv_smul_sub Ker hh (X (l * B + j) ω)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show B + 1 - 1 = B by omega]
  field_simp [hB_pos.ne', hhd_pos.ne']

/-- Multi-dimensional Median-of-Means kernel density estimator across `K` consecutive blocks of
size `B`, defined using the lower sample median:
`momKDE K B h Ker X x ω = lowerSampleMedian (fun l : Fin K ↦ kdeBlock B h Ker X l.1 x ω)`. -/
noncomputable def momKDE {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  lowerSampleMedian (fun l : Fin K ↦ kdeBlock B h Ker X l.1 x ω)

/-- Definitional equality for `Papers.«arxiv-2610.15974».momKDE`. -/
lemma momKDE_def {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (X : ℕ → Ω → (Fin d → ℝ)) :
    momKDE K B h Ker X = fun x ω ↦
      lowerSampleMedian (fun l : Fin K ↦ kdeBlock B h Ker X l.1 x ω) := rfl

@[simp, grind =]
lemma momKDE_apply {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (x : Fin d → ℝ) (ω : Ω) :
    momKDE K B h Ker X x ω =
      lowerSampleMedian (fun l : Fin K ↦ kdeBlock B h Ker X l.1 x ω) := rfl

/-- Pointwise nonnegativity of `momKDE` when `Ker ≥ 0` and `0 ≤ h`. -/
theorem momKDE_nonneg {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] {B : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} (hKer : ∀ u, 0 ≤ Ker u) (hh : 0 ≤ h)
    (X : ℕ → Ω → (Fin d → ℝ)) (x : Fin d → ℝ) (ω : Ω) :
    0 ≤ momKDE K B h Ker X x ω :=
  le_lowerSampleMedian_of_forall_le fun l ↦ kdeBlock_nonneg hKer hh X l.1 x ω

/-- Spatial continuity of `x ↦ momKDE K B h Ker X x ω` when `Ker` is continuous. -/
@[fun_prop]
theorem continuous_momKDE {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Continuous Ker) (X : ℕ → Ω → (Fin d → ℝ)) (ω : Ω) :
    Continuous (fun x ↦ momKDE K B h Ker X x ω) := by
  simp only [momKDE_apply]
  exact continuous_lowerSampleMedian.comp
    (continuous_pi fun l ↦ continuous_kdeBlock B h hKer X l.1 ω)

/-- Sample-space Borel measurability of `ω ↦ momKDE K B h Ker X x ω` for measurable `Ker` and `X`.
-/
theorem measurable_momKDE_sample {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (K : ℕ) [NeZero K]
    (B : ℕ) (h : ℝ) {Ker : (Fin d → ℝ) → ℝ} (hKer : Measurable Ker)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ t, Measurable (X t)) (x : Fin d → ℝ) :
    Measurable (momKDE K B h Ker X x) := by
  simp only [momKDE_def]
  exact measurable_lowerSampleMedian.comp
    (measurable_pi_iff.mpr fun l ↦ measurable_kdeBlock_sample B h hKer hX l.1 x)

/-- Mass-normalized Median-of-Means kernel density estimator
`normalizedMomKDE K B h Ker X x ω = momKDE K B h Ker X x ω / ∫ u, momKDE K B h Ker X u ω`. -/
noncomputable def normalizedMomKDE {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  momKDE K B h Ker X x ω / ∫ u, momKDE K B h Ker X u ω

/-- Definitional equality for `Papers.«arxiv-2610.15974».normalizedMomKDE`. -/
lemma normalizedMomKDE_def {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (X : ℕ → Ω → (Fin d → ℝ)) :
    normalizedMomKDE K B h Ker X =
      fun x ω ↦ momKDE K B h Ker X x ω / ∫ u, momKDE K B h Ker X u ω := rfl

@[simp, grind =]
lemma normalizedMomKDE_apply {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    (Ker : (Fin d → ℝ) → ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (x : Fin d → ℝ) (ω : Ω) :
    normalizedMomKDE K B h Ker X x ω = momKDE K B h Ker X x ω / ∫ u, momKDE K B h Ker X u ω := rfl

/-- Pointwise nonnegativity of `normalizedMomKDE` when `Ker ≥ 0` and `0 ≤ h`. -/
theorem normalizedMomKDE_nonneg {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] {B : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} (hKer : ∀ u, 0 ≤ Ker u) (hh : 0 ≤ h)
    (X : ℕ → Ω → (Fin d → ℝ)) (x : Fin d → ℝ) (ω : Ω) :
    0 ≤ normalizedMomKDE K B h Ker X x ω :=
  div_nonneg (momKDE_nonneg K hKer hh X x ω)
    (integral_nonneg fun u ↦ momKDE_nonneg K hKer hh X u ω)

/-- Spatial Lebesgue integrability of `normalizedMomKDE` when `momKDE` is integrable. -/
theorem integrable_normalizedMomKDE {Ω : Type*} {d : ℕ} {K : ℕ} [NeZero K] {B : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} {X : ℕ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hint : Integrable (fun u ↦ momKDE K B h Ker X u ω) volume) :
    Integrable (fun x ↦ normalizedMomKDE K B h Ker X x ω) volume :=
  hint.div_const _

/-- Unit total Lebesgue integral of `normalizedMomKDE` whenever `0 < ∫ u, momKDE K B h Ker X u ω`.
-/
theorem integral_normalizedMomKDE_eq_one {Ω : Type*} {d : ℕ} {K : ℕ} [NeZero K] {B : ℕ} {h : ℝ}
    {Ker : (Fin d → ℝ) → ℝ} {X : ℕ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hpos : 0 < ∫ u, momKDE K B h Ker X u ω) :
    ∫ x, normalizedMomKDE K B h Ker X x ω = 1 := by
  simp only [normalizedMomKDE_apply]; rw [integral_div, div_self hpos.ne']

/-- Kernel regularity condition on `ℝ^d` (`Fin d → ℝ` with `ℓ^∞` norm): `Ker` is pointwise
nonnegative, Lebesgue integrable with unit integral, uniformly bounded above by `K_sup`,
`L_Ker`-Lipschitz with respect to `‖·‖`, and has finite `β`-th moment `∫ u, Ker u * ‖u‖ ^ β`. -/
def IsHolderDensityKernel {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (K_sup L_Ker β : ℝ) : Prop :=
  (∀ u, 0 ≤ Ker u) ∧ Integrable Ker volume ∧ (∫ u, Ker u = 1) ∧ (∀ u, Ker u ≤ K_sup) ∧
    (∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖) ∧
    Integrable (fun u ↦ Ker u * ‖u‖ ^ β) volume

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsHolderDensityKernel`. -/
lemma isHolderDensityKernel_def {d : ℕ} (Ker : (Fin d → ℝ) → ℝ) (K_sup L_Ker β : ℝ) :
    IsHolderDensityKernel Ker K_sup L_Ker β =
      ((∀ u, 0 ≤ Ker u) ∧ Integrable Ker volume ∧ (∫ u, Ker u = 1) ∧ (∀ u, Ker u ≤ K_sup) ∧
        (∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖) ∧
        Integrable (fun u ↦ Ker u * ‖u‖ ^ β) volume) := rfl

@[simp, grind =]
lemma isHolderDensityKernel_iff {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ} :
    IsHolderDensityKernel Ker K_sup L_Ker β ↔
      (∀ u, 0 ≤ Ker u) ∧ Integrable Ker volume ∧ (∫ u, Ker u = 1) ∧ (∀ u, Ker u ≤ K_sup) ∧
        (∀ u v, |Ker u - Ker v| ≤ L_Ker * ‖u - v‖) ∧
        Integrable (fun u ↦ Ker u * ‖u‖ ^ β) volume := Iff.rfl

/-- Pointwise nonnegativity of a kernel satisfying `IsHolderDensityKernel`. -/
lemma IsHolderDensityKernel.nonneg {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) (u : Fin d → ℝ) : 0 ≤ Ker u := h.1 u

/-- Lebesgue integrability of a kernel satisfying `IsHolderDensityKernel`. -/
lemma IsHolderDensityKernel.integrable {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) : Integrable Ker volume := h.2.1

/-- Unit integral of a kernel satisfying `IsHolderDensityKernel`. -/
lemma IsHolderDensityKernel.integral_eq_one {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) : ∫ u, Ker u = 1 := h.2.2.1

/-- Uniform upper bound of a kernel satisfying `IsHolderDensityKernel`. -/
lemma IsHolderDensityKernel.le_sup {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) (u : Fin d → ℝ) : Ker u ≤ K_sup := h.2.2.2.1 u

/-- Global Lipschitz bound of a kernel satisfying `IsHolderDensityKernel`. -/
lemma IsHolderDensityKernel.abs_sub_le {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) (u v : Fin d → ℝ) :
    |Ker u - Ker v| ≤ L_Ker * ‖u - v‖ := h.2.2.2.2.1 u v

/-- Finite `β`-th moment of a kernel satisfying `IsHolderDensityKernel`. -/
lemma IsHolderDensityKernel.integrable_mul_norm_rpow {d : ℕ} {Ker : (Fin d → ℝ) → ℝ}
    {K_sup L_Ker β : ℝ} (h : IsHolderDensityKernel Ker K_sup L_Ker β) :
    Integrable (fun u ↦ Ker u * ‖u‖ ^ β) volume := h.2.2.2.2.2

/-- Strict positivity `0 < K_sup` of the supremum bound for any `IsHolderDensityKernel`. -/
theorem IsHolderDensityKernel.sup_pos {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) : 0 < K_sup := by
  by_contra hle; push Not at hle
  have hzero : Ker = 0 := funext fun u ↦ le_antisymm ((h.le_sup u).trans hle) (h.nonneg u)
  have hint : ∫ u, Ker u = 0 := by rw [hzero]; simp
  linarith [h.integral_eq_one]

private lemma not_isFiniteMeasure_fin_pi (d : ℕ) [NeZero d] :
    ¬ IsFiniteMeasure (volume : Measure (Fin d → ℝ)) := by
  intro hfin
  have huniv : (volume : Measure (Fin d → ℝ)) Set.univ = ⊤ := by
    have heq : (Set.univ : Set (Fin d → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
    rw [heq, volume_pi_pi]
    simp only [Real.volume_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.top_pow (NeZero.ne d)
  exact hfin.measure_univ_lt_top.ne huniv

/-- The sup-norm of the all-ones vector on `Fin d → ℝ` for `[NeZero d]` is `1`. -/
lemma norm_const_one_fin (d : ℕ) [NeZero d] : ‖(fun _ : Fin d ↦ (1 : ℝ))‖ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  rw [pi_norm_const (1 : ℝ), Real.norm_eq_abs, abs_one]

/-- Strict positivity `0 < L_Ker` of the Lipschitz constant for any `IsHolderDensityKernel` in
positive dimension `[NeZero d]`. -/
theorem IsHolderDensityKernel.lip_pos {d : ℕ} [NeZero d] {Ker : (Fin d → ℝ) → ℝ}
    {K_sup L_Ker β : ℝ} (h : IsHolderDensityKernel Ker K_sup L_Ker β) : 0 < L_Ker := by
  by_contra hle; push Not at hle
  have hL_nn : 0 ≤ L_Ker := by
    have h1 := h.abs_sub_le (fun _ ↦ 1) 0
    rw [sub_zero, norm_const_one_fin d, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hL0 : L_Ker = 0 := le_antisymm hle hL_nn
  have hconst : Ker = fun _ ↦ Ker 0 := funext fun u ↦ by
    have h1 := h.abs_sub_le u 0; rw [hL0, zero_mul] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have hint_const : Integrable (fun _ : Fin d → ℝ ↦ Ker 0) volume := hconst ▸ h.integrable
  rw [integrable_const_iff] at hint_const
  have hc0 : Ker 0 = 0 := hint_const.resolve_right (not_isFiniteMeasure_fin_pi d)
  have hint0 : ∫ u, Ker u = 0 := by rw [hconst, hc0]; simp
  linarith [h.integral_eq_one]

/-- Continuity of any kernel satisfying `IsHolderDensityKernel`. -/
theorem IsHolderDensityKernel.continuous {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) : Continuous Ker := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let M : ℝ := max 1 |L_Ker|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 |L_Ker|)
  refine ⟨ε / M, div_pos hε hM_pos, fun v hv ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]; rw [dist_eq_norm, norm_sub_rev] at hv
  calc
    |Ker u - Ker v| ≤ L_Ker * ‖u - v‖ := h.abs_sub_le u v
    _ ≤ M * ‖u - v‖ := mul_le_mul_of_nonneg_right
        ((le_abs_self L_Ker).trans (le_max_right 1 |L_Ker|)) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hv hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Borel measurability of any kernel satisfying `IsHolderDensityKernel`. -/
theorem IsHolderDensityKernel.measurable {d : ℕ} {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (h : IsHolderDensityKernel Ker K_sup L_Ker β) : Measurable Ker :=
  h.continuous.measurable

/-- Hölder density regularity condition (`f ∈ Σ(β, L)` on `ℝ^d` with `0 < β ≤ 1`): `f` is a
pointwise nonnegative Lebesgue integrable function satisfying `0 < β ≤ 1` and
`|f x - f x'| ≤ L * ‖x - x'‖ ^ β` for all `x, x'`. -/
def IsHolderDensity {d : ℕ} (f : (Fin d → ℝ) → ℝ) (β L : ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ x x', |f x - f x'| ≤ L * ‖x - x'‖ ^ β

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsHolderDensity`. -/
lemma isHolderDensity_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (β L : ℝ) :
    IsHolderDensity f β L =
      ((∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ 0 < β ∧ β ≤ 1 ∧
        ∀ x x', |f x - f x'| ≤ L * ‖x - x'‖ ^ β) := rfl

@[simp, grind =]
lemma isHolderDensity_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ} :
    IsHolderDensity f β L ↔
      (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ 0 < β ∧ β ≤ 1 ∧
        ∀ x x', |f x - f x'| ≤ L * ‖x - x'‖ ^ β := Iff.rfl

/-- Pointwise nonnegativity of `f` under `IsHolderDensity f β L`. -/
lemma IsHolderDensity.nonneg {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) (x : Fin d → ℝ) : 0 ≤ f x := hf.1 x

/-- Lebesgue integrability of `f` under `IsHolderDensity f β L`. -/
lemma IsHolderDensity.integrable {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) : Integrable f volume := hf.2.1

/-- Positivity `0 < β` of the Hölder exponent under `IsHolderDensity f β L`. -/
lemma IsHolderDensity.beta_pos {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) : 0 < β := hf.2.2.1

/-- Upper bound `β ≤ 1` on the Hölder exponent under `IsHolderDensity f β L`. -/
lemma IsHolderDensity.beta_le_one {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) : β ≤ 1 := hf.2.2.2.1

/-- Global Hölder inequality `|f x - f x'| ≤ L * ‖x - x'‖ ^ β` under `IsHolderDensity f β L`. -/
lemma IsHolderDensity.abs_sub_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) (x x' : Fin d → ℝ) :
    |f x - f x'| ≤ L * ‖x - x'‖ ^ β := hf.2.2.2.2 x x'

/-- Continuity of `f` under `IsHolderDensity f β L`. -/
theorem IsHolderDensity.continuous {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcont_rpow : Continuous (fun x' : Fin d → ℝ ↦ ‖x' - x‖ ^ β) :=
    ((continuous_id.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr hf.beta_pos.le
  have htend_norm : Tendsto (fun x' : Fin d → ℝ ↦ ‖x' - x‖ ^ β) (nhds x) (nhds 0) := by
    simpa [Real.zero_rpow hf.beta_pos.ne'] using hcont_rpow.tendsto x
  have hsq : Tendsto (fun x' : Fin d → ℝ ↦ |f x' - f x|) (nhds x) (nhds 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun x' ↦ hf.abs_sub_le x' x)
      (by simpa using tendsto_const_nhds.mul htend_norm)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsq.eventually (gt_mem_nhds hε)] with x' hx'
  rwa [Real.dist_eq]

/-- Borel measurability of `f` under `IsHolderDensity f β L`. -/
theorem IsHolderDensity.measurable {d : ℕ} {f : (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderDensity f β L) : Measurable f :=
  hf.continuous.measurable

/-- Strict positivity `0 < L` of the Hölder seminorm for any `IsHolderDensity f β L` with
`∫ x, f x = 1` in positive dimension `[NeZero d]`. -/
theorem IsHolderDensity.lip_pos_of_integral_eq_one {d : ℕ} [NeZero d]
    {f : (Fin d → ℝ) → ℝ} {β L : ℝ} (hf : IsHolderDensity f β L) (hone : ∫ x, f x = 1) :
    0 < L := by
  by_contra hle; push Not at hle
  have hL_nn : 0 ≤ L := by
    have h1 := hf.abs_sub_le (fun _ ↦ 1) 0
    rw [sub_zero, norm_const_one_fin d, Real.one_rpow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hL0 : L = 0 := le_antisymm hle hL_nn
  have hconst : f = fun _ ↦ f 0 := funext fun x ↦ by
    have h1 := hf.abs_sub_le x 0; rw [hL0, zero_mul] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have hint_const : Integrable (fun _ : Fin d → ℝ ↦ f 0) volume := hconst ▸ hf.integrable
  rw [integrable_const_iff] at hint_const
  have hc0 : f 0 = 0 := hint_const.resolve_right (not_isFiniteMeasure_fin_pi d)
  have hint0 : ∫ x, f x = 0 := by rw [hconst, hc0]; simp
  linarith

/-- Product triangular (tent) probability density kernel on `ℝ^d`:
`tentDensityKernel d u = ∏ i : Fin d, max 0 (1 - |u i|)`. -/
def tentDensityKernel (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, max (0 : ℝ) (1 - |u i|)

/-- Definitional equality for `Papers.«arxiv-2610.15974».tentDensityKernel`. -/
lemma tentDensityKernel_def (d : ℕ) :
    tentDensityKernel d = fun u : Fin d → ℝ ↦ ∏ i : Fin d, max (0 : ℝ) (1 - |u i|) := rfl

@[simp, grind =]
lemma tentDensityKernel_apply (d : ℕ) (u : Fin d → ℝ) :
    tentDensityKernel d u = ∏ i : Fin d, max (0 : ℝ) (1 - |u i|) := rfl

private lemma integrable_and_integral_tent1d :
    Integrable (fun t : ℝ ↦ max (0 : ℝ) (1 - |t|)) volume ∧
      (∫ t : ℝ, max (0 : ℝ) (1 - |t|)) = 1 := by
  let g : ℝ → ℝ := fun t ↦ max (0 : ℝ) (1 - |t|)
  have hg_eq : g = (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - |t|) := by
    ext t; dsimp [g]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; exact max_eq_right (by linarith [abs_le.mpr ht])
    · rw [Set.indicator_of_notMem ht]
      have hgt : 1 < |t| := not_le.mp (fun hle ↦ ht (abs_le.mp hle))
      exact max_eq_left (by linarith)
  have hg_int : Integrable g volume := by
    rw [hg_eq]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  refine ⟨hg_int, ?_⟩
  change ∫ t : ℝ, g t = 1
  rw [hg_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := 1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hleft : (∫ t in (-1 : ℝ)..0, (1 - |t|)) = ∫ t in (-1 : ℝ)..0, (1 + t ^ 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      rw [abs_of_nonpos ht.2]; ring
  have hright : (∫ t in (0 : ℝ)..1, (1 - |t|)) = ∫ t in (0 : ℝ)..1, (1 - t ^ 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [abs_of_nonneg ht.1]; ring
  rw [hleft, hright,
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (continuous_pow 1) _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (continuous_pow 1) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_pow, integral_pow]
  norm_num

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {b : ι → ℝ}
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) : ∏ i ∈ s, b i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    calc
      b j * ∏ i ∈ s, b i ≤ 1 * 1 := mul_le_mul (hb1 j (mem_insert_self j s))
        (ih (fun i hi ↦ hb0 i (mem_insert_of_mem hi)) (fun i hi ↦ hb1 i (mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hb0 i (mem_insert_of_mem hi)) zero_le_one
      _ = 1 := one_mul 1

private lemma abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hpb0 : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg fun i hi ↦ hb0 i (mem_insert_of_mem hi)
    have hpb1 : ∏ i ∈ s, b i ≤ 1 := finset_prod_le_one s
      (fun i hi ↦ hb0 i (mem_insert_of_mem hi)) (fun i hi ↦ hb1 i (mem_insert_of_mem hi))
    have haj0 : 0 ≤ a j := ha0 j (mem_insert_self j s)
    have haj1 : a j ≤ 1 := ha1 j (mem_insert_self j s)
    calc
      |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i|
        = |(a j - b j) * (∏ i ∈ s, b i) + a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := by ring_nf
      _ ≤ |a j - b j| * (∏ i ∈ s, b i) + a j * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hpb0, abs_of_nonneg haj0]
      _ ≤ |a j - b j| * 1 + 1 * ∑ i ∈ s, |a i - b i| := add_le_add
          (mul_le_mul_of_nonneg_left hpb1 (abs_nonneg _))
          (mul_le_mul haj1 (ih (fun i hi ↦ ha0 i (mem_insert_of_mem hi))
            (fun i hi ↦ ha1 i (mem_insert_of_mem hi))
            (fun i hi ↦ hb0 i (mem_insert_of_mem hi))
            (fun i hi ↦ hb1 i (mem_insert_of_mem hi))) (abs_nonneg _) zero_le_one)
      _ = |a j - b j| + ∑ i ∈ s, |a i - b i| := by ring

private lemma abs_max_zero_sub_le (x y : ℝ) : |max (0 : ℝ) x - max (0 : ℝ) y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have hle : y ≤ max 0 x + |x - y| := by
      have h1 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self (y - x)
      linarith [le_max_right (0 : ℝ) x]
    have : max (0 : ℝ) y ≤ max (0 : ℝ) x + |x - y| := max_le (by positivity) hle
    linarith
  · have hle : x ≤ max 0 y + |x - y| := by
      linarith [le_abs_self (x - y), le_max_right (0 : ℝ) y]
    have : max (0 : ℝ) x ≤ max (0 : ℝ) y + |x - y| := max_le (by positivity) hle
    linarith

private lemma tentDensityKernel_lipschitz (d : ℕ) (u v : Fin d → ℝ) :
    |tentDensityKernel d u - tentDensityKernel d v| ≤ (d : ℝ) * ‖u - v‖ := by
  rw [tentDensityKernel_apply, tentDensityKernel_apply]
  refine (abs_prod_sub_prod_le_sum Finset.univ
    (fun _ _ ↦ le_max_left _ _) (fun i _ ↦ max_le zero_le_one (by linarith [abs_nonneg (u i)]))
    (fun _ _ ↦ le_max_left _ _)
    (fun i _ ↦ max_le zero_le_one (by linarith [abs_nonneg (v i)]))).trans ?_
  calc
    ∑ i : Fin d, |max (0 : ℝ) (1 - |u i|) - max (0 : ℝ) (1 - |v i|)|
      ≤ ∑ _i : Fin d, ‖u - v‖ := Finset.sum_le_sum fun i _ ↦ by
        calc
          |max (0 : ℝ) (1 - |u i|) - max (0 : ℝ) (1 - |v i|)|
            ≤ |(1 - |u i|) - (1 - |v i|)| := abs_max_zero_sub_le _ _
          _ = |(|v i| - |u i|)| := by ring_nf
          _ ≤ |u i - v i| := by rw [abs_sub_comm |v i|]; exact abs_abs_sub_abs_le_abs_sub _ _
          _ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
    _ = (d : ℝ) * ‖u - v‖ := by simp

/-- Concrete non-degenerate `d`-dimensional instantiation of `IsHolderDensityKernel` on
`tentDensityKernel d` (`K_sup = 1`, `L_Ker = d`) for any `0 ≤ β`. -/
theorem isHolderDensityKernel_tentDensityKernel (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsHolderDensityKernel (tentDensityKernel d) 1 (d : ℝ) β := by
  obtain ⟨hint1, hone1⟩ := integrable_and_integral_tent1d
  have hnn : ∀ u, 0 ≤ tentDensityKernel d u := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _
  have hle1 : ∀ u, tentDensityKernel d u ≤ 1 := fun u ↦ finset_prod_le_one Finset.univ
    (fun _ _ ↦ le_max_left 0 _) (fun i _ ↦ max_le zero_le_one (by linarith [abs_nonneg (u i)]))
  have hint : Integrable (tentDensityKernel d) volume := by
    rw [tentDensityKernel_def]
    exact Integrable.fintype_prod (f := fun _ : Fin d ↦ fun t : ℝ ↦ max (0 : ℝ) (1 - |t|))
      fun _ ↦ hint1
  have hone : ∫ u, tentDensityKernel d u = 1 := by
    rw [tentDensityKernel_def,
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (fun _ : Fin d ↦ fun t : ℝ ↦ max (0 : ℝ) (1 - |t|))]
    simp [hone1]
  have hmom : Integrable (fun u : Fin d → ℝ ↦ tentDensityKernel d u * ‖u‖ ^ β) volume := by
    have hcont : Continuous (fun u : Fin d → ℝ ↦ tentDensityKernel d u * ‖u‖ ^ β) := by
      refine Continuous.mul ?_ (continuous_norm.rpow_const fun _ ↦ Or.inr hβ)
      rw [tentDensityKernel_def]; fun_prop
    refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hnn u) (Real.rpow_nonneg (norm_nonneg u) β))]
    rcases le_or_gt ‖u‖ 1 with hu1 | hu1
    · calc
        tentDensityKernel d u * ‖u‖ ^ β ≤ tentDensityKernel d u * 1 ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg u) hu1 hβ) (hnn u)
        _ = tentDensityKernel d u := by simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, 1 < |u i| := by
        by_contra hall; push Not at hall
        exact hu1.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hall)
      have hzero_fac : max (0 : ℝ) (1 - |u i|) = 0 := max_eq_left (by linarith)
      rw [tentDensityKernel_apply,
        Finset.prod_eq_zero (Finset.mem_univ i) hzero_fac, zero_mul]
  exact ⟨hnn, hint, hone, hle1, tentDensityKernel_lipschitz d, hmom⟩

/-- Concrete non-degenerate `d`-dimensional instantiation of `IsHolderDensity` on
`tentDensityKernel d` (`L = d`) for `[NeZero d]` and `0 < β ≤ 1`. -/
theorem isHolderDensity_tentDensityKernel (d : ℕ) [NeZero d] {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsHolderDensity (tentDensityKernel d) β (d : ℝ) := by
  have hK := isHolderDensityKernel_tentDensityKernel d hβ0.le
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast NeZero.pos d
  refine ⟨hK.nonneg, hK.integrable, hβ0, hβ1, fun x x' ↦ ?_⟩
  rcases le_or_gt ‖x - x'‖ 1 with hle | hgt
  · calc
      |tentDensityKernel d x - tentDensityKernel d x'|
        ≤ (d : ℝ) * ‖x - x'‖ := tentDensityKernel_lipschitz d x x'
      _ ≤ (d : ℝ) * ‖x - x'‖ ^ β := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
        rcases eq_or_lt_of_le (norm_nonneg (x - x')) with h0 | hpos
        · rw [← h0, Real.zero_rpow hβ0.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hβ1
  · have hbound1 : |tentDensityKernel d x - tentDensityKernel d x'| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hK.nonneg x, hK.le_sup x'], by linarith [hK.le_sup x, hK.nonneg x']⟩
    calc
      |tentDensityKernel d x - tentDensityKernel d x'| ≤ 1 * 1 ^ β := by simpa using hbound1
      _ ≤ (d : ℝ) * ‖x - x'‖ ^ β :=
        mul_le_mul hd1 (Real.rpow_le_rpow zero_le_one hgt.le hβ0.le) (by simp) (Nat.cast_nonneg d)

/-- Any nonnegative Lebesgue density `f` presenting the law `μ.map X₀` of a random vector `X₀` on a
probability space `(Ω, μ)` automatically satisfies `∫ x, f x = 1`. -/
theorem integral_eq_one_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Ω → (Fin d → ℝ)} (hX₀ : Measurable X₀)
    {f : (Fin d → ℝ) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hmap : μ.map X₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x, f x = 1 := by
  have h1 : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real Set.univ = ∫ x, f x := by
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.aestronglyMeasurable]
  rw [← h1, ← hmap, map_measureReal_apply hX₀ MeasurableSet.univ, Set.preimage_univ, probReal_univ]

/-- Bandwidth-smoothed density `f_h(x) = ∫ y, (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y)) * f y` associated
with kernel `Ker` and density `f` on `ℝ^d`. -/
noncomputable def kdeSmoothedDensity {d : ℕ} (h : ℝ) (Ker f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ y, (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y)) * f y

/-- Definitional equality for `Papers.«arxiv-2610.15974».kdeSmoothedDensity`. -/
lemma kdeSmoothedDensity_def {d : ℕ} (h : ℝ) (Ker f : (Fin d → ℝ) → ℝ) :
    kdeSmoothedDensity h Ker f = fun x ↦ ∫ y, (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y)) * f y := rfl

@[simp, grind =]
lemma kdeSmoothedDensity_apply {d : ℕ} (h : ℝ) (Ker f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    kdeSmoothedDensity h Ker f x = ∫ y, (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y)) * f y := rfl

/-- Change-of-variables representation `f_h(x) = ∫ u, Ker u * f (x - h • u)` for `0 < h`. -/
theorem kdeSmoothedDensity_eq_integral_mul {d : ℕ} {h : ℝ} (hh : 0 < h)
    (Ker f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    kdeSmoothedDensity h Ker f x = ∫ u, Ker u * f (x - h • u) := by
  have hhd_pos : 0 < h ^ d := pow_pos hh d
  rw [kdeSmoothedDensity_apply]
  let g₁ : (Fin d → ℝ) → ℝ := fun z ↦ (h ^ d)⁻¹ * (Ker (h⁻¹ • z) * f (x - z))
  have hsub : (∫ y, (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y)) * f y) =
      (h ^ d)⁻¹ * ∫ z, Ker (h⁻¹ • z) * f (x - z) := by
    have htr := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun z : Fin d → ℝ ↦ g₁ (-z)) (-x)
    have heq1 : (fun y : Fin d → ℝ ↦ (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y)) * f y) =
        fun y ↦ g₁ (-(y + -x)) := funext fun y ↦ by
      dsimp [g₁]
      rw [show -(y + -x) = x - y by ext i; simp; ring, sub_sub_cancel, mul_assoc]
    have hsmul1 := Measure.integral_comp_smul (volume : Measure (Fin d → ℝ)) g₁ (-1 : ℝ)
    simp only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow,
      inv_one, one_smul] at hsmul1
    rw [heq1, htr, hsmul1]
    exact integral_const_mul (h ^ d)⁻¹ _
  let g₂ : (Fin d → ℝ) → ℝ := fun u ↦ Ker u * f (x - h • u)
  have hsmul : (∫ z : Fin d → ℝ, Ker (h⁻¹ • z) * f (x - z)) = h ^ d * ∫ u : Fin d → ℝ, g₂ u := by
    have hrew : (fun z : Fin d → ℝ ↦ Ker (h⁻¹ • z) * f (x - z)) = fun z ↦ g₂ (h⁻¹ • z) :=
      funext fun z ↦ by dsimp [g₂]; rw [smul_inv_smul₀ hh.ne']
    rw [hrew, Measure.integral_comp_inv_smul_of_nonneg volume g₂ hh.le,
      Module.finrank_fin_fun ℝ, smul_eq_mul]
  rw [hsub, hsmul, inv_mul_cancel_left₀ hhd_pos.ne']

/-- Expectation identity for `kdeBlock`: when `1 ≤ B`, `0 < h`, every `X t` has the same law as
`X 0` with density `f ≥ 0`, and `Ker` is bounded and measurable,
`∫ ω, kdeBlock B h Ker X l x ω ∂μ = kdeSmoothedDensity h Ker f x`. -/
theorem integral_kdeBlock_eq_kdeSmoothedDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} (hKer_meas : Measurable Ker)
    {K_sup : ℝ} (hKer_nn : ∀ u, 0 ≤ Ker u) (hKer_sup : ∀ u, Ker u ≤ K_sup)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {f : (Fin d → ℝ) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEMeasurable f volume)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (l : ℕ) (x : Fin d → ℝ) :
    ∫ ω, kdeBlock B h Ker X l x ω ∂μ = kdeSmoothedDensity h Ker f x := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let φ : (Fin d → ℝ) → ℝ := fun y ↦ (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y))
  have hφ_meas : Measurable φ := measurable_const.mul <|
    hKer_meas.comp (by fun_prop : Continuous fun y : Fin d → ℝ ↦ h⁻¹ • (x - y)).measurable
  have hφ_bd : ∀ y, |φ y| ≤ (h ^ d)⁻¹ * max 0 K_sup := fun y ↦ by
    dsimp [φ]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (hKer_nn _))]
    exact mul_le_mul_of_nonneg_left ((hKer_sup _).trans (le_max_right 0 K_sup))
      (inv_nonneg.mpr (pow_nonneg hh.le d))
  have hφ_int : ∀ t, Integrable (fun ω ↦ φ (X t ω)) μ := fun t ↦
    Integrable.of_bound (hφ_meas.comp (hX_meas t)).aestronglyMeasurable
      ((h ^ d)⁻¹ * max 0 K_sup)
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hφ_bd _)
  have hk_eq : ∀ ω, kdeBlock B h Ker X l x ω =
      (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ (X (l * B + j) ω) := fun ω ↦ by
    rw [kdeBlock_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [φ]; rw [mul_inv]; ring
  simp_rw [hk_eq]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hφ_int (l * B + j)]
  have hterm : ∀ j ∈ Finset.Icc 1 B, ∫ ω, φ (X (l * B + j) ω) ∂μ = ∫ ω, φ (X 0 ω) ∂μ :=
    fun j _ ↦ ((hX_id (l * B + j)).comp hφ_meas).integral_eq
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show B + 1 - 1 = B by omega, inv_mul_cancel_left₀ hB_pos.ne']
  rw [← integral_map (hX_meas 0).aemeasurable hφ_meas.aestronglyMeasurable, hX_dens,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas (ae_of_all _ hf_nn),
    kdeSmoothedDensity_apply]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [φ]; rw [mul_comm])

/-- Hölder bias bound for `kdeBlock`: under `1 ≤ B`, `0 < h`,
`IsHolderDensityKernel Ker K_sup L_Ker β`, and `IsHolderDensity f β L`, for every block index `l`
and evaluation point `x : Fin d → ℝ`,
`|∫ ω, kdeBlock B h Ker X l x ω ∂μ - f x| ≤ (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β`. -/
theorem abs_integral_kdeBlock_sub_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β L : ℝ}
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderDensity f β L)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (l : ℕ) (x : Fin d → ℝ) :
    |∫ ω, kdeBlock B h Ker X l x ω ∂μ - f x| ≤ (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β := by
  rw [integral_kdeBlock_eq_kdeSmoothedDensity hB hh hKer.measurable hKer.nonneg hKer.le_sup
    hX_meas hX_id hf.nonneg hf.measurable.aemeasurable hX_dens l x,
    kdeSmoothedDensity_eq_integral_mul hh]
  have hpt_exact : ∀ u : Fin d → ℝ,
      |Ker u * (f (x - h • u) - f x)| ≤ (L * h ^ β) * (Ker u * ‖u‖ ^ β) := fun u ↦ by
    rw [abs_mul, abs_of_nonneg (hKer.nonneg u)]
    have h1 := hf.abs_sub_le (x - h • u) x
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le,
      Real.mul_rpow hh.le (norm_nonneg u)] at h1
    calc
      Ker u * |f (x - h • u) - f x| ≤ Ker u * (L * (h ^ β * ‖u‖ ^ β)) :=
        mul_le_mul_of_nonneg_left h1 (hKer.nonneg u)
      _ = (L * h ^ β) * (Ker u * ‖u‖ ^ β) := by ring
  have hint_diff : Integrable (fun u : Fin d → ℝ ↦ Ker u * (f (x - h • u) - f x)) volume := by
    have hcont : Continuous (fun u : Fin d → ℝ ↦ Ker u * (f (x - h • u) - f x)) :=
      hKer.continuous.mul
        ((hf.continuous.comp (by fun_prop : Continuous fun u : Fin d → ℝ ↦ x - h • u)).sub
          continuous_const)
    exact (hKer.integrable_mul_norm_rpow.const_mul (L * h ^ β)).mono'
      hcont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by simpa only [Real.norm_eq_abs] using hpt_exact u)
  have hint_const : Integrable (fun u : Fin d → ℝ ↦ Ker u * f x) volume :=
    hKer.integrable.mul_const (f x)
  have hint_shift : Integrable (fun u : Fin d → ℝ ↦ Ker u * f (x - h • u)) volume := by
    have heq : (fun u : Fin d → ℝ ↦ Ker u * f (x - h • u)) =
        fun u ↦ Ker u * (f (x - h • u) - f x) + Ker u * f x := funext fun u ↦ by ring
    rw [heq]; exact hint_diff.add hint_const
  have hsub_eq : (∫ u, Ker u * f (x - h • u)) - f x = ∫ u, Ker u * (f (x - h • u) - f x) := by
    have hfx : f x = ∫ u, Ker u * f x := by rw [integral_mul_const, hKer.integral_eq_one, one_mul]
    nth_rw 1 [hfx]
    rw [← integral_sub hint_shift hint_const]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  rw [hsub_eq]
  calc
    |∫ u, Ker u * (f (x - h • u) - f x)|
      ≤ ∫ u, |Ker u * (f (x - h • u) - f x)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun u ↦ Ker u * (f (x - h • u) - f x))
    _ ≤ ∫ u, (L * h ^ β) * (Ker u * ‖u‖ ^ β) :=
        integral_mono hint_diff.abs (hKer.integrable_mul_norm_rpow.const_mul _) hpt_exact
    _ = (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β := by rw [integral_const_mul]; ring

end KDEAndBias

end Papers.arxiv_2610_15974
