module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.AppendixSeries
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.FullSpaceRotation
public import Papers.arxiv_2609_37584.FullSpaceSetup

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Locally `L²` Infinite-Band Carriers, Row-Iterated Stress, and Row Sums

This module defines the locally `L²` infinite-band carriers, indexed lattice parameterization,
row-iterated Eshelby stress operator, energy-change functional, and cascade sets needed in
Section 4.2 of Olbermann and Schönberger, *Formation of shear bands through discrete localized
plastic increments* (`arXiv:2609.37584v1`), together with the bridge to `fullSpaceStress` and
closed-form bilateral row sums.

## Main declarations

- `ShearBand.FullSpace.fullRowField`, `ShearBand.FullSpace.bandRowsField`,
  `ShearBand.FullSpace.fullRowAE`, `ShearBand.FullSpace.bandRowsAE`: infinite horizontal row
  and `ℓ`-row triangular-band fields and their `Plane →ₘ[volume] Plane` representatives.
- `ShearBand.FullSpace.latticePt`, `ShearBand.FullSpace.latticeCellAvgLoc`,
  `ShearBand.FullSpace.stressTerm`, `ShearBand.FullSpace.fullSpaceStressLoc`,
  `ShearBand.FullSpace.fullSpaceStressLoc_eq_fullSpaceStress`: indexed lattice points,
  locally `L²` cell averages, row-iterated stress operator, and exact bridge to `fullSpaceStress`.
- `ShearBand.FullSpace.fullSpaceEnergyChangeLoc`, `ShearBand.FullSpace.fullSpaceArgminLoc`,
  `ShearBand.FullSpace.fullSpaceBcalLoc`, `ShearBand.FullSpace.fullSpaceAcalLoc`: locally `L²`
  energy-change functional, minimizers, and cascade sets.
- `ShearBand.FullSpace.tsum_stressTerm_row_same`,
  `ShearBand.FullSpace.tsum_stressTerm_square_off_row`,
  `ShearBand.FullSpace.tsum_stressTerm_tri_off_row`: exact bilateral row-sum evaluations.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, Section 4.2):

- Equations `\eqref{eq:stressr2}` and `\label{le:sums}`, `\label{le:sums2}` applications to
  infinite horizontal bands on `squareLattice` and `triLattice`.

## Formalization notes

None.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-- Infinite horizontal row plastic strain field `γ₀ 1_{⋃_{j ∈ ℤ} B_δ(x₀ + 2j δ e₁)} ν`. -/
@[expose] def fullRowField (x₀ ν : Plane) (γ₀ δ : ℝ) : Plane → Plane :=
  (⋃ j : ℤ, ball (x₀ + (2 * (j : ℝ) * δ) • e₁) δ).indicator (fun _ ↦ γ₀ • ν)

/-- Union of `ℓ` adjacent horizontal row fields on the triangular lattice starting at `x₀`. -/
@[expose] def bandRowsField (x₀ ν : Plane) (γ₀ δ : ℝ) (ℓ : ℕ) (x : Plane) : Plane :=
  ∑ l ∈ Finset.range ℓ, fullRowField (x₀ + (l : ℝ) • (δ • !₂[1, √3])) ν γ₀ δ x

private lemma aestronglyMeasurable_fullRowField (x₀ ν : Plane) (γ₀ δ : ℝ) :
    AEStronglyMeasurable (fullRowField x₀ ν γ₀ δ) volume :=
  (measurable_const.indicator
    (MeasurableSet.iUnion fun _ ↦ measurableSet_ball)).aestronglyMeasurable

private lemma aestronglyMeasurable_bandRowsField (x₀ ν : Plane) (γ₀ δ : ℝ) (ℓ : ℕ) :
    AEStronglyMeasurable (bandRowsField x₀ ν γ₀ δ ℓ) volume := by
  have heq : bandRowsField x₀ ν γ₀ δ ℓ =
      ∑ l ∈ Finset.range ℓ,
        fullRowField (x₀ + (l : ℝ) • (δ • !₂[1, √3])) ν γ₀ δ := by
    ext x
    simp [bandRowsField, Finset.sum_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum _ fun l _ ↦ aestronglyMeasurable_fullRowField _ _ _ _

/-- Equivalence-class representative in `Plane →ₘ[volume] Plane` of `fullRowField`. -/
def fullRowAE (x₀ ν : Plane) (γ₀ δ : ℝ) : Plane →ₘ[volume] Plane :=
  AEEqFun.mk (fullRowField x₀ ν γ₀ δ) (aestronglyMeasurable_fullRowField x₀ ν γ₀ δ)

/-- Equivalence-class representative in `Plane →ₘ[volume] Plane` of `bandRowsField`. -/
def bandRowsAE (x₀ ν : Plane) (γ₀ δ : ℝ) (ℓ : ℕ) : Plane →ₘ[volume] Plane :=
  AEEqFun.mk (bandRowsField x₀ ν γ₀ δ ℓ) (aestronglyMeasurable_bandRowsField x₀ ν γ₀ δ ℓ)

/-- `fullRowAE` agrees almost everywhere with `fullRowField`. -/
theorem fullRowAE_coeFn (x₀ ν : Plane) (γ₀ δ : ℝ) :
    (fullRowAE x₀ ν γ₀ δ : Plane → Plane) =ᵐ[volume] fullRowField x₀ ν γ₀ δ :=
  AEEqFun.coeFn_mk _ _

/-- `bandRowsAE` agrees almost everywhere with `bandRowsField`. -/
theorem bandRowsAE_coeFn (x₀ ν : Plane) (γ₀ δ : ℝ) (ℓ : ℕ) :
    (bandRowsAE x₀ ν γ₀ δ ℓ : Plane → Plane) =ᵐ[volume] bandRowsField x₀ ν γ₀ δ ℓ :=
  AEEqFun.coeFn_mk _ _

/-- Indexed lattice point in `squareLattice` or `triLattice`. -/
@[expose] def latticePt (Λ : Set Plane) (m n : ℤ) : Plane :=
  @ite _ (Λ = squareLattice) (Classical.propDecidable _)
    !₂[2 * (m : ℝ), 2 * (n : ℝ)]
    !₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)]

private lemma triLattice_ne_squareLattice : triLattice ≠ squareLattice := by
  intro h
  have hmem : (!₂[1, √3] : Plane) ∈ triLattice := ⟨0, 1, by ext i; fin_cases i <;> simp⟩
  rw [h] at hmem
  rcases hmem with ⟨m, n, hmn⟩
  have h0 := congrArg (fun v : Plane ↦ v 0) hmn
  simp only [Matrix.cons_val_zero] at h0
  have h0' : (1 : ℤ) = 2 * m := by exact_mod_cast h0
  omega

/-- Coordinate formula for `latticePt squareLattice m n`. -/
theorem latticePt_squareLattice (m n : ℤ) :
    latticePt squareLattice m n = !₂[2 * (m : ℝ), 2 * (n : ℝ)] := by
  simp [latticePt]

/-- Coordinate formula for `latticePt triLattice m n`. -/
theorem latticePt_triLattice (m n : ℤ) :
    latticePt triLattice m n = !₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)] := by
  simp [latticePt, triLattice_ne_squareLattice]

/-- Every `latticePt Λ m n` belongs to `Λ` when `Λ ∈ {squareLattice, triLattice}`. -/
theorem latticePt_mem {Λ : Set Plane} (hΛ : Λ = squareLattice ∨ Λ = triLattice) (m n : ℤ) :
    latticePt Λ m n ∈ Λ := by
  rcases hΛ with rfl | rfl
  · rw [latticePt_squareLattice]; exact ⟨m, n, rfl⟩
  · rw [latticePt_triLattice]; exact ⟨m, n, rfl⟩

/-- `latticePt Λ` is injective on `ℤ × ℤ`. -/
theorem latticePt_inj {Λ : Set Plane} (hΛ : Λ = squareLattice ∨ Λ = triLattice) :
    Function.Injective (fun p : ℤ × ℤ ↦ latticePt Λ p.1 p.2) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  dsimp only at h
  rcases hΛ with rfl | rfl
  · rw [latticePt_squareLattice, latticePt_squareLattice] at h
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    have h1 := congrArg (fun v : Plane ↦ v 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hm : m₁ = m₂ := by exact_mod_cast (by linarith : (m₁ : ℝ) = m₂)
    have hn : n₁ = n₂ := by exact_mod_cast (by linarith : (n₁ : ℝ) = n₂)
    exact Prod.ext hm hn
  · rw [latticePt_triLattice, latticePt_triLattice] at h
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    have h1 := congrArg (fun v : Plane ↦ v 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hs3 : (√3 : ℝ) ≠ 0 := by positivity
    have hn : n₁ = n₂ := by exact_mod_cast mul_left_cancel₀ hs3 h1
    subst hn
    have hm : m₁ = m₂ := by exact_mod_cast (by linarith : (m₁ : ℝ) = m₂)
    exact Prod.ext hm rfl

/-- Membership in `δ • Λ` in terms of `latticePt Λ`. -/
theorem mem_smul_lattice_iff {Λ : Set Plane} (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    {δ : ℝ} {y : Plane} :
    y ∈ δ • Λ ↔ ∃ m n : ℤ, y = δ • latticePt Λ m n := by
  constructor
  · intro hy
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    rcases hΛ with rfl | rfl
    · rcases hz with ⟨m, n, rfl⟩
      exact ⟨m, n, by rw [latticePt_squareLattice]⟩
    · rcases hz with ⟨m, n, rfl⟩
      exact ⟨m, n, by rw [latticePt_triLattice]⟩
  · rintro ⟨m, n, rfl⟩
    exact Set.smul_mem_smul_set (latticePt_mem hΛ m n)

/-- Cell average over `ball y δ` for any locally integrable field `p : Plane → Plane`. -/
@[expose] def latticeCellAvgLoc (δ : ℝ) (p : Plane → Plane) (y : Plane) : Plane :=
  (volume (ball (0 : Plane) δ)).toReal⁻¹ • ∫ z in ball y δ, p z

/-- For any `p : FullSpacePlasticity`, `latticeCellAvgLoc` agrees with `latticeCellAvg`. -/
theorem latticeCellAvgLoc_coe (δ : ℝ) (p : FullSpacePlasticity) (y : Plane) :
    latticeCellAvgLoc δ p y = latticeCellAvg δ p y :=
  rfl

/-- Almost everywhere equal fields have identical cell averages. -/
theorem latticeCellAvgLoc_congr_ae (δ : ℝ) {p₁ p₂ : Plane → Plane}
    (h : p₁ =ᵐ[volume] p₂) (y : Plane) :
    latticeCellAvgLoc δ p₁ y = latticeCellAvgLoc δ p₂ y := by
  simp only [latticeCellAvgLoc]
  rw [setIntegral_congr_ae measurableSet_ball (h.mono fun _ hz _ ↦ hz)]

/-- Cell average is additive on locally integrable fields. -/
theorem latticeCellAvgLoc_add {δ : ℝ} {p₁ p₂ : Plane → Plane} {y : Plane}
    (h₁ : IntegrableOn p₁ (ball y δ) volume) (h₂ : IntegrableOn p₂ (ball y δ) volume) :
    latticeCellAvgLoc δ (fun x ↦ p₁ x + p₂ x) y =
      latticeCellAvgLoc δ p₁ y + latticeCellAvgLoc δ p₂ y := by
  simp only [latticeCellAvgLoc, integral_add h₁ h₂, smul_add]

/-- `fullRowField` is integrable on every ball. -/
theorem integrableOn_ball_fullRowField (x₀ ν : Plane) (γ₀ δ r : ℝ) (y : Plane) :
    IntegrableOn (fullRowField x₀ ν γ₀ δ) (ball y r) volume := by
  refine Measure.integrableOn_of_bounded (M := ‖γ₀ • ν‖) measure_ball_lt_top.ne
    (aestronglyMeasurable_fullRowField x₀ ν γ₀ δ) ?_
  filter_upwards with x
  by_cases hx : x ∈ ⋃ j : ℤ, ball (x₀ + (2 * (j : ℝ) * δ) • e₁) δ <;> simp [fullRowField, hx]

/-- `bandRowsField` is integrable on every ball. -/
theorem integrableOn_ball_bandRowsField (x₀ ν : Plane) (γ₀ δ : ℝ) (ℓ : ℕ)
    (r : ℝ) (y : Plane) :
    IntegrableOn (bandRowsField x₀ ν γ₀ δ ℓ) (ball y r) volume := by
  induction ℓ with
  | zero =>
    have h0 : bandRowsField x₀ ν γ₀ δ 0 = 0 := by ext x; simp [bandRowsField]
    rw [h0]
    exact integrableOn_zero
  | succ ℓ ih =>
    have heq : bandRowsField x₀ ν γ₀ δ (ℓ + 1) = fun x ↦
        bandRowsField x₀ ν γ₀ δ ℓ x +
          fullRowField (x₀ + (ℓ : ℝ) • (δ • !₂[1, √3])) ν γ₀ δ x := by
      ext x
      simp [bandRowsField, Finset.sum_range_succ]
    rw [heq]
    exact ih.add (integrableOn_ball_fullRowField _ _ _ _ _ _)

/-- Canonical Eshelby stress contribution centered at `y` with cell average `c`. -/
@[expose] def stressTerm (δ : ℝ) (c y x : Plane) : Plane :=
  eshelbyGrad δ c (x - y) - (ball y δ).indicator (fun _ ↦ c) x

@[simp]
theorem stressTerm_zero (δ : ℝ) (y x : Plane) : stressTerm δ 0 y x = 0 := by
  simp [stressTerm]

/-- Additivity of `stressTerm` in the cell average `c`. -/
theorem stressTerm_add (δ : ℝ) (c₁ c₂ y x : Plane) :
    stressTerm δ (c₁ + c₂) y x = stressTerm δ c₁ y x + stressTerm δ c₂ y x := by
  simp only [stressTerm, eshelbyGrad_add_dir, indicator_add]
  abel

/-- Homogeneity of `stressTerm` in the cell average `c`. -/
theorem stressTerm_smul_dir (δ r : ℝ) (c y x : Plane) :
    stressTerm δ (r • c) y x = r • stressTerm δ c y x := by
  simp only [stressTerm, eshelbyGrad_smul_dir]
  by_cases hx : x ∈ ball y δ <;> simp [hx, smul_sub]

/-- Scaling invariance of `stressTerm` in `(y, x)` for `0 < δ`. -/
theorem stressTerm_smul_arg {δ : ℝ} (hδ : 0 < δ) (c y x : Plane) :
    stressTerm δ c (δ • y) (δ • x) = stressTerm 1 c y x := by
  simp only [stressTerm, show δ • x - δ • y = δ • (x - y) by module, eshelbyGrad_smul_arg hδ]
  have hmem : δ • x ∈ ball (δ • y) δ ↔ x ∈ ball y 1 := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
      show δ • x - δ • y = δ • (x - y) by module, norm_smul, Real.norm_of_nonneg hδ.le]
    constructor <;> intro h <;> nlinarith
  by_cases h : x ∈ ball y 1 <;> simp [h, hmem]

/-- Reflection invariance of `stressTerm` about `a / 2`. -/
theorem stressTerm_sub_left (δ : ℝ) (c a y x : Plane) :
    stressTerm δ c (a - y) (a - x) = stressTerm δ c y x := by
  simp only [stressTerm]
  have hdiff : (a - x) - (a - y) = -(x - y) := by abel
  have heven : ∀ z : Plane, eshelbyGrad δ c (-z) = eshelbyGrad δ c z := fun z ↦ by
    rw [eshelbyGrad_def, eshelbyGrad_def]
    simp only [norm_neg, inner_neg_right, mul_neg, neg_smul, smul_neg, sub_neg_eq_add]
    split_ifs
    · rfl
    · rfl
  have hmem : a - x ∈ ball (a - y) δ ↔ x ∈ ball y δ := by
    simp [mem_ball, dist_eq_norm, hdiff, norm_sub_rev]
  rw [hdiff, heven]
  by_cases h : x ∈ ball y δ <;> simp [h, hmem]

/-- Exterior decay bound on `‖stressTerm δ c y x‖` for `δ ≤ ‖x - y‖`. -/
theorem norm_stressTerm_le {δ : ℝ} (hδ : 0 < δ) (c y x : Plane) (hdist : δ ≤ ‖x - y‖) :
    ‖stressTerm δ c y x‖ ≤ (δ ^ 2 / (2 * ‖x - y‖ ^ 2)) * ‖c‖ := by
  have hnot : x ∉ ball y δ := by rw [mem_ball, dist_eq_norm, not_lt]; exact hdist
  have hnot0 : x - y ∉ ball (0 : Plane) δ := by simpa [mem_ball, dist_eq_norm] using hnot
  rw [stressTerm, indicator_of_notMem hnot, sub_zero, norm_eshelbyGrad_notMem_ball hδ hnot0]

/-- Row-iterated full-space stress operator `fullSpaceStressLoc Λ μ γ δ p x` for locally `L²`
plasticity fields `p : Plane → Plane`. -/
@[expose] def fullSpaceStressLoc (Λ : Set Plane) (μ γ δ : ℝ)
    (p : Plane → Plane) (x : Plane) : Plane :=
  μ • (γ • e₂ +
    ∑' n : ℤ, ∑' m : ℤ,
      stressTerm δ (latticeCellAvgLoc δ p (δ • latticePt Λ m n)) (δ • latticePt Λ m n) x)

/-- Almost everywhere equal fields produce identical `fullSpaceStressLoc`. -/
theorem fullSpaceStressLoc_congr_ae (Λ : Set Plane) (μ γ δ : ℝ) {p₁ p₂ : Plane → Plane}
    (h : p₁ =ᵐ[volume] p₂) (x : Plane) :
    fullSpaceStressLoc Λ μ γ δ p₁ x = fullSpaceStressLoc Λ μ γ δ p₂ x := by
  simp only [fullSpaceStressLoc]
  simp_rw [latticeCellAvgLoc_congr_ae δ h]

/-- Row-wise summability of Eshelby stress terms with uniformly bounded coefficients
`c : ℤ → Plane`. -/
theorem summable_stressTerm_row {Λ : Set Plane} (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    {δ : ℝ} (hδ : 0 < δ) {c : ℤ → Plane} {C : ℝ} (hc : ∀ m : ℤ, ‖c m‖ ≤ C)
    (n : ℤ) (x : Plane) :
    Summable (fun m : ℤ ↦ stressTerm δ (c m) (δ • latticePt Λ m n) x) := by
  have hC_nn : 0 ≤ C := (norm_nonneg (c 0)).trans (hc 0)
  have h1 : Summable (fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2) := by
    simpa [one_div] using Real.summable_one_div_int_pow.mpr one_lt_two
  have hinv_sq : Summable (fun m : ℤ ↦ (2 * C) * (1 / (m : ℝ) ^ 2)) := h1.mul_left (2 * C)
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ ↦ (2 * C) * (1 / (m : ℝ) ^ 2))
    hinv_sq ?_
  set K : ℤ := Int.ceil (2 * (‖x‖ / δ + |(n : ℝ)| + 1)) + 1
  have hK_le : 2 * (‖x‖ / δ + |(n : ℝ)| + 1) ≤ (K : ℝ) := by
    have h1 : 2 * (‖x‖ / δ + |(n : ℝ)| + 1) ≤
        (Int.ceil (2 * (‖x‖ / δ + |(n : ℝ)| + 1)) : ℝ) := Int.le_ceil _
    have hK_eq : (K : ℝ) = (Int.ceil (2 * (‖x‖ / δ + |(n : ℝ)| + 1)) : ℝ) + 1 := by
      simp [K]
    linarith
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by
    have hnn : 0 ≤ ‖x‖ / δ + |(n : ℝ)| :=
      add_nonneg (div_nonneg (norm_nonneg _) hδ.le) (abs_nonneg _)
    linarith
  have hK_half : ‖x‖ / δ + |(n : ℝ)| + 1 ≤ (K : ℝ) / 2 := by linarith
  rw [Filter.eventually_cofinite]
  have hsub : { m : ℤ | ¬ ‖stressTerm δ (c m) (δ • latticePt Λ m n) x‖ ≤
      (2 * C) * (1 / (m : ℝ) ^ 2) } ⊆ Finset.Icc (-K) K := by
    intro m hm
    rw [Set.mem_ofPred_eq, not_le] at hm
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hm_abs : (K : ℝ) ≤ |(m : ℝ)| := by
      rcases hnot with h1 | h2
      · have : (K : ℝ) < -(m : ℝ) := by exact_mod_cast (by omega : K < -m)
        rw [abs_of_neg (by linarith : (m : ℝ) < 0)]
        linarith
      · have : (K : ℝ) < (m : ℝ) := by exact_mod_cast h2
        rw [abs_of_pos (by linarith : 0 < (m : ℝ))]
        linarith
    have hnorm_ge : |(m : ℝ)| - |(n : ℝ)| ≤ ‖latticePt Λ m n‖ := by
      rcases hΛ with rfl | rfl
      · rw [latticePt_squareLattice]
        have h0 : |(!₂[2 * (m : ℝ), 2 * (n : ℝ)] : Plane) 0| ≤
            ‖(!₂[2 * (m : ℝ), 2 * (n : ℝ)] : Plane)‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (!₂[2 * (m : ℝ), 2 * (n : ℝ)] : Plane) 0
        simp only [Matrix.cons_val_zero] at h0
        have h1 : 2 * |(m : ℝ)| = |2 * (m : ℝ)| := by
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
      · rw [latticePt_triLattice]
        have h0 : |(!₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)] : Plane) 0| ≤
            ‖(!₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)] : Plane)‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (!₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)] : Plane) 0
        simp only [Matrix.cons_val_zero] at h0
        have h1 : 2 * |(m : ℝ)| - |(n : ℝ)| ≤ |2 * (m : ℝ) + (n : ℝ)| := by
          have := abs_add_le (2 * (m : ℝ) + (n : ℝ)) (-(n : ℝ))
          simp only [add_neg_cancel_right, abs_neg, abs_mul,
            abs_of_pos (two_pos : (0 : ℝ) < 2)] at this
          linarith
        linarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
    have h1 : |(m : ℝ)| / 2 ≤ ‖latticePt Λ m n‖ - ‖x‖ / δ := by linarith
    have hm_pos : 0 < |(m : ℝ)| := by linarith
    have hdist_ge : (δ / 2) * |(m : ℝ)| ≤ ‖x - δ • latticePt Λ m n‖ := by
      have htri : δ * ‖latticePt Λ m n‖ - ‖x‖ ≤ ‖x - δ • latticePt Λ m n‖ := by
        have := norm_sub_norm_le (δ • latticePt Λ m n) x
        rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hδ.le] at this
        exact this
      have hmul := mul_le_mul_of_nonneg_left h1 hδ.le
      have hsim : δ * (‖latticePt Λ m n‖ - ‖x‖ / δ) = δ * ‖latticePt Λ m n‖ - ‖x‖ := by
        field_simp [hδ.ne']
      linarith
    have hδ_le : δ ≤ ‖x - δ • latticePt Λ m n‖ := by
      have : 2 ≤ |(m : ℝ)| := by linarith
      nlinarith
    have hle1 := norm_stressTerm_le hδ (c m) (δ • latticePt Λ m n) x hδ_le
    have hsq_ge : (δ ^ 2 / 4) * (m : ℝ) ^ 2 ≤ ‖x - δ • latticePt Λ m n‖ ^ 2 := by
      have hnn : 0 ≤ (δ / 2) * |(m : ℝ)| := by positivity
      have hsq : ((δ / 2) * |(m : ℝ)|) ^ 2 ≤ ‖x - δ • latticePt Λ m n‖ ^ 2 := by nlinarith
      rw [mul_pow, div_pow, sq_abs] at hsq
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hm_ne : (m : ℝ) ≠ 0 := abs_pos.mp hm_pos
    have hdist_pos : 0 < ‖x - δ • latticePt Λ m n‖ := lt_of_lt_of_le hδ hδ_le
    have hdiv_le : δ ^ 2 / (2 * ‖x - δ • latticePt Λ m n‖ ^ 2) ≤ 2 * (1 / (m : ℝ) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : 2 * (1 / (m : ℝ) ^ 2) * (2 * ‖x - δ • latticePt Λ m n‖ ^ 2) ≥
          2 * (1 / (m : ℝ) ^ 2) * (2 * ((δ ^ 2 / 4) * (m : ℝ) ^ 2)) := by
        gcongr
      have hsim : 2 * (1 / (m : ℝ) ^ 2) * (2 * ((δ ^ 2 / 4) * (m : ℝ) ^ 2)) = δ ^ 2 := by
        field_simp [hm_ne]
        norm_num
      linarith
    have hle2 : ‖stressTerm δ (c m) (δ • latticePt Λ m n) x‖ ≤ (2 * C) * (1 / (m : ℝ) ^ 2) := by
      calc ‖stressTerm δ (c m) (δ • latticePt Λ m n) x‖
          ≤ (δ ^ 2 / (2 * ‖x - δ • latticePt Λ m n‖ ^ 2)) * ‖c m‖ := hle1
        _ ≤ (2 * (1 / (m : ℝ) ^ 2)) * C :=
            mul_le_mul hdiv_le (hc m) (norm_nonneg _) (by positivity)
        _ = (2 * C) * (1 / (m : ℝ) ^ 2) := by ring
    linarith
  exact (Finset.finite_toSet (Finset.Icc (-K) K)).subset hsub

private lemma tsum_latticePt_eq_finsum {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {δ : ℝ} (hδ : 0 < δ)
    (G : Plane → Plane) (S : Finset ↑(δ • Λ))
    (hS : ∀ y : ↑(δ • Λ), y ∉ S → G y.1 = 0) :
    (∑' n : ℤ, ∑' m : ℤ, G (δ • latticePt Λ m n)) = ∑ᶠ y : ↑(δ • Λ), G y.1 := by
  classical
  have hfin : ∑ᶠ y : ↑(δ • Λ), G y.1 = ∑ y ∈ S, G y.1 := by
    refine finsum_eq_sum_of_support_subset (fun y : ↑(δ • Λ) ↦ G y.1) ?_
    intro y hy
    rw [Function.mem_support] at hy
    rw [Finset.mem_coe]
    by_contra hnot
    exact hy (hS y hnot)
  let S₀ : Finset Plane := S.image Subtype.val
  have hS_eq : ∑ y ∈ S, G y.1 = ∑ y ∈ S₀, G y :=
    (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
  have hzero_off_S₀ : ∀ m n : ℤ, δ • latticePt Λ m n ∉ S₀ → G (δ • latticePt Λ m n) = 0 := by
    intro m n hm
    have hmem : δ • latticePt Λ m n ∈ δ • Λ := Set.smul_mem_smul_set (latticePt_mem hΛ m n)
    refine hS ⟨δ • latticePt Λ m n, hmem⟩ ?_
    intro hmemS
    exact hm (Finset.mem_image.mpr ⟨_, hmemS, rfl⟩)
  let idx : Plane → ℤ × ℤ := fun y ↦
    if hy : y ∈ δ • Λ then
      let h := (mem_smul_lattice_iff hΛ).mp hy
      (h.choose, h.choose_spec.choose)
    else (0, 0)
  have hidx_eq : ∀ {y : Plane} (hy : y ∈ δ • Λ),
      δ • latticePt Λ (idx y).1 (idx y).2 = y := by
    intro y hy
    simp only [idx, hy, ↓reduceDIte]
    exact ((mem_smul_lattice_iff hΛ).mp hy).choose_spec.choose_spec.symm
  have hidx_pt : ∀ m n : ℤ, idx (δ • latticePt Λ m n) = (m, n) := by
    intro m n
    have hy : δ • latticePt Λ m n ∈ δ • Λ := Set.smul_mem_smul_set (latticePt_mem hΛ m n)
    exact latticePt_inj hΛ (smul_right_injective Plane hδ.ne' (hidx_eq hy))
  let Nset : Finset ℤ := S₀.image (fun y ↦ (idx y).2)
  let Mset : Finset ℤ := S₀.image (fun y ↦ (idx y).1)
  have houter : ∀ n : ℤ, n ∉ Nset → (∑' m : ℤ, G (δ • latticePt Λ m n)) = 0 := by
    intro n hn
    have h0 : ∀ m : ℤ, G (δ • latticePt Λ m n) = 0 := by
      intro m
      refine hzero_off_S₀ m n fun hmem ↦ hn ?_
      exact Finset.mem_image.mpr ⟨_, hmem, congrArg Prod.snd (hidx_pt m n)⟩
    simp [h0]
  have hinner : ∀ n : ℤ,
      (∑' m : ℤ, G (δ • latticePt Λ m n)) = ∑ m ∈ Mset, G (δ • latticePt Λ m n) := by
    intro n
    refine tsum_eq_sum fun m hm ↦ hzero_off_S₀ m n fun hmem ↦ hm ?_
    exact Finset.mem_image.mpr ⟨_, hmem, congrArg Prod.fst (hidx_pt m n)⟩
  rw [tsum_eq_sum houter]
  simp_rw [hinner]
  rw [Finset.sum_comm, ← Finset.sum_product', hfin, hS_eq]
  have hsub_prod : S₀.image idx ⊆ Mset ×ˢ Nset := by
    intro ⟨m, n⟩ hmn
    rw [Finset.mem_image] at hmn
    rcases hmn with ⟨y, hy, heq⟩
    exact Finset.mem_product.mpr ⟨(congrArg Prod.fst heq.symm) ▸ Finset.mem_image_of_mem _ hy,
      (congrArg Prod.snd heq.symm) ▸ Finset.mem_image_of_mem _ hy⟩
  have hzero_prod : ∀ p' ∈ Mset ×ˢ Nset, p' ∉ S₀.image idx →
      G (δ • latticePt Λ p'.1 p'.2) = 0 := by
    intro ⟨m, n⟩ _ hnot
    refine hzero_off_S₀ m n fun hmem ↦ hnot ?_
    exact Finset.mem_image.mpr ⟨_, hmem, hidx_pt m n⟩
  rw [← Finset.sum_subset hsub_prod hzero_prod, Finset.sum_image]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨y', _, rfl⟩
    rw [hidx_eq y'.2]
  · intro y₁ hy₁ y₂ hy₂ h
    rcases Finset.mem_image.mp hy₁ with ⟨y₁', _, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨y₂', _, rfl⟩
    rw [← hidx_eq y₁'.2, ← hidx_eq y₂'.2, h]

/-- Bridge between `fullSpaceStressLoc` and `fullSpaceStress` for any `p : FullSpacePlasticity`
whose lattice cell averages have finite support on `δ • Λ`. -/
theorem fullSpaceStressLoc_eq_fullSpaceStress {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (p : FullSpacePlasticity)
    (hsupp : (Function.support fun y : ↑(δ • Λ) ↦ latticeCellAvg δ p y).Finite)
    (x : Plane) :
    fullSpaceStressLoc Λ μ γ δ p x = fullSpaceStress Λ μ γ δ p x := by
  classical
  change μ • (γ • e₂ +
      ∑' n : ℤ, ∑' m : ℤ,
        stressTerm δ (latticeCellAvg δ p (δ • latticePt Λ m n)) (δ • latticePt Λ m n) x) =
    μ • (γ • e₂ +
      ∑ᶠ y : ↑(δ • Λ),
        (eshelbyGrad δ (latticeCellAvg δ p y) (x - y) -
          (ball (y : Plane) δ).indicator (fun _ ↦ latticeCellAvg δ p y) x))
  congr 2
  refine tsum_latticePt_eq_finsum hΛ hδ (fun y ↦ stressTerm δ (latticeCellAvg δ p y) y x)
    hsupp.toFinset ?_
  intro y hy
  have h0 : latticeCellAvg δ p y = 0 := by
    by_contra hnz
    apply hy
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact hnz
  simp [h0]

/-- Bridge between `fullSpaceStressLoc` and `fullSpaceStress` for any finite sum of localized
ball increments on `δ • Λ`. -/
theorem fullSpaceStressLoc_sum_ballIncR2 {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset Plane) (hS : (S : Set Plane) ⊆ δ • Λ) (ν : Plane → Plane) (c : Plane → ℝ)
    (x : Plane) :
    fullSpaceStressLoc Λ μ γ δ ((∑ y ∈ S, ballIncR2 y (ν y) (c y) δ : FullSpacePlasticity) :
        Plane → Plane) x =
      fullSpaceStress Λ μ γ δ (∑ y ∈ S, ballIncR2 y (ν y) (c y) δ) x := by
  classical
  let p : FullSpacePlasticity := ∑ y ∈ S, ballIncR2 y (ν y) (c y) δ
  let T : Finset ↑(δ • Λ) := S.preimage Subtype.val Subtype.val_injective.injOn
  have hsupp_fin : (Function.support fun y : ↑(δ • Λ) ↦ latticeCellAvg δ p y).Finite := by
    refine (Finset.finite_toSet T).subset ?_
    intro y hy
    rw [Function.mem_support] at hy
    rw [Finset.mem_coe, Finset.mem_preimage]
    by_contra hnot
    apply hy
    rw [show p = ∑ s ∈ S, ballIncR2 s (ν s) (c s) δ from rfl, latticeCellAvg_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ y.1 := fun h ↦ hnot (h ▸ hs)
    exact latticeCellAvg_ballIncR2_of_disjoint δ
      (disjoint_ball_of_mem_smul_lattice hΛ hδ (hS hs) y.2 hne) _ _
  exact fullSpaceStressLoc_eq_fullSpaceStress hΛ μ γ hδ p hsupp_fin x

/-- Locally `L²` energy-change functional `\Fcal_p(q)` evaluating the stress via
`fullSpaceStressLoc`. -/
@[expose] def fullSpaceEnergyChangeLoc (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (p : Plane → Plane) (q : FullSpacePlasticity) : EReal :=
  @ite _ (q = 0) (Classical.propDecidable _) 0
    (@dite _ (∃ y ∈ δ • Λ, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncR2 y ν γ₀ δ)
      (Classical.propDecidable _)
      (fun h ↦
        let y := h.choose
        let ν := h.choose_spec.2.choose
        (((-γ₀ * (volume (ball (0 : Plane) δ)).toReal *
          (⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ - σ_c - γ₀ * μ / 4)) : ℝ) : EReal))
      (fun _ ↦ ⊤))

/-- Energy change of the zero increment vanishes in `fullSpaceEnergyChangeLoc`. -/
@[simp]
theorem fullSpaceEnergyChangeLoc_zero (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (p : Plane → Plane) :
    fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p 0 = 0 := by
  simp [fullSpaceEnergyChangeLoc]

/-- Energy change of `ballIncR2 y ν γ₀ δ` in `fullSpaceEnergyChangeLoc`. -/
theorem fullSpaceEnergyChangeLoc_ballIncR2 {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ σ_c γ : ℝ) {γ₀ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (p : Plane → Plane)
    {y ν : Plane} (hy : y ∈ δ • Λ) (hν : ‖ν‖ = 1) :
    fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p (ballIncR2 y ν γ₀ δ) =
      (((-γ₀ * (volume (ball (0 : Plane) δ)).toReal *
        (⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ - σ_c - γ₀ * μ / 4)) : ℝ) : EReal) := by
  have hne : ballIncR2 y ν γ₀ δ ≠ 0 := ballIncR2_ne_zero y hν hγ₀.ne' hδ
  have hex : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧ ballIncR2 y ν γ₀ δ = ballIncR2 y' ν' γ₀ δ :=
    ⟨y, hy, ν, hν, rfl⟩
  simp only [fullSpaceEnergyChangeLoc, hne, ↓reduceIte, hex, ↓reduceDIte]
  have hinj := ballIncR2_inj hΛ hγ₀.ne' hδ hex.choose_spec.1 hy
    hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2.symm
  congr 2
  rw [hinj.2]
  congr 4
  exact hinj.1

/-- Global minimizers in `FullSpacePlasticity` of `fullSpaceEnergyChangeLoc`. -/
@[expose] def fullSpaceArgminLoc (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (p : Plane → Plane) : Set FullSpacePlasticity :=
  { q | ∀ q' : FullSpacePlasticity,
    fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p q ≤
      fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p q' }

/-- Characterization of `0 ∈ fullSpaceArgminLoc`. -/
theorem zero_mem_fullSpaceArgminLoc_iff {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (p : Plane → Plane) :
    0 ∈ fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ p ↔
      ∀ y' ∈ δ • Λ, ‖fullSpaceStressLoc Λ μ γ δ p y'‖ ≤ σ_c + γ₀ * μ / 4 := by
  have hK : 0 < γ₀ * (volume (ball (0 : Plane) δ)).toReal :=
    mul_pos hγ₀ (volume_ball_fin_two_pos hδ 0)
  constructor
  · intro h0 y' hy'
    by_cases hs : fullSpaceStressLoc Λ μ γ δ p y' = 0
    · have hle := h0 (ballIncR2 y' e₁ γ₀ δ)
      rw [fullSpaceEnergyChangeLoc_zero,
        fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' norm_e₁, hs, inner_zero_left,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
      rw [hs, norm_zero]
      nlinarith
    · set ν' : Plane :=
        ‖fullSpaceStressLoc Λ μ γ δ p y'‖⁻¹ • fullSpaceStressLoc Λ μ γ δ p y'
      have hν' : ‖ν'‖ = 1 := by
        simp only [ν', norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)
      have hle := h0 (ballIncR2 y' ν' γ₀ δ)
      rw [fullSpaceEnergyChangeLoc_zero,
        fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν', ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hle
      have hin : ⟪fullSpaceStressLoc Λ μ γ δ p y', ν'⟫_ℝ =
          ‖fullSpaceStressLoc Λ μ γ δ p y'‖ := by
        simp only [ν', real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hsn : ‖fullSpaceStressLoc Λ μ γ δ p y'‖ ≠ 0 := norm_ne_zero_iff.mpr hs
        field_simp [hsn]
      rw [hin] at hle
      nlinarith
  · intro hbound q'
    by_cases hq0 : q' = 0
    · subst hq0; simp
    · by_cases hex : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧ q' = ballIncR2 y' ν' γ₀ δ
      · rcases hex with ⟨y', hy', ν', hν', rfl⟩
        rw [fullSpaceEnergyChangeLoc_zero,
          fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν', ← EReal.coe_zero,
          EReal.coe_le_coe_iff]
        have hcs : ⟪fullSpaceStressLoc Λ μ γ δ p y', ν'⟫_ℝ ≤
            ‖fullSpaceStressLoc Λ μ γ δ p y'‖ := by
          calc ⟪fullSpaceStressLoc Λ μ γ δ p y', ν'⟫_ℝ
              ≤ ‖fullSpaceStressLoc Λ μ γ δ p y'‖ * ‖ν'‖ := real_inner_le_norm _ _
            _ = ‖fullSpaceStressLoc Λ μ γ δ p y'‖ := by rw [hν', mul_one]
        have hle := hcs.trans (hbound y' hy')
        nlinarith
      · have htop : fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p q' = ⊤ := by
          simp only [fullSpaceEnergyChangeLoc, hq0, ↓reduceIte, hex, ↓reduceDIte]
        rw [htop]
        exact le_top

/-- Characterization of nonzero minimizers in `fullSpaceArgminLoc`. -/
theorem mem_fullSpaceArgminLoc_iff {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (p : Plane → Plane) {y ν : Plane} (hy : y ∈ δ • Λ) (hν : ‖ν‖ = 1) :
    ballIncR2 y ν γ₀ δ ∈ fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ p ↔
      ν = ‖fullSpaceStressLoc Λ μ γ δ p y‖⁻¹ • fullSpaceStressLoc Λ μ γ δ p y ∧
        (∀ y' ∈ δ • Λ, ‖fullSpaceStressLoc Λ μ γ δ p y'‖ ≤ ‖fullSpaceStressLoc Λ μ γ δ p y‖) ∧
        σ_c + γ₀ * μ / 4 ≤ ‖fullSpaceStressLoc Λ μ γ δ p y‖ := by
  have hK : 0 < γ₀ * (volume (ball (0 : Plane) δ)).toReal :=
    mul_pos hγ₀ (volume_ball_fin_two_pos hδ 0)
  have hT : 0 < σ_c + γ₀ * μ / 4 := by positivity
  constructor
  · intro hmin
    have h0 := hmin 0
    rw [fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
      fullSpaceEnergyChangeLoc_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    have hT_le_in : σ_c + γ₀ * μ / 4 ≤ ⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ := by nlinarith
    have hin_le_norm : ⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ ≤
        ‖fullSpaceStressLoc Λ μ γ δ p y‖ := by
      calc ⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ
          ≤ ‖fullSpaceStressLoc Λ μ γ δ p y‖ * ‖ν‖ := real_inner_le_norm _ _
        _ = ‖fullSpaceStressLoc Λ μ γ δ p y‖ := by rw [hν, mul_one]
    have hT_le_norm : σ_c + γ₀ * μ / 4 ≤ ‖fullSpaceStressLoc Λ μ γ δ p y‖ :=
      hT_le_in.trans hin_le_norm
    have hs_ne : fullSpaceStressLoc Λ μ γ δ p y ≠ 0 := by
      rw [← norm_ne_zero_iff]; linarith
    set ν₀ : Plane :=
      ‖fullSpaceStressLoc Λ μ γ δ p y‖⁻¹ • fullSpaceStressLoc Λ μ γ δ p y
    have hν₀ : ‖ν₀‖ = 1 := by
      simp only [ν₀, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne)
    have hin_ν₀ : ⟪fullSpaceStressLoc Λ μ γ δ p y, ν₀⟫_ℝ =
        ‖fullSpaceStressLoc Λ μ γ δ p y‖ := by
      simp only [ν₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsn : ‖fullSpaceStressLoc Λ μ γ δ p y‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
      field_simp [hsn]
    have hself := hmin (ballIncR2 y ν₀ γ₀ δ)
    rw [fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
      fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν₀,
      EReal.coe_le_coe_iff, hin_ν₀] at hself
    have hnorm_le_in : ‖fullSpaceStressLoc Λ μ γ δ p y‖ ≤
        ⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ := by nlinarith
    have hin_eq : ⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ =
        ‖fullSpaceStressLoc Λ μ γ δ p y‖ :=
      le_antisymm hin_le_norm hnorm_le_in
    have hν_eq : ν = ν₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      have hsq : ‖ν - ν₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hν, hν₀, real_inner_comm]
        have hsn : ‖fullSpaceStressLoc Λ μ γ δ p y‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
        have hin' : ⟪ν₀, ν⟫_ℝ = 1 := by
          simp only [ν₀, real_inner_smul_left, hin_eq]
          field_simp [hsn]
        rw [hin']
        ring
      nlinarith [norm_nonneg (ν - ν₀)]
    refine ⟨hν_eq, ?_, hT_le_norm⟩
    intro y' hy'
    by_cases hs' : fullSpaceStressLoc Λ μ γ δ p y' = 0
    · rw [hs', norm_zero]; exact hT.le.trans hT_le_norm
    · set ν' : Plane :=
        ‖fullSpaceStressLoc Λ μ γ δ p y'‖⁻¹ • fullSpaceStressLoc Λ μ γ δ p y'
      have hν' : ‖ν'‖ = 1 := by
        simp only [ν', norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs')
      have hcomp := hmin (ballIncR2 y' ν' γ₀ δ)
      rw [fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
        fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν',
        EReal.coe_le_coe_iff, hin_eq] at hcomp
      have hin' : ⟪fullSpaceStressLoc Λ μ γ δ p y', ν'⟫_ℝ =
          ‖fullSpaceStressLoc Λ μ γ δ p y'‖ := by
        simp only [ν', real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hsn' : ‖fullSpaceStressLoc Λ μ γ δ p y'‖ ≠ 0 := norm_ne_zero_iff.mpr hs'
        field_simp [hsn']
      rw [hin'] at hcomp
      nlinarith
  · rintro ⟨hν_eq, hmax, hthr⟩ q'
    have hs_ne : fullSpaceStressLoc Λ μ γ δ p y ≠ 0 := by
      rw [← norm_ne_zero_iff]; linarith
    have hin_eq : ⟪fullSpaceStressLoc Λ μ γ δ p y, ν⟫_ℝ =
        ‖fullSpaceStressLoc Λ μ γ δ p y‖ := by
      rw [hν_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsn : ‖fullSpaceStressLoc Λ μ γ δ p y‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
      field_simp [hsn]
    by_cases hq0 : q' = 0
    · subst hq0
      rw [fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
        fullSpaceEnergyChangeLoc_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff, hin_eq]
      nlinarith
    · by_cases hex : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧ q' = ballIncR2 y' ν' γ₀ δ
      · rcases hex with ⟨y', hy', ν', hν', rfl⟩
        rw [fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
          fullSpaceEnergyChangeLoc_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν',
          EReal.coe_le_coe_iff, hin_eq]
        have hcs : ⟪fullSpaceStressLoc Λ μ γ δ p y', ν'⟫_ℝ ≤
            ‖fullSpaceStressLoc Λ μ γ δ p y'‖ := by
          calc ⟪fullSpaceStressLoc Λ μ γ δ p y', ν'⟫_ℝ
              ≤ ‖fullSpaceStressLoc Λ μ γ δ p y'‖ * ‖ν'‖ := real_inner_le_norm _ _
            _ = ‖fullSpaceStressLoc Λ μ γ δ p y'‖ := by rw [hν', mul_one]
        have hle := hcs.trans (hmax y' hy')
        nlinarith
      · have htop : fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p q' = ⊤ := by
          simp only [fullSpaceEnergyChangeLoc, hq0, ↓reduceIte, hex, ↓reduceDIte]
        rw [htop]
        exact le_top

/-- Every minimizer of `fullSpaceEnergyChangeLoc` belongs to `fullSpaceIncrements`. -/
theorem mem_fullSpaceIncrements_of_mem_argminLoc {Λ : Set Plane}
    {μ σ_c γ γ₀ δ : ℝ} {p : Plane → Plane} {q : FullSpacePlasticity}
    (hq : q ∈ fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ p) :
    q ∈ fullSpaceIncrements Λ γ₀ δ := by
  by_cases hq0 : q = 0
  · subst hq0; exact Or.inl rfl
  · by_cases hex : ∃ y ∈ δ • Λ, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncR2 y ν γ₀ δ
    · rcases hex with ⟨y, hy, ν, hν, rfl⟩
      exact Or.inr ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have htop : fullSpaceEnergyChangeLoc Λ μ σ_c γ γ₀ δ p q = ⊤ := by
        simp only [fullSpaceEnergyChangeLoc, hq0, ↓reduceIte, hex, ↓reduceDIte]
      have h0 := hq 0
      rw [htop, fullSpaceEnergyChangeLoc_zero] at h0
      exact not_lt_of_ge h0 (EReal.coe_lt_top 0)

/-- Strictly nontrivial `k`-step cascade set `\Bcal_k(p)` on `Plane →ₘ[volume] Plane`. -/
@[expose] def fullSpaceBcalLoc (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ) :
    ℕ → (Plane →ₘ[volume] Plane) → Set (Plane →ₘ[volume] Plane)
  | 0, p => {p}
  | k + 1, p =>
      ⋃ ptilde ∈ fullSpaceBcalLoc Λ μ σ_c γ γ₀ δ k p,
        ((fun q : FullSpacePlasticity ↦ ptilde + q.1) ''
          fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ ptilde) \ {ptilde}

/-- Base case of `fullSpaceBcalLoc` at `k = 0`. -/
@[simp]
theorem fullSpaceBcalLoc_zero (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (p : Plane →ₘ[volume] Plane) :
    fullSpaceBcalLoc Λ μ σ_c γ γ₀ δ 0 p = {p} := rfl

/-- Recursive step of `fullSpaceBcalLoc` at `k + 1`. -/
@[simp]
theorem fullSpaceBcalLoc_succ (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (k : ℕ) (p : Plane →ₘ[volume] Plane) :
    fullSpaceBcalLoc Λ μ σ_c γ γ₀ δ (k + 1) p =
      ⋃ ptilde ∈ fullSpaceBcalLoc Λ μ σ_c γ γ₀ δ k p,
        ((fun q : FullSpacePlasticity ↦ ptilde + q.1) ''
          fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ ptilde) \ {ptilde} := rfl

/-- Permissible cascade set `\Acal_k(p)` on `Plane →ₘ[volume] Plane`. -/
@[expose] def fullSpaceAcalLoc (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ) :
    ℕ → (Plane →ₘ[volume] Plane) → Set (Plane →ₘ[volume] Plane)
  | 0, p => {p}
  | k + 1, p =>
      fullSpaceBcalLoc Λ μ σ_c γ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ fullSpaceAcalLoc Λ μ σ_c γ γ₀ δ k p,
          ((fun q : FullSpacePlasticity ↦ ptilde + q.1) ''
            fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}

/-- Base case of `fullSpaceAcalLoc` at `k = 0`. -/
@[simp]
theorem fullSpaceAcalLoc_zero (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (p : Plane →ₘ[volume] Plane) :
    fullSpaceAcalLoc Λ μ σ_c γ γ₀ δ 0 p = {p} := rfl

/-- Recursive step of `fullSpaceAcalLoc` at `k + 1`. -/
@[simp]
theorem fullSpaceAcalLoc_succ (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (k : ℕ) (p : Plane →ₘ[volume] Plane) :
    fullSpaceAcalLoc Λ μ σ_c γ γ₀ δ (k + 1) p =
      fullSpaceBcalLoc Λ μ σ_c γ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ fullSpaceAcalLoc Λ μ σ_c γ γ₀ δ k p,
          ((fun q : FullSpacePlasticity ↦ ptilde + q.1) ''
            fullSpaceArgminLoc Λ μ σ_c γ γ₀ δ ptilde) ∩ {ptilde} := rfl

/-! ### Cell averages and bilateral row-sum evaluations -/

/-- Lattice cell average of `fullRowField x₀ ν γ₀ δ` at `y ∈ δ • Λ`. -/
theorem latticeCellAvgLoc_fullRowField {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {δ : ℝ} (hδ : 0 < δ) {x₀ : Plane}
    (hstep : ∀ j : ℤ, x₀ + (2 * (j : ℝ) * δ) • e₁ ∈ δ • Λ)
    (ν : Plane) (γ₀ : ℝ) {y : Plane} (hy : y ∈ δ • Λ) :
    latticeCellAvgLoc δ (fullRowField x₀ ν γ₀ δ) y =
      @ite _ (∃ j : ℤ, y = x₀ + (2 * (j : ℝ) * δ) • e₁) (Classical.propDecidable _)
        (γ₀ • ν) 0 := by
  classical
  have hvol_eq : volume (ball y δ) = volume (ball (0 : Plane) δ) := by
    simp [EuclideanSpace.volume_ball_fin_two]
  have hvol_pos : (volume (ball (0 : Plane) δ)).toReal ≠ 0 :=
    (volume_ball_fin_two_pos hδ 0).ne'
  simp only [latticeCellAvgLoc, fullRowField]
  split_ifs with h
  · rcases h with ⟨j, rfl⟩
    have hint : ∫ z in ball (x₀ + (2 * (j : ℝ) * δ) • e₁) δ,
        (⋃ j' : ℤ, ball (x₀ + (2 * (j' : ℝ) * δ) • e₁) δ).indicator (fun _ ↦ γ₀ • ν) z =
        (volume (ball (x₀ + (2 * (j : ℝ) * δ) • e₁) δ)).toReal • (γ₀ • ν) := by
      rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦
        indicator_of_mem (Set.mem_iUnion.mpr ⟨j, hz⟩) _]
      simp [Measure.real]
    rw [hint, hvol_eq, smul_smul, inv_mul_cancel₀ hvol_pos, one_smul]
  · have hzero : ∀ z ∈ ball y δ,
        (⋃ j' : ℤ, ball (x₀ + (2 * (j' : ℝ) * δ) • e₁) δ).indicator (fun _ ↦ γ₀ • ν) z = 0 := by
      intro z hz
      refine indicator_of_notMem ?_ _
      rw [Set.mem_iUnion]
      rintro ⟨j, hj⟩
      have hne : y ≠ x₀ + (2 * (j : ℝ) * δ) • e₁ := fun heq ↦ h ⟨j, heq⟩
      exact Set.disjoint_left.mp (disjoint_ball_of_mem_smul_lattice hΛ hδ hy (hstep j) hne) hz hj
    rw [setIntegral_congr_fun measurableSet_ball hzero]
    simp

/-- Triangular lattice row-and-column step membership. -/
theorem tri_row_step_mem {δ : ℝ} {x₀ : Plane} (hx₀ : x₀ ∈ δ • triLattice) (l j : ℤ) :
    x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁ ∈ δ • triLattice := by
  rcases Set.mem_smul_set.mp hx₀ with ⟨x₀', hx₀', rfl⟩
  rw [show δ • x₀' + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁ =
      δ • (x₀' + ((l : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) by module]
  refine Set.smul_mem_smul_set (add_mem_triLattice hx₀' ⟨j, l, ?_⟩)
  ext i
  fin_cases i <;> simp <;> ring

/-- Lattice cell average of `bandRowsField x₀ ν γ₀ δ ℓ` at `y ∈ δ • triLattice`. -/
theorem latticeCellAvgLoc_bandRowsField {δ : ℝ} (hδ : 0 < δ)
    {x₀ : Plane} (hx₀ : x₀ ∈ δ • triLattice) (ν : Plane) (γ₀ : ℝ) (ℓ : ℕ)
    {y : Plane} (hy : y ∈ δ • triLattice) :
    latticeCellAvgLoc δ (bandRowsField x₀ ν γ₀ δ ℓ) y =
      @ite _ (∃ l ∈ Finset.range ℓ, ∃ j : ℤ,
        y = x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁)
        (Classical.propDecidable _) (γ₀ • ν) 0 := by
  classical
  have hsum_avg : latticeCellAvgLoc δ (bandRowsField x₀ ν γ₀ δ ℓ) y =
      ∑ l ∈ Finset.range ℓ,
        latticeCellAvgLoc δ (fullRowField (x₀ + (l : ℝ) • (δ • !₂[1, √3])) ν γ₀ δ) y := by
    simp only [latticeCellAvgLoc, bandRowsField]
    rw [integral_finsetSum _ fun l _ ↦ integrableOn_ball_fullRowField _ _ _ _ _ _]
    rw [Finset.smul_sum]
  rw [hsum_avg]
  have hterm : ∀ l : ℕ,
      latticeCellAvgLoc δ (fullRowField (x₀ + (l : ℝ) • (δ • !₂[1, √3])) ν γ₀ δ) y =
        @ite _ (∃ j : ℤ, y = x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁)
          (Classical.propDecidable _) (γ₀ • ν) 0 := by
    intro l
    have hstep_l : ∀ j : ℤ,
        x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁ ∈ δ • triLattice :=
      fun j ↦ tri_row_step_mem hx₀ l j
    exact latticeCellAvgLoc_fullRowField (Or.inr rfl) hδ hstep_l ν γ₀ hy
  split_ifs with h
  · rcases h with ⟨l₀, hl₀, j₀, rfl⟩
    rw [← Finset.add_sum_erase _ _ hl₀, hterm l₀]
    have hpos_it : (∃ j : ℤ,
        x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) + (2 * (j₀ : ℝ) * δ) • e₁ =
          x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁) = True :=
      eq_true ⟨j₀, rfl⟩
    have hrest : ∑ l ∈ (Finset.range ℓ).erase l₀,
        latticeCellAvgLoc δ (fullRowField (x₀ + (l : ℝ) • (δ • !₂[1, √3])) ν γ₀ δ)
          (x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) + (2 * (j₀ : ℝ) * δ) • e₁) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_erase] at hl
      rw [hterm l]
      have hfalse : (∃ j : ℤ,
          x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) + (2 * (j₀ : ℝ) * δ) • e₁ =
            x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁) = False :=
        eq_false (by
          rintro ⟨j, heq⟩
          have h1 := congrArg (fun v : Plane ↦ v 1) heq
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            e₁_apply_one, smul_eq_mul, mul_zero, add_zero] at h1
          have hdiff : ((l₀ : ℝ) - l) * (δ * √3) = 0 := by linarith
          have hne : (δ * √3 : ℝ) ≠ 0 := by positivity
          have hl_eq : (l₀ : ℝ) = l := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
          exact hl.1 (Nat.cast_injective hl_eq.symm))
      rw [hfalse]
      simp
    simp only [hpos_it, ↓reduceIte, hrest, add_zero]
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [hterm l]
    have hfalse : (∃ j : ℤ, y = x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁) =
        False := eq_false fun ⟨j, heq⟩ ↦ h ⟨l, hl, j, heq⟩
    simp [hfalse]

private lemma summable_pi_two_iff {f : ℤ → Plane} :
    Summable f ↔ Summable (fun j : ℤ ↦ f j 0) ∧ Summable (fun j : ℤ ↦ f j 1) := by
  constructor
  · intro hf
    exact ⟨(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).summable hf,
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).summable hf⟩
  · rintro ⟨h0, h1⟩
    have heq : f = fun j ↦ f j 0 • e₁ + f j 1 • e₂ :=
      funext fun j ↦ by ext i; fin_cases i <;> simp
    rw [heq]
    exact (h0.smul_const e₁).add (h1.smul_const e₂)

private lemma tsum_pi_two_apply {f : ℤ → Plane} (hf : Summable f) (i : Fin 2) :
    (∑' j : ℤ, f j) i = ∑' j : ℤ, f j i := by
  change (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (∑' j : ℤ, f j) =
    ∑' j : ℤ, (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (f j)
  exact ContinuousLinearMap.map_tsum _ hf

private lemma eq_smul_e₂_of_tsum {f : ℤ → Plane} (hf : Summable f) {c : ℝ}
    (h0 : (∑' j : ℤ, f j 0) = 0) (h1 : (∑' j : ℤ, f j 1) = c) :
    (∑' j : ℤ, f j) = c • e₂ := by
  ext i
  fin_cases i
  · exact (tsum_pi_two_apply hf 0).trans (by simp [h0])
  · exact (tsum_pi_two_apply hf 1).trans (by simp [h1])

private lemma tsum_stressTerm_odd_first_comp_zero {a b : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ ↦ (-(a * (2 * (j : ℝ) + 1) * b)) /
        (((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2)) ∧
      (∑' j : ℤ, (-(a * (2 * (j : ℝ) + 1) * b)) /
        (((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2)) = 0 := by
  let g : ℤ → ℝ := fun j ↦ (-(a * (2 * (j : ℝ) + 1) * b)) /
    (((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2)
  have hbound : ∀ j : ℤ, ‖g j‖ ≤ (a * (3 * √3 / 16)) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by
    intro j
    have hs_pos : 0 < |2 * (j : ℝ) + 1| := by
      have h1 : (1 : ℤ) ≤ |2 * j + 1| := Int.one_le_abs (by omega)
      have : (1 : ℝ) ≤ |2 * (j : ℝ) + 1| := by exact_mod_cast h1
      linarith
    have hs_ne : (2 * (j : ℝ) + 1) ≠ 0 := abs_pos.mp hs_pos
    have hden_pos : 0 < ((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2 := by positivity
    have h2 := ShearBand.Series.two_mul_abs_div_sq_add_sq_le hs_pos b
    rw [sq_abs] at h2
    rw [Real.norm_eq_abs]
    simp only [g, abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_of_pos ha]
    have hle : a * |2 * (j : ℝ) + 1| * |b| / ((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2 =
        (a / 2) * (2 * |2 * (j : ℝ) + 1| * |b| / ((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2) := by ring
    rw [hle]
    calc (a / 2) * (2 * |2 * (j : ℝ) + 1| * |b| / ((2 * (j : ℝ) + 1) ^ 2 + b ^ 2) ^ 2)
        ≤ (a / 2) * (3 * √3 / (8 * (2 * (j : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (a * (3 * √3 / 16)) * (1 / (2 * (j : ℝ) + 1) ^ 2) := by field_simp; ring
  have hsum : Summable g := Summable.of_norm_bounded
    (ShearBand.Series.hasSum_int_odd_inv_sq.summable.mul_left (a * (3 * √3 / 16))) hbound
  refine ⟨hsum, ?_⟩
  let e : ℤ ≃ ℤ := Equiv.subLeft (-1)
  have he : ∑' j : ℤ, g (e j) = ∑' j : ℤ, g j := e.tsum_eq g
  have hneg : ∀ j : ℤ, g (e j) = -g j := fun j ↦ by
    simp only [g, e, Equiv.subLeft_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]
    have hlin : 2 * (-1 - (j : ℝ)) + 1 = -(2 * (j : ℝ) + 1) := by ring
    rw [hlin, neg_sq]
    ring
  simp_rw [hneg, tsum_neg] at he
  linarith

private lemma tsum_stressTerm_even_first_comp_zero {a b : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ ↦ (-(a * (j : ℝ) * b)) / (((j : ℝ) ^ 2 + b ^ 2) ^ 2)) ∧
      (∑' j : ℤ, (-(a * (j : ℝ) * b)) / (((j : ℝ) ^ 2 + b ^ 2) ^ 2)) = 0 := by
  let g : ℤ → ℝ := fun j ↦ (-(a * (j : ℝ) * b)) / (((j : ℝ) ^ 2 + b ^ 2) ^ 2)
  have hbound : ∀ j : ℤ, ‖g j‖ ≤ (a * (3 * √3 / 16)) * (1 / (j : ℝ) ^ 2) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [g]
    · have hs_pos : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
      have hj_ne : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
      have hden_pos : 0 < ((j : ℝ) ^ 2 + b ^ 2) ^ 2 := by positivity
      have h2 := ShearBand.Series.two_mul_abs_div_sq_add_sq_le hs_pos b
      rw [sq_abs] at h2
      rw [Real.norm_eq_abs]
      simp only [g, abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_of_pos ha]
      have hle : a * |(j : ℝ)| * |b| / ((j : ℝ) ^ 2 + b ^ 2) ^ 2 =
          (a / 2) * (2 * |(j : ℝ)| * |b| / ((j : ℝ) ^ 2 + b ^ 2) ^ 2) := by ring
      rw [hle]
      calc (a / 2) * (2 * |(j : ℝ)| * |b| / ((j : ℝ) ^ 2 + b ^ 2) ^ 2)
          ≤ (a / 2) * (3 * √3 / (8 * (j : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (a * (3 * √3 / 16)) * (1 / (j : ℝ) ^ 2) := by ring
  have hsum : Summable g := Summable.of_norm_bounded
    (ShearBand.Series.hasSum_int_inv_sq.summable.mul_left (a * (3 * √3 / 16))) hbound
  refine ⟨hsum, ?_⟩
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  have he : ∑' j : ℤ, g (e j) = ∑' j : ℤ, g j := e.tsum_eq g
  have hneg : ∀ j : ℤ, g (e j) = -g j := fun j ↦ by
    simp only [g, e, Equiv.neg_apply, Int.cast_neg, neg_sq]
    ring
  simp_rw [hneg, tsum_neg] at he
  linarith

/-- Bilateral row sum at an activated center on the row itself: equals
`(-(1 / 2 - π² / 24)) • e₂`. -/
theorem tsum_stressTerm_row_same (j₀ : ℤ) :
    (∑' j : ℤ, stressTerm 1 e₂ ((2 * (j : ℝ)) • e₁) ((2 * (j₀ : ℝ)) • e₁)) =
      (-(1 / 2 - Real.pi ^ 2 / 24)) • e₂ := by
  let f : ℤ → Plane := fun j ↦ stressTerm 1 e₂ ((2 * (j : ℝ)) • e₁) ((2 * (j₀ : ℝ)) • e₁)
  have hf_val : ∀ j : ℤ, f j =
      (if j = j₀ then -(1 / 2 : ℝ) else 1 / (8 * ((j₀ : ℝ) - j) ^ 2)) • e₂ := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      have h0_mem : (0 : Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
      have hmem : (2 * (j : ℝ)) • e₁ ∈ ball ((2 * (j : ℝ)) • e₁) 1 := mem_ball_self zero_lt_one
      simp only [f, ↓reduceIte, stressTerm, sub_self, eshelbyGrad_ball h0_mem,
        indicator_of_mem hmem]
      module
    · simp only [f, hj, ↓reduceIte, stressTerm]
      have hne : (2 * (j₀ : ℝ)) • e₁ ∉ ball ((2 * (j : ℝ)) • e₁) 1 := by
        rw [mem_ball, dist_eq_norm, show (2 * (j₀ : ℝ)) • e₁ - (2 * (j : ℝ)) • e₁ =
            (2 * ((j₀ : ℝ) - j)) • e₁ by module, norm_smul, norm_e₁, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have h1 : (1 : ℝ) ≤ |(j₀ : ℝ) - j| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hj))
        linarith
      have hdiff : (2 * (j₀ : ℝ)) • e₁ - (2 * (j : ℝ)) • e₁ = !₂[2 * ((j₀ : ℝ) - j), 0] := by
        ext i; fin_cases i
        · simp; ring
        · simp
      have hnot0 : !₂[2 * ((j₀ : ℝ) - j), 0] ∉ ball (0 : Plane) 1 := by
        rw [mem_ball_zero_iff, not_lt, ← hdiff]
        rw [mem_ball, dist_eq_norm, not_lt] at hne
        exact hne
      rw [indicator_of_notMem hne, sub_zero, hdiff, eshelbyGrad_e₂_compl_ball hnot0]
      have hmj : (j₀ : ℝ) - j ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hj)
      ext i
      fin_cases i
      · simp
      · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, e₂_apply_one, mul_one, one_pow]
        field_simp [hmj]
        ring
  have h0 : Summable (fun j : ℤ ↦ 1 / (8 * ((j₀ : ℝ) - j) ^ 2)) := by
    let e : ℤ ≃ ℤ := Equiv.subLeft j₀
    rw [← e.summable_iff]
    refine (ShearBand.Series.hasSum_int_inv_sq.summable.mul_left (1 / 8 : ℝ)).congr fun k ↦ ?_
    simp only [e, Function.comp_apply, Equiv.subLeft_apply, Int.cast_sub]
    ring
  have hsplit : (fun j : ℤ ↦ if j = j₀ then -(1 / 2 : ℝ) else 1 / (8 * ((j₀ : ℝ) - j) ^ 2)) =
      fun j ↦ (1 / (8 * ((j₀ : ℝ) - j) ^ 2)) + (if j = j₀ then -(1 / 2 : ℝ) else 0) := by
    ext j; split_ifs with hj <;> [subst hj; skip] <;> simp
  have hsum_sc : Summable (fun j : ℤ ↦
      (if j = j₀ then -(1 / 2 : ℝ) else 1 / (8 * ((j₀ : ℝ) - j) ^ 2))) := by
    rw [hsplit]; exact h0.add (hasSum_ite_eq j₀ (-(1 / 2 : ℝ))).summable
  have hf_eq : (∑' j : ℤ, f j) =
      (∑' j : ℤ, (if j = j₀ then -(1 / 2 : ℝ) else 1 / (8 * ((j₀ : ℝ) - j) ^ 2))) • e₂ := by
    simp_rw [hf_val]; exact hsum_sc.tsum_smul_const e₂
  rw [hf_eq]
  congr 1
  rw [hsplit, h0.tsum_add (hasSum_ite_eq j₀ (-(1 / 2 : ℝ))).summable, tsum_ite_eq]
  have hval : (∑' j : ℤ, 1 / (8 * ((j₀ : ℝ) - j) ^ 2)) = Real.pi ^ 2 / 24 := by
    let e : ℤ ≃ ℤ := Equiv.subLeft j₀
    rw [← e.tsum_eq]
    have hfun : (fun k : ℤ ↦ 1 / (8 * ((j₀ : ℝ) - (e k : ℤ)) ^ 2)) =
        fun k : ℤ ↦ (1 / 8 : ℝ) * (1 / (k : ℝ) ^ 2) := by
      ext k; simp only [e, Equiv.subLeft_apply, Int.cast_sub]; ring
    rw [hfun, tsum_mul_left, ShearBand.Series.hasSum_int_inv_sq.tsum_eq]
    ring
  rw [hval]; ring

/-- Bilateral row sum of a square-lattice horizontal row at an off-row point `(2m, 2n)`
(`n ≠ 0`). -/
theorem tsum_stressTerm_square_off_row {m n : ℤ} (hn : n ≠ 0) :
    (∑' j : ℤ, stressTerm 1 e₂ ((2 * (j : ℝ)) • e₁) (!₂[2 * (m : ℝ), 2 * (n : ℝ)])) =
      (-Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2)) • e₂ := by
  let x : Plane := !₂[2 * (m : ℝ), 2 * (n : ℝ)]
  let f : ℤ → Plane := fun j ↦ stressTerm 1 e₂ ((2 * (j : ℝ)) • e₁) x
  have hf_val : ∀ j : ℤ, f j =
      !₂[-(2 * ((m : ℝ) - j) * (2 * n)) / (16 * (((m : ℝ) - j) ^ 2 + (n : ℝ) ^ 2) ^ 2),
        (1 / 8 : ℝ) * (((m : ℝ) - j) ^ 2 - (n : ℝ) ^ 2) /
          (((m : ℝ) - j) ^ 2 + (n : ℝ) ^ 2) ^ 2] := by
    intro j
    have hne : x ∉ ball ((2 * (j : ℝ)) • e₁) 1 := by
      rw [mem_ball, dist_eq_norm, not_lt]
      have h1 : 1 ≤ |x 1 - ((2 * (j : ℝ)) • e₁) 1| := by
        simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, e₁_apply_one,
          smul_eq_mul, mul_zero, sub_zero, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        linarith
      exact h1.trans (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - (2 * (j : ℝ)) • e₁) 1)
    have hdiff : x - (2 * (j : ℝ)) • e₁ = !₂[2 * ((m : ℝ) - j), 2 * (n : ℝ)] := by
      ext i; fin_cases i
      · simp [x]; ring
      · simp [x]
    have hnot0 : !₂[2 * ((m : ℝ) - j), 2 * (n : ℝ)] ∉ ball (0 : Plane) 1 := by
      rw [mem_ball_zero_iff, not_lt, ← hdiff]
      rw [mem_ball, dist_eq_norm, not_lt] at hne
      exact hne
    rw [show f j = stressTerm 1 e₂ ((2 * (j : ℝ)) • e₁) x from rfl, stressTerm,
      indicator_of_notMem hne, sub_zero, hdiff, eshelbyGrad_e₂_compl_ball hnot0]
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, one_pow]
      field_simp; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul, one_pow]
      field_simp; ring
  have hsum0 : Summable (fun j : ℤ ↦ f j 0) ∧ (∑' j : ℤ, f j 0) = 0 := by
    let e : ℤ ≃ ℤ := Equiv.subLeft m
    have hrew : (fun j : ℤ ↦ f j 0) ∘ e = fun k : ℤ ↦
        (-((1 / 4 : ℝ) * (k : ℝ) * n)) / (((k : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ 2) := by
      ext k
      simp only [Function.comp_apply, hf_val, Matrix.cons_val_zero, e, Equiv.subLeft_apply,
        Int.cast_sub]
      field_simp; ring
    have h0 := tsum_stressTerm_even_first_comp_zero (a := 1 / 4) (b := n) (by norm_num)
    rw [← hrew] at h0
    refine ⟨e.summable_iff.mp h0.1, ?_⟩
    rw [← e.tsum_eq (fun j ↦ f j 0)]
    exact h0.2
  have hsum1 : Summable (fun j : ℤ ↦ f j 1) ∧
      (∑' j : ℤ, f j 1) = -Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2) := by
    let e : ℤ ≃ ℤ := Equiv.subLeft m
    have ha_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hbase := (ShearBand.Series.hasSum_int_sq_sub_div_sq_add_sq ha_pos).mul_left (1 / 8 : ℝ)
    have hrew : (fun j : ℤ ↦ f j 1) ∘ e = fun k : ℤ ↦
        (1 / 8 : ℝ) * (((k : ℝ) ^ 2 - |(n : ℝ)| ^ 2) / ((k : ℝ) ^ 2 + |(n : ℝ)| ^ 2) ^ 2) := by
      ext k
      simp only [Function.comp_apply, hf_val, Matrix.cons_val_one, Matrix.cons_val_zero, e,
        Equiv.subLeft_apply, Int.cast_sub, sq_abs]
      ring
    rw [← hrew] at hbase
    refine ⟨e.summable_iff.mp hbase.summable, ?_⟩
    have he_sum : ∑' c : ℤ, f (e c) 1 = ∑' j : ℤ, f j 1 := e.tsum_eq (fun j ↦ f j 1)
    rw [← he_sum, show (fun c ↦ f (e c) 1) = (fun j ↦ f j 1) ∘ e from rfl, hbase.tsum_eq]
    have hsh : Real.sinh (Real.pi * |(n : ℝ)|) ^ 2 = Real.sinh (Real.pi * n) ^ 2 := by
      rcases le_or_gt 0 n with hn0 | hn0
      · rw [abs_of_nonneg (by exact_mod_cast hn0)]
      · rw [abs_of_neg (by exact_mod_cast hn0), mul_neg, Real.sinh_neg, neg_sq]
    rw [hsh]; ring
  have hf_sum : Summable f := summable_pi_two_iff.mpr ⟨hsum0.1, hsum1.1⟩
  exact eq_smul_e₂_of_tsum hf_sum hsum0.2 hsum1.2

private lemma natAbs_cast_eq_abs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rcases le_or_gt 0 k with hk0 | hk0
  · rw [abs_of_nonneg (by exact_mod_cast hk0), ← Int.cast_natCast k.natAbs,
      Int.natAbs_of_nonneg hk0]
  · rw [abs_of_neg (by exact_mod_cast hk0), ← Int.cast_natCast k.natAbs,
      Int.ofNat_natAbs_of_nonpos hk0.le, Int.cast_neg]

/-- Bilateral row sum of a triangular-lattice horizontal row `n` at an off-row lattice point
`(2m + l, √3 l)` (`l ≠ n`): equals `triBandKernel (l - n).natAbs • e₂`. -/
theorem tsum_stressTerm_tri_off_row (m l n : ℤ) (hln : l ≠ n) :
    (∑' j : ℤ, stressTerm 1 e₂ (!₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)])
        (!₂[2 * (m : ℝ) + (l : ℝ), √3 * (l : ℝ)])) =
      (ShearBand.Series.triBandKernel (l - n).natAbs) • e₂ := by
  let k : ℤ := l - n
  have hk_ne : k ≠ 0 := sub_ne_zero.mpr hln
  let x : Plane := !₂[2 * (m : ℝ) + (l : ℝ), √3 * (l : ℝ)]
  let f : ℤ → Plane := fun j ↦ stressTerm 1 e₂ (!₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)]) x
  have hnot_mem : ∀ j : ℤ, x ∉ ball (!₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)]) 1 := by
    intro j
    rw [mem_ball, dist_eq_norm, not_lt]
    have h1 : 1 ≤ |x 1 - (!₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)] : Plane) 1| := by
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show √3 * (l : ℝ) - √3 * (n : ℝ) = √3 * (k : ℝ) by simp [k]; ring, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 3)]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hs3 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith
    exact h1.trans (by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - !₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)]) 1)
  have hf_val : ∀ j : ℤ, f j =
      !₂[(-(2 * (m - j : ℝ) + k) * (√3 * k)) /
          ((2 * (m - j : ℝ) + k) ^ 2 + (√3 * k) ^ 2) ^ 2,
        (1 / 2 : ℝ) * ((2 * (m - j : ℝ) + k) ^ 2 - (√3 * k) ^ 2) /
          ((2 * (m - j : ℝ) + k) ^ 2 + (√3 * k) ^ 2) ^ 2] := by
    intro j
    have hdiff : x - !₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)] =
        !₂[2 * ((m : ℝ) - j) + k, √3 * k] := by
      ext i; fin_cases i <;> (simp [x, k]; ring)
    have hnot0 : !₂[2 * ((m : ℝ) - j) + k, √3 * k] ∉ ball (0 : Plane) 1 := by
      rw [mem_ball_zero_iff, not_lt, ← hdiff]
      have hj := hnot_mem j
      rw [mem_ball, dist_eq_norm, not_lt] at hj
      exact hj
    rw [show f j = stressTerm 1 e₂ (!₂[2 * (j : ℝ) + (n : ℝ), √3 * (n : ℝ)]) x from rfl,
      stressTerm, indicator_of_notMem (hnot_mem j), sub_zero, hdiff,
      eshelbyGrad_e₂_compl_ball hnot0]
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, one_pow]
      field_simp
    · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul, one_pow]
      field_simp
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht_ne : t ≠ 0 := by intro h; apply hk_ne; rw [ht, h]; ring
    have ht_nat : k.natAbs = 2 * t.natAbs := by
      rw [show k = 2 * t by omega, Int.natAbs_mul]; rfl
    have hkeven : Even k.natAbs := ⟨t.natAbs, by rw [ht_nat]; ring⟩
    have hk_ge : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
    let e : ℤ ≃ ℤ := Equiv.subLeft (m + t)
    have hsum0 : Summable (fun j : ℤ ↦ f j 0) ∧ (∑' j : ℤ, f j 0) = 0 := by
      have hrew : (fun j : ℤ ↦ f j 0) ∘ e = fun s : ℤ ↦
          (-((1 / 4 : ℝ) * (s : ℝ) * (√3 * t))) / (((s : ℝ) ^ 2 + (√3 * t) ^ 2) ^ 2) := by
        ext s
        simp only [Function.comp_apply, hf_val, Matrix.cons_val_zero, e, Equiv.subLeft_apply,
          Int.cast_sub, Int.cast_add]
        have hk_eq : (k : ℝ) = 2 * (t : ℝ) := by exact_mod_cast (by omega : k = 2 * t)
        rw [hk_eq]
        have hlin : 2 * ((m : ℝ) - ((m : ℝ) + t - s)) + 2 * t = 2 * s := by ring
        rw [hlin]
        field_simp; ring
      have h0 := tsum_stressTerm_even_first_comp_zero (a := 1 / 4) (b := √3 * t) (by norm_num)
      rw [← hrew] at h0
      refine ⟨e.summable_iff.mp h0.1, ?_⟩
      rw [← e.tsum_eq (fun j ↦ f j 0)]
      exact h0.2
    have hsum1 : Summable (fun j : ℤ ↦ f j 1) ∧
        (∑' j : ℤ, f j 1) = ShearBand.Series.triBandKernel k.natAbs := by
      have ha_pos : 0 < |(t : ℝ)| * √3 :=
        mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr ht_ne)) (Real.sqrt_pos.mpr (by norm_num))
      have hbase := (ShearBand.Series.hasSum_int_sq_sub_div_sq_add_sq ha_pos).mul_left (1 / 8 : ℝ)
      have hrew : (fun j : ℤ ↦ f j 1) ∘ e = fun s : ℤ ↦
          (1 / 8 : ℝ) * (((s : ℝ) ^ 2 - (|(t : ℝ)| * √3) ^ 2) /
            ((s : ℝ) ^ 2 + (|(t : ℝ)| * √3) ^ 2) ^ 2) := by
        ext s
        simp only [Function.comp_apply, hf_val, Matrix.cons_val_one, Matrix.cons_val_zero, e,
          Equiv.subLeft_apply, Int.cast_sub, Int.cast_add, mul_pow, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hk_eq : (k : ℝ) = 2 * (t : ℝ) := by exact_mod_cast (by omega : k = 2 * t)
        rw [hk_eq]
        have hlin : 2 * ((m : ℝ) - ((m : ℝ) + t - s)) + 2 * t = 2 * s := by ring
        rw [hlin]
        field_simp; ring
      rw [← hrew] at hbase
      refine ⟨e.summable_iff.mp hbase.summable, ?_⟩
      have he_sum : ∑' c : ℤ, f (e c) 1 = ∑' j : ℤ, f j 1 := e.tsum_eq (fun j ↦ f j 1)
      rw [← he_sum, show (fun c ↦ f (e c) 1) = (fun j ↦ f j 1) ∘ e from rfl,
        hbase.tsum_eq, ShearBand.Series.triBandKernel_even hk_ge hkeven]
      have hsh : Real.sinh (Real.pi * (|(t : ℝ)| * √3)) ^ 2 =
          Real.sinh (Real.pi * (k.natAbs : ℝ) * √3 / 2) ^ 2 := by
        have hnat : (k.natAbs : ℝ) = 2 * |(t : ℝ)| := by
          have := congrArg (Nat.cast (R := ℝ)) ht_nat
          push_cast at this
          rw [this, natAbs_cast_eq_abs]
        rw [hnat]; congr 2; ring
      rw [hsh]; ring
    have hf_sum : Summable f := summable_pi_two_iff.mpr ⟨hsum0.1, hsum1.1⟩
    exact eq_smul_e₂_of_tsum hf_sum hsum0.2 hsum1.2
  · have hk_odd : Odd k.natAbs := by
      have : k.natAbs % 2 = 1 := by omega
      exact Nat.odd_iff.mpr this
    let e : ℤ ≃ ℤ := Equiv.subLeft (m + t)
    have hsum0 : Summable (fun j : ℤ ↦ f j 0) ∧ (∑' j : ℤ, f j 0) = 0 := by
      have hrew : (fun j : ℤ ↦ f j 0) ∘ e = fun s : ℤ ↦
          (-(1 * (2 * (s : ℝ) + 1) * (√3 * k))) / (((2 * (s : ℝ) + 1) ^ 2 + (√3 * k) ^ 2) ^ 2) := by
        ext s
        simp only [Function.comp_apply, hf_val, Matrix.cons_val_zero, e, Equiv.subLeft_apply,
          Int.cast_sub, Int.cast_add]
        have hk_eq : (k : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
        have hlin : 2 * ((m : ℝ) - ((m : ℝ) + t - s)) + (k : ℝ) = 2 * (s : ℝ) + 1 := by
          rw [hk_eq]; ring
        rw [hlin, one_mul]; field_simp
      have h0 := tsum_stressTerm_odd_first_comp_zero (a := 1) (b := √3 * k) one_pos
      rw [← hrew] at h0
      refine ⟨e.summable_iff.mp h0.1, ?_⟩
      rw [← e.tsum_eq (fun j ↦ f j 0)]
      exact h0.2
    have hsum1 : Summable (fun j : ℤ ↦ f j 1) ∧
        (∑' j : ℤ, f j 1) = ShearBand.Series.triBandKernel k.natAbs := by
      have ha_pos : 0 < |(k : ℝ)| * √3 :=
        mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)) (Real.sqrt_pos.mpr (by norm_num))
      have hbase :=
        (ShearBand.Series.hasSum_int_odd_sq_sub_div_sq_add_sq ha_pos).mul_left (1 / 2 : ℝ)
      have hrew : (fun j : ℤ ↦ f j 1) ∘ e = fun s : ℤ ↦
          (1 / 2 : ℝ) * (((2 * (s : ℝ) + 1) ^ 2 - (|(k : ℝ)| * √3) ^ 2) /
            ((2 * (s : ℝ) + 1) ^ 2 + (|(k : ℝ)| * √3) ^ 2) ^ 2) := by
        ext s
        simp only [Function.comp_apply, hf_val, Matrix.cons_val_one, Matrix.cons_val_zero, e,
          Equiv.subLeft_apply, Int.cast_sub, Int.cast_add, mul_pow, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hk_eq : (k : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
        have hlin : 2 * ((m : ℝ) - ((m : ℝ) + t - s)) + (k : ℝ) = 2 * (s : ℝ) + 1 := by
          rw [hk_eq]; ring
        rw [hlin]; ring
      rw [← hrew] at hbase
      refine ⟨e.summable_iff.mp hbase.summable, ?_⟩
      have he_sum : ∑' c : ℤ, f (e c) 1 = ∑' j : ℤ, f j 1 := e.tsum_eq (fun j ↦ f j 1)
      rw [← he_sum, show (fun c ↦ f (e c) 1) = (fun j ↦ f j 1) ∘ e from rfl,
        hbase.tsum_eq, ShearBand.Series.triBandKernel_odd hk_odd]
      have hch : Real.cosh (Real.pi * (|(k : ℝ)| * √3) / 2) ^ 2 =
          Real.cosh (Real.pi * (k.natAbs : ℝ) * √3 / 2) ^ 2 := by
        rw [natAbs_cast_eq_abs]; congr 2; ring
      rw [hch]; ring
    have hf_sum : Summable f := summable_pi_two_iff.mpr ⟨hsum0.1, hsum1.1⟩
    exact eq_smul_e₂_of_tsum hf_sum hsum0.2 hsum1.2

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
