module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "A Critical-Scale
   Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series", arXiv:2606.21637,
   https://arxiv.org/abs/2606.21637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Modulus
public import PaperLib.Analysis.Fourier.RectangularPartialSum
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Torus Carriers, Euclidean Shift Norm, $L^2$ Modulus of Continuity, and Coordinate Differences

This module formalizes the geometric and functional-analytic carriers and definitions in Sections 1
and 2 of Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
Fourier Series* (`arXiv:2606.21637`, lines 67–97 and 146–149 of `MRL_Zhizhiashvili_endpoint.tex`):

* The `2π`-periodic `d`-dimensional torus `Fin d → AddCircle (2 * Real.pi)` with normalized Haar
  probability measure `haarTwoPiTorus d = AddCircle.haarTorus (2 * Real.pi) (Fin d)`, corresponding
  to `dx = (2π)⁻ᵈ dx₁ ⋯ dx_d`.
* The Euclidean shift magnitude `torusShiftNorm h = √(∑ j, ‖h j‖ ^ 2)` corresponding to
  `|h| = (h₁² + ⋯ + h_d²)^{1/2}` where `h_j ∈ [-π, π)` is the representative near the origin
  (verified equal to `‖h j‖` via `AddCircle.exists_coe_eq_and_abs_eq_norm`).
* The $L^2$ modulus of continuity
  `l2Modulus f δ = sSup { ‖f(· + h) - f(·)‖_{L²(𝕋ᵈ)} | |h| ≤ max 0 δ }` (`\eqref{eq:modulus}`)
  together with boundedness, nonnegativity, monotonicity, measurability, and shift domination.
* The `j`-th coordinate difference operator `coordDiff j t f x = f (x + coordShift j t) - f x`
  (`Δ_j(t) f(x) = f(x + t e_j) - f(x)`), its Fourier multiplier formula
  `mFourierCoeff (coordDiff j t f) k = (e^{i k_j t} - 1) * mFourierCoeff f k`, Plancherel
  identity, and the pointwise modulus bound `‖Δ_j(t) f‖_{L²} ≤ ω_2(f, t)` used in the proof of
  Theorem `\ref{thm:main}` (lines 237–240).

All proofs rest on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21637

open AddCircle Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. The `2π`-Periodic Torus and Normalized Haar Probability Measure -/

/-- Positivity instance `0 < 2 * Real.pi` for Fourier analysis on `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- Abbreviation for the `d`-dimensional `2π`-periodic torus `𝕋^d = (ℝ / 2πℤ)^d`. -/
abbrev TwoPiTorus (d : ℕ) : Type :=
  Fin d → AddCircle (2 * Real.pi)

/-- Normalized Haar probability measure `dx = (2π)⁻ᵈ dx₁ ⋯ dx_d` on `TwoPiTorus d`. -/
def haarTwoPiTorus (d : ℕ) : Measure (TwoPiTorus d) :=
  haarTorus (2 * Real.pi) (Fin d)

/-- Definitional formula for `haarTwoPiTorus`. -/
theorem haarTwoPiTorus_def (d : ℕ) :
    haarTwoPiTorus d = haarTorus (2 * Real.pi) (Fin d) := by
  rfl

/-- `haarTwoPiTorus d` is a probability measure. -/
instance instIsProbabilityMeasureHaarTwoPiTorus (d : ℕ) :
    IsProbabilityMeasure (haarTwoPiTorus d) :=
  instIsProbabilityMeasureHaarTorus (2 * Real.pi) (Fin d)

/-- `haarTwoPiTorus d` is right-translation invariant. -/
instance instIsAddRightInvariantHaarTwoPiTorus (d : ℕ) :
    (haarTwoPiTorus d).IsAddRightInvariant :=
  instIsAddRightInvariantHaarTorus (2 * Real.pi) (Fin d)

/-- Every `L²` function on `TwoPiTorus d` is Haar-integrable since `haarTwoPiTorus d` is a finite
measure. -/
theorem integrable_of_memLp_two {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    Integrable f (haarTwoPiTorus d) :=
  hf.integrable one_le_two

/-- Right translation preserves `MemLp · 2 (haarTwoPiTorus d)`. -/
theorem memLp_two_comp_add_right {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) (h : TwoPiTorus d) :
    MemLp (fun x ↦ f (x + h)) 2 (haarTwoPiTorus d) :=
  hf.comp_measurePreserving (measurePreserving_add_right (haarTwoPiTorus d) h)

/-! ### 2. Euclidean Torus Shift Magnitude `|h|` and Coordinate Shifts `t e_j` -/

/-- Euclidean shift magnitude `|h| = (h₁² + ⋯ + h_d²)^{1/2}` on `TwoPiTorus d`, where `‖h j‖` is
the quotient norm on `AddCircle (2 * Real.pi)` (equal to `|u_j|` for the unique representative
`u_j ∈ [-π, π)`). -/
def torusShiftNorm {d : ℕ} (h : TwoPiTorus d) : ℝ :=
  Real.sqrt (∑ j : Fin d, ‖h j‖ ^ 2)

/-- Definitional formula for `torusShiftNorm`. -/
theorem torusShiftNorm_def {d : ℕ} (h : TwoPiTorus d) :
    torusShiftNorm h = Real.sqrt (∑ j : Fin d, ‖h j‖ ^ 2) := by
  rfl

/-- `torusShiftNorm h` is nonnegative. -/
theorem torusShiftNorm_nonneg {d : ℕ} (h : TwoPiTorus d) :
    0 ≤ torusShiftNorm h :=
  Real.sqrt_nonneg _

/-- `torusShiftNorm 0 = 0`. -/
@[simp] theorem torusShiftNorm_zero (d : ℕ) :
    torusShiftNorm (0 : TwoPiTorus d) = 0 := by
  simp [torusShiftNorm]

/-- `torusShiftNorm (-h) = torusShiftNorm h`. -/
@[simp] theorem torusShiftNorm_neg {d : ℕ} (h : TwoPiTorus d) :
    torusShiftNorm (-h) = torusShiftNorm h := by
  simp [torusShiftNorm]

/-- `torusShiftNorm` is continuous on `TwoPiTorus d`. -/
theorem continuous_torusShiftNorm (d : ℕ) :
    Continuous (torusShiftNorm (d := d)) := by
  unfold torusShiftNorm
  fun_prop

/-- Reconciliation with the paper's representative convention (lines 89–93): every
`h : TwoPiTorus d` admits a lift `u : Fin d → ℝ` with `|u j| ≤ π` and `(u j : AddCircle (2π)) = h j`
such that `torusShiftNorm h = √(∑ j, (u j) ^ 2)`. -/
theorem exists_repr_Icc_neg_pi_pi_torusShiftNorm {d : ℕ} (h : TwoPiTorus d) :
    ∃ u : Fin d → ℝ,
      (∀ j : Fin d, (u j : AddCircle (2 * Real.pi)) = h j ∧ |u j| ≤ Real.pi) ∧
        torusShiftNorm h = Real.sqrt (∑ j : Fin d, u j ^ 2) := by
  choose u hu_coe hu_abs hu_le using fun j : Fin d ↦
    exists_coe_eq_and_abs_eq_norm (T := 2 * Real.pi) (h j)
  refine ⟨u, fun j ↦ ⟨hu_coe j, ?_⟩, ?_⟩
  · have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
    exact (hu_le j).trans_eq hhalf
  · rw [torusShiftNorm_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hu_abs j, sq_abs]

/-- The `j`-th coordinate vector shift `t e_j` on `TwoPiTorus d`. -/
def coordShift {d : ℕ} (j : Fin d) (t : ℝ) : TwoPiTorus d :=
  Pi.single j (t : AddCircle (2 * Real.pi))

/-- Definitional formula for `coordShift`. -/
theorem coordShift_def {d : ℕ} (j : Fin d) (t : ℝ) :
    coordShift j t = Pi.single j (t : AddCircle (2 * Real.pi)) := by
  rfl

/-- Coordinate evaluation of `coordShift`. -/
@[simp] theorem coordShift_apply_self {d : ℕ} (j : Fin d) (t : ℝ) :
    coordShift j t j = (t : AddCircle (2 * Real.pi)) :=
  Pi.single_eq_same j _

/-- Off-coordinate evaluation of `coordShift`. -/
@[simp] theorem coordShift_apply_of_ne {d : ℕ} {j i : Fin d} (t : ℝ) (hij : i ≠ j) :
    coordShift j t i = 0 :=
  Pi.single_eq_of_ne hij _

/-- `coordShift j 0 = 0`. -/
@[simp] theorem coordShift_zero {d : ℕ} (j : Fin d) :
    coordShift j 0 = 0 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Quotient norm bound `‖(t : AddCircle (2 * Real.pi))‖ ≤ |t|` for any real shift `t : ℝ`. -/
theorem norm_coe_two_pi_le_abs (t : ℝ) :
    ‖(t : AddCircle (2 * Real.pi))‖ ≤ |t| := by
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm : ‖(t : AddCircle (2 * Real.pi))‖ ≤ ‖t‖)

/-- The Euclidean shift norm of a coordinate shift `t e_j` equals `‖(t : AddCircle (2π))‖`, and in
particular satisfies `torusShiftNorm (coordShift j t) ≤ |t|`. -/
theorem torusShiftNorm_coordShift_eq {d : ℕ} (j : Fin d) (t : ℝ) :
    torusShiftNorm (coordShift j t) = ‖(t : AddCircle (2 * Real.pi))‖ := by
  rw [torusShiftNorm_def, Finset.sum_eq_single j]
  · simp [Real.sqrt_sq (norm_nonneg _)]
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Bound `torusShiftNorm (coordShift j t) ≤ |t|`. -/
theorem torusShiftNorm_coordShift_le_abs {d : ℕ} (j : Fin d) (t : ℝ) :
    torusShiftNorm (coordShift j t) ≤ |t| :=
  (torusShiftNorm_coordShift_eq j t).le.trans (norm_coe_two_pi_le_abs t)

/-! ### 3. $L^2$ Translation Difference Norm and Modulus of Continuity `ω_2(f, δ)` -/

/-- The real $L^2(\mathbb{T}^d)$ norm `‖g‖_{L²(𝕋ᵈ)} = (∫ ‖g(x)‖² dx)^{1/2}`. -/
def l2TorusNorm {d : ℕ} (g : TwoPiTorus d → ℂ) : ℝ :=
  Real.sqrt (∫ x : TwoPiTorus d, ‖g x‖ ^ 2 ∂(haarTwoPiTorus d))

/-- Definitional formula for `l2TorusNorm`. -/
theorem l2TorusNorm_def {d : ℕ} (g : TwoPiTorus d → ℂ) :
    l2TorusNorm g = Real.sqrt (∫ x : TwoPiTorus d, ‖g x‖ ^ 2 ∂(haarTwoPiTorus d)) := by
  rfl

/-- `l2TorusNorm g` is nonnegative. -/
theorem l2TorusNorm_nonneg {d : ℕ} (g : TwoPiTorus d → ℂ) :
    0 ≤ l2TorusNorm g :=
  Real.sqrt_nonneg _

/-- Square of `l2TorusNorm g` equals `∫ ‖g x‖ ^ 2 ∂(haarTwoPiTorus d)`. -/
@[simp] theorem sq_l2TorusNorm {d : ℕ} (g : TwoPiTorus d → ℂ) :
    l2TorusNorm g ^ 2 = ∫ x : TwoPiTorus d, ‖g x‖ ^ 2 ∂(haarTwoPiTorus d) :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Connection to `eLpNorm g 2 (haarTwoPiTorus d)`: for `MemLp g 2`, `(eLpNorm g 2).toReal` equals
`l2TorusNorm g`. -/
theorem toReal_eLpNorm_two_eq_l2TorusNorm {d : ℕ} {g : TwoPiTorus d → ℂ}
    (hg : MemLp g 2 (haarTwoPiTorus d)) :
    (eLpNorm g 2 (haarTwoPiTorus d)).toReal = l2TorusNorm g := by
  have hsq : ∫ x : TwoPiTorus d, ‖g x‖ ^ 2 ∂(haarTwoPiTorus d) =
      ((eLpNorm g 2 (haarTwoPiTorus d)).toReal) ^ 2 := by
    have hlin : ∫ x : TwoPiTorus d, ‖g x‖ ^ 2 ∂(haarTwoPiTorus d) =
        (∫⁻ x : TwoPiTorus d, ‖g x‖ₑ ^ (2 : ℝ) ∂(haarTwoPiTorus d)).toReal := by
      have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) (haarTwoPiTorus d) :=
        hg.integrable_norm_pow two_ne_zero
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      norm_cast
    rw [hlin, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [l2TorusNorm_def, hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- Uniform bound `l2TorusNorm (fun x ↦ f (x + h) - f x) ≤ 2 * (eLpNorm f 2).toReal` for
`f ∈ L²(𝕋ᵈ)`. -/
theorem l2TorusNorm_translate_sub_le {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) (h : TwoPiTorus d) :
    l2TorusNorm (fun x ↦ f (x + h) - f x) ≤ 2 * (eLpNorm f 2 (haarTwoPiTorus d)).toReal := by
  have hsub : MemLp (fun x ↦ f (x + h) - f x) 2 (haarTwoPiTorus d) :=
    (memLp_two_comp_add_right hf h).sub hf
  rw [← toReal_eLpNorm_two_eq_l2TorusNorm hsub]
  have hle := eLpNorm_comp_add_sub_le_two_mul (mu := haarTwoPiTorus d) hf.aestronglyMeasurable
    one_le_two h
  have hfin : (2 : ℝ≥0∞) * eLpNorm f 2 (haarTwoPiTorus d) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.eLpNorm_lt_top.ne
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by simp [ENNReal.toReal_mul])

/-- Continuity of the $L^2$ translation difference map `h ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)`
for `f ∈ L²(𝕋ᵈ)`. -/
theorem continuous_l2TorusNorm_translate_sub {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    Continuous (fun h : TwoPiTorus d ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  let F : Lp ℂ 2 (haarTwoPiTorus d) := hf.toLp f
  have hcont : Continuous (fun h : TwoPiTorus d ↦
      ‖Measure.translateLp (haarTwoPiTorus d) 2 h F - F‖) := by
    exact continuous_norm.comp
      ((Measure.continuous_translateLp (mu := haarTwoPiTorus d) ENNReal.ofNat_ne_top F).sub
        continuous_const)
  refine hcont.congr fun h ↦ ?_
  have hsub : MemLp (fun x ↦ f (x + h) - f x) 2 (haarTwoPiTorus d) :=
    (memLp_two_comp_add_right hf h).sub hf
  have hnorm_eq : ‖Measure.translateLp (haarTwoPiTorus d) 2 h F - F‖ =
      (‖Measure.translateLp (haarTwoPiTorus d) 2 h F - F‖ₑ).toReal := by
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [hnorm_eq, Measure.enorm_translateLp_sub]
  have hae : (fun x ↦ F (x + h) - F x) =ᵐ[haarTwoPiTorus d] (fun x ↦ f (x + h) - f x) := by
    have hae0 := hf.coeFn_toLp
    have haeh : (fun x ↦ F (x + h)) =ᵐ[haarTwoPiTorus d] (fun x ↦ f (x + h)) :=
      (measurePreserving_add_right (haarTwoPiTorus d) h).quasiMeasurePreserving.ae_eq_comp hae0
    filter_upwards [haeh, hae0] with x hx1 hx2
    simp [F, hx1, hx2]
  rw [eLpNorm_congr_ae hae, toReal_eLpNorm_two_eq_l2TorusNorm hsub]

/-- The $L^2$ modulus of continuity `ω_2(f, δ) = sup_{|h| ≤ max 0 δ} ‖f(· + h) - f(·)‖_{L²(𝕋ᵈ)}`
from `\eqref{eq:modulus}` (`MRL_Zhizhiashvili_endpoint.tex`, lines 94–97), totalized via `max 0 δ`
so `l2Modulus f δ = 0` for `δ ≤ 0` and `l2Modulus f δ = sup_{|h| ≤ δ} ‖f(· + h) - f(·)‖_{L²}` for
all `δ ≥ 0`. -/
def l2Modulus {d : ℕ} (f : TwoPiTorus d → ℂ) (δ : ℝ) : ℝ :=
  sSup ((fun h : TwoPiTorus d ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)) ''
    {h : TwoPiTorus d | torusShiftNorm h ≤ max 0 δ})

/-- Definitional formula for `l2Modulus`. -/
theorem l2Modulus_def {d : ℕ} (f : TwoPiTorus d → ℂ) (δ : ℝ) :
    l2Modulus f δ =
      sSup ((fun h : TwoPiTorus d ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)) ''
        {h : TwoPiTorus d | torusShiftNorm h ≤ max 0 δ}) := by
  rfl

/-- For `0 ≤ δ`, `l2Modulus f δ = sup_{|h| ≤ δ} ‖f(· + h) - f(·)‖_{L²(𝕋ᵈ)}` matching
`\eqref{eq:modulus}` verbatim. -/
theorem l2Modulus_of_nonneg {d : ℕ} (f : TwoPiTorus d → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    l2Modulus f δ =
      sSup ((fun h : TwoPiTorus d ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)) ''
        {h : TwoPiTorus d | torusShiftNorm h ≤ δ}) := by
  rw [l2Modulus_def, max_eq_right hδ]

private lemma bddAbove_l2Modulus_image {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) (δ : ℝ) :
    BddAbove ((fun h : TwoPiTorus d ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)) ''
      {h : TwoPiTorus d | torusShiftNorm h ≤ max 0 δ}) := by
  refine ⟨2 * (eLpNorm f 2 (haarTwoPiTorus d)).toReal, ?_⟩
  rintro _ ⟨h, _, rfl⟩
  exact l2TorusNorm_translate_sub_le hf h

private lemma zero_mem_l2Modulus_set {d : ℕ} (δ : ℝ) :
    (0 : TwoPiTorus d) ∈ {h : TwoPiTorus d | torusShiftNorm h ≤ max 0 δ} := by
  simp

/-- `l2Modulus f 0 = 0`. -/
@[simp] theorem l2Modulus_zero {d : ℕ} (f : TwoPiTorus d → ℂ) :
    l2Modulus f 0 = 0 := by
  rw [l2Modulus_def, max_self]
  have hset : {h : TwoPiTorus d | torusShiftNorm h ≤ 0} = {0} := by
    ext h
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hh
      have hsq0 : ∑ j : Fin d, ‖h j‖ ^ 2 = 0 := by
        have hnonneg : 0 ≤ ∑ j : Fin d, ‖h j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hle0 : Real.sqrt (∑ j : Fin d, ‖h j‖ ^ 2) = 0 :=
          le_antisymm hh (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt hnonneg]
      ext j
      have hj0 : ‖h j‖ ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖h i‖) (Finset.mem_univ j)).trans_eq
          hsq0) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    · rintro rfl
      simp
  rw [hset, image_singleton, csSup_singleton]
  simp [l2TorusNorm]

/-- For `δ ≤ 0`, `l2Modulus f δ = 0`. -/
theorem l2Modulus_of_nonpos {d : ℕ} (f : TwoPiTorus d → ℂ) {δ : ℝ} (hδ : δ ≤ 0) :
    l2Modulus f δ = 0 := by
  have h0 := l2Modulus_zero f
  rw [l2Modulus_def, max_self] at h0
  rw [l2Modulus_def, max_eq_left hδ, h0]

/-- `l2Modulus f δ` is nonnegative for every `f` and `δ`. -/
theorem l2Modulus_nonneg {d : ℕ} (f : TwoPiTorus d → ℂ) (δ : ℝ) :
    0 ≤ l2Modulus f δ := by
  by_cases h : BddAbove ((fun h : TwoPiTorus d ↦ l2TorusNorm (fun x ↦ f (x + h) - f x)) ''
      {h : TwoPiTorus d | torusShiftNorm h ≤ max 0 δ})
  · refine le_csSup_of_le h ⟨0, zero_mem_l2Modulus_set δ, rfl⟩ ?_
    simp [l2TorusNorm]
  · rw [l2Modulus_def, Real.sSup_of_not_bddAbove h]

/-- Uniform bound `l2Modulus f δ ≤ 2 * (eLpNorm f 2).toReal` for `f ∈ L²(𝕋ᵈ)`. -/
theorem l2Modulus_le_two_mul_eLpNorm {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) (δ : ℝ) :
    l2Modulus f δ ≤ 2 * (eLpNorm f 2 (haarTwoPiTorus d)).toReal := by
  refine csSup_le ⟨_, ⟨0, zero_mem_l2Modulus_set δ, rfl⟩⟩ ?_
  rintro _ ⟨h, _, rfl⟩
  exact l2TorusNorm_translate_sub_le hf h

/-- Every shift `h` with `torusShiftNorm h ≤ δ` (`0 ≤ δ`) satisfies
`‖f(· + h) - f(·)‖_{L²(𝕋ᵈ)} ≤ ω_2(f, δ)`. -/
theorem l2TorusNorm_translate_sub_le_l2Modulus {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {h : TwoPiTorus d} {δ : ℝ}
    (hδ : 0 ≤ δ) (hh : torusShiftNorm h ≤ δ) :
    l2TorusNorm (fun x ↦ f (x + h) - f x) ≤ l2Modulus f δ := by
  refine le_csSup (bddAbove_l2Modulus_image hf δ) ⟨h, ?_, rfl⟩
  simpa [max_eq_right hδ] using hh

/-- `l2Modulus f` is monotone on `ℝ` for `f ∈ L²(𝕋ᵈ)`. -/
theorem monotone_l2Modulus {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    Monotone (l2Modulus f) := by
  intro δ₁ δ₂ h12
  refine csSup_le_csSup (bddAbove_l2Modulus_image hf δ₂)
    ⟨_, ⟨0, zero_mem_l2Modulus_set δ₁, rfl⟩⟩ ?_
  refine image_mono fun h hh ↦ ?_
  exact hh.trans (max_le_max_left 0 h12)

/-- `l2Modulus f` is measurable for `f ∈ L²(𝕋ᵈ)`. -/
theorem measurable_l2Modulus {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    Measurable (l2Modulus f) :=
  (monotone_l2Modulus hf).measurable

/-- For `f ∈ L²(𝕋ᵈ)`, `ω_2(f, δ) → 0` as `δ → 0`. -/
theorem tendsto_l2Modulus_nhds_zero {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    Tendsto (l2Modulus f) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont := (continuous_l2TorusNorm_translate_sub hf).continuousAt (x := (0 : TwoPiTorus d))
  rw [Metric.continuousAt_iff] at hcont
  have h0 : l2TorusNorm (fun x ↦ f (x + 0) - f x) = 0 := by simp [l2TorusNorm]
  obtain ⟨r, hr_pos, hr⟩ := hcont (ε / 2) (half_pos hε)
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr_pos, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2Modulus_nonneg f δ)]
  rcases le_or_gt δ 0 with hδ_pos | hδ_pos
  · rw [l2Modulus_of_nonpos f hδ_pos]
    exact hε
  · have hδ_lt : δ < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ
      exact hδ
    have hle : l2Modulus f δ ≤ ε / 2 := by
      refine csSup_le ⟨_, ⟨0, zero_mem_l2Modulus_set δ, rfl⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      rw [Set.mem_ofPred_eq, max_eq_right hδ_pos.le] at hh
      have hdist : dist h 0 < r := by
        rw [dist_pi_lt_iff hr_pos]
        intro j
        rw [Pi.zero_apply, dist_zero_right]
        have hj_le : ‖h j‖ ≤ torusShiftNorm h := by
          rw [torusShiftNorm_def, ← Real.sqrt_sq (norm_nonneg (h j))]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖h i‖) (Finset.mem_univ j))
        exact (hj_le.trans hh).trans_lt hδ_lt
      have hlt := hr hdist
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (l2TorusNorm_nonneg _)] at hlt
      exact hlt.le
    linarith

/-! ### 4. Coordinate Difference Operator `Δ_j(t) f` (`MRL_Zhizhiashvili_endpoint.tex`, L146–149) -/

/-- Coordinate translation difference `Δ_j(t) f(x) = f(x + t e_j) - f(x)` (`1 ≤ j ≤ d`) from
`MRL_Zhizhiashvili_endpoint.tex`, lines 146–149. -/
def coordDiff {d : ℕ} (j : Fin d) (t : ℝ) (f : TwoPiTorus d → ℂ) (x : TwoPiTorus d) : ℂ :=
  f (x + coordShift j t) - f x

/-- Function-level definitional formula for `coordDiff`. -/
theorem coordDiff_def {d : ℕ} (j : Fin d) (t : ℝ) (f : TwoPiTorus d → ℂ) :
    coordDiff j t f = fun x ↦ f (x + coordShift j t) - f x := by
  rfl

/-- Pointwise evaluation formula for `coordDiff`. -/
@[simp, grind =] theorem coordDiff_apply {d : ℕ} (j : Fin d) (t : ℝ)
    (f : TwoPiTorus d → ℂ) (x : TwoPiTorus d) :
    coordDiff j t f x = f (x + coordShift j t) - f x := by
  rfl

/-- `coordDiff j 0 f = 0`. -/
@[simp] theorem coordDiff_zero {d : ℕ} (j : Fin d) (f : TwoPiTorus d → ℂ) :
    coordDiff j 0 f = 0 := by
  ext x
  simp [coordDiff]

/-- `coordDiff j t f` belongs to `L²(𝕋ᵈ)` whenever `f ∈ L²(𝕋ᵈ)`. -/
theorem memLp_two_coordDiff {d : ℕ} (j : Fin d) (t : ℝ) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    MemLp (coordDiff j t f) 2 (haarTwoPiTorus d) :=
  (memLp_two_comp_add_right hf (coordShift j t)).sub hf

/-- Fourier multiplier formula for `Δ_j(t) f` (`MRL_Zhizhiashvili_endpoint.tex`, line 207):
`mFourierCoeff (Δ_j(t) f) k = (e^{i k_j t} - 1) * mFourierCoeff f k`. -/
theorem mFourierCoeff_coordDiff {d : ℕ} (j : Fin d) (t : ℝ) {f : TwoPiTorus d → ℂ}
    (hf : Integrable f (haarTwoPiTorus d)) (k : Fin d → ℤ) :
    mFourierCoeff (coordDiff j t f) k =
      (Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) - 1) * mFourierCoeff f k := by
  have hf_shift : Integrable (fun x ↦ f (x + coordShift j t)) (haarTwoPiTorus d) :=
    (measurePreserving_add_right (haarTwoPiTorus d) (coordShift j t)).integrable_comp_of_integrable
      hf
  have hsub : coordDiff j t f = (fun x ↦ f (x + coordShift j t)) + (-1 : ℂ) • f := by
    ext x
    simp [coordDiff, sub_eq_add_neg]
  rw [hsub, mFourierCoeff_add hf_shift (hf.smul (-1 : ℂ)), mFourierCoeff_smul,
    mFourierCoeff_comp_add_right]
  have hchar : mFourier (T := 2 * Real.pi) k (coordShift j t) =
      Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) := by
    rw [mFourier_apply]
    have hprod : ∏ i : Fin d, _root_.fourier (k i) (coordShift j t i) =
        _root_.fourier (k j) (t : AddCircle (2 * Real.pi)) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hprod, fourier_coe_apply]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [hchar]
  simp only [smul_eq_mul, neg_one_mul]
  ring

/-- Plancherel identity for `Δ_j(t) f` (`MRL_Zhizhiashvili_endpoint.tex`, lines 211–212):
`HasSum (fun k ↦ ‖mFourierCoeff f k‖ ^ 2 * ‖e^{i k_j t} - 1‖ ^ 2) (l2TorusNorm (Δ_j(t) f) ^ 2)`. -/
theorem hasSum_sq_norm_coordDiff {d : ℕ} (j : Fin d) (t : ℝ) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    HasSum (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff f k‖ ^ 2 * ‖Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) - 1‖ ^ 2)
      (l2TorusNorm (coordDiff j t f) ^ 2) := by
  have hmem := memLp_two_coordDiff j t hf
  have hplanch := hasSum_sq_mFourierCoeff hmem
  rw [sq_l2TorusNorm]
  refine hplanch.congr_fun fun k ↦ ?_
  rw [mFourierCoeff_coordDiff j t (integrable_of_memLp_two hf) k, norm_mul, mul_pow, mul_comm]

/-- Key modulus bound `‖Δ_j(t) f‖_{L²(𝕋ᵈ)} ≤ ω_2(f, t)` for `t ≥ 0`
(`MRL_Zhizhiashvili_endpoint.tex`, line 239). -/
theorem l2TorusNorm_coordDiff_le_l2Modulus {d : ℕ} (j : Fin d) {t : ℝ} (ht : 0 ≤ t)
    {f : TwoPiTorus d → ℂ} (hf : MemLp f 2 (haarTwoPiTorus d)) :
    l2TorusNorm (coordDiff j t f) ≤ l2Modulus f t := by
  refine l2TorusNorm_translate_sub_le_l2Modulus hf ht ?_
  exact (torusShiftNorm_coordShift_le_abs j t).trans_eq (abs_of_nonneg ht)

/-- Squared modulus bound `‖Δ_j(t) f‖_{L²(𝕋ᵈ)}² ≤ ω_2(f, t)²` for `t ≥ 0`. -/
theorem sq_l2TorusNorm_coordDiff_le_sq_l2Modulus {d : ℕ} (j : Fin d) {t : ℝ} (ht : 0 ≤ t)
    {f : TwoPiTorus d → ℂ} (hf : MemLp f 2 (haarTwoPiTorus d)) :
    l2TorusNorm (coordDiff j t f) ^ 2 ≤ l2Modulus f t ^ 2 :=
  pow_le_pow_left₀ (l2TorusNorm_nonneg _) (l2TorusNorm_coordDiff_le_l2Modulus j ht hf) 2

/-- Continuity of `t ↦ l2TorusNorm (coordDiff j t f)` for `f ∈ L²(𝕋ᵈ)`. -/
theorem continuous_l2TorusNorm_coordDiff {d : ℕ} (j : Fin d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) :
    Continuous (fun t : ℝ ↦ l2TorusNorm (coordDiff j t f)) := by
  have hshift : Continuous (fun t : ℝ ↦ coordShift j t) := by
    rw [continuous_pi_iff]
    intro i
    by_cases hij : i = j
    · subst hij
      simpa [coordShift] using (QuotientAddGroup.continuous_mk :
        Continuous fun t : ℝ ↦ (t : AddCircle (2 * Real.pi)))
    · simpa [hij] using continuous_const
  exact (continuous_l2TorusNorm_translate_sub hf).comp hshift

end Papers.arxiv_2606_21637
