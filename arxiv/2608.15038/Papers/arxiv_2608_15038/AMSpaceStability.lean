module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Stability of Individually
   Eventually Positive Semigroups on $L^p$-Spaces", arXiv:2608.15038,
   https://arxiv.org/abs/2608.15038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15038.OperatorRange
public import TauCeti.Analysis.Semigroups.Complexification
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpOrder

import Papers.arxiv_2608_15038.DatkoAndResolvent
import PaperLib.Analysis.SectorialCalculus.Generation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Complex AM-Space Semigroup Stability and the Kreiss Sublinear Growth Question

This module formalizes the complex Banach lattice modulus, uniform operator-range domination on
complexified Banach lattices, the stability theorem $\omega_0(T) = s(A)$ for individually
eventually positive $C_0$-semigroups on complex AM-spaces, an infinite-dimensional non-positive
individually eventually positive AM-space witness, and the Kreiss sublinear growth question from
Loris Arnold, *Stability of Individually Eventually Positive Semigroups on $L^p$-Spaces*
(`arXiv:2608.15038`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_15038.ofRealComplexificationCLM`,
  `Papers.arxiv_2608_15038.reComplexificationCLM`,
  `Papers.arxiv_2608_15038.imComplexificationCLM`, and
  `Papers.arxiv_2608_15038.instPartialOrderComplexification`: canonical continuous real-linear
  maps and positive-cone order on `TauCeti.Complexification E_ℝ`, together with closedness,
  convexity, and constant-$1$ normality of the positive cone.
* `Papers.arxiv_2608_15038.complexModulus`: complex Banach lattice modulus
  $|z| = \sup_{\theta \in [0, 2\pi]} |(\cos\theta)\,\mathrm{Re}\,z + (\sin\theta)\,\mathrm{Im}\,z|$
  constructed via principal-ideal AM-space suprema, with `complexModulus_ofReal`,
  `complexModulus_add_le`, `complexModulus_smul`, and the exact AM-space Taylor-norm identity
  `norm_eq_norm_complexModulus`.
* `Papers.arxiv_2608_15038.corDom_complexification`: uniform eventual principal-ideal domination
  $|T_t J y| \le C \Vert y \Vert T_t g$ for individually eventually positive semigroups on
  `TauCeti.Complexification E_ℝ`.
* `Papers.arxiv_2608_15038.growthBound_eq_complexSpectralBound_amSpace`: equality of the uniform
  growth bound and complex spectral bound $\omega_0(T) = s(A)$ for any complex-linear individually
  eventually positive $C_0$-semigroup on the complexification of a complete real AM-space.
* `Papers.arxiv_2608_15038.amSpaceWitnessSemigroup`: concrete infinite-dimensional complex
  AM-space witness on `TauCeti.Complexification ((ℝ × Fin 3) →ᵇ ℝ)` that is not positive at time
  $t = 1$, is individually eventually positive from $t = 5$ onward, and satisfies
  $\omega_0(T) = s(A) = -1$.
* `Papers.arxiv_2608_15038.IsKreissBounded` and
  `Papers.arxiv_2608_15038.KreissSublinearGrowthQuestion`: Kreiss resolvent boundedness on the
  open right half-plane, the open question on $O(t^{1 - \varepsilon})$ operator-norm growth for
  Kreiss-bounded individually eventually positive semigroups on $L^p(\Omega, \mu)$
  ($1 < p < \infty$), and unconditional verification for uniformly bounded and exponentially stable
  semigroups.

## Source correspondence

* Section 1 (Introduction and complex Banach lattice modulus notation, lines 127–149):
  `instPartialOrderComplexification`, `complexModulus`, `norm_eq_norm_complexModulus`.
* Section 2, Corollary 2.2 (`\label{corDom}`, lines 241–277): `corDom_complexification`.
* Section 3, Remark 3.1 (lines 417–434): `hasGrowthBound_zero_of_complexSpectralBound_lt_zero`,
  `growthBound_eq_complexSpectralBound_amSpace`, `amSpaceWitnessSemigroup`.
* Section 3, Question 3.2 (lines 435–443): `IsKreissBounded`, `KreissSublinearGrowthQuestion`,
  `isKreissBounded_and_isBigO_rpow_of_hasGrowthBound_zero`,
  `isKreissBounded_and_isBigO_rpow_of_growthBound_lt_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2608_15038

open TauCeti.Semigroups

/-! ### Private lattice helpers -/

section LatticeHelpers

private theorem smul_mono_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {r : ℝ} (hr : 0 ≤ r) {x y : E} (hxy : x ≤ y) : r • x ≤ r • y :=
  sub_nonneg.mp (smul_sub r y x ▸ normedLattice_smul_nonneg hr (sub_nonneg.mpr hxy))

private theorem smul_mono_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {r s : ℝ} (hrs : r ≤ s) {x : E} (hx : 0 ≤ x) : r • x ≤ s • x :=
  sub_nonneg.mp (sub_smul s r x ▸ normedLattice_smul_nonneg (sub_nonneg.mpr hrs) hx)

private theorem abs_sub_abs_le_abs_sub {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x y : E) : |(|x| - |y|)| ≤ |x - y| := by
  have h1 : |x| - |y| ≤ |x - y| := sub_le_iff_le_add.mpr <| by
    simpa only [sub_add_cancel] using abs_add_le (x - y) y
  have h2 : -(|x| - |y|) ≤ |x - y| := by
    rw [neg_sub, abs_sub_comm]
    exact sub_le_iff_le_add.mpr <| by simpa only [sub_add_cancel] using abs_add_le (y - x) x
  exact sup_le h1 h2

private theorem abs_finset_sum_le {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {ι : Type*} (s : Finset ι) (f : ι → E) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (abs_add_le (f a) (∑ i ∈ t, f i)).trans (add_le_add le_rfl ih)

end LatticeHelpers

/-! ### Part 1: Complexification Order, Complex Modulus & Complex Domination -/

section ComplexificationOrder

variable {E_ℝ : Type*}

/-- Continuous real-linear embedding `x ↦ x + i 0` of a real normed space into its Taylor
complexification. -/
def ofRealComplexificationCLM [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    E_ℝ →L[ℝ] TauCeti.Complexification E_ℝ :=
  (TauCeti.Complexification.ofRealLI E_ℝ).toContinuousLinearMap

/-- Definitional unfolding of `ofRealComplexificationCLM`. -/
theorem ofRealComplexificationCLM_def [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    ofRealComplexificationCLM (E_ℝ := E_ℝ) =
      (TauCeti.Complexification.ofRealLI E_ℝ).toContinuousLinearMap := by rfl

/-- Evaluation of `ofRealComplexificationCLM`. -/
@[simp, grind =]
theorem ofRealComplexificationCLM_apply [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] (x : E_ℝ) :
    ofRealComplexificationCLM x = TauCeti.Complexification.ofReal x := by
  rw [ofRealComplexificationCLM_def]; exact TauCeti.Complexification.ofRealLI_apply x

/-- `ofRealComplexificationCLM` is injective. -/
theorem injective_ofRealComplexificationCLM [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    Function.Injective (ofRealComplexificationCLM (E_ℝ := E_ℝ)) := by
  rw [ofRealComplexificationCLM_def]; exact (TauCeti.Complexification.ofRealLI E_ℝ).injective

/-- Continuous real-linear projection onto the real part of `TauCeti.Complexification E_ℝ`. -/
def reComplexificationCLM [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    TauCeti.Complexification E_ℝ →L[ℝ] E_ℝ :=
  TauCeti.Complexification.reCLM E_ℝ

/-- Definitional unfolding of `reComplexificationCLM`. -/
theorem reComplexificationCLM_def [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    reComplexificationCLM (E_ℝ := E_ℝ) = TauCeti.Complexification.reCLM E_ℝ := by rfl

/-- Evaluation of `reComplexificationCLM`. -/
@[simp, grind =]
theorem reComplexificationCLM_apply [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
    (z : TauCeti.Complexification E_ℝ) : reComplexificationCLM z = z.re := by
  rw [reComplexificationCLM_def]; exact TauCeti.Complexification.reCLM_apply z

/-- Continuous real-linear projection onto the imaginary part of `TauCeti.Complexification E_ℝ`. -/
def imComplexificationCLM [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    TauCeti.Complexification E_ℝ →L[ℝ] E_ℝ :=
  TauCeti.Complexification.imCLM E_ℝ

/-- Definitional unfolding of `imComplexificationCLM`. -/
theorem imComplexificationCLM_def [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ] :
    imComplexificationCLM (E_ℝ := E_ℝ) = TauCeti.Complexification.imCLM E_ℝ := by rfl

/-- Evaluation of `imComplexificationCLM`. -/
@[simp, grind =]
theorem imComplexificationCLM_apply [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
    (z : TauCeti.Complexification E_ℝ) : imComplexificationCLM z = z.im := by
  rw [imComplexificationCLM_def]; exact TauCeti.Complexification.imCLM_apply z

/-- Canonical complex Banach lattice partial order on `TauCeti.Complexification E_ℝ`:
`z ≤ w` if and only if `z.re ≤ w.re` and `z.im = w.im`, so the positive cone consists of real
elements with nonnegative real part (`0 ≤ z.re` and `z.im = 0`). -/
scoped instance instPartialOrderComplexification [PartialOrder E_ℝ] :
    PartialOrder (TauCeti.Complexification E_ℝ) where
  le z w := z.re ≤ w.re ∧ z.im = w.im
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := TauCeti.Complexification.ext (le_antisymm h₁.1 h₂.1) h₁.2

/-- Characterization of the partial order on `TauCeti.Complexification E_ℝ`. -/
theorem complexification_le_def [PartialOrder E_ℝ] {z w : TauCeti.Complexification E_ℝ} :
    z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im := Iff.rfl

/-- Characterization of nonnegativity in `TauCeti.Complexification E_ℝ`. -/
theorem complexification_nonneg_iff [Zero E_ℝ] [PartialOrder E_ℝ]
    {z : TauCeti.Complexification E_ℝ} : 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  rw [complexification_le_def, TauCeti.Complexification.zero_re,
    TauCeti.Complexification.zero_im, eq_comm]

/-- Real embeddings preserve and reflect the order on `TauCeti.Complexification E_ℝ`. -/
@[simp, grind =]
theorem ofReal_le_ofReal_iff [Zero E_ℝ] [PartialOrder E_ℝ] {x y : E_ℝ} :
    TauCeti.Complexification.ofReal x ≤ TauCeti.Complexification.ofReal y ↔ x ≤ y := by
  simp [complexification_le_def]

/-- Real embeddings preserve and reflect nonnegativity in `TauCeti.Complexification E_ℝ`. -/
@[simp, grind =]
theorem ofReal_nonneg_iff [Zero E_ℝ] [PartialOrder E_ℝ] {x : E_ℝ} :
    0 ≤ TauCeti.Complexification.ofReal x ↔ 0 ≤ x := by
  simp [complexification_nonneg_iff]

/-- Every nonnegative element of `TauCeti.Complexification E_ℝ` equals `ofReal` of its real part. -/
theorem eq_ofReal_re_of_nonneg [Zero E_ℝ] [PartialOrder E_ℝ]
    {z : TauCeti.Complexification E_ℝ} (hz : 0 ≤ z) :
    z = TauCeti.Complexification.ofReal z.re := by
  obtain ⟨_, him⟩ := complexification_nonneg_iff.mp hz; ext <;> simp [him]

/-- Zero belongs to the positive cone of `TauCeti.Complexification E_ℝ`. -/
theorem zero_mem_nonneg_complexification [Zero E_ℝ] [PartialOrder E_ℝ] :
    (0 : TauCeti.Complexification E_ℝ) ∈ {z : TauCeti.Complexification E_ℝ | 0 ≤ z} :=
  Set.mem_ofPred.mpr le_rfl

/-- The positive cone of `TauCeti.Complexification E_ℝ` is closed under addition. -/
theorem add_mem_nonneg_complexification [AddCommMonoid E_ℝ] [PartialOrder E_ℝ]
    [IsOrderedAddMonoid E_ℝ] ⦃z w : TauCeti.Complexification E_ℝ⦄
    (hz : z ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u})
    (hw : w ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u}) :
    z + w ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u} := by
  rw [Set.mem_ofPred, complexification_nonneg_iff] at hz hw ⊢
  exact ⟨add_nonneg hz.1 hw.1, by simp [hz.2, hw.2]⟩

section PositiveCone

variable [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
  [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] [HasSolidNorm E_ℝ]

/-- The positive cone `{z : TauCeti.Complexification E_ℝ | 0 ≤ z}` is closed in the Taylor norm. -/
theorem isClosed_nonneg_complexification :
    IsClosed {z : TauCeti.Complexification E_ℝ | 0 ≤ z} := by
  have heq : {z : TauCeti.Complexification E_ℝ | 0 ≤ z} =
      (reComplexificationCLM (E_ℝ := E_ℝ) ⁻¹' {x : E_ℝ | 0 ≤ x}) ∩
        (imComplexificationCLM (E_ℝ := E_ℝ) ⁻¹' {(0 : E_ℝ)}) := by
    ext z; simp [complexification_nonneg_iff]
  rw [heq]
  exact (isClosed_nonneg.preimage reComplexificationCLM.continuous).inter
    (isClosed_singleton.preimage imComplexificationCLM.continuous)

/-- Multiplying a nonnegative element of `TauCeti.Complexification E_ℝ` by a nonnegative real scalar
preserves nonnegativity. -/
theorem complexification_smul_nonneg {r : ℝ} {z : TauCeti.Complexification E_ℝ}
    (hr : 0 ≤ r) (hz : 0 ≤ z) : 0 ≤ r • z := by
  obtain ⟨hre, him⟩ := complexification_nonneg_iff.mp hz
  exact complexification_nonneg_iff.mpr
    ⟨by simpa using normedLattice_smul_nonneg hr hre, by simp [him]⟩

/-- The positive cone of `TauCeti.Complexification E_ℝ` is invariant under nonnegative real scalar
multiplication. -/
theorem smul_mem_nonneg_complexification ⦃r : ℝ⦄ ⦃z : TauCeti.Complexification E_ℝ⦄ (hr : 0 ≤ r)
    (hz : z ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u}) :
    r • z ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u} :=
  Set.mem_ofPred.mpr (complexification_smul_nonneg hr (Set.mem_ofPred.mp hz))

/-- The positive cone of `TauCeti.Complexification E_ℝ` is normal with constant `1`: if `0 ≤ x` and
`0 ≤ y - x`, then `‖x‖ ≤ 1 * ‖y‖`. -/
theorem norm_le_of_mem_nonneg_complexification ⦃x y : TauCeti.Complexification E_ℝ⦄
    (hx : x ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u})
    (hyx : y - x ∈ {u : TauCeti.Complexification E_ℝ | 0 ≤ u}) :
    ‖x‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  have hx0 : 0 ≤ x := Set.mem_ofPred.mp hx
  have hyx0 : 0 ≤ y - x := Set.mem_ofPred.mp hyx
  obtain ⟨hx_re, hx_im⟩ := complexification_nonneg_iff.mp hx0
  obtain ⟨hyx_re, hyx_im⟩ := complexification_nonneg_iff.mp hyx0
  have hxy_re : x.re ≤ y.re := sub_nonneg.mp (by simpa using hyx_re)
  have hy_re : 0 ≤ y.re := hx_re.trans hxy_re
  have hy_im : y.im = 0 := by
    have hsub : y.im - x.im = 0 := by simpa using hyx_im
    rwa [hx_im, sub_zero] at hsub
  rw [eq_ofReal_re_of_nonneg hx0,
    eq_ofReal_re_of_nonneg (complexification_nonneg_iff.mpr ⟨hy_re, hy_im⟩),
    TauCeti.Complexification.norm_ofReal, TauCeti.Complexification.norm_ofReal]
  exact HasSolidNorm.solid (by rwa [abs_of_nonneg hx_re, abs_of_nonneg hy_re])

end PositiveCone

end ComplexificationOrder

/-! ### Complex Banach lattice modulus and AM-space norm identity -/

section ComplexModulus

private def modulusCurve {E_ℝ : Type*} [AddCommGroup E_ℝ] [Module ℝ E_ℝ] [Lattice E_ℝ]
    (z : TauCeti.Complexification E_ℝ) (θ : ℝ) : E_ℝ :=
  |(Real.cos θ) • z.re + (Real.sin θ) • z.im|

private theorem modulusCurve_nonneg {E_ℝ : Type*} [AddCommGroup E_ℝ] [Module ℝ E_ℝ]
    [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] (z : TauCeti.Complexification E_ℝ) (θ : ℝ) :
    0 ≤ modulusCurve z θ := abs_nonneg _

private theorem circle_exp_neg_smul_re {E_ℝ : Type*} [AddCommGroup E_ℝ] [Module ℝ E_ℝ]
    (z : TauCeti.Complexification E_ℝ) (θ : ℝ) :
    (((Circle.exp (-θ) : ℂ) • z).re) = (Real.cos θ) • z.re + (Real.sin θ) • z.im := by
  have hexp : (Circle.exp (-θ) : ℂ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hre : (Circle.exp (-θ) : ℂ).re = Real.cos θ := by
    rw [hexp]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
  have him : (Circle.exp (-θ) : ℂ).im = -Real.sin θ := by
    rw [hexp]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub]
  rw [TauCeti.Complexification.smul_re, hre, him, neg_smul, sub_neg_eq_add]

private theorem image_modulusCurve_eq_range_circle_abs
    {E_ℝ : Type*} [AddCommGroup E_ℝ] [Module ℝ E_ℝ] [Lattice E_ℝ]
    (z : TauCeti.Complexification E_ℝ) :
    modulusCurve z '' Set.Icc (0 : ℝ) (2 * Real.pi) =
      Set.range (fun w : Circle ↦ |((w : ℂ) • z).re|) := by
  ext x; constructor
  · rintro ⟨θ, -, rfl⟩
    exact ⟨Circle.exp (-θ), by dsimp only; rw [modulusCurve, circle_exp_neg_smul_re]⟩
  · rintro ⟨w, rfl⟩
    let u : ℂ := star (w : ℂ)
    have hu_norm : ‖u‖ = 1 := by simp [u]
    have hcos : Real.cos u.arg = (w : ℂ).re := by
      simpa [hu_norm, u] using Complex.norm_mul_cos_arg u
    have hsin : Real.sin u.arg = -(w : ℂ).im := by
      simpa [hu_norm, u] using Complex.norm_mul_sin_arg u
    rcases le_or_gt 0 u.arg with harg | harg
    · refine ⟨u.arg, ⟨harg, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩, ?_⟩
      simp [modulusCurve, hcos, hsin, neg_smul, sub_eq_add_neg]
    · refine ⟨u.arg + 2 * Real.pi,
        ⟨by linarith [Complex.neg_pi_lt_arg u, Real.pi_pos], by linarith⟩, ?_⟩
      rw [modulusCurve, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin,
        neg_smul, ← sub_eq_add_neg, ← TauCeti.Complexification.smul_re]

private theorem upperBounds_circle_re_eq_abs
    {E_ℝ : Type*} [AddCommGroup E_ℝ] [Module ℝ E_ℝ] [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ]
    (z : TauCeti.Complexification E_ℝ) :
    upperBounds (Set.range fun w : Circle ↦ ((w : ℂ) • z).re) =
      upperBounds (Set.range fun w : Circle ↦ |((w : ℂ) • z).re|) := by
  ext m; simp only [mem_upperBounds, Set.forall_mem_range]; constructor
  · intro hm w; exact sup_le (hm w) (by simpa [Circle.coe_neg, neg_smul] using hm (-w))
  · exact fun hm w ↦ (le_abs_self _).trans (hm w)

variable {E_ℝ : Type*} [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
  [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] [HasSolidNorm E_ℝ]

private theorem modulusCurve_le_sum (z : TauCeti.Complexification E_ℝ) (θ : ℝ) :
    modulusCurve z θ ≤ |z.re| + |z.im| := by
  calc modulusCurve z θ
      ≤ |(Real.cos θ) • z.re| + |(Real.sin θ) • z.im| := abs_add_le _ _
    _ = |Real.cos θ| • |z.re| + |Real.sin θ| • |z.im| := by
        rw [normedLattice_abs_smul, normedLattice_abs_smul]
    _ ≤ (1 : ℝ) • |z.re| + (1 : ℝ) • |z.im| :=
        add_le_add (smul_mono_left (Real.abs_cos_le_one θ) (abs_nonneg _))
          (smul_mono_left (Real.abs_sin_le_one θ) (abs_nonneg _))
    _ = |z.re| + |z.im| := by rw [one_smul, one_smul]

private theorem abs_modulusCurve_sub_le (z : TauCeti.Complexification E_ℝ) (θ₁ θ₂ : ℝ) :
    |modulusCurve z θ₁ - modulusCurve z θ₂| ≤ |θ₁ - θ₂| • (|z.re| + |z.im|) := by
  have hdiff : ((Real.cos θ₁) • z.re + (Real.sin θ₁) • z.im) -
      ((Real.cos θ₂) • z.re + (Real.sin θ₂) • z.im) =
      (Real.cos θ₁ - Real.cos θ₂) • z.re + (Real.sin θ₁ - Real.sin θ₂) • z.im := by
    rw [sub_smul, sub_smul]; abel
  calc |modulusCurve z θ₁ - modulusCurve z θ₂|
      ≤ |((Real.cos θ₁) • z.re + (Real.sin θ₁) • z.im) -
          ((Real.cos θ₂) • z.re + (Real.sin θ₂) • z.im)| := abs_sub_abs_le_abs_sub _ _
    _ = |(Real.cos θ₁ - Real.cos θ₂) • z.re + (Real.sin θ₁ - Real.sin θ₂) • z.im| := by rw [hdiff]
    _ ≤ |(Real.cos θ₁ - Real.cos θ₂) • z.re| + |(Real.sin θ₁ - Real.sin θ₂) • z.im| :=
        abs_add_le _ _
    _ = |Real.cos θ₁ - Real.cos θ₂| • |z.re| + |Real.sin θ₁ - Real.sin θ₂| • |z.im| := by
        rw [normedLattice_abs_smul, normedLattice_abs_smul]
    _ ≤ |θ₁ - θ₂| • |z.re| + |θ₁ - θ₂| • |z.im| :=
        add_le_add (smul_mono_left (Real.abs_cos_sub_cos_le θ₁ θ₂) (abs_nonneg _))
          (smul_mono_left (Real.abs_sin_sub_sin_le θ₁ θ₂) (abs_nonneg _))
    _ = |θ₁ - θ₂| • (|z.re| + |z.im|) := (smul_add _ _ _).symm

variable [CompleteSpace E_ℝ]

private theorem exists_isLUB_modulusCurve (z : TauCeti.Complexification E_ℝ) :
    ∃ m : E_ℝ, IsLUB (modulusCurve z '' Set.Icc (0 : ℝ) (2 * Real.pi)) m := by
  let g₀ : E_ℝ := |z.re| + |z.im|
  have hg₀ : 0 ≤ g₀ := add_nonneg (abs_nonneg z.re) (abs_nonneg z.im)
  let γ_lift : ℝ → PrincipalIdeal E_ℝ g₀ hg₀ := fun θ ↦
    ⟨modulusCurve z θ, (memPrincipalIdeal_iff g₀ (modulusCurve z θ)).mpr ⟨1, zero_le_one, by
      rw [abs_of_nonneg (modulusCurve_nonneg z θ), one_smul]
      exact modulusCurve_le_sum z θ⟩⟩
  have hγ_cont : Continuous γ_lift := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / 2, half_pos hε, fun θ' hθ' ↦ ?_⟩
    rw [dist_eq_norm, PrincipalIdeal.norm_def, PrincipalIdeal.val_sub]
    have hgn : gaugeNorm g₀ (modulusCurve z θ' - modulusCurve z θ) ≤ |θ' - θ| :=
      gaugeNorm_le_of_abs_le (abs_nonneg _) (abs_modulusCurve_sub_le z θ' θ)
    have hlt : |θ' - θ| < ε / 2 := by rwa [Real.dist_eq] at hθ'
    exact hgn.trans_lt (hlt.trans (half_lt_self hε))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  obtain ⟨u₀, hu₀⟩ := IsAMSpace.exists_isLUB_image_Icc h2pi hγ_cont.continuousOn
  refine ⟨u₀.val, ⟨?_, ?_⟩⟩
  · rintro _ ⟨θ, hθ, rfl⟩; exact PrincipalIdeal.le_def.mp (hu₀.1 ⟨θ, hθ, rfl⟩)
  · intro b hb
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, h2pi⟩
    have hb_nonneg : 0 ≤ b ⊓ g₀ :=
      le_inf ((modulusCurve_nonneg z 0).trans (hb ⟨0, h0_mem, rfl⟩)) hg₀
    have hb_mem : MemPrincipalIdeal g₀ (b ⊓ g₀) :=
      (memPrincipalIdeal_iff g₀ (b ⊓ g₀)).mpr
        ⟨1, zero_le_one, by rw [abs_of_nonneg hb_nonneg, one_smul]; exact inf_le_right⟩
    let b_id : PrincipalIdeal E_ℝ g₀ hg₀ := ⟨b ⊓ g₀, hb_mem⟩
    have hb_ub : b_id ∈ upperBounds (γ_lift '' Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact PrincipalIdeal.le_def.mpr (le_inf (hb ⟨θ, hθ, rfl⟩) (modulusCurve_le_sum z θ))
    exact (PrincipalIdeal.le_def.mp (hu₀.2 hb_ub)).trans inf_le_left

/-- The complex Banach lattice modulus $|z| \in E_{\mathbb{R}}$ of an element
$z \in \mathrm{Complexification}(E_{\mathbb{R}})$, constructed as the least upper bound in
$E_{\mathbb{R}}$ of $\{|(\cos\theta)\,\mathrm{Re}\,z + (\sin\theta)\,\mathrm{Im}\,z| :
\theta \in [0, 2\pi]\}$ via the principal-ideal AM-space supremum theorem. -/
def complexModulus (z : TauCeti.Complexification E_ℝ) : E_ℝ :=
  (exists_isLUB_modulusCurve z).choose

/-- `complexModulus z` is the least upper bound of
$\{|(\cos\theta)\,\mathrm{Re}\,z + (\sin\theta)\,\mathrm{Im}\,z| : \theta \in [0, 2\pi]\}$. -/
theorem isLUB_complexModulus_Icc (z : TauCeti.Complexification E_ℝ) :
    IsLUB ((fun θ : ℝ ↦ |(Real.cos θ) • z.re + (Real.sin θ) • z.im|) ''
      Set.Icc (0 : ℝ) (2 * Real.pi)) (complexModulus z) :=
  (exists_isLUB_modulusCurve z).choose_spec

/-- Least-upper-bound characterization of `complexModulus z`. -/
theorem complexModulus_eq_iff_isLUB (z : TauCeti.Complexification E_ℝ) (m : E_ℝ) :
    complexModulus z = m ↔
      IsLUB ((fun θ : ℝ ↦ |(Real.cos θ) • z.re + (Real.sin θ) • z.im|) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) m :=
  ⟨fun h ↦ h ▸ isLUB_complexModulus_Icc z, fun h ↦ (isLUB_complexModulus_Icc z).unique h⟩

/-- `complexModulus z` is the least upper bound of $\{|\mathrm{Re}(w \cdot z)| : w \in \mathbb{T}\}$
in $E_{\mathbb{R}}$. -/
theorem isLUB_complexModulus_circle_abs (z : TauCeti.Complexification E_ℝ) :
    IsLUB (Set.range fun w : Circle ↦ |((w : ℂ) • z).re|) (complexModulus z) := by
  rw [← image_modulusCurve_eq_range_circle_abs z]; exact isLUB_complexModulus_Icc z

/-- `complexModulus z` is the least upper bound of $\{\mathrm{Re}(w \cdot z) : w \in \mathbb{T}\}$
in $E_{\mathbb{R}}$. -/
theorem isLUB_complexModulus_circle_re (z : TauCeti.Complexification E_ℝ) :
    IsLUB (Set.range fun w : Circle ↦ ((w : ℂ) • z).re) (complexModulus z) := by
  rw [IsLUB, IsLeast, upperBounds_circle_re_eq_abs z]; exact isLUB_complexModulus_circle_abs z

/-- Every rotation projection $|\mathrm{Re}(w \cdot z)|$ ($w \in \mathbb{T}$) is bounded above by
`complexModulus z`. -/
theorem abs_circle_smul_re_le_complexModulus (w : Circle) (z : TauCeti.Complexification E_ℝ) :
    |((w : ℂ) • z).re| ≤ complexModulus z := (isLUB_complexModulus_circle_abs z).1 ⟨w, rfl⟩

/-- Every rotation real part $\mathrm{Re}(w \cdot z)$ ($w \in \mathbb{T}$) is bounded above by
`complexModulus z`. -/
theorem circle_smul_re_le_complexModulus (w : Circle) (z : TauCeti.Complexification E_ℝ) :
    ((w : ℂ) • z).re ≤ complexModulus z := (isLUB_complexModulus_circle_re z).1 ⟨w, rfl⟩

/-- The complex Banach lattice modulus is nonnegative everywhere. -/
theorem complexModulus_nonneg (z : TauCeti.Complexification E_ℝ) : 0 ≤ complexModulus z :=
  (abs_nonneg (((1 : Circle) : ℂ) • z).re).trans (abs_circle_smul_re_le_complexModulus 1 z)

/-- On embedded real vectors, `complexModulus` agrees with the real lattice modulus $|x|$. -/
@[simp, grind =]
theorem complexModulus_ofReal (x : E_ℝ) :
    complexModulus (TauCeti.Complexification.ofReal x) = |x| := by
  apply le_antisymm
  · refine (isLUB_complexModulus_circle_abs _).2 ?_
    rintro _ ⟨w, rfl⟩; dsimp only
    have hre : ((w : ℂ) • TauCeti.Complexification.ofReal x).re = (w : ℂ).re • x := by simp
    rw [hre, normedLattice_abs_smul]
    have hw_le : |(w : ℂ).re| ≤ 1 := by simpa using Complex.abs_re_le_norm (w : ℂ)
    exact (smul_mono_left hw_le (abs_nonneg x)).trans_eq (one_smul ℝ |x|)
  · simpa using abs_circle_smul_re_le_complexModulus 1 (TauCeti.Complexification.ofReal x)

/-- `complexModulus` vanishes at `0`. -/
@[simp, grind =]
theorem complexModulus_zero : complexModulus (0 : TauCeti.Complexification E_ℝ) = 0 := by
  simpa using complexModulus_ofReal (0 : E_ℝ)

/-- Subadditivity (triangle inequality) of the complex Banach lattice modulus:
`|z + w| ≤ |z| + |w|`. -/
theorem complexModulus_add_le (z w : TauCeti.Complexification E_ℝ) :
    complexModulus (z + w) ≤ complexModulus z + complexModulus w := by
  refine (isLUB_complexModulus_circle_re (z + w)).2 ?_
  rintro _ ⟨u, rfl⟩; dsimp only
  rw [smul_add, TauCeti.Complexification.add_re]
  exact add_le_add (circle_smul_re_le_complexModulus u z) (circle_smul_re_le_complexModulus u w)

/-- Absolute homogeneity of the complex Banach lattice modulus under complex scalars:
`|c • z| = ‖c‖ • |z|`. -/
@[simp, grind =]
theorem complexModulus_smul (c : ℂ) (z : TauCeti.Complexification E_ℝ) :
    complexModulus (c • z) = ‖c‖ • complexModulus z := by
  have hcircle : ∀ u : Circle, complexModulus ((u : ℂ) • z) = complexModulus z := fun u ↦ by
    have hrange : (Set.range fun w : Circle ↦ ((w : ℂ) • ((u : ℂ) • z)).re) =
        (Set.range fun w : Circle ↦ ((w : ℂ) • z).re) := by
      ext y; constructor
      · rintro ⟨w, rfl⟩; exact ⟨w * u, by simp [mul_smul]⟩
      · rintro ⟨w, rfl⟩; exact ⟨w * u⁻¹, by simp [mul_smul]⟩
    refine (isLUB_complexModulus_circle_re ((u : ℂ) • z)).unique ?_
    rw [hrange]; exact isLUB_complexModulus_circle_re z
  have hreal : ∀ {r : ℝ}, 0 < r → ∀ v : TauCeti.Complexification E_ℝ,
      complexModulus (r • v) = r • complexModulus v := fun {r} hr v ↦ by
    apply le_antisymm
    · refine (isLUB_complexModulus_circle_re (r • v)).2 ?_
      rintro _ ⟨w, rfl⟩; dsimp only
      have hcomm : ((w : ℂ) • (r • v)).re = r • ((w : ℂ) • v).re := by
        rw [← Complex.coe_smul, smul_comm, Complex.coe_smul, TauCeti.Complexification.real_smul_re]
      rw [hcomm]; exact smul_mono_right hr.le (circle_smul_re_le_complexModulus w v)
    · have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
      have hub : r⁻¹ • complexModulus (r • v) ∈
          upperBounds (Set.range fun w : Circle ↦ ((w : ℂ) • v).re) := by
        rintro _ ⟨w, rfl⟩; dsimp only
        have hle := circle_smul_re_le_complexModulus w (r • v)
        have hcomm : ((w : ℂ) • (r • v)).re = r • ((w : ℂ) • v).re := by
          rw [← Complex.coe_smul, smul_comm, Complex.coe_smul,
            TauCeti.Complexification.real_smul_re]
        rw [hcomm] at hle
        simpa [inv_smul_smul₀ hr.ne'] using smul_mono_right hinv hle
      simpa [smul_inv_smul₀ hr.ne'] using
        smul_mono_right hr.le ((isLUB_complexModulus_circle_re v).2 hub)
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : Circle := ⟨c / (‖c‖ : ℂ), by simp [Submonoid.unitSphere, hnorm_pos.ne']⟩
    have hu : ((‖c‖ : ℝ) : ℂ) * (u : ℂ) = c :=
      mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
    have hcz : c • z = ‖c‖ • ((u : ℂ) • z) := by rw [← Complex.coe_smul, smul_smul, hu]
    rw [hcz, hreal hnorm_pos, hcircle u]

/-- The Taylor norm on `TauCeti.Complexification E_ℝ` is bounded above by the norm of
`complexModulus z` on any complete real Banach lattice. -/
theorem norm_le_norm_complexModulus (z : TauCeti.Complexification E_ℝ) :
    ‖z‖ ≤ ‖complexModulus z‖ := by
  rw [TauCeti.Complexification.norm_le_iff]; intro w
  refine HasSolidNorm.solid ?_
  rw [abs_of_nonneg (complexModulus_nonneg z)]
  exact abs_circle_smul_re_le_complexModulus w z

/-- On the Taylor complexification of any complete real AM-space, the Taylor norm coincides with
the AM-space lattice norm of `complexModulus z`: $\Vert z \Vert = \Vert |z| \Vert$. -/
theorem norm_eq_norm_complexModulus [IsAMSpace E_ℝ] (z : TauCeti.Complexification E_ℝ) :
    ‖z‖ = ‖complexModulus z‖ := by
  refine le_antisymm (norm_le_norm_complexModulus z) ?_
  let g₀ : E_ℝ := |z.re| + |z.im|
  have hg₀_nn : 0 ≤ g₀ := add_nonneg (abs_nonneg z.re) (abs_nonneg z.im)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hstep : ∀ n : ℕ,
      ‖complexModulus z‖ ≤ ‖z‖ + (2 * Real.pi / ((n : ℝ) + 1)) * ‖g₀‖ := fun n ↦ by
    let N : ℕ := n + 1; have hN_pos : 0 < (N : ℝ) := by dsimp [N]; positivity
    let K : Finset ℕ := Finset.range (N + 1)
    have hK_ne : K.Nonempty := Finset.nonempty_range_add_one
    let pt : ℕ → ℝ := fun k ↦ ((k : ℝ) / (N : ℝ)) * (2 * Real.pi)
    let δ : ℝ := 2 * Real.pi / (N : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity [Real.pi_pos]
    let s_N : E_ℝ := K.sup' hK_ne (fun k ↦ modulusCurve z (pt k))
    have hub : s_N + δ • g₀ ∈
        upperBounds (modulusCurve z '' Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      rintro _ ⟨θ, hθ, rfl⟩
      let x : ℝ := (θ / (2 * Real.pi)) * (N : ℝ)
      have hx_nn : 0 ≤ x := by dsimp [x]; positivity [hθ.1, Real.pi_pos]
      let k : ℕ := ⌊x⌋₊
      have hk_mem : k ∈ K := by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hdiv : θ / (2 * Real.pi) ≤ 1 := (div_le_one h2pi_pos).mpr hθ.2
        exact Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hdiv hN_pos.le).trans_eq (one_mul _))
      have hθ_eq : θ = (x / (N : ℝ)) * (2 * Real.pi) := by
        dsimp [x]; rw [mul_div_cancel_right₀ _ hN_pos.ne', div_mul_cancel₀ _ h2pi_pos.ne']
      have hpt_le : pt k ≤ θ := hθ_eq ▸ mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.floor_le hx_nn) hN_pos.le) h2pi_pos.le
      have hdist_le : |θ - pt k| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hpt_le), hθ_eq]
        have hlt : x - (k : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
        calc (x / (N : ℝ)) * (2 * Real.pi) - ((k : ℝ) / (N : ℝ)) * (2 * Real.pi)
            = ((x - (k : ℝ)) / (N : ℝ)) * (2 * Real.pi) := by ring
          _ ≤ (1 / (N : ℝ)) * (2 * Real.pi) := by gcongr
          _ = δ := by dsimp [δ]; ring
      have hdiff_le : modulusCurve z θ - modulusCurve z (pt k) ≤ δ • g₀ :=
        (le_abs_self _).trans
          ((abs_modulusCurve_sub_le z θ (pt k)).trans (smul_mono_left hdist_le hg₀_nn))
      have heq : modulusCurve z θ =
          modulusCurve z (pt k) + (modulusCurve z θ - modulusCurve z (pt k)) := by abel
      rw [heq]; exact add_le_add (Finset.le_sup' (fun j ↦ modulusCurve z (pt j)) hk_mem) hdiff_le
    have hmod_le : complexModulus z ≤ s_N + δ • g₀ := (isLUB_complexModulus_Icc z).2 hub
    have hsN_nn : 0 ≤ s_N := (modulusCurve_nonneg z (pt 0)).trans
      (Finset.le_sup' (fun j ↦ modulusCurve z (pt j)) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    have hsum_nn : 0 ≤ s_N + δ • g₀ := add_nonneg hsN_nn (normedLattice_smul_nonneg hδ_nn hg₀_nn)
    have hsolid : ‖complexModulus z‖ ≤ ‖s_N + δ • g₀‖ :=
      HasSolidNorm.solid (by rwa [abs_of_nonneg (complexModulus_nonneg z), abs_of_nonneg hsum_nn])
    have hsN_norm : ‖s_N‖ ≤ ‖z‖ := by
      rw [IsAMSpace.norm_finset_sup'_eq K hK_ne _ (fun k _ ↦ modulusCurve_nonneg z (pt k))]
      refine Finset.sup'_le hK_ne _ fun k _ ↦ ?_
      change ‖|(Real.cos (pt k)) • z.re + (Real.sin (pt k)) • z.im|‖ ≤ ‖z‖
      rw [norm_abs_eq_norm, ← circle_exp_neg_smul_re z (pt k)]
      exact TauCeti.Complexification.norm_circle_smul_re_le (Circle.exp (-pt k)) z
    calc ‖complexModulus z‖
        ≤ ‖s_N‖ + ‖δ • g₀‖ := hsolid.trans (norm_add_le _ _)
      _ = ‖s_N‖ + δ * ‖g₀‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_nn]
      _ ≤ ‖z‖ + (2 * Real.pi / ((n : ℝ) + 1)) * ‖g₀‖ := by dsimp [δ, N]; push_cast; gcongr
  have hzero : Tendsto (fun n : ℕ ↦ (2 * Real.pi) * (1 / ((n : ℝ) + 1)) * ‖g₀‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 2 * Real.pi)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat).mul (tendsto_const_nhds (x := ‖g₀‖))
  have htend : Tendsto (fun n : ℕ ↦ ‖z‖ + (2 * Real.pi / ((n : ℝ) + 1)) * ‖g₀‖) atTop (𝓝 ‖z‖) := by
    have hadd := (tendsto_const_nhds (x := ‖z‖)).add hzero; rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ‖complexModulus z‖)) htend
    (Eventually.of_forall hstep)

/-- Uniform principal-ideal domination on a complexified Banach lattice: if $T$ is an individually
eventually positive $C_0$-semigroup on `TauCeti.Complexification E_ℝ`, $g \in (E_{\mathbb{R}})_+$,
and $J : Y \to E_{\mathbb{R}}$ is a bounded real linear operator from a real Banach space $Y$ whose
range lies in the principal ideal $E_g$, then there exist $t_0 \ge 0$ and $C \ge 0$ such that for
all $t \ge t_0$, $T_t (\mathrm{ofReal}\,g) \ge 0$ and
$|T_t (\mathrm{ofReal}(J y))| \le C \Vert y \Vert \,\mathrm{Re}(T_t (\mathrm{ofReal}\,g))$ for every
$y \in Y$. -/
theorem corDom_complexification
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : StronglyContinuousSemigroup (TauCeti.Complexification E_ℝ))
    (hpos : IsIndividuallyEventuallyPositive T)
    (g : E_ℝ) (hg : 0 ≤ g)
    (J : Y →L[ℝ] E_ℝ) (hJ : ∀ y : Y, MemPrincipalIdeal g (J y)) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, t₀ ≤ t →
        0 ≤ T.realOperator t (TauCeti.Complexification.ofReal g) ∧
          ∀ y : Y,
            complexModulus (T.realOperator t (TauCeti.Complexification.ofReal (J y))) ≤
              (C * ‖y‖) • (T.realOperator t (TauCeti.Complexification.ofReal g)).re := by
  have hT_emb : ∀ f : E_ℝ, 0 ≤ f → ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t →
      ∃ ft : E_ℝ, 0 ≤ ft ∧ T t (ofRealComplexificationCLM f) = ofRealComplexificationCLM ft := by
    intro f hf
    obtain ⟨t₀, ht₀⟩ := (isIndividuallyEventuallyPositive_iff T).mp hpos
      (TauCeti.Complexification.ofReal f) (ofReal_nonneg_iff.mpr hf)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hnn := ht₀ t ht
    refine ⟨(T t (TauCeti.Complexification.ofReal f)).re,
      (complexification_nonneg_iff.mp hnn).1, ?_⟩
    rw [ofRealComplexificationCLM_apply, ofRealComplexificationCLM_apply]
    exact eq_ofReal_re_of_nonneg hnn
  obtain ⟨t₀, ht₀, C, hC, hdom⟩ :=
    corDom_embedded (ofRealComplexificationCLM (E_ℝ := E_ℝ))
      injective_ofRealComplexificationCLM T hT_emb g hg J hJ
  refine ⟨t₀, ht₀, C, hC, fun t ht ↦ ?_⟩
  obtain ⟨gt, hgt_nn, hgt_eq, hy_dom⟩ := hdom t ht
  simp only [ofRealComplexificationCLM_apply] at hgt_eq
  have hgt_nonneg_c : 0 ≤ T.realOperator t (TauCeti.Complexification.ofReal g) := by
    rw [hgt_eq, ofReal_nonneg_iff]; exact hgt_nn
  have hgt_re : (T.realOperator t (TauCeti.Complexification.ofReal g)).re = gt := by
    rw [hgt_eq, TauCeti.Complexification.ofReal_re]
  refine ⟨hgt_nonneg_c, fun y ↦ ?_⟩
  obtain ⟨wy, hwy_eq, hwy_abs⟩ := hy_dom y
  simp only [ofRealComplexificationCLM_apply] at hwy_eq
  rw [hwy_eq, complexModulus_ofReal, hgt_re]; exact hwy_abs

end ComplexModulus

/-! ### Part 2: Stability of Individually Eventually Positive Semigroups on Complex AM-Spaces -/

section AMSpaceStability

private theorem intervalIntegral_nonneg_complexification
    {E_ℝ : Type*} [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
    [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] [HasSolidNorm E_ℝ] [CompleteSpace E_ℝ]
    {a b : ℝ} (hab : a ≤ b) {φ : ℝ → TauCeti.Complexification E_ℝ}
    (hφ_int : IntervalIntegrable φ volume a b)
    (hφ_nn : ∀ u ∈ Set.Icc a b, 0 ≤ φ u) :
    0 ≤ ∫ u in a..b, φ u := by
  let K : Set (TauCeti.Complexification E_ℝ) := {z | 0 ≤ z}
  have hK_conv : Convex ℝ K := fun x hx y hy r s hr hs _ ↦
    add_mem_nonneg_complexification (smul_mem_nonneg_complexification hr hx)
      (smul_mem_nonneg_complexification hs hy)
  change (∫ u in a..b, φ u) ∈ K
  by_contra hz
  obtain ⟨ℓ, c, hℓz, hℓK⟩ :=
    geometric_hahn_banach_point_closed hK_conv isClosed_nonneg_complexification hz
  have hc_neg : c < 0 := by simpa only [map_zero] using hℓK 0 zero_mem_nonneg_complexification
  have hℓ_nonneg : ∀ w ∈ K, 0 ≤ ℓ w := fun w hw ↦ by
    by_contra! hw_neg
    let r : ℝ := (|c| + 1) / (-ℓ w)
    have hr_pos : 0 < r := div_pos (by positivity) (neg_pos.mpr hw_neg)
    have hrw : c < ℓ (r • w) := hℓK (r • w) (smul_mem_nonneg_complexification hr_pos.le hw)
    have hval : ℓ (r • w) = -(|c| + 1) := by
      have hw_ne : ℓ w ≠ 0 := hw_neg.ne
      rw [map_smul, smul_eq_mul]; dsimp only [r]; field_simp [hw_ne]
    rw [hval] at hrw; linarith [neg_abs_le c]
  have hcomp : ℓ (∫ u in a..b, φ u) = ∫ u in a..b, ℓ (φ u) :=
    (ℓ.intervalIntegral_comp_comm hφ_int).symm
  have hint_nn : 0 ≤ ∫ u in a..b, ℓ (φ u) :=
    intervalIntegral.integral_nonneg hab fun u hu ↦
      hℓ_nonneg (φ u) (Set.mem_ofPred.mpr (hφ_nn u hu))
  linarith

/-- If $T$ is a complex-linear individually eventually positive $C_0$-semigroup on the
complexification of a complete real AM-space $E_{\mathbb{R}}$ and $s(A) < 0$, then $T$ is
uniformly bounded (`∃ M ≥ 1, T.HasGrowthBound 0 M`). -/
theorem hasGrowthBound_zero_of_complexSpectralBound_lt_zero
    {E_ℝ : Type*} [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
    [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] [HasSolidNorm E_ℝ]
    [CompleteSpace E_ℝ] [IsAMSpace E_ℝ]
    (T : StronglyContinuousSemigroup (TauCeti.Complexification E_ℝ))
    (hT : T.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive T)
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < 0) :
    ∃ M : ℝ, 1 ≤ M ∧ T.HasGrowthBound 0 M := by
  have hpt_pos : ∀ f₀ : E_ℝ, 0 ≤ f₀ →
      ∃ B : ℝ, ∀ t : ℝ≥0, ‖T t (TauCeti.Complexification.ofReal f₀)‖ ≤ B := by
    intro f₀ hf₀
    let f : TauCeti.Complexification E_ℝ := TauCeti.Complexification.ofReal f₀
    have hf : 0 ≤ f := ofReal_nonneg_iff.mpr hf₀
    obtain ⟨a, ha_nn, ha⟩ := (isIndividuallyEventuallyPositive_iff_realOperator T).mp hpos f hf
    let γ : ℝ → E_ℝ := fun u ↦ (T.realOperator u f).re
    have hγ_cont : Continuous γ :=
      (reComplexificationCLM.continuous.comp (T.continuous_realOperator_apply f)).congr fun _ ↦
        reComplexificationCLM_apply _
    have ha_le : a ≤ a + 1 := by linarith
    obtain ⟨g, hg_lub⟩ := IsAMSpace.exists_isLUB_image_Icc ha_le hγ_cont.continuousOn
    have ha_mem : a ∈ Set.Icc a (a + 1) := ⟨le_rfl, ha_le⟩
    have hγ_nn : ∀ u ∈ Set.Icc a (a + 1), 0 ≤ γ u := fun u hu ↦
      (complexification_nonneg_iff.mp (ha u hu.1)).1
    have hγ_le_g : ∀ u ∈ Set.Icc a (a + 1), γ u ≤ g := fun u hu ↦ hg_lub.1 ⟨u, hu, rfl⟩
    have hg_nn : 0 ≤ g := (hγ_nn a ha_mem).trans (hγ_le_g a ha_mem)
    have hγ_norm : ∀ u : Set.Icc a (a + 1), ‖γ u.1‖ ≤ ‖g‖ := fun u ↦
      HasSolidNorm.solid (by
        rw [abs_of_nonneg (hγ_nn u.1 u.2), abs_of_nonneg hg_nn]; exact hγ_le_g u.1 u.2)
    let I := Set.Icc a (a + 1)
    let Y := ↥(lp (fun _ : I ↦ ℝ) 1)
    have hp1 : 0 < (1 : ℝ≥0∞).toReal := by simp
    have hsum_c : ∀ c : Y, Summable (fun u : I ↦ ‖c u‖) := fun c ↦ by
      simpa using (lp.memℓp c).summable hp1
    have hsum_vec_norm : ∀ c : Y, Summable (fun u : I ↦ ‖(c u) • γ u.1‖) := fun c ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun u ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hγ_norm u) (norm_nonneg (c u)))
        ((hsum_c c).mul_right ‖g‖)
    have hsum_vec : ∀ c : Y, Summable (fun u : I ↦ (c u) • γ u.1) := fun c ↦
      (hsum_vec_norm c).of_norm
    let J_lin : Y →ₗ[ℝ] E_ℝ :=
      { toFun := fun c ↦ ∑' u : I, (c u) • γ u.1
        map_add' := fun c₁ c₂ ↦ by
          change (∑' u : I, (c₁ u + c₂ u) • γ u.1) = _
          simp_rw [add_smul]; exact (hsum_vec c₁).tsum_add (hsum_vec c₂)
        map_smul' := fun r c ↦ by
          change (∑' u : I, (r * c u) • γ u.1) = r • ∑' u : I, (c u) • γ u.1
          simp_rw [mul_smul]; exact (hsum_vec c).tsum_const_smul r }
    have hJ_bound : ∀ c : Y, ‖J_lin c‖ ≤ ‖g‖ * ‖c‖ := fun c ↦ by
      have hhas : HasSum (fun u : I ↦ ‖c u‖) ‖c‖ := by simpa using lp.hasSum_norm hp1 c
      calc ‖∑' u : I, (c u) • γ u.1‖
          ≤ ∑' u : I, ‖(c u) • γ u.1‖ := norm_tsum_le_tsum_norm (hsum_vec_norm c)
        _ ≤ ∑' u : I, ‖c u‖ * ‖g‖ :=
            (hsum_vec_norm c).tsum_le_tsum
              (fun u ↦ by
                rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hγ_norm u) (norm_nonneg (c u)))
              ((hsum_c c).mul_right ‖g‖)
        _ = (∑' u : I, ‖c u‖) * ‖g‖ := tsum_mul_right
        _ = ‖g‖ * ‖c‖ := by rw [hhas.tsum_eq, mul_comm]
    let J : Y →L[ℝ] E_ℝ := LinearMap.mkContinuous J_lin ‖g‖ hJ_bound
    have hJ_ideal : ∀ c : Y, MemPrincipalIdeal g (J c) := fun c ↦ by
      refine (memPrincipalIdeal_iff g (J c)).mpr ⟨‖c‖, norm_nonneg c, ?_⟩
      have hhas_vec : HasSum (fun u : I ↦ (c u) • γ u.1) (J c) := (hsum_vec c).hasSum
      have hhas_norm : HasSum (fun u : I ↦ |c u|) ‖c‖ := by
        simpa [Real.norm_eq_abs] using lp.hasSum_norm hp1 c
      have hhas_g : HasSum (fun u : I ↦ |c u| • g) (‖c‖ • g) := hhas_norm.smul_const g
      have hcont_abs : Continuous (fun x : E_ℝ ↦ |x|) := continuous_id.sup continuous_neg
      have htend_diff := Filter.Tendsto.sub hhas_g ((hcont_abs.tendsto (J c)).comp hhas_vec)
      refine sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto htend_diff ?_)
      refine Eventually.of_forall fun s ↦ sub_nonneg.mpr ?_
      calc |∑ u ∈ s, (c u) • γ u.1|
          ≤ ∑ u ∈ s, |(c u) • γ u.1| := abs_finset_sum_le s _
        _ ≤ ∑ u ∈ s, |c u| • g := Finset.sum_le_sum fun u _ ↦ by
            rw [normedLattice_abs_smul, abs_of_nonneg (hγ_nn u.1 u.2)]
            exact smul_mono_right (abs_nonneg (c u)) (hγ_le_g u.1 u.2)
    have hJ_single : ∀ u : I,
        J (lp.single (E := fun _ : I ↦ ℝ) 1 u (1 : ℝ)) = γ u.1 := fun u ↦ by
      change ∑' v : I, (lp.single (E := fun _ : I ↦ ℝ) 1 u (1 : ℝ) v) • γ v.1 = γ u.1
      rw [tsum_eq_single u]
      · simp
      · intro v hvu; simp [Pi.single_eq_of_ne hvu]
    obtain ⟨t₀', ht₀'_nn, C, hC_nn, hdom⟩ := corDom_complexification T hpos g hg_nn J hJ_ideal
    let t₀ : ℝ := max a t₀'
    have ht₀_nn : 0 ≤ t₀ := ha_nn.trans (le_max_left a t₀')
    have hg_cone : ∀ s : ℝ, t₀ ≤ s →
        T.realOperator s (TauCeti.Complexification.ofReal g) ∈
          {z : TauCeti.Complexification E_ℝ | 0 ≤ z} := fun s hs ↦
      Set.mem_ofPred.mpr (hdom s ((le_max_right a t₀').trans hs)).1
    have hpt_step : ∀ s : ℝ, t₀ ≤ s → ∀ u ∈ Set.Icc a (a + 1),
        0 ≤ C • T.realOperator s (TauCeti.Complexification.ofReal g) -
          T.realOperator (s + u) f := by
      intro s hs u hu
      have hs_nn : 0 ≤ s := ht₀_nn.trans hs
      have hu_nn : 0 ≤ u := ha_nn.trans hu.1
      let u_sub : I := ⟨u, hu⟩
      let e_u : Y := lp.single (E := fun _ : I ↦ ℝ) 1 u_sub (1 : ℝ)
      have he_norm : ‖e_u‖ = 1 := by
        dsimp only [e_u]
        rw [lp.norm_single (E := fun _ : I ↦ ℝ) zero_lt_one, norm_one]
      obtain ⟨hgs_nn, hy_dom⟩ := hdom s ((le_max_right a t₀').trans hs)
      have hdom_u := hy_dom e_u
      rw [he_norm, mul_one, hJ_single u_sub] at hdom_u
      have hTu_eq : TauCeti.Complexification.ofReal (γ u) = T.realOperator u f :=
        (eq_ofReal_re_of_nonneg (ha u hu.1)).symm
      have hTsu_eq : T.realOperator s (TauCeti.Complexification.ofReal (γ u)) =
          T.realOperator (s + u) f := by
        rw [hTu_eq, T.realOperator_add_apply s u hs_nn hu_nn f]
      have hTsu_nn : 0 ≤ T.realOperator (s + u) f := ha (s + u) (by linarith [hu.1, hs_nn])
      have hmod_su : complexModulus (T.realOperator (s + u) f) = (T.realOperator (s + u) f).re := by
        conv_lhs => rw [eq_ofReal_re_of_nonneg hTsu_nn]
        rw [complexModulus_ofReal, abs_of_nonneg (complexification_nonneg_iff.mp hTsu_nn).1]
      rw [hTsu_eq, hmod_su] at hdom_u
      obtain ⟨_, hgs_im⟩ := complexification_nonneg_iff.mp hgs_nn
      obtain ⟨_, hsu_im⟩ := complexification_nonneg_iff.mp hTsu_nn
      exact complexification_nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hdom_u,
        by simp [hgs_im, hsu_im]⟩
    obtain ⟨H₀, hH₀_mem, -, -, htail⟩ :=
      tendsto_tail_integral_of_eventually_mem_cone T hT
        isClosed_nonneg_complexification zero_mem_nonneg_complexification
        add_mem_nonneg_complexification smul_mem_nonneg_complexification
        norm_le_of_mem_nonneg_complexification hspec ht₀_nn hg_cone
    let T_cut : ℝ := t₀ + a + 1
    have htail_bound : ∀ t : ℝ, T_cut ≤ t → ‖T.realOperator t f‖ ≤ C * ‖H₀‖ := fun t ht ↦ by
      let α_t : ℝ := t - a - 1
      let β_t : ℝ := t - a
      have ht₀_α : t₀ ≤ α_t := by dsimp [α_t, T_cut] at ht ⊢; linarith
      have hαβ : α_t ≤ β_t := by dsimp [α_t, β_t]; linarith
      have ht₀_β : t₀ ≤ β_t := ht₀_α.trans hαβ
      let orb_g : ℝ → TauCeti.Complexification E_ℝ :=
        fun s ↦ T.realOperator s (TauCeti.Complexification.ofReal g)
      have horb_cont : Continuous orb_g :=
        T.continuous_realOperator_apply (TauCeti.Complexification.ofReal g)
      have hC_int : IntervalIntegrable (fun s ↦ C • orb_g s) volume α_t β_t :=
        (continuous_const.smul horb_cont).intervalIntegrable α_t β_t
      have hint_diff : 0 ≤ ∫ s in α_t..β_t, (C • orb_g s - T.realOperator t f) := by
        refine intervalIntegral_nonneg_complexification hαβ
          (hC_int.sub intervalIntegrable_const) fun s hs ↦ ?_
        have hs_t₀ : t₀ ≤ s := ht₀_α.trans hs.1
        have hts_mem : t - s ∈ Set.Icc a (a + 1) := by
          dsimp [α_t, β_t] at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa only [orb_g, add_sub_cancel] using hpt_step s hs_t₀ (t - s) hts_mem
      have hlen : β_t - α_t = 1 := by dsimp [α_t, β_t]; ring
      have hsub1 := intervalIntegral.integral_sub hC_int
        (intervalIntegrable_const (μ := volume) (a := α_t) (b := β_t) (c := T.realOperator t f))
      rw [hsub1, intervalIntegral.integral_smul, intervalIntegral.integral_const, hlen,
        one_smul] at hint_diff
      have hsplit_nn : 0 ≤ (∫ s in t₀..β_t, orb_g s) - (∫ s in α_t..β_t, orb_g s) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (horb_cont.intervalIntegrable (μ := volume) t₀ α_t)
          (horb_cont.intervalIntegrable (μ := volume) α_t β_t)
        have hsub : (∫ s in t₀..β_t, orb_g s) - (∫ s in α_t..β_t, orb_g s) =
            ∫ s in t₀..α_t, orb_g s := by rw [← hadj, add_sub_cancel_right]
        rw [hsub]
        exact intervalIntegral_nonneg_complexification ht₀_α
          (horb_cont.intervalIntegrable (μ := volume) t₀ α_t)
          fun s hs ↦ Set.mem_ofPred.mp (hg_cone s hs.1)
      have hH₀_diff : 0 ≤ H₀ - ∫ s in t₀..β_t, orb_g s := Set.mem_ofPred.mp (htail β_t ht₀_β).2
      have hCH₀_sub : 0 ≤ C • H₀ - T.realOperator t f := by
        have h1 := complexification_smul_nonneg hC_nn hH₀_diff
        have h2 := complexification_smul_nonneg hC_nn hsplit_nn
        have hsum : C • H₀ - T.realOperator t f =
            C • (H₀ - ∫ s in t₀..β_t, orb_g s) +
              (C • ((∫ s in t₀..β_t, orb_g s) - (∫ s in α_t..β_t, orb_g s)) +
                (C • (∫ s in α_t..β_t, orb_g s) - T.realOperator t f)) := by
          rw [smul_sub, smul_sub]; abel
        rw [hsum]
        exact Set.mem_ofPred.mp (add_mem_nonneg_complexification (Set.mem_ofPred.mpr h1)
          (add_mem_nonneg_complexification (Set.mem_ofPred.mpr h2) (Set.mem_ofPred.mpr hint_diff)))
      have hTf_nn : 0 ≤ T.realOperator t f := ha t (by dsimp [T_cut] at ht; linarith)
      have hnorm := norm_le_of_mem_nonneg_complexification
        (Set.mem_ofPred.mpr hTf_nn) (Set.mem_ofPred.mpr hCH₀_sub)
      rwa [one_mul, norm_smul, Real.norm_of_nonneg hC_nn] at hnorm
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t : ℝ ↦ T.realOperator t f) (s := Set.Icc 0 T_cut)
      (T.continuous_realOperator_apply f).continuousOn
    refine ⟨max B₁ (C * ‖H₀‖), fun t ↦ ?_⟩; rw [← T.realOperator_coe t]
    rcases le_or_gt (t : ℝ) T_cut with hle | hgt
    · exact (hB₁ (t : ℝ) ⟨t.coe_nonneg, hle⟩).trans (le_max_left _ _)
    · exact (htail_bound (t : ℝ) hgt.le).trans (le_max_right _ _)
  have hpt_all : ∀ z : TauCeti.Complexification E_ℝ, ∃ B : ℝ, ∀ t : ℝ≥0, ‖T t z‖ ≤ B := fun z ↦ by
    let p₁ := |z.re| + z.re; let p₂ := |z.re|; let q₁ := |z.im| + z.im; let q₂ := |z.im|
    obtain ⟨B₁, hB₁⟩ := hpt_pos p₁
      (by simpa [p₁, sub_neg_eq_add] using sub_nonneg.mpr (neg_le_abs z.re))
    obtain ⟨B₂, hB₂⟩ := hpt_pos p₂ (abs_nonneg z.re)
    obtain ⟨B₃, hB₃⟩ := hpt_pos q₁
      (by simpa [q₁, sub_neg_eq_add] using sub_nonneg.mpr (neg_le_abs z.im))
    obtain ⟨B₄, hB₄⟩ := hpt_pos q₂ (abs_nonneg z.im)
    refine ⟨B₁ + B₂ + B₃ + B₄, fun t ↦ ?_⟩
    let ofR := TauCeti.Complexification.ofReal (X := E_ℝ)
    have hz_eq : z = (ofR p₁ - ofR p₂) + Complex.I • (ofR q₁ - ofR q₂) := by
      ext <;> simp [ofR, p₁, p₂, q₁, q₂]
    have hTz : T t z =
        (T t (ofR p₁) - T t (ofR p₂)) + Complex.I • (T t (ofR q₁) - T t (ofR q₂)) := by
      conv_lhs => rw [hz_eq]
      rw [map_add, map_sub, hT.map_smul, map_sub]
    rw [hTz]
    have hre_le := (norm_sub_le (T t (ofR p₁)) (T t (ofR p₂))).trans (add_le_add (hB₁ t) (hB₂ t))
    have him_le : ‖Complex.I • (T t (ofR q₁) - T t (ofR q₂))‖ ≤ B₃ + B₄ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hB₃ t) (hB₄ t))
    linarith [norm_add_le (T t (ofR p₁) - T t (ofR p₂))
      (Complex.I • (T t (ofR q₁) - T t (ofR q₂)))]
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := fun t : ℝ≥0 ↦ T t) hpt_all
  refine ⟨max 1 M₀, le_max_left 1 M₀,
    StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_left 1 M₀) fun t _ ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one, T.realOperator_def]
  exact (hM₀ t.toNNReal).trans (le_max_right 1 M₀)

/-- On the Taylor complexification of any complete real AM-space $E_{\mathbb{R}}$, the uniform
growth bound of a complex-linear individually eventually positive $C_0$-semigroup $T$ coincides
with the complex spectral bound of its generator: $\omega_0(T) = s(A)$. -/
theorem growthBound_eq_complexSpectralBound_amSpace
    {E_ℝ : Type*} [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
    [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] [HasSolidNorm E_ℝ]
    [CompleteSpace E_ℝ] [IsAMSpace E_ℝ]
    (T : StronglyContinuousSemigroup (TauCeti.Complexification E_ℝ))
    (hT : T.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive T) :
    T.growthBound = TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) := by
  refine le_antisymm ?_ (T.complexSpectralBound_complexGenerator_le_growthBound hT)
  have hshift_le : ∀ lam : ℝ,
      TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < (lam : EReal) →
        T.growthBound ≤ (lam : EReal) := by
    intro lam hlam
    have hT_lam : (T.expShift lam).IsComplexLinear := hT.expShift lam
    have hpos_lam : IsIndividuallyEventuallyPositive (T.expShift lam) :=
      hpos.expShift (fun _ _ hr hx ↦ complexification_smul_nonneg hr hx) lam
    have hspec_lam :
        TauCeti.Semigroups.complexSpectralBound ((T.expShift lam).complexGenerator hT_lam) < 0 := by
      rw [T.complexGenerator_expShift hT lam, TauCeti.Semigroups.complexSpectralBound_subScalar,
        Complex.ofReal_re]
      revert hlam
      generalize TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) = s
      induction s using EReal.rec with
      | bot => intro _; simp
      | coe s₀ =>
        intro hs₀
        have hlt : s₀ < lam := EReal.coe_lt_coe_iff.mp hs₀
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
      | top => intro htop; exact absurd htop (not_lt_of_ge le_top)
    obtain ⟨M, _, hb₀⟩ :=
      hasGrowthBound_zero_of_complexSpectralBound_lt_zero (T.expShift lam) hT_lam hpos_lam hspec_lam
    have hb_lam : T.HasGrowthBound lam M := by
      simpa only [StronglyContinuousSemigroup.expShift_expShift, add_neg_cancel,
        StronglyContinuousSemigroup.expShift_zero, sub_neg_eq_add, zero_add] using
        hb₀.expShift (lambda := -lam)
    exact T.growthBound_le_of_hasGrowthBound hb_lam
  have hgb_lt_top : T.growthBound < ⊤ := T.growthBound_lt_top
  generalize hs : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) = s
  rw [hs] at hshift_le
  induction s using EReal.rec with
  | top => exact le_top
  | coe s₀ =>
    generalize hw : T.growthBound = w at hshift_le hgb_lt_top
    induction w using EReal.rec with
    | bot => exact bot_le
    | coe w₀ =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hlt
      let mid : ℝ := (s₀ + w₀) / 2
      have hmid_gt : (s₀ : EReal) < (mid : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by dsimp [mid]; linarith)
      have hw_le : w₀ ≤ mid := EReal.coe_le_coe_iff.mp (hshift_le mid hmid_gt)
      dsimp [mid] at hw_le; linarith
    | top => exact absurd hgb_lt_top (lt_irrefl ⊤)
  | bot =>
    generalize hw : T.growthBound = w at hshift_le hgb_lt_top
    induction w using EReal.rec with
    | bot => exact le_rfl
    | coe w₀ =>
      have hw_le : w₀ ≤ w₀ - 1 :=
        EReal.coe_le_coe_iff.mp (hshift_le (w₀ - 1) (EReal.bot_lt_coe (w₀ - 1)))
      linarith
    | top => exact absurd hgb_lt_top (lt_irrefl ⊤)

end AMSpaceStability

/-! ### Non-vacuity witness on an infinite-dimensional complex AM-space -/

section AMSpaceWitness

private def tentBCF {α : Type*} [TopologicalSpace α]
    (π : α → ℝ) (hπ : Continuous π) (k : ℕ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ max 0 (1 - |π p - (k : ℝ)|))
    (continuous_const.max (continuous_const.sub (continuous_abs.comp (hπ.sub continuous_const))))
    1 fun p ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

private theorem not_finiteDimensional_complexification_bcf_of_retract
    {α : Type*} [TopologicalSpace α] (π : α → ℝ) (hπ : Continuous π)
    (σ : ℕ → α) (hσ : ∀ k : ℕ, π (σ k) = (k : ℝ)) :
    ¬ FiniteDimensional ℂ (TauCeti.Complexification (α →ᵇ ℝ)) := by
  intro hfdC
  have hfdR_comp : FiniteDimensional ℝ (TauCeti.Complexification (α →ᵇ ℝ)) :=
    FiniteDimensional.trans ℝ ℂ (TauCeti.Complexification (α →ᵇ ℝ))
  have hsurj : Function.Surjective (reComplexificationCLM (E_ℝ := α →ᵇ ℝ)).toLinearMap :=
    fun f ↦ ⟨TauCeti.Complexification.ofReal f, by simp⟩
  have hfdR : FiniteDimensional ℝ (α →ᵇ ℝ) :=
    LinearMap.finiteDimensional_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
  let n : ℕ := Module.finrank ℝ (α →ᵇ ℝ) + 1
  let L : (Fin n → ℝ) →ₗ[ℝ] (α →ᵇ ℝ) :=
    { toFun := fun c ↦ ∑ i : Fin n, c i • tentBCF π hπ i.1
      map_add' := fun _ _ ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        dsimp only [RingHom.id_apply]
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] }
  have htent_eval : ∀ i j : ℕ, tentBCF π hπ i (σ j) = if j = i then 1 else 0 := fun i j ↦ by
    change max (0 : ℝ) (1 - |π (σ j) - (i : ℝ)|) = if j = i then 1 else 0
    rw [hσ j]; split_ifs with hji
    · subst hji; simp
    · refine max_eq_left ?_
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; ext j
    have heval : (L c) (σ j.1) = 0 := by rw [LinearMap.mem_ker.mp hc]; rfl
    have hsum : (L c) (σ j.1) = c j := by
      change (∑ i : Fin n, c i • tentBCF π hπ i.1) (σ j.1) = c j
      rw [FunLike.coe_sum, Finset.sum_apply]
      simp_rw [smul_apply, smul_eq_mul, htent_eval]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa [hsum] using heval
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle; omega

/-- The complex AM-space `TauCeti.Complexification (ℝ →ᵇ ℝ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_complexification_bcf_real :
    ¬ FiniteDimensional ℂ (TauCeti.Complexification (ℝ →ᵇ ℝ)) :=
  not_finiteDimensional_complexification_bcf_of_retract id continuous_id
    (fun k ↦ (k : ℝ)) (fun _ ↦ rfl)

/-- The complex AM-space `TauCeti.Complexification ((ℝ × Fin 3) →ᵇ ℝ)` is infinite-dimensional
over `ℂ`. -/
theorem not_finiteDimensional_complexification_bcf_fin3 :
    ¬ FiniteDimensional ℂ (TauCeti.Complexification ((ℝ × Fin 3) →ᵇ ℝ)) :=
  not_finiteDimensional_complexification_bcf_of_retract Prod.fst continuous_fst
    (fun k ↦ ((k : ℝ), 0)) (fun _ ↦ rfl)

private def matP : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 3
private def matQ : Fin 3 → Fin 3 → ℝ := fun i j ↦ (if i = j then (1 : ℝ) else 0) - 1 / 3
private def witnessV : Fin 3 → ℝ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 0
private def witnessX : Fin 3 → ℝ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -2
private def matN : Fin 3 → Fin 3 → ℝ := fun i j ↦ witnessV i * witnessX j
private def matKernel (t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦ Real.exp (-t) * matP i j + Real.exp (-(2 * t)) * (matQ i j + t * matN i j)

private theorem matKernel_zero (i j : Fin 3) : matKernel 0 i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [matKernel, matP, matQ, matN]

private theorem matKernel_mul (s t : ℝ) (i j : Fin 3) :
    (∑ k : Fin 3, matKernel s i k * matKernel t k j) = matKernel (s + t) i j := by
  have he1 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(2 * (s + t))) = Real.exp (-(2 * s)) * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Fin.sum_univ_three, matKernel, he1, he2]
  fin_cases i <;> fin_cases j <;> simp [matP, matQ, matN, witnessV, witnessX] <;> ring

private theorem continuous_fiberMatrixFun (M : Fin 3 → Fin 3 → ℝ) (f : (ℝ × Fin 3) →ᵇ ℝ) :
    Continuous (fun p : ℝ × Fin 3 ↦ ∑ j : Fin 3, M p.2 j * f (p.1, j)) := by
  have hterm : ∀ j : Fin 3, Continuous (fun p : ℝ × Fin 3 ↦ M p.2 j * f (p.1, j)) := fun j ↦
    ((continuous_of_discreteTopology (f := fun i : Fin 3 ↦ M i j)).comp continuous_snd).mul
      (f.continuous.comp (continuous_fst.prodMk continuous_const))
  simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private theorem norm_fiberMatrixFun_le (M : Fin 3 → Fin 3 → ℝ)
    (f : (ℝ × Fin 3) →ᵇ ℝ) (p : ℝ × Fin 3) :
    ‖∑ j : Fin 3, M p.2 j * f (p.1, j)‖ ≤ (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖f‖ := by
  have hrow : ∑ j : Fin 3, |M p.2 j| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M i j| :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j))
      (Finset.mem_univ p.2)
  calc ‖∑ j : Fin 3, M p.2 j * f (p.1, j)‖
      ≤ ∑ j : Fin 3, ‖M p.2 j * f (p.1, j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, |M p.2 j| * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (p.1, j)) (abs_nonneg _)
    _ = (∑ j : Fin 3, |M p.2 j|) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hrow (norm_nonneg f)

private def fiberMatrixBCF (M : Fin 3 → Fin 3 → ℝ) (f : (ℝ × Fin 3) →ᵇ ℝ) : (ℝ × Fin 3) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ ∑ j : Fin 3, M p.2 j * f (p.1, j)) (continuous_fiberMatrixFun M f)
    ((∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖f‖) (norm_fiberMatrixFun_le M f)

private def fiberMatrixCLM (M : Fin 3 → Fin 3 → ℝ) :
    ((ℝ × Fin 3) →ᵇ ℝ) →L[ℝ] ((ℝ × Fin 3) →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fiberMatrixBCF M
      map_add' := fun f₁ f₂ ↦ by
        ext p
        change (∑ j : Fin 3, M p.2 j * (f₁ (p.1, j) + f₂ (p.1, j))) =
          (∑ j : Fin 3, M p.2 j * f₁ (p.1, j)) + ∑ j : Fin 3, M p.2 j * f₂ (p.1, j)
        simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        ext p
        change (∑ j : Fin 3, M p.2 j * (r * f (p.1, j))) = r * ∑ j : Fin 3, M p.2 j * f (p.1, j)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    (∑ i : Fin 3, ∑ j : Fin 3, |M i j|)
    fun f ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (continuous_fiberMatrixFun M f)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (norm_nonneg f))
      (norm_fiberMatrixFun_le M f)

private theorem fiberMatrixCLM_apply (M : Fin 3 → Fin 3 → ℝ)
    (f : (ℝ × Fin 3) →ᵇ ℝ) (p : ℝ × Fin 3) :
    fiberMatrixCLM M f p = ∑ j : Fin 3, M p.2 j * f (p.1, j) := by rfl

private theorem norm_fiberMatrixCLM_le (M : Fin 3 → Fin 3 → ℝ) :
    ‖fiberMatrixCLM M‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M i j| :=
  LinearMap.mkContinuous_norm_le _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _

/-- Real-valued $C_0$-semigroup on `(ℝ × Fin 3) →ᵇ ℝ` acting fiberwise by
$S(t) = e^{-t} P + e^{-2t}(Q + t N)$. -/
def amSpaceWitnessRealSemigroup : StronglyContinuousSemigroup ((ℝ × Fin 3) →ᵇ ℝ) where
  toFun t := fiberMatrixCLM (matKernel (t : ℝ))
  map_zero' := by
    ext f p
    simp only [NNReal.coe_zero, fiberMatrixCLM_apply, matKernel_zero, ContinuousLinearMap.id_apply]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro j _ hjp; simp [Ne.symm hjp]
    · intro hp; exact absurd (Finset.mem_univ p.2) hp
  map_add' s t := by
    ext f p
    simp only [NNReal.coe_add, ContinuousLinearMap.comp_apply, fiberMatrixCLM_apply]
    have hmul : (∑ j : Fin 3, matKernel (s : ℝ) p.2 j *
        ∑ k : Fin 3, matKernel (t : ℝ) j k * f (p.1, k)) =
        ∑ k : Fin 3, (∑ j : Fin 3, matKernel (s : ℝ) p.2 j * matKernel (t : ℝ) j k) *
          f (p.1, k) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    rw [hmul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← matKernel_mul]
  continuousAt_zero' f := by
    have hdecomp : (fun t : ℝ≥0 ↦ fiberMatrixCLM (matKernel (t : ℝ)) f) = fun t : ℝ≥0 ↦
        Real.exp (-(t : ℝ)) • fiberMatrixCLM matP f +
          Real.exp (-(2 * (t : ℝ))) • fiberMatrixCLM matQ f +
          ((t : ℝ) * Real.exp (-(2 * (t : ℝ)))) • fiberMatrixCLM matN f := by
      funext t; ext p
      simp only [add_apply, smul_apply, smul_eq_mul, fiberMatrixCLM_apply, matKernel]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdecomp]
    have hc1 : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) :=
      Real.continuous_exp.comp continuous_subtype_val.neg
    have hc2 : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(2 * (t : ℝ)))) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)
    exact (((hc1.smul continuous_const).add (hc2.smul continuous_const)).add
      ((continuous_subtype_val.mul hc2).smul continuous_const)).continuousAt

private theorem amSpaceWitnessRealSemigroup_apply (t : ℝ≥0) :
    amSpaceWitnessRealSemigroup t = fiberMatrixCLM (matKernel (t : ℝ)) := by rfl

/-- Concrete $C_0$-semigroup on the infinite-dimensional complex AM-space
`TauCeti.Complexification ((ℝ × Fin 3) →ᵇ ℝ)` acting fiberwise by
$S(t) = e^{-t} P + e^{-2t}(Q + t N)$, which fails positivity at $t = 1$ yet is individually
eventually positive from $t = 5$ onward with $\omega_0(T) = s(A) = -1$. -/
def amSpaceWitnessSemigroup :
    StronglyContinuousSemigroup (TauCeti.Complexification ((ℝ × Fin 3) →ᵇ ℝ)) :=
  amSpaceWitnessRealSemigroup.complexify

/-- Definitional unfolding of `amSpaceWitnessSemigroup`. -/
theorem amSpaceWitnessSemigroup_def :
    amSpaceWitnessSemigroup = amSpaceWitnessRealSemigroup.complexify := by rfl

/-- `amSpaceWitnessSemigroup` is complex linear. -/
theorem isComplexLinear_amSpaceWitnessSemigroup : amSpaceWitnessSemigroup.IsComplexLinear :=
  amSpaceWitnessRealSemigroup.isComplexLinear_complexify

/-- `amSpaceWitnessSemigroup` is not a positive semigroup: positivity fails at time $t = 1$. -/
theorem not_positive_amSpaceWitnessSemigroup :
    ¬ (∀ (t : ℝ≥0) (z : TauCeti.Complexification ((ℝ × Fin 3) →ᵇ ℝ)),
      0 ≤ z → 0 ≤ amSpaceWitnessSemigroup t z) := by
  intro hall
  let f₂ : (ℝ × Fin 3) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ if p.2 = (2 : Fin 3) then (1 : ℝ) else 0)
    ((continuous_of_discreteTopology
      (f := fun j : Fin 3 ↦ if j = (2 : Fin 3) then (1 : ℝ) else 0)).comp continuous_snd)
    1 (fun _ ↦ by split_ifs <;> norm_num)
  have hf₂_nn : 0 ≤ f₂ := fun p ↦ by
    change 0 ≤ if p.2 = (2 : Fin 3) then (1 : ℝ) else 0; split_ifs <;> norm_num
  have h1 := hall 1 (TauCeti.Complexification.ofReal f₂) (ofReal_nonneg_iff.mpr hf₂_nn)
  have hre_nn : 0 ≤ (amSpaceWitnessSemigroup 1 (TauCeti.Complexification.ofReal f₂)).re
      ((0 : ℝ), (0 : Fin 3)) :=
    (complexification_nonneg_iff.mp h1).1 ((0 : ℝ), (0 : Fin 3))
  have hval : (amSpaceWitnessSemigroup 1 (TauCeti.Complexification.ofReal f₂)).re
      ((0 : ℝ), (0 : Fin 3)) = Real.exp (-1) * (1 / 3) - Real.exp (-2) * (7 / 3) := by
    rw [amSpaceWitnessSemigroup_def, StronglyContinuousSemigroup.complexify_apply_ofReal,
      TauCeti.Complexification.ofReal_re, amSpaceWitnessRealSemigroup_apply, fiberMatrixCLM_apply]
    dsimp only [f₂]
    simp only [NNReal.coe_one, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      Fin.sum_univ_three, matKernel, matP, matQ, matN, witnessV, witnessX, Fin.isValue]
    norm_num; ring
  rw [hval] at hre_nn
  have hmul : 0 ≤ (3 * Real.exp 2) * (Real.exp (-1) * (1 / 3) - Real.exp (-2) * (7 / 3)) :=
    mul_nonneg (by positivity [Real.exp_pos 2]) hre_nn
  have hsimp : (3 * Real.exp 2) * (Real.exp (-1) * (1 / 3) - Real.exp (-2) * (7 / 3)) =
      Real.exp 1 - 7 := by
    have he21 : Real.exp 2 * Real.exp (-1) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he22 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    linear_combination he21 - 7 * he22
  rw [hsimp] at hmul; linarith [Real.exp_one_lt_d9]

/-- `amSpaceWitnessSemigroup` is individually eventually positive (with threshold $t_0 = 5$). -/
theorem isIndividuallyEventuallyPositive_amSpaceWitnessSemigroup :
    IsIndividuallyEventuallyPositive amSpaceWitnessSemigroup := by
  rw [isIndividuallyEventuallyPositive_iff]; intro z hz; refine ⟨5, fun t ht ↦ ?_⟩
  have hz_re : 0 ≤ z.re := (complexification_nonneg_iff.mp hz).1
  rw [eq_ofReal_re_of_nonneg hz, amSpaceWitnessSemigroup_def,
    StronglyContinuousSemigroup.complexify_apply_ofReal, ofReal_nonneg_iff]
  intro ⟨x, hi⟩
  change 0 ≤ amSpaceWitnessRealSemigroup t z.re (x, hi)
  rw [amSpaceWitnessRealSemigroup_apply, fiberMatrixCLM_apply]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hz_re (x, j))
  have ht5 : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsum4 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ (t : ℝ)) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum4
  have hexp_ge : 6 * (t : ℝ) + 1 ≤ Real.exp (t : ℝ) := by nlinarith
  have hfactor : ∀ q n : ℝ, -1 / 3 ≤ q → -2 ≤ n →
      0 ≤ Real.exp (-(t : ℝ)) * (1 / 3) + Real.exp (-(2 * (t : ℝ))) * (q + (t : ℝ) * n) := by
    intro q n hq hn
    have he_split : Real.exp (-(t : ℝ)) = Real.exp (-(2 * (t : ℝ))) * Real.exp (t : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he_split]
    have hprod := mul_nonneg (Real.exp_nonneg (-(2 * (t : ℝ))))
      (by nlinarith : 0 ≤ Real.exp (t : ℝ) * (1 / 3) + (q + (t : ℝ) * n))
    linarith
  fin_cases hi <;> fin_cases j <;>
    exact hfactor _ _ (by norm_num [matQ]) (by norm_num [matN, witnessV, witnessX])

/-- The uniform growth bound of `amSpaceWitnessSemigroup` is `-1`. -/
theorem growthBound_amSpaceWitnessSemigroup :
    amSpaceWitnessSemigroup.growthBound = (-1 : EReal) := by
  have hb_real : amSpaceWitnessRealSemigroup.HasGrowthBound (-1) 27 := by
    refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (by norm_num) fun t ht ↦ ?_
    rw [amSpaceWitnessRealSemigroup.realOperator_def, amSpaceWitnessRealSemigroup_apply,
      Real.coe_toNNReal t ht]
    refine (norm_fiberMatrixCLM_le (matKernel t)).trans ?_
    have hexp_1t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2t_exp : (1 + 2 * t) * Real.exp (-t) ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 + 2 * t ≤ 2 * (1 + t))
        (Real.exp_nonneg (-t))
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (1 + t) ≤ 2 * Real.exp t)
        (Real.exp_nonneg (-t))
      have h3 : 2 * Real.exp t * Real.exp (-t) = 2 := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact h1.trans (h2.trans_eq h3)
    have hentry : ∀ i j : Fin 3, |matKernel t i j| ≤ 3 * Real.exp (-t) := fun i j ↦ by
      have hq : |matQ i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [matQ]
      have hn : |matN i j| ≤ 2 := by
        fin_cases i <;> fin_cases j <;> norm_num [matN, witnessV, witnessX]
      have he2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |matKernel t i j|
          ≤ |Real.exp (-t) * matP i j| + |Real.exp (-(2 * t)) * (matQ i j + t * matN i j)| :=
            abs_add_le _ _
        _ = Real.exp (-t) * (1 / 3) + Real.exp (-(2 * t)) * |matQ i j + t * matN i j| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num [matP]),
              abs_mul, abs_of_pos (Real.exp_pos _)]; rfl
        _ ≤ Real.exp (-t) * (1 / 3) + Real.exp (-(2 * t)) * (1 + 2 * t) := by
            gcongr
            calc |matQ i j + t * matN i j|
                ≤ |matQ i j| + |t * matN i j| := abs_add_le _ _
              _ = |matQ i j| + t * |matN i j| := by rw [abs_mul, abs_of_nonneg ht]
              _ ≤ 1 + t * 2 := add_le_add hq (mul_le_mul_of_nonneg_left hn ht)
              _ = 1 + 2 * t := by ring
        _ = Real.exp (-t) * (1 / 3 + (1 + 2 * t) * Real.exp (-t)) := by rw [he2]; ring
        _ ≤ Real.exp (-t) * (1 / 3 + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ ≤ 3 * Real.exp (-t) := by linarith [Real.exp_nonneg (-t)]
    calc (∑ i : Fin 3, ∑ j : Fin 3, |matKernel t i j|)
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (3 * Real.exp (-t)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = 27 * Real.exp (-1 * t) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [neg_one_mul]; push_cast; ring
  refine le_antisymm
    (by simpa using amSpaceWitnessSemigroup.growthBound_le_of_hasGrowthBound hb_real.complexify) ?_
  rw [amSpaceWitnessSemigroup.growthBound_def]; refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  change ((-1 : ℝ) : EReal) ≤ (ω : EReal); rw [EReal.coe_le_coe_iff]; by_contra! hlt
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  let t : ℝ := (Real.log M + 1) / (-1 - ω)
  have ht_pos : 0 < t := div_pos (by positivity [Real.log_nonneg hb.one_le]) (by linarith)
  let u₁ : (ℝ × Fin 3) →ᵇ ℝ := BoundedContinuousFunction.const (ℝ × Fin 3) (1 : ℝ)
  have hu₁_norm_le : ‖u₁‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp [u₁]
  have hTu₁ : amSpaceWitnessRealSemigroup.realOperator t u₁ ((0 : ℝ), (0 : Fin 3)) =
      Real.exp (-t) := by
    rw [amSpaceWitnessRealSemigroup.realOperator_def, amSpaceWitnessRealSemigroup_apply,
      Real.coe_toNNReal t ht_pos.le, fiberMatrixCLM_apply]; dsimp only [u₁]
    simp only [BoundedContinuousFunction.const_apply, Fin.sum_univ_three, matKernel, matP, matQ,
      matN, witnessV, witnessX, Fin.isValue]; norm_num; ring
  have hexp_le_op : Real.exp (-t) ≤ ‖amSpaceWitnessSemigroup.realOperator t‖ := by
    rw [amSpaceWitnessSemigroup_def, amSpaceWitnessRealSemigroup.norm_complexify_realOperator t]
    calc Real.exp (-t)
        = ‖amSpaceWitnessRealSemigroup.realOperator t u₁ ((0 : ℝ), (0 : Fin 3))‖ := by
          rw [hTu₁, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ ‖amSpaceWitnessRealSemigroup.realOperator t u₁‖ :=
          (amSpaceWitnessRealSemigroup.realOperator t u₁).norm_coe_le_norm _
      _ ≤ ‖amSpaceWitnessRealSemigroup.realOperator t‖ * ‖u₁‖ :=
          (amSpaceWitnessRealSemigroup.realOperator t).le_opNorm u₁
      _ ≤ ‖amSpaceWitnessRealSemigroup.realOperator t‖ * 1 :=
          mul_le_mul_of_nonneg_left hu₁_norm_le (norm_nonneg _)
      _ = ‖amSpaceWitnessRealSemigroup.realOperator t‖ := mul_one _
  have hbound : Real.exp (-t) ≤ M * Real.exp (ω * t) := hexp_le_op.trans (hb.bound t ht_pos.le)
  have hlin : t + ω * t = (ω + 1) * t := by ring
  have hprod : 1 ≤ M * Real.exp ((ω + 1) * t) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg t)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_left_comm (Real.exp t) M (Real.exp (ω * t)), ← Real.exp_add, hlin] at hmul
  have hexp_val : (ω + 1) * t = -(Real.log M + 1) := by
    have hne : -1 - ω ≠ 0 := by linarith
    dsimp [t]; field_simp [hne]; ring
  rw [hexp_val, Real.exp_neg, Real.exp_add, Real.exp_log hM_pos, mul_inv_rev,
    mul_comm (Real.exp 1)⁻¹, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hprod
  linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)]

/-- By the AM-space stability theorem `growthBound_eq_complexSpectralBound_amSpace`, the complex
generator of `amSpaceWitnessSemigroup` has complex spectral bound `-1`. -/
theorem complexSpectralBound_amSpaceWitnessSemigroup :
    TauCeti.Semigroups.complexSpectralBound
      (amSpaceWitnessSemigroup.complexGenerator isComplexLinear_amSpaceWitnessSemigroup) =
      (-1 : EReal) :=
  (growthBound_eq_complexSpectralBound_amSpace amSpaceWitnessSemigroup
    isComplexLinear_amSpaceWitnessSemigroup
    isIndividuallyEventuallyPositive_amSpaceWitnessSemigroup).symm.trans
    growthBound_amSpaceWitnessSemigroup

end AMSpaceWitness

/-! ### Part 3: Kreiss-Bounded Semigroups and the Sublinear Growth Question -/

section KreissQuestion

/-- A complex-linear strongly continuous semigroup $T$ on a complex normed space $E$ is
*Kreiss-bounded* if the open right half-plane $\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ lies in
the resolvent set of its complex generator $A$ and there exists $C \ge 0$ such that
$\Vert R(z, A) \Vert \le C / \mathrm{Re}\,z$ for all $\mathrm{Re}\,z > 0$. -/
def IsKreissBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear) : Prop :=
  (∀ z : ℂ, 0 < z.re → z ∈ LinearPMap.resolventSet (T.complexGenerator hT)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re →
      ‖LinearPMap.resolvent (T.complexGenerator hT) z‖ ≤ C / z.re

/-- Definitional unfolding of `IsKreissBounded`. -/
theorem isKreissBounded_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear) :
    IsKreissBounded T hT =
      ((∀ z : ℂ, 0 < z.re → z ∈ LinearPMap.resolventSet (T.complexGenerator hT)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re →
          ‖LinearPMap.resolvent (T.complexGenerator hT) z‖ ≤ C / z.re) := by rfl

/-- Logical characterization of `IsKreissBounded`. -/
@[simp, grind =]
theorem isKreissBounded_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear) :
    IsKreissBounded T hT ↔
      (∀ z : ℂ, 0 < z.re → z ∈ LinearPMap.resolventSet (T.complexGenerator hT)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re →
          ‖LinearPMap.resolvent (T.complexGenerator hT) z‖ ≤ C / z.re := by rfl

/-- Every uniformly bounded complex-linear $C_0$-semigroup (`T.HasGrowthBound 0 M`) on a complex
Banach space is Kreiss-bounded with constant $M$. -/
theorem isKreissBounded_of_hasGrowthBound_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : StronglyContinuousSemigroup E} (hT : T.IsComplexLinear)
    {M : ℝ} (hb : T.HasGrowthBound 0 M) :
    IsKreissBounded T hT := by
  rw [isKreissBounded_iff]
  refine ⟨fun z hz ↦ T.mem_resolventSet_complexGenerator hT hb hz,
    M, zero_le_one.trans hb.one_le, fun z hz ↦ ?_⟩
  simpa only [sub_zero] using T.norm_resolvent_complexGenerator_le hT hb hz

/-- Every uniformly bounded complex-linear $C_0$-semigroup (`T.HasGrowthBound 0 M`) on a complex
Banach space is Kreiss-bounded and satisfies $\Vert T_t \Vert = O(t^{1 - \varepsilon})$ as
$t \to \infty$ for every $\varepsilon \in (0, 1)$. -/
theorem isKreissBounded_and_isBigO_rpow_of_hasGrowthBound_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : StronglyContinuousSemigroup E} (hT : T.IsComplexLinear)
    {M : ℝ} (hb : T.HasGrowthBound 0 M) :
    IsKreissBounded T hT ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Asymptotics.IsBigO Filter.atTop
          (fun t : ℝ ↦ ‖T.realOperator t‖) (fun t : ℝ ↦ t ^ (1 - ε)) := by
  refine ⟨isKreissBounded_of_hasGrowthBound_zero hT hb, fun ε hε ↦ ?_⟩
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hexp_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_nn : 0 ≤ t := zero_le_one.trans ht
  have hT_le : ‖T.realOperator t‖ ≤ M := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t ht_nn
  have hrpow_ge : 1 ≤ t ^ (1 - ε) := Real.one_le_rpow ht hexp_nn
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (zero_le_one.trans hrpow_ge)]
  exact hT_le.trans ((mul_one M).symm.trans_le (mul_le_mul_of_nonneg_left hrpow_ge hM_nn))

/-- Every uniformly exponentially stable complex-linear $C_0$-semigroup (`T.growthBound < 0`) on a
complex Banach space is Kreiss-bounded and satisfies $\Vert T_t \Vert = O(t^{1 - \varepsilon})$ as
$t \to \infty$ for every $\varepsilon \in (0, 1)$. -/
theorem isKreissBounded_and_isBigO_rpow_of_growthBound_lt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : StronglyContinuousSemigroup E} (hT : T.IsComplexLinear)
    (hlt : T.growthBound < 0) :
    IsKreissBounded T hT ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Asymptotics.IsBigO Filter.atTop
          (fun t : ℝ ↦ ‖T.realOperator t‖) (fun t : ℝ ↦ t ^ (1 - ε)) := by
  have hlt0 : T.growthBound < ((0 : ℝ) : EReal) := by rwa [EReal.coe_zero]
  obtain ⟨M, hb⟩ := T.exists_hasGrowthBound_of_growthBound_lt hlt0
  exact isKreissBounded_and_isBigO_rpow_of_hasGrowthBound_zero hT hb

open scoped ComplexOrder in
/-- Open question on polynomial growth gaps below linear growth for Kreiss-bounded individually
eventually positive $C_0$-semigroups on reflexive complex $L^p$-spaces ($1 < p < \infty$): whether
every Kreiss-bounded, individually eventually positive complex-linear $C_0$-semigroup
$(T_t)_{t \ge 0}$ on $L^p(\Omega, \mu)$ admits $\varepsilon \in (0, 1)$ such that
$\Vert T_t \Vert = O(t^{1 - \varepsilon})$ as $t \to \infty$.

Literature: Loris Arnold, *Stability of Individually Eventually Positive Semigroups on
$L^p$-Spaces*, `arXiv:2608.15038` (see also L. Arnold and C. Coine, *Growth rate of eventually
positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ. 23, 7,
2023; L. Arnold, *Polynomial gaps below linear growth for Kreiss bounded semigroups and operators*,
`arXiv:2608.13397`, 2026). -/
def KreissSublinearGrowthQuestion : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p ≠ ⊤ →
    ∀ (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear),
      IsKreissBounded T hT → IsIndividuallyEventuallyPositive T →
      ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
        Asymptotics.IsBigO Filter.atTop
          (fun t : ℝ ↦ ‖T.realOperator t‖) (fun t : ℝ ↦ t ^ (1 - ε))

open scoped ComplexOrder in
/-- Definitional unfolding of `KreissSublinearGrowthQuestion`. -/
theorem kreissSublinearGrowthQuestion_def :
    KreissSublinearGrowthQuestion.{u} =
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)],
        1 < p → p ≠ ⊤ →
        ∀ (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear),
          IsKreissBounded T hT → IsIndividuallyEventuallyPositive T →
          ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
            Asymptotics.IsBigO Filter.atTop
              (fun t : ℝ ↦ ‖T.realOperator t‖) (fun t : ℝ ↦ t ^ (1 - ε))) := by rfl

open scoped ComplexOrder in
/-- Logical characterization of `KreissSublinearGrowthQuestion`. -/
@[simp, grind =]
theorem kreissSublinearGrowthQuestion_iff :
    KreissSublinearGrowthQuestion.{u} ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)],
        1 < p → p ≠ ⊤ →
        ∀ (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear),
          IsKreissBounded T hT → IsIndividuallyEventuallyPositive T →
          ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
            Asymptotics.IsBigO Filter.atTop
              (fun t : ℝ ↦ ‖T.realOperator t‖) (fun t : ℝ ↦ t ^ (1 - ε)) := by rfl

end KreissQuestion

end Papers.arxiv_2608_15038

end
