module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex-Analysis Preliminaries, Positive Semidefinite Calculus, and Subdifferential Chain Rules

This module develops under standard Lean axioms the convex-analytic vocabulary, positive
semidefinite operator and matrix calculus, Fenchel conjugate transformation formulas, and
finite-dimensional subdifferential composition identities underlying the analysis of mirror flows
with convex quadratic losses.

All definitions and theorems are formulated first over a general real inner product space `E` (and
finite-dimensional real inner product spaces `E`, `F`), allowing direct instantiation on Euclidean
spaces `EuclideanSpace ℝ (Fin d)`, product spaces, and symmetric matrix spaces, followed by
explicit specializations to `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`.

## Main declarations

* `Papers.arxiv_2606_23198.IsGammaZero`, `Papers.arxiv_2606_23198.effDom`,
  `Papers.arxiv_2606_23198.fenchelConj`, `Papers.arxiv_2606_23198.subdiff`,
  `Papers.arxiv_2606_23198.subdiffDom`, `Papers.arxiv_2606_23198.indicatorFun`,
  `Papers.arxiv_2606_23198.supportFun`, `Papers.arxiv_2606_23198.argminSet`: extended-real
  convex-analysis primitives, biconjugacy, subgradient reciprocity, gradient singleton
  characterization, indicator/support conjugacy, and positive real scaling.
* `Papers.arxiv_2606_23198.IsGammaZero.locally_bddBelow`,
  `Papers.arxiv_2606_23198.IsGammaZero.continuousOn_toReal_intrinsicInterior`,
  `Papers.arxiv_2606_23198.intrinsicInterior_effDom_subset_subdiffDom`,
  `Papers.arxiv_2606_23198.intrinsicInterior_add`,
  `Papers.arxiv_2606_23198.intrinsicInterior_submodule`,
  `Papers.arxiv_2606_23198.intrinsicInterior_vadd`,
  `Papers.arxiv_2606_23198.intrinsicInterior_singleton_add`: affine minorization, continuity on
  the relative interior, nonemptiness of the subdifferential on the relative interior of the
  effective domain, and relative interior calculus in finite dimension.
* `Papers.arxiv_2606_23198.IsSymmPSD`, `Papers.arxiv_2606_23198.psdPinverse`,
  `Papers.arxiv_2606_23198.psdSqrt`, `Papers.arxiv_2606_23198.psdPinverseSqrt`,
  `Papers.arxiv_2606_23198.isSymmPSD_toEuclideanLin`,
  `Papers.arxiv_2606_23198.psdPinverse_toEuclideanLin`,
  `Papers.arxiv_2606_23198.psdSqrt_toEuclideanLin`: spectral square root and Moore–Penrose
  pseudoinverse calculus for symmetric positive semidefinite operators and real matrices.
* `Papers.arxiv_2606_23198.translateFun`, `Papers.arxiv_2606_23198.fenchelConj_translateFun`,
  `Papers.arxiv_2606_23198.isGammaZero_comp_linear`,
  `Papers.arxiv_2606_23198.fenchelConj_comp_linear`,
  `Papers.arxiv_2606_23198.fenchelConj_comp_linear_attained`: Fenchel conjugates of translations
  and linear precompositions under relative-interior qualification, with attainment on the
  effective domain.
* `Papers.arxiv_2606_23198.subdiff_translate_comp_linear`,
  `Papers.arxiv_2606_23198.mirrorReducedPotential`,
  `Papers.arxiv_2606_23198.isGammaZero_fenchelConj_psdSqrt_sub_inner`,
  `Papers.arxiv_2606_23198.subdiff_fenchelConj_psdSqrt_sub_inner`,
  `Papers.arxiv_2606_23198.subdiff_fenchelConj_sqrt_sub_inner_matrix`: affine-composition
  subdifferential rule and subdifferential formula for the reduced mirror-flow potential.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{sec:notations}` (Section 2, lines 76–105): `IsGammaZero`, `effDom`, `fenchelConj`,
  `subdiff`, `subdiffDom`, `indicatorFun`, `supportFun`, `argminSet`, `IsSymmPSD`, `psdPinverse`,
  `psdSqrt`, `psdPinverseSqrt`, and their structural properties.
* `\label{lem:subdiff}` (Section 5.1, Lemma 5.1, lines 602–616): `mirrorReducedPotential`,
  `isGammaZero_fenchelConj_psdSqrt_sub_inner`, `subdiff_fenchelConj_psdSqrt_sub_inner`, and
  `subdiff_fenchelConj_sqrt_sub_inner_matrix`.
* `\label{prop:translation-conjugate}` (Appendix A, Proposition A.1, lines 891–894):
  `translateFun`, `fenchelConj_translateFun`, and `fenchelConj_translateFun_euclidean`.
* `\label{prop:conjugate_composition}` (Appendix A, Proposition A.2, lines 896–903):
  `isGammaZero_comp_linear`, `fenchelConj_comp_linear`, `fenchelConj_comp_linear_attained`,
  `fenchelConj_comp_toEuclideanLin`, and `fenchelConj_comp_toEuclideanLin_attained`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped Gradient InnerProductSpace MatrixOrder Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Private `EReal` arithmetic and semicontinuity helpers -/

section ERealHelpers

private def erealMulPosOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun z := (c : EReal) * z
  invFun z := ((c⁻¹ : ℝ) : EReal) * z
  left_inv z := by
    dsimp only; induction z with
    | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
    | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
  right_inv z := by
    dsimp only; induction z with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.2 hc), EReal.coe_mul_bot_of_pos hc]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.2 hc), EReal.coe_mul_top_of_pos hc]
  map_rel_iff' {a b} := EReal.coe_mul_le_coe_mul_iff hc a b

@[simp] private lemma erealMulPosOrderIso_apply {c : ℝ} (hc : 0 < c) (z : EReal) :
    erealMulPosOrderIso hc z = (c : EReal) * z := rfl
@[simp] private lemma erealMulPosOrderIso_symm_apply {c : ℝ} (hc : 0 < c) (z : EReal) :
    (erealMulPosOrderIso hc).symm z = ((c⁻¹ : ℝ) : EReal) * z := rfl

private lemma coe_mul_eq_top_iff_of_pos {c : ℝ} (hc : 0 < c) {z : EReal} :
    (c : EReal) * z = ⊤ ↔ z = ⊤ := by
  induction z <;> simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
private lemma coe_mul_eq_bot_iff_of_pos {c : ℝ} (hc : 0 < c) {z : EReal} :
    (c : EReal) * z = ⊥ ↔ z = ⊥ := by
  induction z <;> simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]

private lemma coe_mul_coe_sub_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) (z : EReal) :
    (c : EReal) * ((r : EReal) - z) = ((c * r : ℝ) : EReal) - (c : EReal) * z := by
  induction z with
  | bot => rw [EReal.coe_sub_bot, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc,
      EReal.coe_sub_bot]
  | coe s => simp only [← EReal.coe_sub, ← EReal.coe_mul, mul_sub]
  | top => rw [EReal.sub_top, EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc,
      EReal.sub_top]

private lemma coe_add_sub_ereal (a b : ℝ) (z : EReal) :
    ((a + b : ℝ) : EReal) - z = ((a : EReal) - z) + (b : EReal) := by
  induction z with | bot => simp | coe s => (norm_cast; ring) | top => simp
private lemma sub_coe_eq_top_iff {z : EReal} {r : ℝ} : z - (r : EReal) = ⊤ ↔ z = ⊤ := by
  induction z <;> simp [← EReal.coe_sub]
private lemma sub_coe_eq_bot_iff {z : EReal} {r : ℝ} : z - (r : EReal) = ⊥ ↔ z = ⊥ := by
  induction z <;> simp [← EReal.coe_sub]
private lemma sub_coe_le_coe_iff {z : EReal} {a b : ℝ} :
    z - (a : EReal) ≤ (b : EReal) ↔ z ≤ ((b + a : ℝ) : EReal) := by
  induction z with | bot => simp | coe s => (norm_cast; exact sub_le_iff_le_add) | top => simp
private lemma coe_le_sub_coe_iff {a b : ℝ} {z : EReal} :
    (a : EReal) ≤ z - (b : EReal) ↔ ((a + b : ℝ) : EReal) ≤ z := by
  induction z with | bot => simp | coe s => (norm_cast; exact le_sub_iff_add_le) | top => simp

private lemma lowerSemicontinuous_sub_coe {X : Type*} [TopologicalSpace X] {ψ : X → EReal}
    (hψ : LowerSemicontinuous ψ) {g : X → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ ψ x - (g x : EReal)) := by
  intro x y hy
  obtain ⟨r, hyr, hrx⟩ := EReal.exists_between_coe_real hy
  dsimp only at hrx
  have hlt : ((r + g x : ℝ) : EReal) < ψ x := by
    induction hψx : ψ x with
    | bot => rw [hψx] at hrx; simp at hrx
    | coe s => rw [hψx] at hrx; norm_cast at hrx ⊢; linarith
    | top => exact EReal.coe_lt_top _
  obtain ⟨s, hrs, hsx⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff] at hrs
  filter_upwards [hψ x s hsx, hg.continuousAt.eventually (gt_mem_nhds (by linarith : g x < s - r))]
    with x' hψ' hg'
  exact hyr.trans_le (coe_le_sub_coe_iff.2 ((EReal.coe_le_coe_iff.2 (by linarith)).trans hψ'.le))

end ERealHelpers

/-! ### Convex-analysis vocabulary and foundational properties -/

section ConvexVocabulary

variable {E : Type*}

/-- The effective domain `dom f = {x | f x ≠ ⊤}` of an extended-real function `f : E → EReal`. -/
def effDom (f : E → EReal) : Set E := {x : E | f x ≠ ⊤}
/-- Defining set-comprehension of `effDom`. -/
theorem effDom_def (f : E → EReal) : effDom f = {x : E | f x ≠ ⊤} := (rfl)
/-- Pointwise membership characterization of `effDom`. -/
@[simp, grind =] theorem mem_effDom_iff {f : E → EReal} {x : E} : x ∈ effDom f ↔ f x ≠ ⊤ :=
  (Iff.rfl)
/-- Scaling by a positive real `c > 0` leaves the effective domain unchanged. -/
@[simp] theorem effDom_coe_mul {c : ℝ} (hc : 0 < c) (f : E → EReal) :
    effDom (fun x ↦ (c : EReal) * f x) = effDom f := by
  ext x; simp [coe_mul_eq_top_iff_of_pos hc]

/-- The extended-real indicator function `ι_C : E → EReal` (`0` on `C` and `⊤` outside `C`). -/
noncomputable def indicatorFun (C : Set E) : E → EReal := TauCeti.erealIndicator C
/-- Defining identification of `indicatorFun` with `TauCeti.erealIndicator`. -/
theorem indicatorFun_def (C : Set E) : indicatorFun C = TauCeti.erealIndicator C := (rfl)
/-- On `C`, `indicatorFun C` evaluates to `0`. -/
@[simp, grind =] theorem indicatorFun_of_mem {C : Set E} {x : E} (hx : x ∈ C) :
    indicatorFun C x = 0 := TauCeti.erealIndicator_of_mem hx
/-- Outside `C`, `indicatorFun C` evaluates to `⊤`. -/
@[simp, grind =] theorem indicatorFun_of_notMem {C : Set E} {x : E} (hx : x ∉ C) :
    indicatorFun C x = ⊤ := TauCeti.erealIndicator_of_notMem hx
/-- The effective domain of `indicatorFun C` is `C`. -/
@[simp] theorem effDom_indicatorFun (C : Set E) : effDom (indicatorFun C) = C := by
  ext x; by_cases hx : x ∈ C <;> simp [hx]

/-- The set `Argmin_{x ∈ C} f(x)` of minimizers of `f : E → ℝ` over `C`. -/
def argminSet (C : Set E) (f : E → ℝ) : Set E := {x ∈ C | ∀ y ∈ C, f x ≤ f y}
/-- Defining set-comprehension of `argminSet`. -/
theorem argminSet_def (C : Set E) (f : E → ℝ) :
    argminSet C f = {x ∈ C | ∀ y ∈ C, f x ≤ f y} := (rfl)
/-- Pointwise membership characterization of `argminSet`. -/
@[simp, grind =] theorem mem_argminSet_iff {C : Set E} {f : E → ℝ} {x : E} :
    x ∈ argminSet C f ↔ x ∈ C ∧ ∀ y ∈ C, f x ≤ f y := (Iff.rfl)
/-- Equivalence between membership in `argminSet C f` and `x ∈ C ∧ IsMinOn f C x`. -/
theorem mem_argminSet_iff_isMinOn {C : Set E} {f : E → ℝ} {x : E} :
    x ∈ argminSet C f ↔ x ∈ C ∧ IsMinOn f C x := by rw [mem_argminSet_iff, isMinOn_iff]

end ConvexVocabulary

section InnerProductConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate `f ∈ Γ₀(E)` asserting that `f : E → EReal` is proper (`∀ x, f x ≠ ⊥` and
`∃ x₀, f x₀ ≠ ⊤`), has convex real epigraph `{(x, r) | f x ≤ r}`, and is lower semicontinuous. -/
def IsGammaZero (f : E → EReal) : Prop :=
  TauCeti.IsProper f ∧ Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f
/-- Defining conjunction of `IsGammaZero`. -/
theorem isGammaZero_def (f : E → EReal) :
    IsGammaZero f ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f := (Iff.rfl)
/-- Simp characterization of `IsGammaZero`. -/
@[simp, grind =] theorem isGammaZero_iff {f : E → EReal} :
    IsGammaZero f ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f := (Iff.rfl)
/-- A functional in `Γ₀(E)` is proper. -/
theorem IsGammaZero.isProper {f : E → EReal} (hf : IsGammaZero f) : TauCeti.IsProper f :=
  (isGammaZero_iff.1 hf).1
/-- A functional in `Γ₀(E)` has convex real epigraph. -/
theorem IsGammaZero.convex_epigraph {f : E → EReal} (hf : IsGammaZero f) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := (isGammaZero_iff.1 hf).2.1
/-- A functional in `Γ₀(E)` is lower semicontinuous. -/
theorem IsGammaZero.lowerSemicontinuous {f : E → EReal} (hf : IsGammaZero f) :
    LowerSemicontinuous f := (isGammaZero_iff.1 hf).2.2
/-- A functional in `Γ₀(E)` never takes the value `⊥`. -/
theorem IsGammaZero.ne_bot {f : E → EReal} (hf : IsGammaZero f) (x : E) : f x ≠ ⊥ :=
  hf.isProper.ne_bot x
/-- A functional in `Γ₀(E)` has nonempty effective domain. -/
theorem IsGammaZero.effDom_nonempty {f : E → EReal} (hf : IsGammaZero f) :
    (effDom f).Nonempty := hf.isProper.exists_ne_top
/-- A functional in `Γ₀(E)` has convex effective domain. -/
theorem IsGammaZero.convex_effDom {f : E → EReal} (hf : IsGammaZero f) :
    Convex ℝ (effDom f) := TauCeti.convex_setOf_ne_top hf.convex_epigraph
/-- On its effective domain, the real representative `x ↦ (f x).toReal` of `f ∈ Γ₀(E)` is convex. -/
theorem IsGammaZero.convexOn_toReal {f : E → EReal} (hf : IsGammaZero f) :
    ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) :=
  TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot

/-- The Fenchel conjugate `f^*(w) = sup_{x ∈ E} (⟪w, x⟫_ℝ - f(x))` on `E`. -/
noncomputable def fenchelConj (f : E → EReal) : E → EReal := TauCeti.fenchelConjugate (innerₗ E) f
/-- Defining identification of `fenchelConj` with `TauCeti.fenchelConjugate (innerₗ E)`. -/
theorem fenchelConj_def (f : E → EReal) :
    fenchelConj f = TauCeti.fenchelConjugate (innerₗ E) f := (rfl)
/-- Pointwise supremum formula `fenchelConj f w = ⨆ x, (⟪w, x⟫_ℝ - f x)`. -/
theorem fenchelConj_apply (f : E → EReal) (w : E) :
    fenchelConj f w = ⨆ x : E, ((⟪w, x⟫_ℝ : EReal) - f x) := by
  rw [fenchelConj_def, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun x ↦ by rw [innerₗ_apply_apply, real_inner_comm]
/-- Fenchel–Young inequality in difference form: `⟪w, x⟫_ℝ - f x ≤ fenchelConj f w`. -/
theorem sub_le_fenchelConj (f : E → EReal) (x w : E) :
    (⟪w, x⟫_ℝ : EReal) - f x ≤ fenchelConj f w := by
  simpa only [fenchelConj_def, innerₗ_apply_apply, real_inner_comm x w] using
    TauCeti.sub_le_fenchelConjugate (innerₗ E) f x w
/-- Fenchel–Young inequality in additive form: `⟪w, x⟫_ℝ ≤ f x + fenchelConj f w`. -/
theorem le_add_fenchelConj {f : E → EReal} {x w : E} (hx : f x ≠ ⊥)
    (hw : fenchelConj f w ≠ ⊥) : (⟪w, x⟫_ℝ : EReal) ≤ f x + fenchelConj f w := by
  simpa only [fenchelConj_def, innerₗ_apply_apply, real_inner_comm x w] using
    TauCeti.le_add_fenchelConjugate (innerₗ E) hx hw
/-- For `f ∈ Γ₀(E)`, `fenchelConj f` never takes the value `⊥`. -/
theorem IsGammaZero.fenchelConj_ne_bot {f : E → EReal} (hf : IsGammaZero f) (w : E) :
    fenchelConj f w ≠ ⊥ := hf.isProper.fenchelConjugate_ne_bot (innerₗ E) w

/-- The convex subdifferential `∂f(x)` of `f : E → EReal` at `x : E` for the inner product. -/
def subdiff (f : E → EReal) (x : E) : Set E := TauCeti.subdifferential (innerₗ E) f x
/-- Defining identification of `subdiff` with `TauCeti.subdifferential (innerₗ E)`. -/
theorem subdiff_def (f : E → EReal) (x : E) :
    subdiff f x = TauCeti.subdifferential (innerₗ E) f x := (rfl)
/-- Pointwise subgradient characterization: `z ∈ subdiff f x` iff `f x` is finite and
`f x + ⟪z, y - x⟫_ℝ ≤ f y` for all `y : E`. -/
@[simp, grind =] theorem mem_subdiff_iff {f : E → EReal} {x z : E} :
    z ∈ subdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y : E, f x + (⟪z, y - x⟫_ℝ : EReal) ≤ f y := by
  rw [subdiff_def, TauCeti.mem_subdifferential_iff]
  simp only [innerₗ_apply_apply, real_inner_comm _ z]
/-- Fenchel–Young equality characterization of `subdiff`. -/
theorem mem_subdiff_iff_add_fenchelConj_eq {f : E → EReal} {x z : E} :
    z ∈ subdiff f x ↔ f x + fenchelConj f z = (⟪z, x⟫_ℝ : EReal) := by
  rw [subdiff_def, fenchelConj_def, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    innerₗ_apply_apply, real_inner_comm]
/-- For every `f : E → EReal` and `x : E`, `subdiff f x` is convex. -/
theorem convex_subdiff (f : E → EReal) (x : E) : Convex ℝ (subdiff f x) :=
  TauCeti.convex_subdifferential (innerₗ E) f x
/-- For every `f : E → EReal` and `x : E`, `subdiff f x` is closed. -/
theorem isClosed_subdiff (f : E → EReal) (x : E) : IsClosed (subdiff f x) :=
  TauCeti.isClosed_subdifferential (innerₗ E)
    (fun u ↦ (continuous_const.inner continuous_id).congr fun v ↦ (innerₗ_apply_apply u v).symm)
    f x
/-- Monotonicity of `subdiff`: for `z₁ ∈ subdiff f x₁` and `z₂ ∈ subdiff f x₂`,
`0 ≤ ⟪z₂ - z₁, x₂ - x₁⟫_ℝ`. -/
theorem subdiff_monotone {f : E → EReal} {x₁ x₂ z₁ z₂ : E}
    (h₁ : z₁ ∈ subdiff f x₁) (h₂ : z₂ ∈ subdiff f x₂) : 0 ≤ ⟪z₂ - z₁, x₂ - x₁⟫_ℝ := by
  have h := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) h₁ h₂
  simp only [innerₗ_apply_apply] at h
  have hc₁ : ⟪z₁, x₂ - x₁⟫_ℝ = ⟪x₂ - x₁, z₁⟫_ℝ := real_inner_comm _ _
  have hc₂ : ⟪z₂, x₂ - x₁⟫_ℝ = ⟪x₂ - x₁, z₂⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left, hc₁, hc₂]; linarith

/-- The domain `dom ∂f = {x | (subdiff f x).Nonempty}` of the subdifferential of `f`. -/
def subdiffDom (f : E → EReal) : Set E := {x : E | (subdiff f x).Nonempty}
/-- Defining set-comprehension of `subdiffDom`. -/
theorem subdiffDom_def (f : E → EReal) : subdiffDom f = {x : E | (subdiff f x).Nonempty} := (rfl)
/-- Pointwise membership characterization of `subdiffDom`. -/
@[simp, grind =] theorem mem_subdiffDom_iff {f : E → EReal} {x : E} :
    x ∈ subdiffDom f ↔ (subdiff f x).Nonempty := (Iff.rfl)
/-- Every point at which `f` admits a subgradient belongs to `effDom f`. -/
theorem subdiffDom_subset_effDom (f : E → EReal) : subdiffDom f ⊆ effDom f := by
  rintro x ⟨z, hz⟩; exact (mem_subdiff_iff.1 hz).2.1

/-- The support function `σ_C = fenchelConj (indicatorFun C)` of `C ⊆ E`. -/
noncomputable def supportFun (C : Set E) : E → EReal := fenchelConj (indicatorFun C)
/-- Defining formula `supportFun C = fenchelConj (indicatorFun C)`. -/
theorem supportFun_def (C : Set E) : supportFun C = fenchelConj (indicatorFun C) := (rfl)
/-- The Fenchel conjugate of `indicatorFun C` is `supportFun C`. -/
@[simp] theorem fenchelConj_indicatorFun (C : Set E) :
    fenchelConj (indicatorFun C) = supportFun C := (rfl)
/-- Explicit supremum representation `supportFun C w = ⨆ x ∈ C, (⟪w, x⟫_ℝ : EReal)`. -/
theorem supportFun_apply (C : Set E) (w : E) :
    supportFun C w = ⨆ x ∈ C, (⟪w, x⟫_ℝ : EReal) := by
  rw [supportFun_def, fenchelConj_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · by_cases hx : x ∈ C
    · simpa only [indicatorFun_of_mem hx, sub_zero] using le_biSup (fun y ↦ (⟪w, y⟫_ℝ : EReal)) hx
    · simp [hx]
  · simpa only [indicatorFun_of_mem hx, sub_zero] using
      le_iSup (fun y ↦ (⟪w, y⟫_ℝ : EReal) - indicatorFun C y) x

/-- For a nonempty closed convex set `C ⊆ E`, `indicatorFun C` belongs to `Γ₀(E)`. -/
theorem isGammaZero_indicatorFun {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) : IsGammaZero (indicatorFun C) :=
  isGammaZero_iff.2 ⟨TauCeti.isProper_erealIndicator_iff.2 hC_ne,
    TauCeti.convex_epigraph_erealIndicator_iff.2 hC_conv,
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hC_closed⟩

/-- Positive scalar multiplication preserves `Γ₀(E)`. -/
theorem isGammaZero_coe_mul {c : ℝ} (hc : 0 < c) {f : E → EReal} (hf : IsGammaZero f) :
    IsGammaZero (fun x ↦ (c : EReal) * f x) := by
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2
    ⟨fun x ↦ (coe_mul_eq_bot_iff_of_pos hc).not.2 (hf.ne_bot x), ?_⟩,
    (TauCeti.convex_epigraph_coe_mul_iff hc f).2 hf.convex_epigraph, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hf.effDom_nonempty; exact ⟨x₀, (coe_mul_eq_top_iff_of_pos hc).not.2 hx₀⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    have hpre : (fun x ↦ (c : EReal) * f x) ⁻¹' Iic y = f ⁻¹' Iic (((c⁻¹ : ℝ) : EReal) * y) := by
      ext x; simp only [mem_preimage, mem_Iic, ← erealMulPosOrderIso_apply hc,
        ← erealMulPosOrderIso_symm_apply hc, OrderIso.le_symm_apply]
    rw [hpre]; exact lowerSemicontinuous_iff_isClosed_preimage.1 hf.lowerSemicontinuous _

/-- Positive scalar homogeneity of `subdiff`: `subdiff (c * f) x = c • subdiff f x` for `0 < c`. -/
theorem subdiff_coe_mul {c : ℝ} (hc : 0 < c) (f : E → EReal) (x : E) :
    subdiff (fun y ↦ (c : EReal) * f y) x = c • subdiff f x := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_subdiff_iff, mem_subdiff_iff,
    ne_eq, coe_mul_eq_bot_iff_of_pos hc, ne_eq, coe_mul_eq_top_iff_of_pos hc]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ forall_congr' fun y ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [hr, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, real_inner_smul_left]
  have hlin : c * r + ⟪w, y - x⟫_ℝ = c * (r + c⁻¹ * ⟪w, y - x⟫_ℝ) := by
    rw [mul_add, mul_inv_cancel_left₀ hc.ne']
  rw [hlin, EReal.coe_mul, EReal.coe_mul_le_coe_mul_iff hc]

/-- Positive scalar scaling rule for `fenchelConj`:
`fenchelConj (c * f) w = c * fenchelConj f (c⁻¹ • w)` for `0 < c`. -/
theorem fenchelConj_coe_mul {c : ℝ} (hc : 0 < c) (f : E → EReal) (w : E) :
    fenchelConj (fun x ↦ (c : EReal) * f x) w = (c : EReal) * fenchelConj f (c⁻¹ • w) := by
  rw [fenchelConj_apply, fenchelConj_apply, ← erealMulPosOrderIso_apply hc,
    (erealMulPosOrderIso hc).map_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [erealMulPosOrderIso_apply hc, coe_mul_coe_sub_of_pos hc, real_inner_smul_left,
    mul_inv_cancel_left₀ hc.ne']

/-- Every functional `f ∈ Γ₀(E)` admits a global continuous affine minorant on `E`. -/
theorem IsGammaZero.exists_affine_minorant {f : E → EReal} (hf : IsGammaZero f) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ y : E, ((ℓ y + c : ℝ) : EReal) ≤ f y := by
  obtain ⟨x₀, hx₀⟩ := hf.effDom_nonempty
  have ht : (((f x₀).toReal - 1 : ℝ) : EReal) < f x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hf.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ :=
    TauCeti.exists_affine_le_of_lt hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot ht
  exact ⟨ℓ, c, hle⟩

/-- Every functional `f ∈ Γ₀(E)` is locally bounded below by a finite real constant around `x`. -/
theorem IsGammaZero.locally_bddBelow {f : E → EReal} (hf : IsGammaZero f) (x : E) :
    ∃ m : ℝ, ∀ᶠ y in 𝓝 x, (m : EReal) ≤ f y := by
  obtain ⟨ℓ, c, hle⟩ := hf.exists_affine_minorant
  refine ⟨ℓ x + c - ‖ℓ‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hle y)
  have hdist : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le
  have hnorm : |ℓ y - ℓ x| ≤ ‖ℓ‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (ℓ.le_opNorm (y - x)).trans (mul_le_of_le_one_right (norm_nonneg ℓ) hdist)
  linarith [(abs_le.1 hnorm).1]

section CompleteSpace

variable [CompleteSpace E]

/-- Fenchel conjugacy preserves `Γ₀(E)` on any complete real inner product space. -/
theorem IsGammaZero.fenchelConj {f : E → EReal} (hf : IsGammaZero f) :
    IsGammaZero (Papers.arxiv_2606_23198.fenchelConj f) :=
  isGammaZero_iff.2
    ⟨TauCeti.isProper_fenchelConjugate_innerₗ hf.isProper hf.convex_epigraph hf.lowerSemicontinuous,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) f,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f⟩

/-- Fenchel–Moreau biconjugacy `(f^*)^* = f` on a complete real inner product space. -/
theorem IsGammaZero.fenchelConj_fenchelConj {f : E → EReal} (hf : IsGammaZero f) :
    Papers.arxiv_2606_23198.fenchelConj (Papers.arxiv_2606_23198.fenchelConj f) = f :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot

/-- Subgradient reciprocity on `Γ₀(E)`: `w ∈ subdiff f x ↔ x ∈ subdiff (fenchelConj f) w`. -/
theorem IsGammaZero.mem_subdiff_iff_mem_subdiff_fenchelConj {f : E → EReal} (hf : IsGammaZero f)
    {x w : E} : w ∈ subdiff f x ↔ x ∈ subdiff (Papers.arxiv_2606_23198.fenchelConj f) w := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ E).flip
      (TauCeti.fenchelConjugate (innerₗ E) f) x = f x := by
    rw [flip_innerₗ]; exact congrFun hf.fenchelConj_fenchelConj x
  simpa only [subdiff_def, fenchelConj_def, flip_innerₗ] using
    (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) hbiconj).symm

/-- Singleton subdifferential characterization at a point of differentiability in the interior of
the effective domain. -/
theorem subdiff_eq_singleton_of_hasGradientAt {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_bot : ∀ y, f y ≠ ⊥) {x v : E}
    (hdom : ∀ᶠ y in 𝓝 x, f y ≠ ⊤) (hg : HasGradientAt (fun y ↦ (f y).toReal) v x) :
    subdiff f x = {v} := by
  ext w; rw [mem_singleton_iff]
  refine ⟨fun hw ↦ (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hw hdom
    hg.differentiableAt).unique hg, ?_⟩
  rintro rfl; rw [← hg.gradient]
  exact TauCeti.gradient_toReal_mem_subdifferential hf_conv hf_bot hdom.self_of_nhds
    hg.differentiableAt

/-- For a convex real-valued `g : E → ℝ` with gradient `v` at `x`, `subdiff (g ·) x = {v}`. -/
theorem subdiff_coe_eq_singleton_of_hasGradientAt {g : E → ℝ} (hg_conv : ConvexOn ℝ univ g)
    {x v : E} (hg : HasGradientAt g v x) :
    subdiff (fun y ↦ (g y : EReal)) x = {v} := by
  have hepi : Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
  exact subdiff_eq_singleton_of_hasGradientAt hepi (fun y ↦ EReal.coe_ne_bot (g y))
    (Eventually.of_forall fun y ↦ EReal.coe_ne_top (g y)) (by simpa using hg)

/-- For a convex real-valued `g : E → ℝ` differentiable at `x`, `subdiff (g ·) x = {∇ g x}`. -/
theorem subdiff_coe_eq_singleton_of_differentiableAt {g : E → ℝ} (hg_conv : ConvexOn ℝ univ g)
    {x : E} (hg : DifferentiableAt ℝ g x) :
    subdiff (fun y ↦ (g y : EReal)) x = {∇ g x} :=
  subdiff_coe_eq_singleton_of_hasGradientAt hg_conv hg.hasGradientAt

/-- For a nonempty closed convex set `C ⊆ E` in a complete space, `supportFun C ∈ Γ₀(E)`. -/
theorem isGammaZero_supportFun {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) : IsGammaZero (supportFun C) :=
  (isGammaZero_indicatorFun hC_ne hC_conv hC_closed).fenchelConj
/-- Conjugacy `fenchelConj (supportFun C) = indicatorFun C` for nonempty closed convex `C ⊆ E`. -/
theorem fenchelConj_supportFun {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) : fenchelConj (supportFun C) = indicatorFun C :=
  (isGammaZero_indicatorFun hC_ne hC_conv hC_closed).fenchelConj_fenchelConj

end CompleteSpace

end InnerProductConvex

/-! ### Finite-dimensional relative interior, continuity, and subdifferential domain -/

section RelativeInterior

/-- Translation invariance of `intrinsicInterior`: `ri (a +ᵥ s) = a +ᵥ ri s`. -/
theorem intrinsicInterior_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s : Set E) :
    intrinsicInterior ℝ (a +ᵥ s) = a +ᵥ intrinsicInterior ℝ s := by
  simpa only [AffineIsometryEquiv.coe_toAffineIsometry, AffineIsometryEquiv.coe_constVAdd,
    image_vadd] using
    (AffineIsometryEquiv.constVAdd ℝ E a).toAffineIsometry.intrinsicInterior_image s

/-- Right singleton-sum translation invariance of `intrinsicInterior`. -/
theorem intrinsicInterior_add_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (a : E) :
    intrinsicInterior ℝ (s + {a}) = intrinsicInterior ℝ s + {a} := by
  have h (t : Set E) : t + {a} = a +ᵥ t := by
    ext x; simp only [Set.add_singleton, Set.mem_image, mem_vadd_set, vadd_eq_add]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [add_comm]
  rw [h, h, intrinsicInterior_vadd]

/-- Left singleton-sum translation invariance of `intrinsicInterior`. -/
theorem intrinsicInterior_singleton_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (s : Set E) : intrinsicInterior ℝ ({a} + s) = {a} + intrinsicInterior ℝ s := by
  rw [add_comm, intrinsicInterior_add_singleton, add_comm]

/-- Symmetry of `intrinsicInterior` under negation: `ri (-s) = - ri s`. -/
theorem intrinsicInterior_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) :
    intrinsicInterior ℝ (-s) = -intrinsicInterior ℝ s := by
  let φ : E ≃ᴬ[ℝ] E := (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).toContinuousAffineEquiv
  have himg (t : Set E) : φ '' t = -t := by ext x; simp [φ]
  simpa only [himg] using φ.intrinsicInterior_image s

/-- The relative interior of any linear submodule `K` is `K` itself. -/
@[simp] theorem intrinsicInterior_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Submodule ℝ E) : intrinsicInterior ℝ (K : Set E) = (K : Set E) := by
  have hspan : affineSpan ℝ (K : Set E) = K.toAffineSubspace := K.toAffineSubspace.affineSpan_coe
  have hpre : ((↑) ⁻¹' (K : Set E) : Set (affineSpan ℝ (K : Set E))) = univ := by
    ext y; simpa [hspan] using y.2
  rw [intrinsicInterior, hpre, interior_univ, image_univ, Subtype.range_coe, hspan]; rfl

private lemma mem_intrinsicInterior_of_zero_mem_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (h0 : (0 : E) ∈ C) {x : E} :
    x ∈ intrinsicInterior ℝ C ↔
      ∃ u ∈ interior {w : (affineSpan ℝ C).direction | (w : E) ∈ C}, (u : E) = x := by
  let p₀ : affineSpan ℝ C := ⟨0, subset_affineSpan ℝ C h0⟩
  let _ : Nonempty (affineSpan ℝ C) := ⟨p₀⟩
  let e := Homeomorph.vaddConst p₀
  have he : (Subtype.val : affineSpan ℝ C → E) ∘ e = Subtype.val := by ext w; simp [e, p₀]
  have hset : ((↑) ⁻¹' C : Set (affineSpan ℝ C)) =
      e '' {w : (affineSpan ℝ C).direction | (w : E) ∈ C} := by
    rw [← e.preimage_symm]; ext y; simp [e, p₀]
  rw [intrinsicInterior, hset, ← e.image_interior, ← image_comp, he]; rfl

private lemma vectorSpan_eq_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (h0 : (0 : E) ∈ C) : vectorSpan ℝ C = Submodule.span ℝ C := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ h0]; congr 1; ext x; simp

/-- Linear images commute with `intrinsicInterior` for convex sets in finite dimension. -/
theorem intrinsicInterior_linearMap_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (L '' C) = L '' intrinsicInterior ℝ C := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · simp
  obtain ⟨c₀, hc₀⟩ := hC_ne.intrinsicInterior hC
  set C₀ : Set E := (-c₀) +ᵥ C
  have hC₀_conv : Convex ℝ C₀ := hC.vadd (-c₀)
  have h0_ri : (0 : E) ∈ intrinsicInterior ℝ C₀ := by
    rw [intrinsicInterior_vadd]; exact ⟨c₀, hc₀, neg_add_cancel c₀⟩
  have h0_mem : (0 : E) ∈ C₀ := intrinsicInterior_subset h0_ri
  have hL0_mem : (0 : F) ∈ L '' C₀ := ⟨0, h0_mem, map_zero L⟩
  set U : Submodule ℝ E := (affineSpan ℝ C₀).direction
  set V : Submodule ℝ F := (affineSpan ℝ (L '' C₀)).direction
  have hU_span : U = Submodule.span ℝ C₀ := by
    rw [show U = vectorSpan ℝ C₀ from direction_affineSpan ℝ C₀,
      vectorSpan_eq_span_of_zero_mem h0_mem]
  have hV_span : V = Submodule.span ℝ (L '' C₀) := by
    rw [show V = vectorSpan ℝ (L '' C₀) from direction_affineSpan ℝ (L '' C₀),
      vectorSpan_eq_span_of_zero_mem hL0_mem]
  have hUV : U.map L = V := by rw [hU_span, hV_span, LinearMap.map_span]
  let L_res : U →ₗ[ℝ] V :=
    { toFun := fun u ↦ ⟨L u.1, hUV ▸ Submodule.mem_map_of_mem u.2⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add L u₁.1 u₂.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul L r u.1) }
  have hL_surj : Surjective L_res := by
    rintro ⟨v, hv⟩; rw [← hUV] at hv
    obtain ⟨x, hxU, rfl⟩ := Submodule.mem_map.1 hv; exact ⟨⟨x, hxU⟩, rfl⟩
  set S_U : Set U := {u : U | (u : E) ∈ C₀}
  set S_V : Set V := {v : V | (v : F) ∈ L '' C₀}
  have hSU_conv : Convex ℝ S_U := hC₀_conv.linear_preimage U.subtype
  have h0_intU : (0 : U) ∈ interior S_U := by
    obtain ⟨u, hu, hu0⟩ := (mem_intrinsicInterior_of_zero_mem_iff h0_mem).1 h0_ri
    exact (show u = (0 : U) from Subtype.ext hu0) ▸ hu
  have hS_img : L_res '' S_U = S_V := by
    ext ⟨v, hv⟩; simp only [S_U, S_V, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ⟨u.1, hu, congrArg Subtype.val huv⟩, fun ⟨x, hx, hxv⟩ ↦ ?_⟩
    exact ⟨⟨x, hU_span ▸ Submodule.subset_span hx⟩, hx, Subtype.ext hxv⟩
  have hint_eq : interior S_V = L_res '' interior S_U := by
    refine le_antisymm ?_ ?_
    · intro v hv
      have hev : ∀ᶠ t : ℝ in 𝓝 1, t • v ∈ interior S_V :=
        (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using isOpen_interior.mem_nhds hv)
      obtain ⟨t, ht_int, ht_gt⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 1))).exists
      replace ht_gt : 1 < t := mem_Ioi.1 ht_gt
      have ht_pos : 0 < t := zero_lt_one.trans ht_gt
      obtain ⟨u, hu, hLu⟩ : t • v ∈ L_res '' S_U := hS_img ▸ interior_subset ht_int
      set a : ℝ := 1 - t⁻¹; set b : ℝ := t⁻¹
      have ha : 0 < a := sub_pos.2 (inv_lt_one_of_one_lt₀ ht_gt)
      have hb : 0 < b := inv_pos.2 ht_pos
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0_intU)
      refine ⟨b • u, mem_interior_iff_mem_nhds.2
        (Metric.mem_nhds_iff.2 ⟨a * r, mul_pos ha hr, fun w hw ↦ ?_⟩), ?_⟩
      · set z : U := a⁻¹ • (w - b • u)
        have hz : z ∈ Metric.ball (0 : U) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
          exact (inv_mul_lt_iff₀ ha).2 (by simpa [dist_eq_norm] using hw)
        have hw_eq : w = a • z + b • u := by simp only [z, smul_inv_smul₀ ha.ne', sub_add_cancel]
        exact hw_eq ▸ hSU_conv (hball hz) hu ha.le hb.le (sub_add_cancel 1 t⁻¹)
      · rw [map_smul, hLu, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    · obtain ⟨R, hR⟩ := L_res.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL_surj)
      rintro _ ⟨u, hu, rfl⟩
      have hmap_cont : Continuous (fun v : V ↦ u + R (v - L_res u)) :=
        continuous_const.add
          (R.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
      have hnhds : {v : V | u + R (v - L_res u) ∈ interior S_U} ∈ 𝓝 (L_res u) :=
        hmap_cont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hu)
      refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hnhds fun v hv ↦ ?_)
      rw [← hS_img]
      have hLR : L_res (R (v - L_res u)) = v - L_res u := by
        simpa using LinearMap.congr_fun hR (v - L_res u)
      exact ⟨u + R (v - L_res u), interior_subset hv, by rw [map_add, hLR, add_sub_cancel]⟩
  have hri0 : intrinsicInterior ℝ (L '' C₀) = L '' intrinsicInterior ℝ C₀ := by
    ext y; rw [mem_intrinsicInterior_of_zero_mem_iff hL0_mem, hint_eq]
    simp only [mem_image, mem_intrinsicInterior_of_zero_mem_iff h0_mem]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨L_res u, ⟨u, hu, rfl⟩, rfl⟩
  have hshift (S : Set E) : L '' ((-c₀) +ᵥ S) = (-L c₀) +ᵥ (L '' S) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨L x, ⟨x, hx, rfl⟩, by rw [map_add, map_neg]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨-c₀ + x, ⟨x, hx, rfl⟩, by rw [map_add, map_neg]⟩
  have h2 : intrinsicInterior ℝ (L '' C₀) = (-L c₀) +ᵥ intrinsicInterior ℝ (L '' C) := by
    rw [show C₀ = (-c₀) +ᵥ C from rfl, hshift C, intrinsicInterior_vadd]
  have h3 : (-L c₀) +ᵥ intrinsicInterior ℝ (L '' C) = (-L c₀) +ᵥ (L '' intrinsicInterior ℝ C) := by
    rw [← h2, hri0, intrinsicInterior_vadd (-c₀) C, hshift]
  simpa [vadd_vadd] using congrArg (fun T : Set F ↦ L c₀ +ᵥ T) h3

/-- Minkowski sum of relative interiors: for convex `A, B ⊆ E` in finite dimension,
`intrinsicInterior ℝ (A + B) = intrinsicInterior ℝ A + intrinsicInterior ℝ B`. -/
theorem intrinsicInterior_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) :
    intrinsicInterior ℝ (A + B) = intrinsicInterior ℝ A + intrinsicInterior ℝ B := by
  let S : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E + LinearMap.snd ℝ E E
  have hprod (X Y : Set E) : S '' (X ×ˢ Y) = X + Y := by ext z; simp [S, Set.mem_add]
  rw [← hprod A B, intrinsicInterior_linearMap_image S (hA.prod hB),
    intrinsicInterior_prod_eq, hprod]

/-- On a finite-dimensional real inner product space, `x ↦ (f x).toReal` for `f ∈ Γ₀(E)` is
continuous on `intrinsicInterior ℝ (effDom f)`. -/
theorem IsGammaZero.continuousOn_toReal_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} (hf : IsGammaZero f) :
    ContinuousOn (fun x ↦ (f x).toReal) (intrinsicInterior ℝ (effDom f)) :=
  hf.convexOn_toReal.continuousOn_intrinsicInterior

/-- Subgradient existence on `intrinsicInterior ℝ (effDom f)` for any convex extended-real
functional avoiding `⊥` on a finite-dimensional real inner product space. -/
theorem nonempty_subdiff_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_bot : ∀ x, f x ≠ ⊥) {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (effDom f)) : (subdiff f x₀).Nonempty := by
  let g : E → EReal := fun z ↦ f (x₀ + z)
  have hg_dom : effDom g = (-x₀) +ᵥ effDom f := by
    ext z; simp [g, effDom, mem_vadd_set_iff_neg_vadd_mem]
  have h0_ri : (0 : E) ∈ intrinsicInterior ℝ (effDom g) := by
    rw [hg_dom, intrinsicInterior_vadd]; exact ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have h0_mem : (0 : E) ∈ effDom g := intrinsicInterior_subset h0_ri
  let V : Submodule ℝ E := (affineSpan ℝ (effDom g)).direction
  let g_V : V → EReal := fun v ↦ g v.1
  have hgV_conv : Convex ℝ {p : V × ℝ | g_V p.1 ≤ p.2} := by
    let A : V × ℝ →ᵃ[ℝ] E × ℝ := AffineMap.const ℝ (V × ℝ) (x₀, (0 : ℝ)) +
      (V.subtype.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap
    convert hf_conv.affine_preimage A using 1; ext ⟨v, r⟩; simp [A, g_V, g]
  obtain ⟨u₀, hu₀_int, hu₀_zero⟩ := (mem_intrinsicInterior_of_zero_mem_iff h0_mem).1 h0_ri
  have h0_intV : (0 : V) ∈ interior {v : V | g_V v ≠ ⊤} :=
    (show u₀ = (0 : V) from Subtype.ext hu₀_zero) ▸ hu₀_int
  obtain ⟨w_V, hw_V⟩ :=
    TauCeti.nonempty_subdifferential_of_mem_interior hgV_conv (fun v ↦ hf_bot (x₀ + v.1)) h0_intV
  refine ⟨w_V.1, mem_subdiff_iff.2 ⟨hf_bot x₀, intrinsicInterior_subset hx₀, fun y ↦ ?_⟩⟩
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top]; exact le_top
  have hy_dom : y - x₀ ∈ effDom g := by simpa [g, add_sub_cancel] using hy_top
  have hy_V : y - x₀ ∈ V := by
    rw [show V = vectorSpan ℝ (effDom g) from direction_affineSpan ℝ (effDom g)]
    simpa using vsub_mem_vectorSpan ℝ hy_dom h0_mem
  simpa only [g_V, g, Submodule.coe_zero, add_zero, sub_zero, innerₗ_apply_apply,
    Submodule.coe_inner, real_inner_comm _ w_V.1, add_sub_cancel] using
    TauCeti.add_le_of_mem_subdifferential (innerₗ V) hw_V ⟨y - x₀, hy_V⟩

/-- For `f ∈ Γ₀(E)` in finite dimension, `intrinsicInterior ℝ (effDom f) ⊆ subdiffDom f`. -/
theorem intrinsicInterior_effDom_subset_subdiffDom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} (hf : IsGammaZero f) :
    intrinsicInterior ℝ (effDom f) ⊆ subdiffDom f :=
  fun _ hx ↦ nonempty_subdiff_of_mem_intrinsicInterior hf.convex_epigraph hf.ne_bot hx

end RelativeInterior

/-! ### Positive semidefinite linear operator and matrix calculus -/

section PSDCalculus

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate stating that `M : E →ₗ[ℝ] E` is symmetric and positive semidefinite:
`M.IsSymmetric ∧ ∀ x, 0 ≤ ⟪x, M x⟫_ℝ`. -/
def IsSymmPSD (M : E →ₗ[ℝ] E) : Prop := M.IsSymmetric ∧ ∀ x : E, 0 ≤ ⟪x, M x⟫_ℝ
/-- Defining conjunction of `IsSymmPSD`. -/
theorem isSymmPSD_def (M : E →ₗ[ℝ] E) :
    IsSymmPSD M ↔ M.IsSymmetric ∧ ∀ x : E, 0 ≤ ⟪x, M x⟫_ℝ := (Iff.rfl)
/-- Unfolding characterization of `IsSymmPSD`. -/
@[grind =] theorem isSymmPSD_iff {M : E →ₗ[ℝ] E} :
    IsSymmPSD M ↔ M.IsSymmetric ∧ ∀ x : E, 0 ≤ ⟪x, M x⟫_ℝ := (Iff.rfl)
/-- Equivalence between `IsSymmPSD M` and Mathlib's `LinearMap.IsPositive M` over `ℝ`. -/
theorem isSymmPSD_iff_isPositive {M : E →ₗ[ℝ] E} : IsSymmPSD M ↔ M.IsPositive := by
  rw [isSymmPSD_iff, LinearMap.isPositive_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ by rw [real_inner_comm]
/-- A symmetric positive semidefinite operator satisfies `LinearMap.IsPositive`. -/
theorem IsSymmPSD.isPositive {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) : M.IsPositive :=
  isSymmPSD_iff_isPositive.1 hM
/-- A symmetric positive semidefinite operator is symmetric. -/
theorem IsSymmPSD.isSymmetric {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) : M.IsSymmetric :=
  (isSymmPSD_iff.1 hM).1
/-- Nonnegativity of the quadratic form `⟪x, M x⟫_ℝ` for `IsSymmPSD M`. -/
theorem IsSymmPSD.inner_nonneg {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (x : E) : 0 ≤ ⟪x, M x⟫_ℝ :=
  (isSymmPSD_iff.1 hM).2 x
/-- The zero operator is symmetric positive semidefinite. -/
theorem isSymmPSD_zero : IsSymmPSD (0 : E →ₗ[ℝ] E) :=
  isSymmPSD_iff_isPositive.2 LinearMap.isPositive_zero

private lemma psd_eigenvalue_nonneg {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue M μ) : 0 ≤ μ := by
  obtain ⟨x, hx_eig, hx_ne⟩ := (Submodule.ne_bot_iff _).1 (Module.End.hasEigenvalue_iff.1 hμ)
  have hx : M x = μ • x := Module.End.mem_eigenspace_iff.1 hx_eig
  have hinner : 0 ≤ ⟪x, M x⟫_ℝ := hM.inner_nonneg x
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  exact nonneg_of_mul_nonneg_left hinner (pow_pos (norm_pos_iff.2 hx_ne) 2)

end GeneralInnerProduct

section FiniteDimensionalPSD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension, `IsSymmPSD M` implies `M.adjoint = M`. -/
theorem IsSymmPSD.adjoint_eq {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) : M.adjoint = M :=
  hM.isPositive.adjoint_eq
/-- Moore–Penrose pseudoinverse `M†` of `M : E →ₗ[ℝ] E`. -/
noncomputable def psdPinverse (M : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := M.moorePenroseInverse
/-- Defining identification of `psdPinverse` with `LinearMap.moorePenroseInverse`. -/
theorem psdPinverse_def (M : E →ₗ[ℝ] E) : psdPinverse M = M.moorePenroseInverse := (rfl)
/-- Spectral positive semidefinite square root `M^{1/2}` of `M : E →ₗ[ℝ] E` (`0` outside
`IsSymmPSD`). -/
noncomputable def psdSqrt (M : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := by
  classical exact if hM : IsSymmPSD M then hM.isPositive.sqrt else 0
/-- Defining `dite` formula of `psdSqrt`. -/
theorem psdSqrt_def (M : E →ₗ[ℝ] E) :
    psdSqrt M = @dite (E →ₗ[ℝ] E) (IsSymmPSD M) (Classical.propDecidable _)
      (fun hM ↦ hM.isPositive.sqrt) (fun _ ↦ 0) := (rfl)
/-- For `hM : IsSymmPSD M`, `psdSqrt M` coincides with `hM.isPositive.sqrt`. -/
theorem psdSqrt_of_isSymmPSD {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdSqrt M = hM.isPositive.sqrt := by rw [psdSqrt_def]; exact dite_eq_left hM
/-- Outside `IsSymmPSD`, `psdSqrt` evaluates to `0`. -/
@[simp] theorem psdSqrt_of_not_isSymmPSD {M : E →ₗ[ℝ] E} (hM : ¬ IsSymmPSD M) :
    psdSqrt M = 0 := by rw [psdSqrt_def]; exact dite_eq_right hM
/-- Diagonal action of `psdSqrt M` on any ordered orthonormal eigenbasis of `M`. -/
theorem psdSqrt_apply_eigenvectorBasis {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (i : Fin n) :
    psdSqrt M (hM.isSymmetric.eigenvectorBasis hn i) =
      Real.sqrt (hM.isSymmetric.eigenvalues hn i) • hM.isSymmetric.eigenvectorBasis hn i := by
  rw [psdSqrt_of_isSymmPSD hM]; exact hM.isPositive.sqrt_apply_eigenvectorBasis hn i
/-- Square root `(M†)^{1/2}` of the Moore–Penrose pseudoinverse of `M`. -/
noncomputable def psdPinverseSqrt (M : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := psdSqrt (psdPinverse M)
/-- Defining formula `psdPinverseSqrt M = psdSqrt (psdPinverse M)`. -/
theorem psdPinverseSqrt_def (M : E →ₗ[ℝ] E) :
    psdPinverseSqrt M = psdSqrt (psdPinverse M) := (rfl)

private lemma psdSqrt_eq_cfc {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdSqrt M = hM.isSymmetric.cfc Real.sqrt := by
  rw [psdSqrt_of_isSymmPSD hM, hM.isSymmetric.eq_cfc_iff Real.sqrt]
  exact fun μ x hx ↦ hM.isPositive.sqrt_apply_of_apply_eq_smul hx

private lemma psdPinverse_eq_cfc {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdPinverse M = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) := by
  rw [psdPinverse_def]; symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  have hid : hM.isSymmetric.cfc _root_.id = M := hM.isSymmetric.cfc_id
  have h1 : M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M = M := by
    calc M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M
        = hM.isSymmetric.cfc _root_.id *
            (hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) * hM.isSymmetric.cfc _root_.id) := by rw [hid]; rfl
      _ = hM.isSymmetric.cfc (fun μ ↦ μ * (μ⁻¹ * μ)) := by
          rw [← hM.isSymmetric.cfc_mul, ← hM.isSymmetric.cfc_mul]; rfl
      _ = hM.isSymmetric.cfc _root_.id :=
          hM.isSymmetric.cfc_congr fun μ _ ↦ by simpa [mul_assoc] using mul_inv_mul_cancel μ
      _ = M := hid
  have h2 : hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) =
      hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) := by
    calc hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹)
        = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) *
            (hM.isSymmetric.cfc _root_.id * hM.isSymmetric.cfc (fun μ ↦ μ⁻¹)) := by rw [hid]; rfl
      _ = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹ * (μ * μ⁻¹)) := by
          rw [← hM.isSymmetric.cfc_mul, ← hM.isSymmetric.cfc_mul]; rfl
      _ = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) :=
          hM.isSymmetric.cfc_congr fun μ _ ↦ by
            simpa [mul_assoc, inv_inv] using mul_inv_mul_cancel μ⁻¹
  have h3 : (M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹)).IsSymmetric := by
    have heq : M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) = hM.isSymmetric.cfc (fun μ ↦ μ * μ⁻¹) := by
      calc M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹)
          = hM.isSymmetric.cfc _root_.id * hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) := by rw [hid]; rfl
        _ = hM.isSymmetric.cfc (fun μ ↦ μ * μ⁻¹) := (hM.isSymmetric.cfc_mul _ _).symm
    exact heq ▸ hM.isSymmetric.isSymmetric_cfc _
  have h4 : (hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M).IsSymmetric := by
    have heq : hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹ * μ) := by
      calc hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) ∘ₗ M
          = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) * hM.isSymmetric.cfc _root_.id := by rw [hid]; rfl
        _ = hM.isSymmetric.cfc (fun μ ↦ μ⁻¹ * μ) := (hM.isSymmetric.cfc_mul _ _).symm
    exact heq ▸ hM.isSymmetric.isSymmetric_cfc _
  exact ⟨h1, h2, h3, h4⟩

/-- `psdPinverse M` is symmetric positive semidefinite for `IsSymmPSD M`. -/
theorem isSymmPSD_psdPinverse {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    IsSymmPSD (psdPinverse M) := by
  rw [psdPinverse_eq_cfc hM, isSymmPSD_iff_isPositive]
  exact hM.isSymmetric.isPositive_cfc fun μ hμ ↦
    inv_nonneg.2 (psd_eigenvalue_nonneg hM (μ := μ) hμ)
/-- `psdSqrt M` is symmetric positive semidefinite for `IsSymmPSD M`. -/
theorem isSymmPSD_psdSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) : IsSymmPSD (psdSqrt M) := by
  rw [psdSqrt_of_isSymmPSD hM, isSymmPSD_iff_isPositive]; exact hM.isPositive.sqrt_isPositive
/-- `psdPinverseSqrt M` is symmetric positive semidefinite for `IsSymmPSD M`. -/
theorem isSymmPSD_psdPinverseSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    IsSymmPSD (psdPinverseSqrt M) := isSymmPSD_psdSqrt (isSymmPSD_psdPinverse hM)

private lemma psdPinverseSqrt_eq_cfc {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdPinverseSqrt M = hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹) := by
  rw [psdPinverseSqrt_def, psdSqrt_eq_cfc (isSymmPSD_psdPinverse hM)]
  have heq : (isSymmPSD_psdPinverse hM).isSymmetric.cfc Real.sqrt =
      (hM.isSymmetric.isSymmetric_cfc (fun μ ↦ μ⁻¹)).cfc Real.sqrt := by
    congr 1; exact psdPinverse_eq_cfc hM
  rw [heq, ← hM.isSymmetric.cfc_comp]; rfl

/-- `psdSqrt M ∘ₗ psdSqrt M = M` for `IsSymmPSD M`. -/
@[simp] theorem psdSqrt_comp_psdSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdSqrt M ∘ₗ psdSqrt M = M := by rw [psdSqrt_of_isSymmPSD hM]; exact hM.isPositive.sqrt_sq
/-- Pointwise form `psdSqrt M (psdSqrt M x) = M x`. -/
@[simp] theorem psdSqrt_psdSqrt_apply {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (x : E) :
    psdSqrt M (psdSqrt M x) = M x := LinearMap.congr_fun (psdSqrt_comp_psdSqrt hM) x
/-- `psdPinverseSqrt M ∘ₗ psdPinverseSqrt M = psdPinverse M` for `IsSymmPSD M`. -/
@[simp] theorem psdPinverseSqrt_comp_psdPinverseSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdPinverseSqrt M ∘ₗ psdPinverseSqrt M = psdPinverse M :=
  psdSqrt_comp_psdSqrt (isSymmPSD_psdPinverse hM)
/-- Pointwise form `psdPinverseSqrt M (psdPinverseSqrt M x) = psdPinverse M x`. -/
@[simp] theorem psdPinverseSqrt_psdPinverseSqrt_apply {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (x : E) :
    psdPinverseSqrt M (psdPinverseSqrt M x) = psdPinverse M x :=
  LinearMap.congr_fun (psdPinverseSqrt_comp_psdPinverseSqrt hM) x
/-- `psdSqrt M` has the same range as `M`. -/
@[simp] theorem range_psdSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    LinearMap.range (psdSqrt M) = LinearMap.range M := by
  rw [psdSqrt_of_isSymmPSD hM]; exact hM.isPositive.range_sqrt
/-- `psdSqrt M` has the same kernel as `M`. -/
@[simp] theorem ker_psdSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    LinearMap.ker (psdSqrt M) = LinearMap.ker M := by
  rw [psdSqrt_of_isSymmPSD hM]; exact hM.isPositive.ker_sqrt

/-- `psdPinverse M` has the same kernel as `M` for `IsSymmPSD M`. -/
@[simp] theorem ker_psdPinverse {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    LinearMap.ker (psdPinverse M) = LinearMap.ker M := by
  ext x; simp only [LinearMap.mem_ker]; constructor
  · intro hx
    have hcomm : M ∘ₗ psdPinverse M = psdPinverse M ∘ₗ M := by
      rw [psdPinverse_eq_cfc hM]
      exact (hM.isSymmetric.commute_cfc (Commute.refl M) (fun μ ↦ μ⁻¹)).eq
    have hmp := M.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x
    rw [← psdPinverse_def] at hmp
    have hMx : M (psdPinverse M (M x)) = M (M (psdPinverse M x)) :=
      congrArg M (LinearMap.congr_fun hcomm.symm x)
    rw [← hmp, hMx, hx, map_zero, map_zero]
  · intro hx; rw [psdPinverse_eq_cfc hM]
    have hx' : M x = ((0 : ℝ) : ℝ) • x := by simp [hx]
    simpa using hM.isSymmetric.cfc_apply_of_apply_eq_smul (μ := (0 : ℝ)) (fun μ ↦ μ⁻¹) hx'

/-- `psdPinverse M` has the same range as `M` for `IsSymmPSD M`. -/
@[simp] theorem range_psdPinverse {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    LinearMap.range (psdPinverse M) = LinearMap.range M := by
  calc LinearMap.range (psdPinverse M)
      = LinearMap.range (psdPinverse M).adjoint := by rw [(isSymmPSD_psdPinverse hM).adjoint_eq]
    _ = (LinearMap.ker (psdPinverse M))ᗮ := (psdPinverse M).orthogonal_ker.symm
    _ = (LinearMap.ker M)ᗮ := by rw [ker_psdPinverse hM]
    _ = LinearMap.range M.adjoint := M.orthogonal_ker
    _ = LinearMap.range M := by rw [hM.adjoint_eq]
/-- `psdPinverseSqrt M` has the same kernel as `M` for `IsSymmPSD M`. -/
@[simp] theorem ker_psdPinverseSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    LinearMap.ker (psdPinverseSqrt M) = LinearMap.ker M := by
  rw [psdPinverseSqrt_def, ker_psdSqrt (isSymmPSD_psdPinverse hM), ker_psdPinverse hM]
/-- `psdPinverseSqrt M` has the same range as `M` for `IsSymmPSD M`. -/
@[simp] theorem range_psdPinverseSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    LinearMap.range (psdPinverseSqrt M) = LinearMap.range M := by
  rw [psdPinverseSqrt_def, range_psdSqrt (isSymmPSD_psdPinverse hM), range_psdPinverse hM]

/-- `(M†)^{1/2} M = M^{1/2}` for `IsSymmPSD M`. -/
@[simp] theorem psdPinverseSqrt_comp_self {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdPinverseSqrt M ∘ₗ M = psdSqrt M := by
  have hid : hM.isSymmetric.cfc _root_.id = M := hM.isSymmetric.cfc_id
  rw [psdPinverseSqrt_eq_cfc hM, psdSqrt_eq_cfc hM]
  calc hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹) ∘ₗ M
      = hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹) * hM.isSymmetric.cfc _root_.id := by
        rw [hid]; rfl
    _ = hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹ * μ) := (hM.isSymmetric.cfc_mul _ _).symm
    _ = hM.isSymmetric.cfc Real.sqrt := hM.isSymmetric.cfc_congr fun μ hμ ↦ by
        rcases (psd_eigenvalue_nonneg hM (μ := μ) hμ).eq_or_lt with rfl | hpos
        · simp
        · calc Real.sqrt μ⁻¹ * μ = (Real.sqrt μ)⁻¹ * (Real.sqrt μ * Real.sqrt μ) := by
                rw [Real.sqrt_inv, Real.mul_self_sqrt hpos.le]
            _ = Real.sqrt μ := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hpos).ne' (Real.sqrt μ)
/-- Pointwise form `psdPinverseSqrt M (M x) = psdSqrt M x`. -/
@[simp] theorem psdPinverseSqrt_self_apply {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (x : E) :
    psdPinverseSqrt M (M x) = psdSqrt M x := LinearMap.congr_fun (psdPinverseSqrt_comp_self hM) x

/-- `M (M†)^{1/2} = M^{1/2}` for `IsSymmPSD M`. -/
@[simp] theorem self_comp_psdPinverseSqrt {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    M ∘ₗ psdPinverseSqrt M = psdSqrt M := by
  have hid : hM.isSymmetric.cfc _root_.id = M := hM.isSymmetric.cfc_id
  rw [psdPinverseSqrt_eq_cfc hM, psdSqrt_eq_cfc hM]
  calc M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹)
      = hM.isSymmetric.cfc _root_.id * hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹) := by
        rw [hid]; rfl
    _ = hM.isSymmetric.cfc (fun μ ↦ μ * Real.sqrt μ⁻¹) := (hM.isSymmetric.cfc_mul _ _).symm
    _ = hM.isSymmetric.cfc Real.sqrt := hM.isSymmetric.cfc_congr fun μ hμ ↦ by
        rcases (psd_eigenvalue_nonneg hM (μ := μ) hμ).eq_or_lt with rfl | hpos
        · simp
        · calc μ * Real.sqrt μ⁻¹ = (Real.sqrt μ * Real.sqrt μ) * (Real.sqrt μ)⁻¹ := by
                rw [Real.sqrt_inv, Real.mul_self_sqrt hpos.le]
            _ = Real.sqrt μ := mul_inv_cancel_right₀ (Real.sqrt_pos.2 hpos).ne' (Real.sqrt μ)
/-- Pointwise form `M (psdPinverseSqrt M x) = psdSqrt M x`. -/
@[simp] theorem self_psdPinverseSqrt_apply {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (x : E) :
    M (psdPinverseSqrt M x) = psdSqrt M x := LinearMap.congr_fun (self_comp_psdPinverseSqrt hM) x

/-- `M ∘ₗ psdPinverse M` is `(LinearMap.range M).starProjection`. -/
theorem self_comp_psdPinverse_eq_starProjection {M : E →ₗ[ℝ] E} (_hM : IsSymmPSD M) :
    M ∘ₗ psdPinverse M = ↑(LinearMap.range M).starProjection := by
  have hmp := M.isMoorePenroseInverse_moorePenroseInverse
  rw [← psdPinverse_def] at hmp
  have hp : (M ∘ₗ psdPinverse M).IsSymmetricProjection :=
    ⟨LinearMap.ext fun x ↦ hmp.apply_apply_apply (psdPinverse M x), hmp.isSymmetric_comp⟩
  have hr : LinearMap.range (M ∘ₗ psdPinverse M) = LinearMap.range M := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩; exact ⟨M x, hmp.apply_apply_apply x⟩
  exact hp.ext (Submodule.isSymmetricProjection_starProjection (LinearMap.range M))
    (by simpa using hr)

/-- `psdSqrt M ∘ₗ psdPinverseSqrt M` coincides with `M ∘ₗ psdPinverse M` for `IsSymmPSD M`. -/
theorem psdSqrt_comp_psdPinverseSqrt_eq_self_comp_psdPinverse {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) :
    psdSqrt M ∘ₗ psdPinverseSqrt M = M ∘ₗ psdPinverse M := by
  have hid : hM.isSymmetric.cfc _root_.id = M := hM.isSymmetric.cfc_id
  rw [psdSqrt_eq_cfc hM, psdPinverseSqrt_eq_cfc hM, psdPinverse_eq_cfc hM]
  have hL : hM.isSymmetric.cfc Real.sqrt ∘ₗ hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ⁻¹) =
      hM.isSymmetric.cfc (fun μ ↦ Real.sqrt μ * Real.sqrt μ⁻¹) :=
    (hM.isSymmetric.cfc_mul _ _).symm
  have hR : M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) = hM.isSymmetric.cfc (fun μ ↦ μ * μ⁻¹) := by
    calc M ∘ₗ hM.isSymmetric.cfc (fun μ ↦ μ⁻¹)
        = hM.isSymmetric.cfc _root_.id * hM.isSymmetric.cfc (fun μ ↦ μ⁻¹) := by rw [hid]; rfl
      _ = hM.isSymmetric.cfc (fun μ ↦ μ * μ⁻¹) := (hM.isSymmetric.cfc_mul _ _).symm
  rw [hL, hR]; refine hM.isSymmetric.cfc_congr fun μ hμ ↦ ?_
  rcases (psd_eigenvalue_nonneg hM (μ := μ) hμ).eq_or_lt with rfl | hpos
  · simp
  · rw [Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', mul_inv_cancel₀ hpos.ne']

/-- For `q ∈ LinearMap.range M`, `M (psdPinverse M q) = q`. -/
theorem self_psdPinverse_eq_of_mem_range {M : E →ₗ[ℝ] E} (_hM : IsSymmPSD M) {q : E}
    (hq : q ∈ LinearMap.range M) : M (psdPinverse M q) = q := by
  obtain ⟨x, rfl⟩ := hq; exact M.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x
/-- For `q ∈ LinearMap.range M` and `IsSymmPSD M`, `psdSqrt M (psdPinverseSqrt M q) = q`. -/
theorem psdSqrt_psdPinverseSqrt_eq_of_mem_range {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E}
    (hq : q ∈ LinearMap.range M) : psdSqrt M (psdPinverseSqrt M q) = q := by
  have h := LinearMap.congr_fun (psdSqrt_comp_psdPinverseSqrt_eq_self_comp_psdPinverse hM) q
  simpa only [LinearMap.comp_apply, self_psdPinverse_eq_of_mem_range hM hq] using h
/-- `psdSqrt M (psdPinverseSqrt M v) = v` iff `v ∈ LinearMap.range M` for `IsSymmPSD M`. -/
theorem psdSqrt_psdPinverseSqrt_eq_iff {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {v : E} :
    psdSqrt M (psdPinverseSqrt M v) = v ↔ v ∈ LinearMap.range M := by
  refine ⟨fun hv ↦ ?_, psdSqrt_psdPinverseSqrt_eq_of_mem_range hM⟩
  rw [← range_psdSqrt hM, ← hv]; exact LinearMap.mem_range_self (psdSqrt M) (psdPinverseSqrt M v)

end FiniteDimensionalPSD

/-! ### Matrix bridge on `EuclideanSpace ℝ (Fin d)` -/

section MatrixBridge

variable {d : ℕ}

/-- The adjoint of `Matrix.toEuclideanLin A` on `EuclideanSpace ℝ (Fin d)` is
`Matrix.toEuclideanLin A.transpose`. -/
theorem adjoint_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin A.transpose := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- A positive semidefinite real matrix `A` induces `IsSymmPSD (Matrix.toEuclideanLin A)`. -/
theorem isSymmPSD_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    IsSymmPSD (Matrix.toEuclideanLin A) := by
  refine isSymmPSD_iff.2 ⟨Matrix.isSymmetric_toEuclideanLin_iff.2 hA.isHermitian, fun x ↦ ?_⟩
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
  exact hA.dotProduct_mulVec_nonneg x.ofLp

/-- `psdPinverse (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin A.covariancePseudoInverse` for
positive semidefinite `A`. -/
theorem psdPinverse_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    psdPinverse (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin A.covariancePseudoInverse :=
  (Matrix.toEuclideanLin_covariancePseudoInverse hA).symm

/-- `psdSqrt (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin (CFC.sqrt A)` for positive
semidefinite `A`, proved via uniqueness of the symmetric positive semidefinite square root. -/
theorem psdSqrt_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    psdSqrt (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin (CFC.sqrt A) := by
  have hA_nn : 0 ≤ A := Matrix.nonneg_iff_posSemidef.2 hA
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
  have hcomp : Matrix.toEuclideanLin (CFC.sqrt A) ∘ₗ Matrix.toEuclideanLin (CFC.sqrt A) =
      Matrix.toEuclideanLin A := by
    rw [← Matrix.toLpLin_mul_same, CFC.sqrt_mul_sqrt_self A hA_nn]
  rw [psdSqrt_of_isSymmPSD (isSymmPSD_toEuclideanLin hA)]
  exact ((isSymmPSD_toEuclideanLin hA).isPositive.sqrt_unique
    (isSymmPSD_toEuclideanLin hsqrt_psd).isPositive hcomp).symm

/-- `psdPinverseSqrt (Matrix.toEuclideanLin A) =
Matrix.toEuclideanLin (CFC.sqrt A.covariancePseudoInverse)` for positive semidefinite `A`. -/
theorem psdPinverseSqrt_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    psdPinverseSqrt (Matrix.toEuclideanLin A) =
      Matrix.toEuclideanLin (CFC.sqrt A.covariancePseudoInverse) := by
  rw [psdPinverseSqrt_def, psdPinverse_toEuclideanLin hA,
    psdSqrt_toEuclideanLin (Matrix.posSemidef_covariancePseudoInverse A)]

end MatrixBridge

end PSDCalculus

/-! ### Translation conjugate, linear-composition conjugate, and subdifferential chain rules -/

section ConjugatesAndSubdiffs

/-- Translation operator `(τ_a f)(w) = f(w - a)` on functions on an additive group. -/
def translateFun {E : Type*} [AddGroup E] (a : E) (f : E → EReal) : E → EReal :=
  fun w ↦ f (w - a)
/-- Defining lambda expression of `translateFun`. -/
theorem translateFun_def {E : Type*} [AddGroup E] (a : E) (f : E → EReal) :
    translateFun a f = fun w ↦ f (w - a) := (rfl)
/-- Pointwise evaluation of `translateFun`. -/
@[simp, grind =]
theorem translateFun_apply {E : Type*} [AddGroup E] (a : E) (f : E → EReal) (w : E) :
    translateFun a f w = f (w - a) := (rfl)

/-- Effective domain of a translated function: `effDom (translateFun a f) = a +ᵥ effDom f`. -/
@[simp]
theorem effDom_translateFun {E : Type*} [AddCommGroup E] (a : E) (f : E → EReal) :
    effDom (translateFun a f) = a +ᵥ effDom f := by
  ext w; simp [effDom, mem_vadd_set_iff_neg_vadd_mem, sub_eq_add_neg, add_comm]

/-- Translation preserves `Γ₀(E)`. -/
theorem isGammaZero_translateFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) {f : E → EReal} (hf : IsGammaZero f) :
    IsGammaZero (translateFun a f) := by
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun w ↦ hf.ne_bot (w - a), ?_⟩, ?_,
    hf.lowerSemicontinuous.comp (continuous_id.sub continuous_const)⟩
  · obtain ⟨x₀, hx₀⟩ := hf.effDom_nonempty; exact ⟨x₀ + a, by simpa using hx₀⟩
  · let A : E × ℝ →ᵃ[ℝ] E × ℝ :=
      AffineMap.const ℝ (E × ℝ) (-a, (0 : ℝ)) + (LinearMap.id : E × ℝ →ₗ[ℝ] E × ℝ).toAffineMap
    convert hf.convex_epigraph.affine_preimage A using 1
    ext ⟨w, r⟩; simp [A, sub_eq_add_neg, add_comm]

/-- Fenchel conjugate of a translated function:
`fenchelConj (translateFun a f) x = fenchelConj f x + (⟪x, a⟫_ℝ : EReal)`. -/
theorem fenchelConj_translateFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (f : E → EReal) (x : E) :
    fenchelConj (translateFun a f) x = fenchelConj f x + (⟪x, a⟫_ℝ : EReal) := by
  rw [fenchelConj_apply, fenchelConj_apply]
  simp only [translateFun_apply]
  have hreindex : (⨆ w : E, ((⟪x, w⟫_ℝ : EReal) - f (w - a))) =
      ⨆ u : E, ((⟪x, u + a⟫_ℝ : EReal) - f u) := by
    rw [← (Equiv.addRight a).iSup_comp]; simp
  rw [hreindex]
  have hterm (u : E) : ((⟪x, u + a⟫_ℝ : EReal) - f u) =
      (((⟪x, u⟫_ℝ : EReal) - f u) - ((-⟪x, a⟫_ℝ : ℝ) : EReal)) := by
    rw [inner_add_right, coe_add_sub_ereal]; simp [sub_eq_add_neg]
  simp_rw [hterm]
  rw [EReal.iSup_sub_coe]; simp [sub_eq_add_neg]

section FiniteDimensionalComposition

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Precomposing `f ∈ Γ₀(E)` with `L : F →ₗ[ℝ] E` stays in `Γ₀(F)` whenever
`0 ∈ intrinsicInterior ℝ (effDom f + LinearMap.range L)`. -/
theorem isGammaZero_comp_linear {f : E → EReal} (hf : IsGammaZero f) (L : F →ₗ[ℝ] E)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (effDom f + (LinearMap.range L : Set E))) :
    IsGammaZero (f ∘ L) := by
  obtain ⟨w, hw, _, ⟨u, rfl⟩, hwu⟩ := Set.mem_add.1 (intrinsicInterior_subset h0)
  have hu_dom : f (L (-u)) ≠ ⊤ := by
    have hLu : L (-u) = w := by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hwu).symm
    rwa [hLu]
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun v ↦ hf.ne_bot (L v), ⟨-u, hu_dom⟩⟩, ?_,
    hf.lowerSemicontinuous.comp L.continuous_of_finiteDimensional⟩
  exact hf.convex_epigraph.linear_preimage (L.prodMap LinearMap.id)

/-- Weak duality for linear precomposition: whenever `L.adjoint y = x`,
`fenchelConj (f ∘ L) x ≤ fenchelConj f y`. -/
theorem fenchelConj_comp_linear_le_of_adjoint_eq (f : E → EReal) (L : F →ₗ[ℝ] E) {x : F} {y : E}
    (hy : L.adjoint y = x) :
    fenchelConj (f ∘ L) x ≤ fenchelConj f y := by
  rw [fenchelConj_apply]
  refine iSup_le fun u ↦ ?_
  rw [← hy, LinearMap.adjoint_inner_left]
  exact sub_le_fenchelConj f (L u) y

/-- Attainment for the Fenchel conjugate of `f ∘ L`: if `f ∈ Γ₀(E)`,
`0 ∈ intrinsicInterior ℝ (effDom f + LinearMap.range L)`, and `x ∈ effDom (fenchelConj (f ∘ L))`,
then `∃ y : E, L.adjoint y = x ∧ fenchelConj (f ∘ L) x = fenchelConj f y`. -/
theorem fenchelConj_comp_linear_attained {f : E → EReal} (hf : IsGammaZero f) (L : F →ₗ[ℝ] E)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (effDom f + (LinearMap.range L : Set E))) {x : F}
    (hx : x ∈ effDom (fenchelConj (f ∘ L))) :
    ∃ y : E, L.adjoint y = x ∧ fenchelConj (f ∘ L) x = fenchelConj f y := by
  have hfL : IsGammaZero (f ∘ L) := isGammaZero_comp_linear hf L h0
  set r : ℝ := (fenchelConj (f ∘ L) x).toReal
  have hr_coe : fenchelConj (f ∘ L) x = (r : EReal) :=
    (EReal.coe_toReal hx (hfL.fenchelConj_ne_bot x)).symm
  let p : E → EReal := fun z ↦ ⨅ u : F, (f (z + L u) - (⟪x, u⟫_ℝ : EReal))
  have hp0 : p 0 = ((-r : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
    · refine EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hs
      have hlt : ((-s : ℝ) : EReal) < fenchelConj (f ∘ L) x := by
        rw [hr_coe, EReal.coe_lt_coe_iff]; linarith
      rw [fenchelConj_apply, lt_iSup_iff] at hlt
      obtain ⟨u, hu⟩ := hlt
      refine (iInf_le _ u).trans ?_
      simp only [zero_add, Function.comp_apply] at hu ⊢
      refine sub_coe_le_coe_iff.2 ?_
      induction hfu : f (L u) with
      | bot => exact (hf.ne_bot (L u) hfu).elim
      | coe t => rw [hfu] at hu; norm_cast at hu ⊢; linarith
      | top => rw [hfu] at hu; simp at hu
    · have hle : (⟪x, u⟫_ℝ : EReal) - f (L u) ≤ (r : EReal) :=
        hr_coe ▸ sub_le_fenchelConj (f ∘ L) u x
      simp only [zero_add] at hle ⊢
      refine coe_le_sub_coe_iff.2 ?_
      induction hfu : f (L u) with
      | bot => exact (hf.ne_bot (L u) hfu).elim
      | coe t => rw [hfu] at hle; norm_cast at hle ⊢; linarith
      | top => exact le_top
  have hp_conv : Convex ℝ {q : E × ℝ | p q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hq₁ hq₂ ⊢
    refine EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hs
    set ε : ℝ := s - (a * q₁.2 + b * q₂.2)
    have hε : 0 < ε := sub_pos.2 hs
    have hq₁_lt : p q₁.1 < ((q₁.2 + ε : ℝ) : EReal) :=
      hq₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right q₁.2 hε))
    have hq₂_lt : p q₂.1 < ((q₂.2 + ε : ℝ) : EReal) :=
      hq₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right q₂.2 hε))
    obtain ⟨u₁, hu₁⟩ := iInf_lt_iff.1 hq₁_lt
    obtain ⟨u₂, hu₂⟩ := iInf_lt_iff.1 hq₂_lt
    have hfu₁ : f (q₁.1 + L u₁) ≤ ((q₁.2 + ε + ⟪x, u₁⟫_ℝ : ℝ) : EReal) :=
      sub_coe_le_coe_iff.1 hu₁.le
    have hfu₂ : f (q₂.1 + L u₂) ≤ ((q₂.2 + ε + ⟪x, u₂⟫_ℝ : ℝ) : EReal) :=
      sub_coe_le_coe_iff.1 hu₂.le
    set u : F := a • u₁ + b • u₂
    have hzL : a • q₁.1 + b • q₂.1 + L u = a • (q₁.1 + L u₁) + b • (q₂.1 + L u₂) := by
      simp only [u, map_add, map_smul]; module
    have hcomb := hf.convex_epigraph (x := (q₁.1 + L u₁, q₁.2 + ε + ⟪x, u₁⟫_ℝ))
      (y := (q₂.1 + L u₂, q₂.2 + ε + ⟪x, u₂⟫_ℝ)) hfu₁ hfu₂ ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, ← hzL] at hcomb
    have hlin : a * (q₁.2 + ε + ⟪x, u₁⟫_ℝ) + b * (q₂.2 + ε + ⟪x, u₂⟫_ℝ) = s + ⟪x, u⟫_ℝ := by
      have hε_ab : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
      simp only [u, inner_add_right, real_inner_smul_right, ε] at hε_ab ⊢; linarith
    rw [hlin] at hcomb
    exact (iInf_le _ u).trans (sub_coe_le_coe_iff.2 hcomb)
  have hp_dom : effDom p = effDom f + (LinearMap.range L : Set E) := by
    ext z
    simp only [effDom, p, mem_ofPred_eq, ne_eq, iInf_eq_top, sub_coe_eq_top_iff, not_forall,
      Set.mem_add, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨z + L u, hu, -L u, ⟨-u, map_neg L u⟩, by abel⟩
    · rintro ⟨w, hw, _, ⟨u, rfl⟩, rfl⟩; exact ⟨-u, by simpa [map_neg] using hw⟩
  have hp_bot : ∀ z : E, p z ≠ ⊥ := by
    intro z hz_bot
    have hz_dom : z ∈ effDom f + (LinearMap.range L : Set E) := by
      rw [← hp_dom, mem_effDom_iff, hz_bot]; exact bot_ne_top
    have hv_dir : -z ∈ (affineSpan ℝ (effDom f + (LinearMap.range L : Set E))).direction := by
      rw [direction_affineSpan]
      simpa using vsub_mem_vectorSpan ℝ (intrinsicInterior_subset h0) hz_dom
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0 hv_dir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    replace hε_pos : 0 < ε := mem_Ioi.1 hε_pos
    rw [zero_add, smul_neg, ← hp_dom] at hε_mem
    set m : ℝ := if p (-(ε • z)) = ⊥ then 0 else (p (-(ε • z))).toReal
    have hm_le : p (-(ε • z)) ≤ (m : EReal) := by
      by_cases h : p (-(ε • z)) = ⊥
      · rw [h]; exact bot_le
      · simp only [m, h, ↓reduceIte]; exact EReal.le_coe_toReal hε_mem
    have h1e : 1 + ε ≠ 0 := by positivity
    set a : ℝ := 1 / (1 + ε)
    set b : ℝ := ε / (1 + ε)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : a + b = 1 := by simp only [a, b]; rw [← add_div, div_self h1e]
    have hcomb0 : a • (-(ε • z)) + b • z = 0 := by
      rw [smul_neg, smul_smul, ← neg_smul, ← add_smul]
      have h0coeff : -(a * ε) + b = 0 := by
        simp only [a, b]; rw [div_mul_eq_mul_div, one_mul, neg_add_cancel]
      rw [h0coeff, zero_smul]
    set t₂ : ℝ := (-r - 1 - a * m) / b
    have ht₂ : p z ≤ (t₂ : EReal) := by rw [hz_bot]; exact bot_le
    have h0_le := hp_conv (x := (-(ε • z), m)) (y := (z, t₂)) hm_le ht₂ ha.le hb.le hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, hcomb0, hp0, EReal.coe_le_coe_iff] at h0_le
    linarith [mul_div_cancel₀ (-r - 1 - a * m) hb.ne']
  obtain ⟨y, hy_sub⟩ :=
    nonempty_subdiff_of_mem_intrinsicInterior hp_conv hp_bot (hp_dom.symm ▸ h0)
  have hineq (w : E) (u : F) :
      ((-r + ⟪y, w⟫_ℝ + ⟪x - L.adjoint y, u⟫_ℝ : ℝ) : EReal) ≤ f w := by
    have hz := (mem_subdiff_iff.1 hy_sub).2.2 (w - L u)
    have hzu : p (w - L u) ≤ f w - (⟪x, u⟫_ℝ : EReal) := by
      simpa only [sub_add_cancel] using
        iInf_le (fun v : F ↦ f (w - L u + L v) - (⟪x, v⟫_ℝ : EReal)) u
    have h1 : ((-r + ⟪y, w - L u⟫_ℝ : ℝ) : EReal) ≤ f w - (⟪x, u⟫_ℝ : EReal) := by
      simpa only [hp0, sub_zero, ← EReal.coe_add] using hz.trans hzu
    have h2 : ((-r + ⟪y, w - L u⟫_ℝ + ⟪x, u⟫_ℝ : ℝ) : EReal) ≤ f w := coe_le_sub_coe_iff.1 h1
    have hlin : -r + ⟪y, w - L u⟫_ℝ + ⟪x, u⟫_ℝ = -r + ⟪y, w⟫_ℝ + ⟪x - L.adjoint y, u⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left, LinearMap.adjoint_inner_left]; ring
    rwa [hlin] at h2
  have hadj : L.adjoint y = x := by
    by_contra hne
    have hnsq_pos : 0 < ‖x - L.adjoint y‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))) 2
    obtain ⟨w₀, hw₀⟩ := hf.effDom_nonempty
    set fw₀ : ℝ := (f w₀).toReal
    set t : ℝ := (fw₀ + r - ⟪y, w₀⟫_ℝ + 1) / ‖x - L.adjoint y‖ ^ 2
    have htest := hineq w₀ (t • (x - L.adjoint y))
    rw [← EReal.coe_toReal hw₀ (hf.ne_bot w₀), EReal.coe_le_coe_iff,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at htest
    linarith [div_mul_cancel₀ (fw₀ + r - ⟪y, w₀⟫_ℝ + 1) hnsq_pos.ne']
  have hconj_le : fenchelConj f y ≤ fenchelConj (f ∘ L) x := by
    rw [hr_coe, fenchelConj_apply]
    refine iSup_le fun w ↦ EReal.coe_sub_le_comm.2 ?_
    have hw := hineq w 0
    simp only [inner_zero_right, add_zero] at hw
    exact le_trans (by rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 (by linarith)) hw
  exact ⟨y, hadj, le_antisymm (fenchelConj_comp_linear_le_of_adjoint_eq f L hadj) hconj_le⟩

/-- Fenchel conjugate of a linear precomposition:
`fenchelConj (f ∘ L) x = ⨅ (y : E) (_ : L.adjoint y = x), fenchelConj f y`. -/
theorem fenchelConj_comp_linear {f : E → EReal} (hf : IsGammaZero f) (L : F →ₗ[ℝ] E)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (effDom f + (LinearMap.range L : Set E))) (x : F) :
    fenchelConj (f ∘ L) x = ⨅ (y : E) (_ : L.adjoint y = x), fenchelConj f y := by
  have hweak : fenchelConj (f ∘ L) x ≤ ⨅ (y : E) (_ : L.adjoint y = x), fenchelConj f y :=
    le_iInf₂ fun y hy ↦ fenchelConj_comp_linear_le_of_adjoint_eq f L hy
  refine le_antisymm hweak ?_
  by_cases hx : x ∈ effDom (fenchelConj (f ∘ L))
  · obtain ⟨y, hy, heq⟩ := fenchelConj_comp_linear_attained hf L h0 hx
    exact (iInf₂_le y hy).trans_eq heq.symm
  · rw [mem_effDom_iff, not_not] at hx
    rw [hx] at hweak ⊢
    rw [top_le_iff.1 hweak]

omit [FiniteDimensional ℝ F] in
private lemma zero_mem_intrinsicInterior_translateFun {g : E → EReal} (hg : IsGammaZero g)
    (L : F →ₗ[ℝ] E) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range L : Set E)) :
    (0 : E) ∈ intrinsicInterior ℝ (effDom (translateFun (-a) g) + (LinearMap.range L : Set E)) := by
  rw [intrinsicInterior_add (isGammaZero_translateFun (-a) hg).convex_effDom
    (LinearMap.range L).convex, effDom_translateFun, intrinsicInterior_vadd,
    intrinsicInterior_submodule]
  obtain ⟨w, hw, z, hz, hwz⟩ := Set.mem_add.1 ha
  exact Set.mem_add.2 ⟨-a + w, ⟨w, hw, rfl⟩, z, hz, by rw [← hwz]; abel⟩

/-- Affine-precomposition preservation of `Γ₀`: if `g ∈ Γ₀(E)` and
`a ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range L`, then `u ↦ g (a + L u)` is in `Γ₀(F)`. -/
theorem isGammaZero_translate_comp_linear {g : E → EReal} (hg : IsGammaZero g) (L : F →ₗ[ℝ] E)
    {a : E} (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range L : Set E)) :
    IsGammaZero (fun u : F ↦ g (a + L u)) := by
  have hfeq : (fun u : F ↦ g (a + L u)) = translateFun (-a) g ∘ L := by
    ext u; simp [sub_eq_add_neg, add_comm]
  exact hfeq ▸ isGammaZero_comp_linear (isGammaZero_translateFun (-a) hg) L
    (zero_mem_intrinsicInterior_translateFun hg L ha)

/-- Affine-composition subdifferential chain rule: if `g ∈ Γ₀(E)` and
`a ∈ intrinsicInterior ℝ (effDom g) + LinearMap.range L`, then
`subdiff (fun v ↦ g (a + L v)) u = L.adjoint '' subdiff g (a + L u)`. -/
theorem subdiff_translate_comp_linear {g : E → EReal} (hg : IsGammaZero g) (L : F →ₗ[ℝ] E)
    {a : E} (ha : a ∈ intrinsicInterior ℝ (effDom g) + (LinearMap.range L : Set E)) (u : F) :
    subdiff (fun v : F ↦ g (a + L v)) u = L.adjoint '' subdiff g (a + L u) := by
  let f : E → EReal := translateFun (-a) g
  have hf : IsGammaZero f := isGammaZero_translateFun (-a) hg
  have h0 := zero_mem_intrinsicInterior_translateFun hg L ha
  have hψ : (fun v : F ↦ g (a + L v)) = f ∘ L := by ext v; simp [f, sub_eq_add_neg, add_comm]
  ext x; rw [hψ, Set.mem_image]; constructor
  · intro hx
    have hx_dom : x ∈ effDom (fenchelConj (f ∘ L)) :=
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ F) hx
    obtain ⟨y, hy_adj, hy_conj⟩ := fenchelConj_comp_linear_attained hf L h0 hx_dom
    refine ⟨y, ?_, hy_adj⟩
    have hfy := mem_subdiff_iff_add_fenchelConj_eq.1 hx
    rw [hy_conj, fenchelConj_translateFun (-a) g y, inner_neg_right, EReal.coe_neg,
      ← sub_eq_add_neg] at hfy
    have hswap : (f ∘ L) u + (fenchelConj g y - (⟪y, a⟫_ℝ : EReal)) =
        g (a + L u) + fenchelConj g y - (⟪y, a⟫_ℝ : EReal) := by
      have hfu : (f ∘ L) u = g (a + L u) := by simp [f, sub_eq_add_neg, add_comm]
      rw [hfu, add_comm (g (a + L u)), EReal.sub_coe_add_eq_add_sub, add_comm (fenchelConj g y)]
    rw [hswap, EReal.sub_coe_eq_iff_eq_add_coe, ← hy_adj, LinearMap.adjoint_inner_left,
      ← EReal.coe_add, ← inner_add_right, add_comm (L u) a] at hfy
    exact mem_subdiff_iff_add_fenchelConj_eq.2 hfy
  · rintro ⟨y, hy_sub, rfl⟩
    rw [← hψ, mem_subdiff_iff]
    obtain ⟨hbot, htop, hineq⟩ := mem_subdiff_iff.1 hy_sub
    refine ⟨hbot, htop, fun v ↦ ?_⟩
    have hinner : ⟪L.adjoint y, v - u⟫_ℝ = ⟪y, (a + L v) - (a + L u)⟫_ℝ := by
      rw [LinearMap.adjoint_inner_left, show a + L v - (a + L u) = L (v - u) by rw [map_sub]; abel]
    exact hinner ▸ hineq (a + L v)

end FiniteDimensionalComposition

section MirrorSubdiffLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reduced potential `φ(u) = h^*(a + M^{1/2} u) - ⟪(M†)^{1/2} q, u⟫_ℝ` governing the rescaled
subgradient-flow formulation of a mirror flow with potential `h` and quadratic loss operator `M`. -/
noncomputable def mirrorReducedPotential (h : E → EReal) (M : E →ₗ[ℝ] E) (q a u : E) : EReal :=
  fenchelConj h (a + psdSqrt M u) - (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal)
/-- Defining formula of `mirrorReducedPotential`. -/
theorem mirrorReducedPotential_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q a u : E) :
    mirrorReducedPotential h M q a u =
      fenchelConj h (a + psdSqrt M u) - (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal) := (rfl)
/-- Pointwise evaluation of `mirrorReducedPotential`. -/
@[simp, grind =] theorem mirrorReducedPotential_apply (h : E → EReal) (M : E →ₗ[ℝ] E) (q a u : E) :
    mirrorReducedPotential h M q a u =
      fenchelConj h (a + psdSqrt M u) - (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal) := (rfl)

/-- Under `h ∈ Γ₀(E)`, `IsSymmPSD M`, and
`a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + LinearMap.range M`, the functional
`u ↦ fenchelConj h (a + psdSqrt M u) - ⟪psdPinverseSqrt M q, u⟫_ℝ` belongs to `Γ₀(E)`. -/
theorem isGammaZero_fenchelConj_psdSqrt_sub_inner {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) :
    IsGammaZero
      (fun u : E ↦ fenchelConj h (a + psdSqrt M u) - (⟪psdPinverseSqrt M q, u⟫_ℝ : EReal)) := by
  have ha' : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range (psdSqrt M) : Set E) := by rwa [range_psdSqrt hM]
  let ψ : E → EReal := fun u ↦ fenchelConj h (a + psdSqrt M u)
  have hψ : IsGammaZero ψ := isGammaZero_translate_comp_linear hh.fenchelConj (psdSqrt M) ha'
  refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2
    ⟨fun u ↦ sub_coe_eq_bot_iff.not.2 (hψ.ne_bot u), ?_⟩, ?_,
    lowerSemicontinuous_sub_coe hψ.lowerSemicontinuous (continuous_const.inner continuous_id)⟩
  · obtain ⟨u₀, hu₀⟩ := hψ.effDom_nonempty; exact ⟨u₀, sub_coe_eq_top_iff.not.2 hu₀⟩
  · convert (TauCeti.convex_epigraph_add_affine_iff (f := ψ) (innerₗ E)
      (-psdPinverseSqrt M q) 0).2 hψ.convex_epigraph using 1
    ext ⟨u, r⟩; simp [ψ, innerₗ_apply_apply, real_inner_comm, sub_eq_add_neg]

/-- `mirrorReducedPotential h M q a` belongs to `Γ₀(E)` under
`a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + LinearMap.range M`. -/
theorem isGammaZero_mirrorReducedPotential {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) :
    IsGammaZero (mirrorReducedPotential h M q a) :=
  isGammaZero_fenchelConj_psdSqrt_sub_inner hh hM q ha

/-- Subdifferential formula for the reduced mirror-flow potential: under `h ∈ Γ₀(E)`,
`IsSymmPSD M`, and `a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + LinearMap.range M`,
`subdiff (fun v ↦ fenchelConj h (a + psdSqrt M v) - ⟪psdPinverseSqrt M q, v⟫_ℝ) u =
  (fun y ↦ psdSqrt M y - psdPinverseSqrt M q) '' subdiff (fenchelConj h) (a + psdSqrt M u)`. -/
theorem subdiff_fenchelConj_psdSqrt_sub_inner {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) (u : E) :
    subdiff
        (fun v : E ↦ fenchelConj h (a + psdSqrt M v) - (⟪psdPinverseSqrt M q, v⟫_ℝ : EReal)) u =
      (fun y : E ↦ psdSqrt M y - psdPinverseSqrt M q) ''
        subdiff (fenchelConj h) (a + psdSqrt M u) := by
  have ha' : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range (psdSqrt M) : Set E) := by rwa [range_psdSqrt hM]
  have hchain := subdiff_translate_comp_linear hh.fenchelConj (psdSqrt M) ha' u
  rw [(isSymmPSD_psdSqrt hM).adjoint_eq] at hchain
  have hrew : (fun v : E ↦ fenchelConj h (a + psdSqrt M v) - (⟪psdPinverseSqrt M q, v⟫_ℝ : EReal)) =
      fun v : E ↦ fenchelConj h (a + psdSqrt M v) +
        ((innerₗ E v (-psdPinverseSqrt M q) + 0 : ℝ) : EReal) := by
    ext v; simp [innerₗ_apply_apply, real_inner_comm, sub_eq_add_neg]
  ext z; rw [hrew, subdiff_def, TauCeti.mem_subdifferential_add_affine_iff, ← subdiff_def, hchain]
  simp only [sub_neg_eq_add, Set.mem_image]; constructor
  · rintro ⟨y, hy, hyz⟩; exact ⟨y, hy, sub_eq_iff_eq_add.2 hyz⟩
  · rintro ⟨y, hy, hyz⟩; exact ⟨y, hy, sub_eq_iff_eq_add.1 hyz⟩

/-- Subdifferential formula stated directly for `mirrorReducedPotential h M q a`. -/
theorem subdiff_mirrorReducedPotential {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) {a : E}
    (ha : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) (u : E) :
    subdiff (mirrorReducedPotential h M q a) u =
      (fun y : E ↦ psdSqrt M y - psdPinverseSqrt M q) ''
        subdiff (fenchelConj h) (a + psdSqrt M u) :=
  subdiff_fenchelConj_psdSqrt_sub_inner hh hM q ha u

end MirrorSubdiffLemma

/-! ### Explicit specializations to `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ` -/

section EuclideanMatrixSpecializations

variable {d : ℕ}

/-- Euclidean specialization of the translation conjugate identity on `EuclideanSpace ℝ (Fin d)`. -/
theorem fenchelConj_translateFun_euclidean (a : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (translateFun a f) x = fenchelConj f x + (⟪x, a⟫_ℝ : EReal) :=
  fenchelConj_translateFun a f x
/-- Matrix specialization of `Γ₀`-preservation under linear precomposition on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isGammaZero_comp_toEuclideanLin {f : EuclideanSpace ℝ (Fin d) → EReal} (hf : IsGammaZero f)
    (L : Matrix (Fin d) (Fin d) ℝ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
      intrinsicInterior ℝ (effDom f + (LinearMap.range L.toEuclideanLin : Set _))) :
    IsGammaZero (f ∘ L.toEuclideanLin) := isGammaZero_comp_linear hf L.toEuclideanLin h0
/-- Matrix specialization of the Fenchel conjugate composition formula on
`EuclideanSpace ℝ (Fin d)` with `L.transpose`. -/
theorem fenchelConj_comp_toEuclideanLin {f : EuclideanSpace ℝ (Fin d) → EReal} (hf : IsGammaZero f)
    (L : Matrix (Fin d) (Fin d) ℝ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
      intrinsicInterior ℝ (effDom f + (LinearMap.range L.toEuclideanLin : Set _)))
    (x : EuclideanSpace ℝ (Fin d)) :
    fenchelConj (f ∘ L.toEuclideanLin) x =
      ⨅ (y : EuclideanSpace ℝ (Fin d)) (_ : L.transpose.toEuclideanLin y = x), fenchelConj f y := by
  simpa only [adjoint_toEuclideanLin] using fenchelConj_comp_linear hf L.toEuclideanLin h0 x
/-- Matrix specialization of attainment for `fenchelConj (f ∘ L.toEuclideanLin)` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem fenchelConj_comp_toEuclideanLin_attained {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hf : IsGammaZero f) (L : Matrix (Fin d) (Fin d) ℝ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
      intrinsicInterior ℝ (effDom f + (LinearMap.range L.toEuclideanLin : Set _)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom (fenchelConj (f ∘ L.toEuclideanLin))) :
    ∃ y : EuclideanSpace ℝ (Fin d), L.transpose.toEuclideanLin y = x ∧
      fenchelConj (f ∘ L.toEuclideanLin) x = fenchelConj f y := by
  simpa only [adjoint_toEuclideanLin] using
    fenchelConj_comp_linear_attained hf L.toEuclideanLin h0 hx
/-- Matrix specialization of `Γ₀`-membership for the reduced mirror-flow potential on
`EuclideanSpace ℝ (Fin d)`, written with `CFC.sqrt M` and `CFC.sqrt M.covariancePseudoInverse`. -/
theorem isGammaZero_fenchelConj_sqrt_sub_inner_matrix {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (q : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _)) :
    IsGammaZero (fun u : EuclideanSpace ℝ (Fin d) ↦
      fenchelConj h (a + (CFC.sqrt M).toEuclideanLin u) -
        (⟪(CFC.sqrt M.covariancePseudoInverse).toEuclideanLin q, u⟫_ℝ : EReal)) := by
  have h := isGammaZero_fenchelConj_psdSqrt_sub_inner hh (isSymmPSD_toEuclideanLin hM) q ha
  rwa [psdSqrt_toEuclideanLin hM, psdPinverseSqrt_toEuclideanLin hM] at h
/-- Matrix specialization of the reduced mirror-flow subdifferential formula on
`EuclideanSpace ℝ (Fin d)`, written with `CFC.sqrt M` and `CFC.sqrt M.covariancePseudoInverse`. -/
theorem subdiff_fenchelConj_sqrt_sub_inner_matrix {h : EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (q : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _)) (u : EuclideanSpace ℝ (Fin d)) :
    subdiff (fun v : EuclideanSpace ℝ (Fin d) ↦
      fenchelConj h (a + (CFC.sqrt M).toEuclideanLin v) -
        (⟪(CFC.sqrt M.covariancePseudoInverse).toEuclideanLin q, v⟫_ℝ : EReal)) u =
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (CFC.sqrt M).toEuclideanLin y - (CFC.sqrt M.covariancePseudoInverse).toEuclideanLin q) ''
          subdiff (fenchelConj h) (a + (CFC.sqrt M).toEuclideanLin u) := by
  have h := subdiff_fenchelConj_psdSqrt_sub_inner hh (isSymmPSD_toEuclideanLin hM) q ha u
  rwa [psdSqrt_toEuclideanLin hM, psdPinverseSqrt_toEuclideanLin hM] at h

end EuclideanMatrixSpecializations

end ConjugatesAndSubdiffs

end Papers.arxiv_2606_23198

end

end
