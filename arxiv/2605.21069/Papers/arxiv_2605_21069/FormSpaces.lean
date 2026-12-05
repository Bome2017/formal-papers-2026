module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2605_21069.SimplicialComplex

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Weighted `ℓᵖ(Σ, m)` Spaces, Quadratic Forms, and Simplicial Laplacians

This module formalizes the Hilbert-space and unbounded-operator setup of Section 2.1 of Bartmann
and Keller, *The complex property of the boundary operator on simplicial complexes*
(`arXiv:2605.21069`):

- Weighted discrete measure `simplexMeasure W` and Banach/Hilbert spaces `lpForm W p` and
  `L2Form W = MeasureTheory.Lp ℂ 2 (simplexMeasure W)` with inner product
  `⟪f, g⟫_ℂ = ∑_{τ} m(τ) \overline{f(τ)} g(τ)`, inclusion `ℓ² ⊆ D(∂)`, and density of `C_c(\Sigma)`.
- Up-, down-, and Hodge quadratic forms `𝒬⁺`, `𝒬⁻`, `𝒬ᴴ` and their Dirichlet and Neumann
  domains `D(Q^\circ_D) ≤ D(Q^\circ_N)`.
- Dirichlet and Neumann operators `δ_D`, `δ_N`, `∂_D`, `∂_N`, `(δ + ∂)_D`, `(δ + ∂)_N` as
  `LinearPMap`s and the six self-adjoint simplicial Laplacians `Δ^\circ_D` and `Δ^\circ_N`.

## Main declarations

- `Papers.arxiv_2605_21069.simplexMeasure`, `Papers.arxiv_2605_21069.lpForm`,
  `Papers.arxiv_2605_21069.L2Form`, `Papers.arxiv_2605_21069.inner_l2Form_eq_tsum`,
  `Papers.arxiv_2605_21069.l2Form_mem_boundaryDom`,
  `Papers.arxiv_2605_21069.denseRange_finsuppToL2`.
- `Papers.arxiv_2605_21069.energyPlus`, `Papers.arxiv_2605_21069.energyMinus`,
  `Papers.arxiv_2605_21069.energyHodge`, `Papers.arxiv_2605_21069.deltaN`,
  `Papers.arxiv_2605_21069.deltaD`, `Papers.arxiv_2605_21069.boundaryN`,
  `Papers.arxiv_2605_21069.boundaryD`, `Papers.arxiv_2605_21069.diracN`,
  `Papers.arxiv_2605_21069.diracD`, `Papers.arxiv_2605_21069.laplacianPlusD`,
  `Papers.arxiv_2605_21069.laplacianMinusD`, `Papers.arxiv_2605_21069.laplacianHodgeD`,
  `Papers.arxiv_2605_21069.laplacianPlusN`, `Papers.arxiv_2605_21069.laplacianMinusN`,
  `Papers.arxiv_2605_21069.laplacianHodgeN`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 2.1 (lines 115–138).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_21069

section HilbertSpaces

variable {X : Type*} {K : PreAbstractSimplicialComplex X} (W : WeightedSimplicialComplex K)

/-- Discrete measurable space on `W.Simplex`. -/
scoped instance instMeasurableSpaceSimplex :
    MeasurableSpace W.Simplex := ⊤

/-- Weighted counting measure `m` on `W.Simplex`, defined via `Measure.count.withDensity` so it
works for vertex sets `X` of arbitrary cardinality. -/
def simplexMeasure : Measure W.Simplex :=
  Measure.count.withDensity (fun τ : W.Simplex ↦ ENNReal.ofReal (W.weight τ.1))

/-- Every singleton `{τ}` has positive finite measure `ENNReal.ofReal (W.weight τ.1)` under
`simplexMeasure W`. -/
@[simp]
theorem simplexMeasure_singleton (τ : W.Simplex) :
    simplexMeasure W {τ} = ENNReal.ofReal (W.weight τ.1) := by
  rw [simplexMeasure, withDensity_apply _ MeasurableSet.of_discrete, lintegral_singleton]
  simp

/-- A property holds almost everywhere with respect to `simplexMeasure W` if and only if it holds
for every active simplex `τ : W.Simplex`. -/
@[simp]
theorem ae_simplexMeasure_iff {p : W.Simplex → Prop} :
    (∀ᵐ τ ∂simplexMeasure W, p τ) ↔ ∀ τ : W.Simplex, p τ := by
  rw [simplexMeasure, ae_withDensity_iff Measurable.of_discrete, Measure.ae_count_iff]
  refine ⟨fun h τ ↦ h τ (ENNReal.ofReal_pos.mpr (W.weight_pos_simplex τ)).ne',
    fun h τ _ ↦ h τ⟩

/-- Weighted Banach space `ℓᵖ(\Sigma, m)` for `p ∈ [1, ∞]`. -/
abbrev lpForm (p : ℝ≥0∞) : Type _ :=
  MeasureTheory.Lp ℂ p (simplexMeasure W)

/-- Weighted Hilbert space `ℓ²(\Sigma, m)` of square-summable complex cochains. -/
abbrev L2Form : Type _ :=
  MeasureTheory.Lp ℂ 2 (simplexMeasure W)

/-- Two elements of `lpForm W p` are equal if and only if they agree pointwise on `W.Simplex`. -/
theorem lpForm_ext_iff {p : ℝ≥0∞} {f g : lpForm W p} :
    f = g ↔ ∀ τ : W.Simplex, (f : W.Simplex → ℂ) τ = (g : W.Simplex → ℂ) τ := by
  rw [Lp.ext_iff, Filter.EventuallyEq, ae_simplexMeasure_iff]

/-- Pointwise addition on `lpForm W p`. -/
theorem lpForm_add_apply {p : ℝ≥0∞} (f g : lpForm W p) (τ : W.Simplex) :
    ((f + g : lpForm W p) : W.Simplex → ℂ) τ =
      (f : W.Simplex → ℂ) τ + (g : W.Simplex → ℂ) τ :=
  (ae_simplexMeasure_iff W).mp (Lp.coeFn_add f g) τ

/-- Pointwise scalar multiplication on `lpForm W p`. -/
@[simp]
theorem lpForm_smul_apply {p : ℝ≥0∞} (c : ℂ) (f : lpForm W p) (τ : W.Simplex) :
    ((c • f : lpForm W p) : W.Simplex → ℂ) τ = c * (f : W.Simplex → ℂ) τ :=
  (ae_simplexMeasure_iff W).mp (Lp.coeFn_smul c f) τ

/-- Pointwise subtraction on `lpForm W p`. -/
theorem lpForm_sub_apply {p : ℝ≥0∞} (f g : lpForm W p) (τ : W.Simplex) :
    ((f - g : lpForm W p) : W.Simplex → ℂ) τ =
      (f : W.Simplex → ℂ) τ - (g : W.Simplex → ℂ) τ :=
  (ae_simplexMeasure_iff W).mp (Lp.coeFn_sub f g) τ

/-- Pointwise zero on `lpForm W p`. -/
theorem lpForm_zero_apply {p : ℝ≥0∞} (τ : W.Simplex) :
    ((0 : lpForm W p) : W.Simplex → ℂ) τ = 0 :=
  (ae_simplexMeasure_iff W).mp (Lp.coeFn_zero ℂ p (simplexMeasure W)) τ

/-- `∑' i, ENNReal.ofReal (a i) < ⊤` iff `Summable a` for nonnegative `a : ι → ℝ`. -/
theorem tsum_ofReal_lt_top_iff_summable {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑' i, ENNReal.ofReal (a i)) < ⊤ ↔ Summable a := by
  have heq : (fun i ↦ ENNReal.ofReal (a i)) = (fun i ↦ (Real.toNNReal (a i) : ℝ≥0∞)) := rfl
  rw [lt_top_iff_ne_top, heq, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  refine summable_congr fun i ↦ Real.coe_toNNReal (a i) (ha i)

/-- Lebesgue integral of `g : W.Simplex → ℝ≥0∞` against `simplexMeasure W`. -/
theorem lintegral_simplexMeasure (g : W.Simplex → ℝ≥0∞) :
    ∫⁻ τ, g τ ∂simplexMeasure W = ∑' τ : W.Simplex, ENNReal.ofReal (W.weight τ.1) * g τ := by
  rw [simplexMeasure, lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete
    Measurable.of_discrete]
  exact lintegral_count _

/-- Characterization of `MemLp f 1 (simplexMeasure W)` via summability of `m(τ) ‖f(τ)‖`. -/
theorem memLp_one_iff_summable (f : W.Simplex → ℂ) :
    MemLp f 1 (simplexMeasure W) ↔
      Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖f τ‖) := by
  rw [memLp_one_iff_integrable, Integrable, and_iff_right
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, HasFiniteIntegral,
    lintegral_simplexMeasure]
  have hconv : ∀ τ : W.Simplex, ENNReal.ofReal (W.weight τ.1) * ‖f τ‖ₑ =
      ENNReal.ofReal (W.weight τ.1 * ‖f τ‖) := by
    intro τ
    rw [← ofReal_norm, ENNReal.ofReal_mul (W.weight_pos_simplex τ).le]
  simp_rw [hconv]
  exact tsum_ofReal_lt_top_iff_summable fun τ ↦
    mul_nonneg (W.weight_pos_simplex τ).le (norm_nonneg _)

/-- Characterization of `MemLp f 2 (simplexMeasure W)` via summability of `m(τ) ‖f(τ)‖²`. -/
theorem memLp_two_iff_summable (f : W.Simplex → ℂ) :
    MemLp f 2 (simplexMeasure W) ↔
      Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖f τ‖ ^ 2) := by
  have haesm : AEStronglyMeasurable f (simplexMeasure W) :=
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop haesm,
    lintegral_simplexMeasure]
  have hconv : ∀ τ : W.Simplex, ENNReal.ofReal (W.weight τ.1) * ‖f τ‖ₑ ^ (2 : ℝ≥0∞).toReal =
      ENNReal.ofReal (W.weight τ.1 * ‖f τ‖ ^ 2) := by
    intro τ
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := rfl
    rw [h2, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (W.weight_pos_simplex τ).le]
  simp_rw [hconv]
  exact tsum_ofReal_lt_top_iff_summable fun τ ↦
    mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)

/-- Construct an element of `L2Form W` from a square-summable function `f : W.Simplex → ℂ`. -/
def toL2Form (f : W.Simplex → ℂ)
    (hf : Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖f τ‖ ^ 2)) : L2Form W :=
  ((memLp_two_iff_summable W f).mpr hf).toLp f

/-- Pointwise evaluation of `toL2Form`. -/
@[simp]
theorem toL2Form_apply (f : W.Simplex → ℂ)
    (hf : Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖f τ‖ ^ 2)) (τ : W.Simplex) :
    (toL2Form W f hf : W.Simplex → ℂ) τ = f τ :=
  (ae_simplexMeasure_iff W).mp (((memLp_two_iff_summable W f).mpr hf).coeFn_toLp) τ

/-- Every `f : L2Form W` has square-summable coordinates `∑_τ m(τ) ‖f(τ)‖² < ∞`. -/
theorem summable_l2Form (f : L2Form W) :
    Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖(f : W.Simplex → ℂ) τ‖ ^ 2) :=
  (memLp_two_iff_summable W (f : W.Simplex → ℂ)).mp (Lp.memLp f)

/-- Squared norm formula `‖f‖² = ∑_{τ} m(τ) ‖f(τ)‖²` on `L2Form W`. -/
theorem norm_sq_l2Form_eq_tsum (f : L2Form W) :
    ‖f‖ ^ 2 = ∑' τ : W.Simplex, W.weight τ.1 * ‖(f : W.Simplex → ℂ) τ‖ ^ 2 := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have haesm : AEStronglyMeasurable (f : W.Simplex → ℂ) (simplexMeasure W) :=
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop haesm, lintegral_simplexMeasure]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := rfl
  rw [h2, one_div, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hconv : ∀ τ : W.Simplex,
      ENNReal.ofReal (W.weight τ.1) * ‖(f : W.Simplex → ℂ) τ‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (W.weight τ.1 * ‖(f : W.Simplex → ℂ) τ‖ ^ 2) := by
    intro τ
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (W.weight_pos_simplex τ).le]
  simp_rw [hconv]
  have hsum := summable_l2Form W f
  have hnn : ∀ τ : W.Simplex, 0 ≤ W.weight τ.1 * ‖(f : W.Simplex → ℂ) τ‖ ^ 2 :=
    fun τ ↦ mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Inner product formula `⟪f, g⟫_ℂ = ∑_{τ} m(τ) \overline{f(τ)} g(τ)` on `L2Form W`. -/
theorem inner_l2Form_eq_tsum (f g : L2Form W) :
    ⟪f, g⟫_ℂ = ∑' τ : W.Simplex,
      (W.weight τ.1 : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) * (g : W.Simplex → ℂ) τ := by
  have hpol := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) f g
  simp only [RCLike.I_to_complex] at hpol
  have hs1 : Summable (fun τ : W.Simplex ↦
      ((W.weight τ.1 * ‖((f + g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_l2Form W (f + g))
  have hs2 : Summable (fun τ : W.Simplex ↦
      ((W.weight τ.1 * ‖((f - g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_l2Form W (f - g))
  have hs3 : Summable (fun τ : W.Simplex ↦
      ((W.weight τ.1 * ‖((f + Complex.I • g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_l2Form W (f + Complex.I • g))
  have hs4 : Summable (fun τ : W.Simplex ↦
      ((W.weight τ.1 * ‖((f - Complex.I • g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_l2Form W (f - Complex.I • g))
  have h1 : (RCLike.ofReal (‖f + g‖ ^ 2) : ℂ) = ∑' τ : W.Simplex,
      ((W.weight τ.1 * ‖((f + g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast norm_sq_l2Form_eq_tsum W (f + g)
  have h2 : (RCLike.ofReal (‖f - g‖ ^ 2) : ℂ) = ∑' τ : W.Simplex,
      ((W.weight τ.1 * ‖((f - g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast norm_sq_l2Form_eq_tsum W (f - g)
  have h3 : (RCLike.ofReal (‖f + Complex.I • g‖ ^ 2) : ℂ) = ∑' τ : W.Simplex,
      ((W.weight τ.1 * ‖((f + Complex.I • g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast norm_sq_l2Form_eq_tsum W (f + Complex.I • g)
  have h4 : (RCLike.ofReal (‖f - Complex.I • g‖ ^ 2) : ℂ) = ∑' τ : W.Simplex,
      ((W.weight τ.1 * ‖((f - Complex.I • g : L2Form W) : W.Simplex → ℂ) τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast norm_sq_l2Form_eq_tsum W (f - Complex.I • g)
  push_cast at h1 h2 h3 h4 hs1 hs2 hs3 hs4
  rw [hpol, h1, h2, h3, h4, ← Summable.tsum_sub hs1 hs2, ← Summable.tsum_sub hs4 hs3,
    ← tsum_mul_right, ← Summable.tsum_add (hs1.sub hs2) ((hs4.sub hs3).mul_right Complex.I),
    ← tsum_div_const]
  refine tsum_congr fun τ ↦ ?_
  have hpt := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)
    ((f : W.Simplex → ℂ) τ) ((g : W.Simplex → ℂ) τ)
  simp only [RCLike.inner_apply, RCLike.I_to_complex, smul_eq_mul] at hpt
  have hadd := lpForm_add_apply W f g τ
  have hsub := lpForm_sub_apply W f g τ
  have hadd3 := lpForm_add_apply W f (Complex.I • g) τ
  have hsub4 := lpForm_sub_apply W f (Complex.I • g) τ
  have hsmul := lpForm_smul_apply W Complex.I g τ
  push_cast at hadd hsub hadd3 hsub4
  rw [hadd, hsub, hadd3, hsub4, hsmul]
  linear_combination -(W.weight τ.1 : ℂ) * hpt

/-- Every `f : L2Form W` belongs to `boundaryDom W` (`ℓ² ⊆ D(∂)`). -/
theorem l2Form_mem_boundaryDom (f : L2Form W) : (f : W.Simplex → ℂ) ∈ boundaryDom W := by
  classical
  intro ρ
  refine Summable.of_nonneg_of_le
    (fun τ ↦ by split_ifs <;> [exact mul_nonneg (W.weight_pos_simplex τ).le (norm_nonneg _); simp])
    (fun τ ↦ ?_)
    (((W.summable_cofaces ρ).mul_left (1 / 2)).add ((summable_l2Form W f).mul_left (1 / 2)))
  split_ifs with hf
  · have hw := (W.weight_pos_simplex τ).le
    have hquad : 0 ≤ (‖(f : W.Simplex → ℂ) τ‖ - 1) ^ 2 := sq_nonneg _
    nlinarith
  · have hnn : 0 ≤ W.weight τ.1 * ‖(f : W.Simplex → ℂ) τ‖ ^ 2 :=
      mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)
    linarith

/-- Embedding of finitely supported cochains `C_c(\Sigma)` into `L2Form W`. -/
def finsuppToL2 : (W.Simplex →₀ ℂ) →ₗ[ℂ] L2Form W where
  toFun φ := toL2Form W φ (summable_of_ne_finset_zero (s := φ.support) fun τ hτ ↦ by
    simp [Finsupp.notMem_support_iff.mp hτ])
  map_add' φ₁ φ₂ := by
    rw [lpForm_ext_iff]
    intro τ
    simp only [lpForm_add_apply, toL2Form_apply, Finsupp.coe_add, Pi.add_apply]
  map_smul' c φ := by
    rw [lpForm_ext_iff]
    intro τ
    simp only [lpForm_smul_apply, toL2Form_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]

/-- Pointwise evaluation of `finsuppToL2 W φ`. -/
@[simp]
theorem finsuppToL2_apply (φ : W.Simplex →₀ ℂ) (τ : W.Simplex) :
    (finsuppToL2 W φ : W.Simplex → ℂ) τ = φ τ :=
  toL2Form_apply W φ (summable_of_ne_finset_zero (s := φ.support) fun σ hσ ↦ by
    simp [Finsupp.notMem_support_iff.mp hσ]) τ

/-- `C_c(\Sigma)` is dense in `L2Form W`. -/
theorem denseRange_finsuppToL2 : Dense (Set.range (finsuppToL2 W)) := by
  have hrange : Set.range (finsuppToL2 W) = (LinearMap.range (finsuppToL2 W) : Set (L2Form W)) :=
    rfl
  rw [hrange, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  rw [lpForm_ext_iff]
  intro τ
  have horth := hg (finsuppToL2 W (Finsupp.single τ 1)) ⟨Finsupp.single τ 1, rfl⟩
  rw [inner_l2Form_eq_tsum, tsum_eq_single τ] at horth
  · simp only [finsuppToL2_apply, Finsupp.single_eq_same, map_one, mul_one] at horth
    simp only [lpForm_zero_apply]
    have hw : (W.weight τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (W.weight_ne_zero τ)
    exact (mul_eq_zero.mp horth).resolve_left hw
  · intro σ hστ
    simp [finsuppToL2_apply, Finsupp.single_eq_of_ne hστ]

end HilbertSpaces

/-! ### Quadratic forms, Dirichlet/Neumann operators, and Laplacians -/

section QuadraticFormsAndLaplacians

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

/-- Up-Laplacian quadratic form `𝒬⁺(ω) = ∑_{τ ∈ \Sigma} m(τ) ‖δω(τ)‖² ∈ [0, ∞]`. -/
def energyPlus (ω : W.Simplex → ℂ) : ℝ≥0∞ :=
  ∑' τ : W.Simplex, ENNReal.ofReal (W.weight τ.1 * ‖δ.toLinearMap ω τ‖ ^ 2)

/-- Definitional equation for `energyPlus`. -/
theorem energyPlus_def (ω : W.Simplex → ℂ) :
    energyPlus W δ ω =
      ∑' τ : W.Simplex, ENNReal.ofReal (W.weight τ.1 * ‖δ.toLinearMap ω τ‖ ^ 2) := rfl

/-- Down-Laplacian quadratic form `𝒬⁻(ω) = ∑_{τ ∈ \Sigma} m(τ) ‖∂ω(τ)‖² ∈ [0, ∞]`. -/
def energyMinus (ω : W.Simplex → ℂ) : ℝ≥0∞ :=
  ∑' τ : W.Simplex, ENNReal.ofReal (W.weight τ.1 * ‖boundary W δ ω τ‖ ^ 2)

/-- Definitional equation for `energyMinus`. -/
theorem energyMinus_def (ω : W.Simplex → ℂ) :
    energyMinus W δ ω =
      ∑' τ : W.Simplex, ENNReal.ofReal (W.weight τ.1 * ‖boundary W δ ω τ‖ ^ 2) := rfl

/-- Hodge-Laplacian quadratic form `𝒬ᴴ(ω) = ∑_{τ ∈ \Sigma} m(τ) ‖δω(τ) + ∂ω(τ)‖² ∈ [0, ∞]`. -/
def energyHodge (ω : W.Simplex → ℂ) : ℝ≥0∞ :=
  ∑' τ : W.Simplex, ENNReal.ofReal (W.weight τ.1 * ‖δ.toLinearMap ω τ + boundary W δ ω τ‖ ^ 2)

/-- Definitional equation for `energyHodge`. -/
theorem energyHodge_def (ω : W.Simplex → ℂ) :
    energyHodge W δ ω =
      ∑' τ : W.Simplex,
        ENNReal.ofReal (W.weight τ.1 * ‖δ.toLinearMap ω τ + boundary W δ ω τ‖ ^ 2) := rfl

/-- `energyPlus W δ ω < ⊤` iff `τ ↦ m(τ) ‖δω(τ)‖²` is summable. -/
theorem energyPlus_lt_top_iff (ω : W.Simplex → ℂ) :
    energyPlus W δ ω < ⊤ ↔ Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖δ.toLinearMap ω τ‖ ^ 2) :=
  tsum_ofReal_lt_top_iff_summable fun τ ↦
    mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)

/-- `energyMinus W δ ω < ⊤` iff `τ ↦ m(τ) ‖∂ω(τ)‖²` is summable. -/
theorem energyMinus_lt_top_iff (ω : W.Simplex → ℂ) :
    energyMinus W δ ω < ⊤ ↔ Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖boundary W δ ω τ‖ ^ 2) :=
  tsum_ofReal_lt_top_iff_summable fun τ ↦
    mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)

/-- `energyHodge W δ ω < ⊤` iff `τ ↦ m(τ) ‖δω(τ) + ∂ω(τ)‖²` is summable. -/
theorem energyHodge_lt_top_iff (ω : W.Simplex → ℂ) :
    energyHodge W δ ω < ⊤ ↔
      Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖δ.toLinearMap ω τ + boundary W δ ω τ‖ ^ 2) :=
  tsum_ofReal_lt_top_iff_summable fun τ ↦
    mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)

private theorem norm_add_sq_le_two_mul (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq1 : ‖a + b‖ * ‖a + b‖ ≤ (‖a‖ + ‖b‖) * (‖a‖ + ‖b‖) :=
    mul_self_le_mul_self (norm_nonneg _) htri
  have hsq2 : 0 ≤ (‖a‖ - ‖b‖) * (‖a‖ - ‖b‖) := mul_self_nonneg _
  linarith [show ‖a + b‖ ^ 2 = ‖a + b‖ * ‖a + b‖ by ring,
    show ‖a‖ ^ 2 = ‖a‖ * ‖a‖ by ring, show ‖b‖ ^ 2 = ‖b‖ * ‖b‖ by ring]

private theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι)
    (g : ι → ℝ) : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    push_cast
    have hsum : ∑ i ∈ s, (g a - g i) ^ 2 =
        (s.card : ℝ) * g a ^ 2 - 2 * g a * (∑ i ∈ s, g i) + ∑ i ∈ s, g i ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ i ∈ s, (g a - g i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (g a + ∑ i ∈ s, g i) ^ 2 =
        g a ^ 2 + 2 * g a * (∑ i ∈ s, g i) + (∑ i ∈ s, g i) ^ 2 := by ring
    linarith

/-- Neumann form domain `D(Q⁺_N) = {f ∈ ℓ² | 𝒬⁺(f) < ∞}`. -/
def domPlusN : Submodule ℂ (L2Form W) where
  carrier := {h | energyPlus W δ (h : W.Simplex → ℂ) < ⊤}
  zero_mem' := by
    change energyPlus W δ (((0 : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyPlus_lt_top_iff]
    have h0 : ((0 : L2Form W) : W.Simplex → ℂ) = 0 := funext (lpForm_zero_apply W)
    rw [h0]
    simp only [_root_.map_zero, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, summable_zero]
  add_mem' {f g} hf hg := by
    change energyPlus W δ (f : W.Simplex → ℂ) < ⊤ at hf
    change energyPlus W δ (g : W.Simplex → ℂ) < ⊤ at hg
    change energyPlus W δ (((f + g : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyPlus_lt_top_iff] at hf hg ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
      (fun τ ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
    have hsum_fn : ((f + g : L2Form W) : W.Simplex → ℂ) =
        (f : W.Simplex → ℂ) + (g : W.Simplex → ℂ) := funext (lpForm_add_apply W f g)
    rw [hsum_fn, _root_.map_add, Pi.add_apply]
    have hsq := norm_add_sq_le_two_mul (δ.toLinearMap f τ) (δ.toLinearMap g τ)
    have hw := (W.weight_pos_simplex τ).le
    nlinarith
  smul_mem' c {f} hf := by
    change energyPlus W δ (f : W.Simplex → ℂ) < ⊤ at hf
    change energyPlus W δ (((c • f : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyPlus_lt_top_iff] at hf ⊢
    have hsmul_fn : ((c • f : L2Form W) : W.Simplex → ℂ) = c • (f : W.Simplex → ℂ) :=
      funext (lpForm_smul_apply W c f)
    rw [hsmul_fn, _root_.map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    simpa [mul_left_comm] using hf.const_smul (‖c‖ ^ 2)

/-- Neumann coboundary operator `δ_N : D(Q⁺_N) ⊆ ℓ² → ℓ²`. -/
def deltaN : L2Form W →ₗ.[ℂ] L2Form W where
  domain := domPlusN W δ
  toFun :=
    { toFun := fun f ↦ toL2Form W (δ.toLinearMap (f.1 : W.Simplex → ℂ))
        ((energyPlus_lt_top_iff W δ _).mp f.2)
      map_add' := fun f g ↦ by
        rw [lpForm_ext_iff]
        intro τ
        have hsum_fn : ((f.1 + g.1 : L2Form W) : W.Simplex → ℂ) =
            (f.1 : W.Simplex → ℂ) + (g.1 : W.Simplex → ℂ) := funext (lpForm_add_apply W f.1 g.1)
        simp only [toL2Form_apply, lpForm_add_apply, Submodule.coe_add]
        rw [hsum_fn, _root_.map_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [lpForm_ext_iff]
        intro τ
        have hsmul_fn : ((c • f.1 : L2Form W) : W.Simplex → ℂ) = c • (f.1 : W.Simplex → ℂ) :=
          funext (lpForm_smul_apply W c f.1)
        simp only [toL2Form_apply, lpForm_smul_apply, Submodule.coe_smul, RingHom.id_apply]
        rw [hsmul_fn, _root_.map_smul, Pi.smul_apply, smul_eq_mul] }

/-- Every finitely supported cochain `φ : W.Simplex →₀ ℂ` lies in `domPlusN W δ` by local
summability. -/
theorem finsupp_mem_domPlusN (φ : W.Simplex →₀ ℂ) : finsuppToL2 W φ ∈ domPlusN W δ := by
  classical
  change energyPlus W δ (((finsuppToL2 W φ : L2Form W) : W.Simplex → ℂ)) < ⊤
  rw [energyPlus_lt_top_iff]
  have hfn : ((finsuppToL2 W φ : L2Form W) : W.Simplex → ℂ) = (φ : W.Simplex → ℂ) :=
    funext (finsuppToL2_apply W φ)
  rw [hfn]
  have hφ : (φ : W.Simplex → ℂ) = ∑ τ ∈ φ.support, Pi.single τ (φ τ) := by
    ext σ; simp [Finset.sum_apply, Pi.single_apply]
  rw [hφ, _root_.map_sum]
  refine Summable.of_nonneg_of_le
    (f := fun σ ↦ (φ.support.card : ℝ) *
      ∑ τ ∈ φ.support, W.weight σ.1 * ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2)
    (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
    (fun σ ↦ ?_) ?_
  · have htri : ‖(∑ τ ∈ φ.support, δ.toLinearMap (Pi.single τ (φ τ))) σ‖ ^ 2 ≤
        (φ.support.card : ℝ) * ∑ τ ∈ φ.support, ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2 := by
      rw [Finset.sum_apply]
      calc
        ‖∑ τ ∈ φ.support, δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2 ≤
            (∑ τ ∈ φ.support, ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (φ.support.card : ℝ) * ∑ τ ∈ φ.support, ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq_real φ.support _
    calc
      W.weight σ.1 * ‖(∑ τ ∈ φ.support, δ.toLinearMap (Pi.single τ (φ τ))) σ‖ ^ 2 ≤
          W.weight σ.1 * ((φ.support.card : ℝ) *
            ∑ τ ∈ φ.support, ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htri (W.weight_pos_simplex σ).le
      _ = (φ.support.card : ℝ) *
          ∑ τ ∈ φ.support, W.weight σ.1 * ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        ring
  · have hsingle_sum : ∀ τ : W.Simplex,
        Summable (fun σ : W.Simplex ↦
          W.weight σ.1 * ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2) := by
      intro τ
      have hsingle : Pi.single τ (φ τ) = φ τ • Pi.single τ (1 : ℂ) := by
        ext σ; by_cases h : σ = τ <;> simp [h]
      have hle : ∀ σ : W.Simplex,
          W.weight σ.1 * ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2 ≤
            ‖φ τ‖ ^ 2 * if IsFace τ.1 σ.1 then W.weight σ.1 else 0 := by
        intro σ
        rw [hsingle, _root_.map_smul, Pi.smul_apply, smul_eq_mul, CoboundaryOperator.apply_single]
        by_cases hf : IsFace τ.1 σ.1
        · simp only [hf, ↓reduceIte]
          have hsq : ‖(δ.sign τ σ : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, δ.sign_sq_of_isFace hf]
          rw [norm_mul, mul_pow, hsq, mul_one]
          ring_nf; exact le_rfl
        · simp [δ.sign_eq_zero_of_not_isFace hf, hf]
      exact Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
        hle ((W.summable_cofaces τ).mul_left (‖φ τ‖ ^ 2))
    have hfin : Summable (fun σ : W.Simplex ↦
        ∑ τ ∈ φ.support, W.weight σ.1 * ‖δ.toLinearMap (Pi.single τ (φ τ)) σ‖ ^ 2) := by
      generalize φ.support = s
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, summable_zero]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hsingle_sum a).add ih
    exact hfin.mul_left (φ.support.card : ℝ)

/-- Neumann form domain `D(Q⁻_N) = {f ∈ ℓ² | 𝒬⁻(f) < ∞}`. -/
def domMinusN : Submodule ℂ (L2Form W) where
  carrier := {h | energyMinus W δ (h : W.Simplex → ℂ) < ⊤}
  zero_mem' := by
    change energyMinus W δ (((0 : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyMinus_lt_top_iff]
    have h0 : ((0 : L2Form W) : W.Simplex → ℂ) = 0 := funext (lpForm_zero_apply W)
    have hb0 : boundary W δ 0 = 0 := by ext ρ; simp [boundary_def]
    rw [h0, hb0]
    simp
  add_mem' {f g} hf hg := by
    change energyMinus W δ (f : W.Simplex → ℂ) < ⊤ at hf
    change energyMinus W δ (g : W.Simplex → ℂ) < ⊤ at hg
    change energyMinus W δ (((f + g : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyMinus_lt_top_iff] at hf hg ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
      (fun τ ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
    have hsum_fn : ((f + g : L2Form W) : W.Simplex → ℂ) =
        (f : W.Simplex → ℂ) + (g : W.Simplex → ℂ) := funext (lpForm_add_apply W f g)
    have hblin : boundary W δ ((f : W.Simplex → ℂ) + (g : W.Simplex → ℂ)) =
        boundary W δ f + boundary W δ g :=
      (boundaryLinearMap W δ).map_add
        ⟨f, l2Form_mem_boundaryDom W f⟩ ⟨g, l2Form_mem_boundaryDom W g⟩
    rw [hsum_fn, hblin, Pi.add_apply]
    have hsq := norm_add_sq_le_two_mul (boundary W δ f τ) (boundary W δ g τ)
    have hw := (W.weight_pos_simplex τ).le
    nlinarith
  smul_mem' c {f} hf := by
    change energyMinus W δ (f : W.Simplex → ℂ) < ⊤ at hf
    change energyMinus W δ (((c • f : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyMinus_lt_top_iff] at hf ⊢
    have hsmul_fn : ((c • f : L2Form W) : W.Simplex → ℂ) = c • (f : W.Simplex → ℂ) :=
      funext (lpForm_smul_apply W c f)
    have hblin : boundary W δ (c • (f : W.Simplex → ℂ)) = c • boundary W δ f :=
      (boundaryLinearMap W δ).map_smul c ⟨f, l2Form_mem_boundaryDom W f⟩
    rw [hsmul_fn, hblin]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    simpa [mul_left_comm] using hf.const_smul (‖c‖ ^ 2)

/-- Neumann boundary operator `∂_N : D(Q⁻_N) ⊆ ℓ² → ℓ²`. -/
def boundaryN : L2Form W →ₗ.[ℂ] L2Form W where
  domain := domMinusN W δ
  toFun :=
    { toFun := fun f ↦ toL2Form W (boundary W δ (f.1 : W.Simplex → ℂ))
        ((energyMinus_lt_top_iff W δ _).mp f.2)
      map_add' := fun f g ↦ by
        rw [lpForm_ext_iff]
        intro τ
        have hsum_fn : ((f.1 + g.1 : L2Form W) : W.Simplex → ℂ) =
            (f.1 : W.Simplex → ℂ) + (g.1 : W.Simplex → ℂ) :=
          funext (lpForm_add_apply W f.1 g.1)
        have hblin :
            boundary W δ ((f.1 : W.Simplex → ℂ) + (g.1 : W.Simplex → ℂ)) =
              boundary W δ f.1 + boundary W δ g.1 :=
          (boundaryLinearMap W δ).map_add
            ⟨f.1, l2Form_mem_boundaryDom W f.1⟩ ⟨g.1, l2Form_mem_boundaryDom W g.1⟩
        simp only [toL2Form_apply, lpForm_add_apply, Submodule.coe_add]
        rw [hsum_fn, hblin, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [lpForm_ext_iff]
        intro τ
        have hsmul_fn : ((c • f.1 : L2Form W) : W.Simplex → ℂ) = c • (f.1 : W.Simplex → ℂ) :=
          funext (lpForm_smul_apply W c f.1)
        have hblin : boundary W δ (c • (f.1 : W.Simplex → ℂ)) = c • boundary W δ f.1 :=
          (boundaryLinearMap W δ).map_smul c ⟨f.1, l2Form_mem_boundaryDom W f.1⟩
        simp only [toL2Form_apply, lpForm_smul_apply, Submodule.coe_smul, RingHom.id_apply]
        rw [hsmul_fn, hblin, Pi.smul_apply, smul_eq_mul] }

/-- Every finitely supported cochain `φ : W.Simplex →₀ ℂ` lies in `domMinusN W δ`. -/
theorem finsupp_mem_domMinusN (φ : W.Simplex →₀ ℂ) : finsuppToL2 W φ ∈ domMinusN W δ := by
  classical
  change energyMinus W δ (((finsuppToL2 W φ : L2Form W) : W.Simplex → ℂ)) < ⊤
  rw [energyMinus_lt_top_iff]
  have hfn : ((finsuppToL2 W φ : L2Form W) : W.Simplex → ℂ) = (φ : W.Simplex → ℂ) :=
    funext (finsuppToL2_apply W φ)
  rw [hfn]
  let suppFaces : Finset W.Simplex :=
    φ.support.biUnion fun τ ↦ τ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight)
  refine summable_of_ne_finset_zero (s := suppFaces) fun ρ hρ ↦ ?_
  have hterm0 : ∀ τ : W.Simplex, (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * φ τ = 0 := by
    intro τ
    by_cases hτ : τ ∈ φ.support
    · have hnot : ¬ IsFace ρ.1 τ.1 := by
        intro hf
        apply hρ
        rw [Finset.mem_biUnion]
        exact ⟨τ, hτ, Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hf.1)⟩
      simp [δ.sign_eq_zero_of_not_isFace hnot]
    · simp [Finsupp.notMem_support_iff.mp hτ]
  have hzero : boundary W δ φ ρ = 0 := by
    rw [boundary_def]
    simp only [hterm0, tsum_zero, mul_zero]
  simp [hzero]

/-- Neumann Hodge-Dirac form domain `D(Qᴴ_N) = {f ∈ ℓ² | 𝒬ᴴ(f) < ∞}`. -/
def domHodgeN : Submodule ℂ (L2Form W) where
  carrier := {h | energyHodge W δ (h : W.Simplex → ℂ) < ⊤}
  zero_mem' := by
    change energyHodge W δ (((0 : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyHodge_lt_top_iff]
    have h0 : ((0 : L2Form W) : W.Simplex → ℂ) = 0 := funext (lpForm_zero_apply W)
    have hb0 : boundary W δ 0 = 0 := by ext ρ; simp [boundary_def]
    rw [h0, hb0]
    simp
  add_mem' {f g} hf hg := by
    change energyHodge W δ (f : W.Simplex → ℂ) < ⊤ at hf
    change energyHodge W δ (g : W.Simplex → ℂ) < ⊤ at hg
    change energyHodge W δ (((f + g : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyHodge_lt_top_iff] at hf hg ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
      (fun τ ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
    have hsum_fn : ((f + g : L2Form W) : W.Simplex → ℂ) =
        (f : W.Simplex → ℂ) + (g : W.Simplex → ℂ) := funext (lpForm_add_apply W f g)
    have hblin : boundary W δ ((f : W.Simplex → ℂ) + (g : W.Simplex → ℂ)) =
        boundary W δ f + boundary W δ g :=
      (boundaryLinearMap W δ).map_add
        ⟨f, l2Form_mem_boundaryDom W f⟩ ⟨g, l2Form_mem_boundaryDom W g⟩
    rw [hsum_fn, _root_.map_add, hblin, Pi.add_apply, Pi.add_apply]
    have hrearr : (δ.toLinearMap f τ + δ.toLinearMap g τ) +
        (boundary W δ f τ + boundary W δ g τ) =
        (δ.toLinearMap f τ + boundary W δ f τ) + (δ.toLinearMap g τ + boundary W δ g τ) := by
      ring
    rw [hrearr]
    have hsq := norm_add_sq_le_two_mul
      (δ.toLinearMap f τ + boundary W δ f τ) (δ.toLinearMap g τ + boundary W δ g τ)
    have hw := (W.weight_pos_simplex τ).le
    nlinarith
  smul_mem' c {f} hf := by
    change energyHodge W δ (f : W.Simplex → ℂ) < ⊤ at hf
    change energyHodge W δ (((c • f : L2Form W) : W.Simplex → ℂ)) < ⊤
    rw [energyHodge_lt_top_iff] at hf ⊢
    have hsmul_fn : ((c • f : L2Form W) : W.Simplex → ℂ) = c • (f : W.Simplex → ℂ) :=
      funext (lpForm_smul_apply W c f)
    have hblin : boundary W δ (c • (f : W.Simplex → ℂ)) = c • boundary W δ f :=
      (boundaryLinearMap W δ).map_smul c ⟨f, l2Form_mem_boundaryDom W f⟩
    rw [hsmul_fn, _root_.map_smul, hblin]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, norm_mul, mul_pow]
    simpa [mul_left_comm] using hf.const_smul (‖c‖ ^ 2)

/-- Neumann operator `(δ + ∂)_N : D(Qᴴ_N) ⊆ ℓ² → ℓ²`. -/
def diracN : L2Form W →ₗ.[ℂ] L2Form W where
  domain := domHodgeN W δ
  toFun :=
    { toFun := fun f ↦ toL2Form W
        (δ.toLinearMap (f.1 : W.Simplex → ℂ) + boundary W δ (f.1 : W.Simplex → ℂ))
        ((energyHodge_lt_top_iff W δ _).mp f.2)
      map_add' := fun f g ↦ by
        rw [lpForm_ext_iff]
        intro τ
        have hsum_fn : ((f.1 + g.1 : L2Form W) : W.Simplex → ℂ) =
            (f.1 : W.Simplex → ℂ) + (g.1 : W.Simplex → ℂ) :=
          funext (lpForm_add_apply W f.1 g.1)
        have hblin :
            boundary W δ ((f.1 : W.Simplex → ℂ) + (g.1 : W.Simplex → ℂ)) =
              boundary W δ f.1 + boundary W δ g.1 :=
          (boundaryLinearMap W δ).map_add
            ⟨f.1, l2Form_mem_boundaryDom W f.1⟩ ⟨g.1, l2Form_mem_boundaryDom W g.1⟩
        simp only [toL2Form_apply, lpForm_add_apply, Submodule.coe_add, Pi.add_apply]
        rw [hsum_fn, _root_.map_add, hblin, Pi.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        rw [lpForm_ext_iff]
        intro τ
        have hsmul_fn : ((c • f.1 : L2Form W) : W.Simplex → ℂ) = c • (f.1 : W.Simplex → ℂ) :=
          funext (lpForm_smul_apply W c f.1)
        have hblin : boundary W δ (c • (f.1 : W.Simplex → ℂ)) = c • boundary W δ f.1 :=
          (boundaryLinearMap W δ).map_smul c ⟨f.1, l2Form_mem_boundaryDom W f.1⟩
        simp only [toL2Form_apply, lpForm_smul_apply, Submodule.coe_smul, Pi.add_apply,
          RingHom.id_apply]
        rw [hsmul_fn, _root_.map_smul, hblin]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }

/-- Every finitely supported cochain `φ : W.Simplex →₀ ℂ` lies in `domHodgeN W δ`. -/
theorem finsupp_mem_domHodgeN (φ : W.Simplex →₀ ℂ) : finsuppToL2 W φ ∈ domHodgeN W δ := by
  change energyHodge W δ (((finsuppToL2 W φ : L2Form W) : W.Simplex → ℂ)) < ⊤
  rw [energyHodge_lt_top_iff]
  have h1 := (energyPlus_lt_top_iff W δ _).mp (finsupp_mem_domPlusN W δ φ)
  have h2 := (energyMinus_lt_top_iff W δ _).mp (finsupp_mem_domMinusN W δ φ)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
    (fun τ ↦ ?_) ((h1.mul_left 2).add (h2.mul_left 2))
  have hsq := norm_add_sq_le_two_mul
    (δ.toLinearMap (finsuppToL2 W φ) τ) (boundary W δ (finsuppToL2 W φ) τ)
  have hw := (W.weight_pos_simplex τ).le
  nlinarith

/-- Dirichlet form domain `D(Q⁺_D)`: closure of `C_c(\Sigma)` in the graph norm of `δ_N`. -/
def domPlusD : Submodule ℂ (L2Form W) where
  carrier := {f | ∃ hf : f ∈ domPlusN W δ, ∃ u : ℕ → (W.Simplex →₀ ℂ),
    Tendsto (fun n ↦ finsuppToL2 W (u n)) atTop (𝓝 f) ∧
    Tendsto (fun n ↦ deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩)
      atTop (𝓝 (deltaN W δ ⟨f, hf⟩))}
  zero_mem' := ⟨zero_mem _, fun _ ↦ 0, by simp, by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hfN, u, hu1, hu2⟩
    rcases hg with ⟨hgN, v, hv1, hv2⟩
    refine ⟨add_mem hfN hgN, fun n ↦ u n + v n, ?_, ?_⟩
    · simpa [_root_.map_add] using hu1.add hv1
    · have hstep : ∀ n,
          deltaN W δ ⟨finsuppToL2 W (u n + v n), finsupp_mem_domPlusN W δ (u n + v n)⟩ =
          deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩ +
            deltaN W δ ⟨finsuppToL2 W (v n), finsupp_mem_domPlusN W δ (v n)⟩ := by
        intro n
        have hsub : (⟨finsuppToL2 W (u n + v n), finsupp_mem_domPlusN W δ (u n + v n)⟩ :
            (deltaN W δ).domain) =
            ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩ +
              ⟨finsuppToL2 W (v n), finsupp_mem_domPlusN W δ (v n)⟩ := by
          ext; simp
        rw [hsub, LinearPMap.map_add]
      have hlim : deltaN W δ ⟨f + g, add_mem hfN hgN⟩ =
          deltaN W δ ⟨f, hfN⟩ + deltaN W δ ⟨g, hgN⟩ :=
        (deltaN W δ).map_add ⟨f, hfN⟩ ⟨g, hgN⟩
      simp_rw [hstep, hlim]
      exact hu2.add hv2
  smul_mem' c {f} hf := by
    rcases hf with ⟨hfN, u, hu1, hu2⟩
    refine ⟨Submodule.smul_mem _ c hfN, fun n ↦ c • u n, ?_, ?_⟩
    · simpa [_root_.map_smul] using hu1.const_smul c
    · have hstep : ∀ n,
          deltaN W δ ⟨finsuppToL2 W (c • u n), finsupp_mem_domPlusN W δ (c • u n)⟩ =
          c • deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩ := by
        intro n
        have hsub : (⟨finsuppToL2 W (c • u n), finsupp_mem_domPlusN W δ (c • u n)⟩ :
            (deltaN W δ).domain) =
            c • ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩ := by
          ext; simp
        rw [hsub, LinearPMap.map_smul]
      have hlim : deltaN W δ ⟨c • f, Submodule.smul_mem _ c hfN⟩ =
          c • deltaN W δ ⟨f, hfN⟩ :=
        (deltaN W δ).map_smul c ⟨f, hfN⟩
      simp_rw [hstep, hlim]
      exact hu2.const_smul c

/-- `domPlusD W δ ≤ domPlusN W δ`. -/
theorem domPlusD_le_domPlusN : domPlusD W δ ≤ domPlusN W δ :=
  fun _ ⟨hfN, _⟩ ↦ hfN

/-- Every finitely supported cochain lies in `domPlusD W δ`. -/
theorem finsupp_mem_domPlusD (φ : W.Simplex →₀ ℂ) : finsuppToL2 W φ ∈ domPlusD W δ :=
  ⟨finsupp_mem_domPlusN W δ φ, fun _ ↦ φ, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Dirichlet coboundary operator `δ_D = δ_N|_{D(Q⁺_D)}`. -/
def deltaD : L2Form W →ₗ.[ℂ] L2Form W :=
  (deltaN W δ).domRestrict (domPlusD W δ)

/-- Dirichlet form domain `D(Q⁻_D)`: closure of `C_c(\Sigma)` in the graph norm of `∂_N`. -/
def domMinusD : Submodule ℂ (L2Form W) where
  carrier := {f | ∃ hf : f ∈ domMinusN W δ, ∃ u : ℕ → (W.Simplex →₀ ℂ),
    Tendsto (fun n ↦ finsuppToL2 W (u n)) atTop (𝓝 f) ∧
    Tendsto (fun n ↦ boundaryN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domMinusN W δ (u n)⟩)
      atTop (𝓝 (boundaryN W δ ⟨f, hf⟩))}
  zero_mem' := ⟨zero_mem _, fun _ ↦ 0, by simp, by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hfN, u, hu1, hu2⟩
    rcases hg with ⟨hgN, v, hv1, hv2⟩
    refine ⟨add_mem hfN hgN, fun n ↦ u n + v n, ?_, ?_⟩
    · simpa [_root_.map_add] using hu1.add hv1
    · have hstep : ∀ n,
          boundaryN W δ ⟨finsuppToL2 W (u n + v n), finsupp_mem_domMinusN W δ (u n + v n)⟩ =
          boundaryN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domMinusN W δ (u n)⟩ +
            boundaryN W δ ⟨finsuppToL2 W (v n), finsupp_mem_domMinusN W δ (v n)⟩ := by
        intro n
        have hsub : (⟨finsuppToL2 W (u n + v n), finsupp_mem_domMinusN W δ (u n + v n)⟩ :
            (boundaryN W δ).domain) =
            ⟨finsuppToL2 W (u n), finsupp_mem_domMinusN W δ (u n)⟩ +
              ⟨finsuppToL2 W (v n), finsupp_mem_domMinusN W δ (v n)⟩ := by
          ext; simp
        rw [hsub, LinearPMap.map_add]
      have hlim : boundaryN W δ ⟨f + g, add_mem hfN hgN⟩ =
          boundaryN W δ ⟨f, hfN⟩ + boundaryN W δ ⟨g, hgN⟩ :=
        (boundaryN W δ).map_add ⟨f, hfN⟩ ⟨g, hgN⟩
      simp_rw [hstep, hlim]
      exact hu2.add hv2
  smul_mem' c {f} hf := by
    rcases hf with ⟨hfN, u, hu1, hu2⟩
    refine ⟨Submodule.smul_mem _ c hfN, fun n ↦ c • u n, ?_, ?_⟩
    · simpa [_root_.map_smul] using hu1.const_smul c
    · have hstep : ∀ n,
          boundaryN W δ ⟨finsuppToL2 W (c • u n), finsupp_mem_domMinusN W δ (c • u n)⟩ =
          c • boundaryN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domMinusN W δ (u n)⟩ := by
        intro n
        have hsub : (⟨finsuppToL2 W (c • u n), finsupp_mem_domMinusN W δ (c • u n)⟩ :
            (boundaryN W δ).domain) =
            c • ⟨finsuppToL2 W (u n), finsupp_mem_domMinusN W δ (u n)⟩ := by
          ext; simp
        rw [hsub, LinearPMap.map_smul]
      have hlim : boundaryN W δ ⟨c • f, Submodule.smul_mem _ c hfN⟩ =
          c • boundaryN W δ ⟨f, hfN⟩ :=
        (boundaryN W δ).map_smul c ⟨f, hfN⟩
      simp_rw [hstep, hlim]
      exact hu2.const_smul c

/-- `domMinusD W δ ≤ domMinusN W δ`. -/
theorem domMinusD_le_domMinusN : domMinusD W δ ≤ domMinusN W δ :=
  fun _ ⟨hfN, _⟩ ↦ hfN

/-- Dirichlet boundary operator `∂_D = ∂_N|_{D(Q⁻_D)}`. -/
def boundaryD : L2Form W →ₗ.[ℂ] L2Form W :=
  (boundaryN W δ).domRestrict (domMinusD W δ)

/-- Dirichlet Hodge-Dirac form domain `D(Qᴴ_D)`: closure of `C_c(\Sigma)` in the graph norm of
`(δ + ∂)_N`. -/
def domHodgeD : Submodule ℂ (L2Form W) where
  carrier := {f | ∃ hf : f ∈ domHodgeN W δ, ∃ u : ℕ → (W.Simplex →₀ ℂ),
    Tendsto (fun n ↦ finsuppToL2 W (u n)) atTop (𝓝 f) ∧
    Tendsto (fun n ↦ diracN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domHodgeN W δ (u n)⟩)
      atTop (𝓝 (diracN W δ ⟨f, hf⟩))}
  zero_mem' := ⟨zero_mem _, fun _ ↦ 0, by simp, by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hfN, u, hu1, hu2⟩
    rcases hg with ⟨hgN, v, hv1, hv2⟩
    refine ⟨add_mem hfN hgN, fun n ↦ u n + v n, ?_, ?_⟩
    · simpa [_root_.map_add] using hu1.add hv1
    · have hstep : ∀ n,
          diracN W δ ⟨finsuppToL2 W (u n + v n), finsupp_mem_domHodgeN W δ (u n + v n)⟩ =
          diracN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domHodgeN W δ (u n)⟩ +
            diracN W δ ⟨finsuppToL2 W (v n), finsupp_mem_domHodgeN W δ (v n)⟩ := by
        intro n
        have hsub : (⟨finsuppToL2 W (u n + v n), finsupp_mem_domHodgeN W δ (u n + v n)⟩ :
            (diracN W δ).domain) =
            ⟨finsuppToL2 W (u n), finsupp_mem_domHodgeN W δ (u n)⟩ +
              ⟨finsuppToL2 W (v n), finsupp_mem_domHodgeN W δ (v n)⟩ := by
          ext; simp
        rw [hsub, LinearPMap.map_add]
      have hlim : diracN W δ ⟨f + g, add_mem hfN hgN⟩ =
          diracN W δ ⟨f, hfN⟩ + diracN W δ ⟨g, hgN⟩ :=
        (diracN W δ).map_add ⟨f, hfN⟩ ⟨g, hgN⟩
      simp_rw [hstep, hlim]
      exact hu2.add hv2
  smul_mem' c {f} hf := by
    rcases hf with ⟨hfN, u, hu1, hu2⟩
    refine ⟨Submodule.smul_mem _ c hfN, fun n ↦ c • u n, ?_, ?_⟩
    · simpa [_root_.map_smul] using hu1.const_smul c
    · have hstep : ∀ n,
          diracN W δ ⟨finsuppToL2 W (c • u n), finsupp_mem_domHodgeN W δ (c • u n)⟩ =
          c • diracN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domHodgeN W δ (u n)⟩ := by
        intro n
        have hsub : (⟨finsuppToL2 W (c • u n), finsupp_mem_domHodgeN W δ (c • u n)⟩ :
            (diracN W δ).domain) =
            c • ⟨finsuppToL2 W (u n), finsupp_mem_domHodgeN W δ (u n)⟩ := by
          ext; simp
        rw [hsub, LinearPMap.map_smul]
      have hlim : diracN W δ ⟨c • f, Submodule.smul_mem _ c hfN⟩ =
          c • diracN W δ ⟨f, hfN⟩ :=
        (diracN W δ).map_smul c ⟨f, hfN⟩
      simp_rw [hstep, hlim]
      exact hu2.const_smul c

/-- `domHodgeD W δ ≤ domHodgeN W δ`. -/
theorem domHodgeD_le_domHodgeN : domHodgeD W δ ≤ domHodgeN W δ :=
  fun _ ⟨hfN, _⟩ ↦ hfN

/-- Every finitely supported cochain lies in `domHodgeD W δ`. -/
theorem finsupp_mem_domHodgeD (φ : W.Simplex →₀ ℂ) : finsuppToL2 W φ ∈ domHodgeD W δ :=
  ⟨finsupp_mem_domHodgeN W δ φ, fun _ ↦ φ, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Dirichlet operator `(δ + ∂)_D = (δ + ∂)_N|_{D(Qᴴ_D)}`. -/
def diracD : L2Form W →ₗ.[ℂ] L2Form W :=
  (diracN W δ).domRestrict (domHodgeD W δ)

/-- Partial composition `g ∘ f` of two unbounded linear operators on its natural domain
`{x ∈ D(f) | f x ∈ D(g)}`. -/
def partialComp {E F G : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (g : F →ₗ.[ℂ] G) (f : E →ₗ.[ℂ] F) : E →ₗ.[ℂ] G :=
  let dom : Submodule ℂ E := (g.domain.comap f.toFun).map f.domain.subtype
  g.comp (f.domRestrict dom) fun x ↦ by
    rcases Submodule.mem_map.mp x.2.1 with ⟨y, hy, hyx⟩
    have hy_eq : y = ⟨x.1, x.2.2⟩ := Subtype.ext hyx
    have hval : (f.domRestrict dom) x = f.toFun y := by
      rw [hy_eq]
      exact LinearPMap.domRestrict_apply rfl
    rw [hval]
    exact hy

/-- Dirichlet up-Laplacian `Δ⁺_D = ∂_N ∘ δ_D`. -/
def laplacianPlusD : L2Form W →ₗ.[ℂ] L2Form W :=
  partialComp (boundaryN W δ) (deltaD W δ)

/-- Dirichlet down-Laplacian `Δ⁻_D = δ_N ∘ ∂_D`. -/
def laplacianMinusD : L2Form W →ₗ.[ℂ] L2Form W :=
  partialComp (deltaN W δ) (boundaryD W δ)

/-- Dirichlet Hodge Laplacian `Δᴴ_D = (δ + ∂)_N ∘ (δ + ∂)_D`. -/
def laplacianHodgeD : L2Form W →ₗ.[ℂ] L2Form W :=
  partialComp (diracN W δ) (diracD W δ)

/-- Neumann up-Laplacian `Δ⁺_N = ∂_D ∘ δ_N`. -/
def laplacianPlusN : L2Form W →ₗ.[ℂ] L2Form W :=
  partialComp (boundaryD W δ) (deltaN W δ)

/-- Neumann down-Laplacian `Δ⁻_N = δ_D ∘ ∂_N`. -/
def laplacianMinusN : L2Form W →ₗ.[ℂ] L2Form W :=
  partialComp (deltaD W δ) (boundaryN W δ)

/-- Neumann Hodge Laplacian `Δᴴ_N = (δ + ∂)_D ∘ (δ + ∂)_N`. -/
def laplacianHodgeN : L2Form W →ₗ.[ℂ] L2Form W :=
  partialComp (diracD W δ) (diracN W δ)

end QuadraticFormsAndLaplacians

end Papers.arxiv_2605_21069
