module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun
   Shi, "Perturbation is All You Need for Extrapolating Language Models", arXiv:2605.04344 (v2),
   https://arxiv.org/abs/2605.04344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04344.Defs
public import Papers.arxiv_2605_04344.CoreTheorems
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Feature-Map Identifiability, RKHS Characterization, and Lipschitz TV Bounds

Complete formalization of the feature-map identifiability results (Theorem S7), the reproducing
kernel Hilbert space (RKHS) generalization (Theorem S9), and the Lipschitz total-variation
perturbation bound from Appendix S2 of Cen–Zhu–Shen–Shi (`arXiv:2605.04344v2`,
`main_v3_arxiv.tex`), built on `Papers/arxiv_2605_04344/Defs.lean`
and `Papers/arxiv_2605_04344/CoreTheorems.lean`.

## Main declarations (`Papers.arxiv_2605_04344`)

- `thm_extrap_feature_map_ui`, `thm_extrap_feature_map`, `thm_extrap_feature_map_id`,
  `thm_extrap_feature_map_rightInverse`: Theorem S7 for affine link functions `t ↦ a * t + b`
  (for any `a, b : ℝ`, including `a = 0`) and linear link `id`, via both feature-expectation span
  and `d × N` expectation-matrix right invertibility (`Φ * R = 1`).
- `rkhsLinearFunctional`, `rkhsLinearFunctional_def`, `rkhsLinearFunctional_apply`,
  `rkhsLinearFunctional_h_eq`, `thm_extrap_RKHS`, `thm_extrap_RKHS_general`,
  `thm_extrap_RKHS_of_bounded`, `thm_extrap_RKHS_general_of_bounded`: Theorem S9 over an arbitrary
  Mathlib `RKHS ℝ H 𝓧 ℝ`.
- `etaT_le_of_lipschitz`, `extrapUncertainty_le_two_mul_lipschitz`: repaired Lipschitz TV bound
  `extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * L * δ`.

## Source correspondence

From `main_v3_arxiv.tex` (`arXiv:2605.04344v2`):
- `thm: extrap_feature_map` (lines 1788–1803, 1822–1824, proof 2242–2279):
  `thm_extrap_feature_map_ui`, `thm_extrap_feature_map`, `thm_extrap_feature_map_id`,
  `thm_extrap_feature_map_rightInverse`.
- `thm: extrap_RKHS` (lines 1847–1866, proof 2319–2348): `rkhsLinearFunctional`,
  `rkhsLinearFunctional_h_eq`, `thm_extrap_RKHS`, `thm_extrap_RKHS_general`,
  `thm_extrap_RKHS_of_bounded`, `thm_extrap_RKHS_general_of_bounded`.
- Lipschitz TV remark (lines 1816–1818): `etaT_le_of_lipschitz`,
  `extrapUncertainty_le_two_mul_lipschitz`.

## Formalization notes

See `Papers/arxiv_2605_04344/README.md`: Theorem S7 (`thm: extrap_feature_map`) was updated in
`v2` from general injective links to affine links `t ↦ a * t + b` and holds here without
requiring `a ≠ 0` (the constant-link case `a = 0` gives identical base kernels directly); the
Lipschitz TV remark (`line 1817`) still omits the factor of `2` from `thm_extrap_perturb_part_i`;
and Fubini's theorem in Theorem S9 (`thm: extrap_RKHS`) uses composite
`perturbedKernel`-integrability for unbounded `f_j` (derived automatically for bounded measurable
features in `thm_extrap_RKHS_of_bounded`).

All definitions and theorems hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_04344

open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

section FeatureMapIdentifiability

private lemma integrable_inner_left {𝓧 E : Type*} [MeasurableSpace 𝓧]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure 𝓧}
    {φ : 𝓧 → E} (hφ : Integrable φ μ) (w : E) :
    Integrable (fun y ↦ ⟪w, φ y⟫_ℝ) μ := by
  have hcomp := (innerSL ℝ w).integrable_comp hφ
  simpa [Function.comp_def, innerSL_apply_apply] using hcomp

private lemma feature_expectation_inner_eq_zero {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] [MeasurableSingletonClass 𝓥] {d : ℕ}
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧}
    (φ : 𝓧 → EuclideanSpace ℝ (Fin d)) (ψ : Θ → 𝓥 → EuclideanSpace ℝ (Fin d))
    {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hP : ∀ θ y v, (P θ y).real {v} = a * ⟪ψ θ v, φ y⟫_ℝ + b)
    (hint : ∀ x ∈ 𝒳, Integrable φ (T x)) {θ θ' : Θ}
    (hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0)
    (v : 𝓥) {x : 𝓧} (hx : x ∈ 𝒳) :
    ⟪ψ θ v - ψ θ' v, ∫ y, φ y ∂T x⟫_ℝ = 0 := by
  have hker : perturbedKernel P T θ x = perturbedKernel P T θ' x :=
    (tvMetric_eq_zero_iff).mp (hEq x hx)
  have hreal : (perturbedKernel P T θ x).real {v} = (perturbedKernel P T θ' x).real {v} := by
    rw [hker]
  rw [perturbedKernel_real_apply_set P T θ x (measurableSet_singleton v),
    perturbedKernel_real_apply_set P T θ' x (measurableSet_singleton v)] at hreal
  have h_eval (γ : Θ) :
      ∫ y, (P γ y).real {v} ∂T x = a * ⟪ψ γ v, ∫ y, φ y ∂T x⟫_ℝ + b := by
    have h_inner_int : Integrable (fun y ↦ ⟪ψ γ v, φ y⟫_ℝ) (T x) :=
      integrable_inner_left (hint x hx) (ψ γ v)
    have h_mul_int : Integrable (fun y ↦ a * ⟪ψ γ v, φ y⟫_ℝ) (T x) :=
      h_inner_int.const_mul a
    have h_const_int : Integrable (fun _ : 𝓧 ↦ b) (T x) := integrable_const b
    have h_comm : ∫ y, ⟪ψ γ v, φ y⟫_ℝ ∂T x = ⟪ψ γ v, ∫ y, φ y ∂T x⟫_ℝ := by
      simpa [innerSL_apply_apply] using (innerSL ℝ (ψ γ v)).integral_comp_comm (hint x hx)
    calc
      ∫ y, (P γ y).real {v} ∂T x
        = ∫ y, (a * ⟪ψ γ v, φ y⟫_ℝ + b) ∂T x := by simp_rw [hP]
      _ = (∫ y, a * ⟪ψ γ v, φ y⟫_ℝ ∂T x) + ∫ _y, b ∂T x :=
          integral_add h_mul_int h_const_int
      _ = a * (∫ y, ⟪ψ γ v, φ y⟫_ℝ ∂T x) + b := by
          rw [integral_const_mul, integral_const]
          simp
      _ = a * ⟪ψ γ v, ∫ y, φ y ∂T x⟫_ℝ + b := by rw [h_comm]
  rw [h_eval θ, h_eval θ'] at hreal
  have hinner : ⟪ψ θ v, ∫ y, φ y ∂T x⟫_ℝ = ⟪ψ θ' v, ∫ y, φ y ∂T x⟫_ℝ :=
    mul_left_cancel₀ ha (add_right_cancel hreal)
  rw [inner_sub_left, sub_eq_zero]
  exact hinner

private lemma assumpUI_of_psi_eq {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] [Countable 𝓥] {d : ℕ}
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] {𝒳 : Set 𝓧}
    (φ : 𝓧 → EuclideanSpace ℝ (Fin d)) (ψ : Θ → 𝓥 → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (hP : ∀ θ y v, (P θ y).real {v} = a * ⟪ψ θ v, φ y⟫_ℝ + b)
    (hpsi : ∀ θ θ',
      (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0) →
      ∀ v, ψ θ v = ψ θ' v) :
    AssumpUI P T 𝒳 := by
  rw [assumpUI_iff]
  intro θ θ' hEq x hx
  have hψ := hpsi θ θ' hEq
  have hmeas : P θ x = P θ' x := by
    refine Measure.ext_of_singleton fun v ↦ ?_
    have hreal : (P θ x).real {v} = (P θ' x).real {v} := by
      rw [hP θ x v, hP θ' x v, hψ v]
    exact (measureReal_eq_measureReal_iff).mp hreal
  rw [hmeas, tvMetric_self]

/-- Feature-map unique identifiability: under an affine link
`(P θ x).real {v} = a * ⟪ψ θ v, φ x⟫_ℝ + b`, if the expected features
`{∫ y, φ y ∂T x | x ∈ 𝒳}` span `EuclideanSpace ℝ (Fin d)`, then `AssumpUI P T 𝒳` holds
(including the constant-link case `a = 0`). -/
theorem thm_extrap_feature_map_ui {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] [Countable 𝓥] [MeasurableSingletonClass 𝓥] {d : ℕ}
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧}
    (φ : 𝓧 → EuclideanSpace ℝ (Fin d)) (ψ : Θ → 𝓥 → EuclideanSpace ℝ (Fin d))
    (a b : ℝ)
    (hP : ∀ θ x v, (P θ x).real {v} = a * ⟪ψ θ v, φ x⟫_ℝ + b)
    (hint : ∀ x ∈ 𝒳, Integrable φ (T x))
    (hspan : Submodule.span ℝ ((fun x ↦ ∫ y, φ y ∂T x) '' 𝒳) = ⊤) :
    AssumpUI P T 𝒳 := by
  by_cases ha : a = 0
  · rw [assumpUI_iff]
    intro θ θ' _ x _
    have hmeas : P θ x = P θ' x := by
      refine Measure.ext_of_singleton fun v ↦ ?_
      have hreal : (P θ x).real {v} = (P θ' x).real {v} := by
        rw [hP θ x v, hP θ' x v, ha]
        simp
      exact (measureReal_eq_measureReal_iff).mp hreal
    rw [hmeas, tvMetric_self]
  · refine assumpUI_of_psi_eq P T φ ψ a b hP fun θ θ' hEq v ↦ ?_
    let w : EuclideanSpace ℝ (Fin d) := ψ θ v - ψ θ' v
    have h_orth : ∀ u ∈ Submodule.span ℝ ((fun x ↦ ∫ y, φ y ∂T x) '' 𝒳), ⟪w, u⟫_ℝ = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ (inner_zero_right w)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro z ⟨x, hx, rfl⟩
      exact feature_expectation_inner_eq_zero P T φ ψ ha b hP hint hEq v hx
    have hw_mem : w ∈ Submodule.span ℝ ((fun x ↦ ∫ y, φ y ∂T x) '' 𝒳) := by
      rw [hspan]
      exact Submodule.mem_top
    have hw_zero : w = 0 := inner_self_eq_zero.mp (h_orth w hw_mem)
    exact sub_eq_zero.mp hw_zero

/-- Feature-map zero perturbation cost: under an affine link
`(P θ x).real {v} = a * ⟪ψ θ v, φ x⟫_ℝ + b` and spanning expected features, `AssumpZeroSCE P T 𝒳`
holds and hence
`extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ)`
for every `δ > 0`. -/
theorem thm_extrap_feature_map {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] [Countable 𝓥] [MeasurableSingletonClass 𝓥] {d : ℕ}
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] (𝒳 : Set 𝓧)
    (φ : 𝓧 → EuclideanSpace ℝ (Fin d)) (ψ : Θ → 𝓥 → EuclideanSpace ℝ (Fin d))
    (a b : ℝ)
    (hP : ∀ θ x v, (P θ x).real {v} = a * ⟪ψ θ v, φ x⟫_ℝ + b)
    (hint : ∀ x ∈ 𝒳, Integrable φ (T x))
    (hspan : Submodule.span ℝ ((fun x ↦ ∫ y, φ y ∂T x) '' 𝒳) = ⊤) :
    AssumpZeroSCE P T 𝒳 ∧
      ∀ δ > 0, extrapUncertainty (perturbedClass P T) 𝒳 δ ≤
        extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ) := by
  have hUI : AssumpUI P T 𝒳 :=
    thm_extrap_feature_map_ui P T φ ψ a b hP hint hspan
  have hSCE : AssumpZeroSCE P T 𝒳 := lemma_ui_imply_zero_cost P T 𝒳 hUI
  refine ⟨hSCE, fun δ hδ ↦ ?_⟩
  have hle := thm_extrap_perturb_part_ii P T 𝒳 hδ.le
  have hcost : perturbationCost P T 𝒳 δ = 0 := (assumpZeroSCE_iff P T 𝒳).mp hSCE δ hδ
  linarith

/-- Linear/identity-link specialization (`a = 1`, `b = 0`) of feature-map identifiability: if
`(P θ x).real {v} = ⟪ψ θ v, φ x⟫_ℝ` and the expected features span `EuclideanSpace ℝ (Fin d)`,
then `AssumpZeroSCE P T 𝒳` holds together with the zero-cost extrapolation uncertainty bound. -/
theorem thm_extrap_feature_map_id {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] [Countable 𝓥] [MeasurableSingletonClass 𝓥] {d : ℕ}
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] (𝒳 : Set 𝓧)
    (φ : 𝓧 → EuclideanSpace ℝ (Fin d)) (ψ : Θ → 𝓥 → EuclideanSpace ℝ (Fin d))
    (hP : ∀ θ x v, (P θ x).real {v} = ⟪ψ θ v, φ x⟫_ℝ)
    (hint : ∀ x ∈ 𝒳, Integrable φ (T x))
    (hspan : Submodule.span ℝ ((fun x ↦ ∫ y, φ y ∂T x) '' 𝒳) = ⊤) :
    AssumpZeroSCE P T 𝒳 ∧
      ∀ δ > 0, extrapUncertainty (perturbedClass P T) 𝒳 δ ≤
        extrapUncertaintyE (baseClass P) 𝒳 (rhoTE T 𝒳 δ) :=
  thm_extrap_feature_map P T 𝒳 φ ψ 1 0
    (fun θ x v ↦ by simpa using hP θ x v) hint hspan

/-- Matrix right-inverse variant of feature-map identifiability: under an affine link
`(P θ z).real {v} = a * ⟪ψ θ v, φ z⟫_ℝ + b`, when `𝒳 = Set.range x` is indexed by
`x : Fin N → 𝓧` and the `d × N` feature expectation matrix `Φ` with entries
`Φ k j = (∫ y, φ y ∂T (x j)) k` has a right inverse `R` (`Φ * R = 1`), both
`AssumpUI P T (Set.range x)` and `AssumpZeroSCE P T (Set.range x)` hold (including `a = 0`). -/
theorem thm_extrap_feature_map_rightInverse {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] [Countable 𝓥] [MeasurableSingletonClass 𝓥]
    {d N : ℕ} (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] (x : Fin N → 𝓧)
    (φ : 𝓧 → EuclideanSpace ℝ (Fin d)) (ψ : Θ → 𝓥 → EuclideanSpace ℝ (Fin d))
    (a b : ℝ)
    (hP : ∀ θ z v, (P θ z).real {v} = a * ⟪ψ θ v, φ z⟫_ℝ + b)
    (hint : ∀ j : Fin N, Integrable φ (T (x j)))
    (Φ : Matrix (Fin d) (Fin N) ℝ) (R : Matrix (Fin N) (Fin d) ℝ)
    (hΦ : ∀ (k : Fin d) (j : Fin N), Φ k j = (∫ y, φ y ∂T (x j)) k)
    (hR : Φ * R = 1) :
    AssumpUI P T (Set.range x) ∧ AssumpZeroSCE P T (Set.range x) := by
  have hUI : AssumpUI P T (Set.range x) := by
    by_cases ha : a = 0
    · rw [assumpUI_iff]
      intro θ θ' _ z _
      have hmeas : P θ z = P θ' z := by
        refine Measure.ext_of_singleton fun v ↦ ?_
        have hreal : (P θ z).real {v} = (P θ' z).real {v} := by
          rw [hP θ z v, hP θ' z v, ha]
          simp
        exact (measureReal_eq_measureReal_iff).mp hreal
      rw [hmeas, tvMetric_self]
    · have hint_range : ∀ z ∈ Set.range x, Integrable φ (T z) := by
        rintro z ⟨j, rfl⟩
        exact hint j
      refine assumpUI_of_psi_eq P T φ ψ a b hP fun θ θ' hEq v ↦ ?_
      let w : EuclideanSpace ℝ (Fin d) := ψ θ v - ψ θ' v
      let wVec : Fin d → ℝ := fun k ↦ w k
      have hker : Φ.transpose *ᵥ wVec = 0 := by
        ext j
        have hzero := feature_expectation_inner_eq_zero P T φ ψ ha b hP hint_range hEq v
          (Set.mem_range_self j)
        have hsum : (Φ.transpose *ᵥ wVec) j = ⟪w, ∫ y, φ y ∂T (x j)⟫_ℝ := by
          rw [PiLp.inner_apply]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hΦ]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [wVec, RCLike.inner_apply]
        rw [hsum, hzero, Pi.zero_apply]
      have hT : R.transpose * Φ.transpose = 1 := by
        rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
      have hwVec : wVec = 0 := by
        calc
          wVec = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ wVec := (Matrix.one_mulVec wVec).symm
          _ = (R.transpose * Φ.transpose) *ᵥ wVec := by rw [hT]
          _ = R.transpose *ᵥ (Φ.transpose *ᵥ wVec) := by rw [Matrix.mulVec_mulVec]
          _ = R.transpose *ᵥ 0 := by rw [hker]
          _ = 0 := Matrix.mulVec_zero R.transpose
      have hw : w = 0 := by
        ext k
        exact congr_fun hwVec k
      exact sub_eq_zero.mp hw
  exact ⟨hUI, lemma_ui_imply_zero_cost P T (Set.range x) hUI⟩

end FeatureMapIdentifiability

section RKHSIdentifiability

/-- Perturbation-expectation linear functional `L_x(g) = ∫ y, g y ∂T x` acting on elements
`g : H` of a reproducing kernel Hilbert space `RKHS ℝ H 𝓧 ℝ`. -/
noncomputable def rkhsLinearFunctional {𝓧 H : Type*} [MeasurableSpace 𝓧]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (T : Kernel 𝓧 𝓧) (x : 𝓧) (g : H) : ℝ :=
  ∫ y, g y ∂T x

/-- Definitional unfolding of `rkhsLinearFunctional`. -/
lemma rkhsLinearFunctional_def {𝓧 H : Type*} [MeasurableSpace 𝓧]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (T : Kernel 𝓧 𝓧) (x : 𝓧) :
    (rkhsLinearFunctional T x : H → ℝ) = fun g ↦ ∫ y, g y ∂T x := by
  rfl

/-- Evaluation of `rkhsLinearFunctional T x g` as a Bochner integral. -/
@[simp, grind =]
lemma rkhsLinearFunctional_apply {𝓧 H : Type*} [MeasurableSpace 𝓧]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (T : Kernel 𝓧 𝓧) (x : 𝓧) (g : H) :
    rkhsLinearFunctional T x g = ∫ y, g y ∂T x := by
  rfl

/-- Fubini identity for `rkhsLinearFunctional` on RKHS feature expectations `h θ j`:
when `(h θ j) y = ∫ v, f j v ∂P θ y` and `f j` is integrable under `perturbedKernel P T θ x`,
we have `rkhsLinearFunctional T x (h θ j) = ∫ v, f j v ∂perturbedKernel P T θ x`. -/
theorem rkhsLinearFunctional_h_eq {𝓧 𝓥 Θ H : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) {d : ℕ}
    (f : Fin d → 𝓥 → ℝ) (h : Θ → Fin d → H) (θ : Θ) (j : Fin d) (x : 𝓧)
    (hh : ∀ y, (h θ j) y = ∫ v, f j v ∂P θ y)
    (hf : Integrable (f j) (perturbedKernel P T θ x)) :
    rkhsLinearFunctional T x (h θ j) = ∫ v, f j v ∂perturbedKernel P T θ x := by
  rw [rkhsLinearFunctional_apply, perturbedKernel_def] at *
  rw [ProbabilityTheory.Kernel.integral_comp hf]
  exact integral_congr_ae (Filter.Eventually.of_forall hh)

/-- General RKHS identifiability condition: if agreement of
`rkhsLinearFunctional T x (h θ j)` and `rkhsLinearFunctional T x (h θ' j)` over all `x ∈ 𝒳`
and `j : Fin d` forces `θ = θ'`, then `AssumpUI P T 𝒳` and `AssumpZeroSCE P T 𝒳` hold. -/
theorem thm_extrap_RKHS_general {𝓧 𝓥 Θ H : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} {d : ℕ}
    (f : Fin d → 𝓥 → ℝ) (h : Θ → Fin d → H)
    (hh : ∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y)
    (hf_int : ∀ θ x j, x ∈ 𝒳 → Integrable (f j) (perturbedKernel P T θ x))
    (h_inj : ∀ θ θ',
      (∀ x ∈ 𝒳, ∀ j, rkhsLinearFunctional T x (h θ j) = rkhsLinearFunctional T x (h θ' j)) →
      θ = θ') :
    AssumpUI P T 𝒳 ∧ AssumpZeroSCE P T 𝒳 := by
  have hUI : AssumpUI P T 𝒳 := by
    rw [assumpUI_iff]
    intro θ θ' hEq x hx
    have hθ : θ = θ' := by
      refine h_inj θ θ' fun z hz j ↦ ?_
      have hker : perturbedKernel P T θ z = perturbedKernel P T θ' z :=
        (tvMetric_eq_zero_iff).mp (hEq z hz)
      rw [rkhsLinearFunctional_h_eq P T f h θ j z (hh θ j) (hf_int θ z j hz),
        rkhsLinearFunctional_h_eq P T f h θ' j z (hh θ' j) (hf_int θ' z j hz), hker]
    rw [hθ, tvMetric_self]
  exact ⟨hUI, lemma_ui_imply_zero_cost P T 𝒳 hUI⟩

/-- Two-step RKHS identifiability condition: if `{rkhsLinearFunctional T x | x ∈ 𝒳}`
separates elements of the RKHS `H` and `(j ↦ h θ j)` separates parameters `θ : Θ`, then
`AssumpUI P T 𝒳` and `AssumpZeroSCE P T 𝒳` hold. -/
theorem thm_extrap_RKHS {𝓧 𝓥 Θ H : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} {d : ℕ}
    (f : Fin d → 𝓥 → ℝ) (h : Θ → Fin d → H)
    (hh : ∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y)
    (hf_int : ∀ θ x j, x ∈ 𝒳 → Integrable (f j) (perturbedKernel P T θ x))
    (hL_inj : ∀ u v : H,
      (∀ x ∈ 𝒳, rkhsLinearFunctional T x u = rkhsLinearFunctional T x v) → u = v)
    (hh_inj : ∀ θ θ', (∀ j, h θ j = h θ' j) → θ = θ') :
    AssumpUI P T 𝒳 ∧ AssumpZeroSCE P T 𝒳 := by
  refine thm_extrap_RKHS_general P T f h hh hf_int fun θ θ' hEq ↦ ?_
  exact hh_inj θ θ' fun j ↦ hL_inj (h θ j) (h θ' j) fun x hx ↦ hEq x hx j

private lemma integrable_perturbedKernel_of_bounded {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {d : ℕ}
    (f : Fin d → 𝓥 → ℝ) (hf_meas : ∀ j, Measurable (f j))
    (hf_bdd : ∃ C : ℝ, ∀ j v, |f j v| ≤ C) (θ : Θ) (x : 𝓧) (j : Fin d) :
    Integrable (f j) (perturbedKernel P T θ x) := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine Integrable.of_bound (hf_meas j).aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun v ↦ (Real.norm_eq_abs _).trans_le (hC j v)

/-- Bounded-feature corollary of two-step RKHS identifiability: derives composite
`perturbedKernel`-integrability automatically from measurability and uniform boundedness of
`f : Fin d → 𝓥 → ℝ`. -/
theorem thm_extrap_RKHS_of_bounded {𝓧 𝓥 Θ H : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓥] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} {d : ℕ}
    (f : Fin d → 𝓥 → ℝ) (h : Θ → Fin d → H)
    (hf_meas : ∀ j, Measurable (f j))
    (hf_bdd : ∃ C : ℝ, ∀ j v, |f j v| ≤ C)
    (hh : ∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y)
    (hL_inj : ∀ u v : H,
      (∀ x ∈ 𝒳, rkhsLinearFunctional T x u = rkhsLinearFunctional T x v) → u = v)
    (hh_inj : ∀ θ θ', (∀ j, h θ j = h θ' j) → θ = θ') :
    AssumpUI P T 𝒳 ∧ AssumpZeroSCE P T 𝒳 :=
  thm_extrap_RKHS P T f h hh
    (fun θ x j _ ↦ integrable_perturbedKernel_of_bounded P T f hf_meas hf_bdd θ x j)
    hL_inj hh_inj

/-- Bounded-feature corollary of general RKHS identifiability: derives composite
`perturbedKernel`-integrability automatically from measurability and uniform boundedness of
`f : Fin d → 𝓥 → ℝ`. -/
theorem thm_extrap_RKHS_general_of_bounded {𝓧 𝓥 Θ H : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H 𝓧 ℝ]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} {d : ℕ}
    (f : Fin d → 𝓥 → ℝ) (h : Θ → Fin d → H)
    (hf_meas : ∀ j, Measurable (f j))
    (hf_bdd : ∃ C : ℝ, ∀ j v, |f j v| ≤ C)
    (hh : ∀ θ j y, (h θ j) y = ∫ v, f j v ∂P θ y)
    (h_inj : ∀ θ θ',
      (∀ x ∈ 𝒳, ∀ j, rkhsLinearFunctional T x (h θ j) = rkhsLinearFunctional T x (h θ' j)) →
      θ = θ') :
    AssumpUI P T 𝒳 ∧ AssumpZeroSCE P T 𝒳 :=
  thm_extrap_RKHS_general P T f h hh
    (fun θ x j _ ↦ integrable_perturbedKernel_of_bounded P T f hf_meas hf_bdd θ x j)
    h_inj

end RKHSIdentifiability

section LipschitzTVBound

/-- Lipschitz total-variation control on the perturbation kernel `T` bounds `etaT T 𝒳 δ ≤ L * δ`
for every nonempty support `𝒳`, `0 ≤ δ`, and `0 ≤ L` (including `L = 0`). -/
theorem etaT_le_of_lipschitz {𝓧 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧]
    (T : Kernel 𝓧 𝓧) {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty) {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hLip : ∀ x x', tvMetric (T x) (T x') ≤ L * dist x x') :
    etaT T 𝒳 δ ≤ L * δ := by
  rw [etaT_def]
  refine Real.iSup_le (fun x' ↦ ?_) (mul_nonneg hL hδ)
  by_cases hx' : supportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hL1 : 0 < L + 1 := by linarith
    let ε' : ℝ := ε / (L + 1)
    have hε' : 0 < ε' := div_pos hε hL1
    have hlt : supportDist x' 𝒳 < supportDist x' 𝒳 + ε' := lt_add_of_pos_right _ hε'
    rw [supportDist_def, Metric.infDist_lt_iff h𝒳] at hlt
    obtain ⟨x₀, hx₀, hdist⟩ := hlt
    have hbdd : BddBelow (Set.range fun x : 𝒳 ↦ tvMetric (T x.1) (T x')) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact tvMetric_nonneg _ _⟩
    have hinf : (⨅ x : 𝒳, tvMetric (T x.1) (T x')) ≤ tvMetric (T x₀) (T x') :=
      ciInf_le hbdd ⟨x₀, hx₀⟩
    have htv : tvMetric (T x₀) (T x') ≤ L * dist x' x₀ := by
      simpa [dist_comm] using hLip x₀ x'
    have hdist_le : dist x' x₀ ≤ δ + ε' := by
      rw [supportDist_def] at hx'
      linarith
    have hmul : L * dist x' x₀ ≤ L * (δ + ε') := mul_le_mul_of_nonneg_left hdist_le hL
    have hLeps : L * ε' ≤ ε := by
      calc
        L * (ε / (L + 1)) = (L / (L + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hL1).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    linarith
  · simp [hx', mul_nonneg hL hδ]

/-- Repaired Lipschitz TV perturbation bound: when `T` is `L`-Lipschitz in `tvMetric` (`0 ≤ L`),
`extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * L * δ` for all nonempty `𝒳` and `0 ≤ δ`
(including `L = 0`). -/
theorem extrapUncertainty_le_two_mul_lipschitz {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T] {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty)
    {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hLip : ∀ x x', tvMetric (T x) (T x') ≤ L * dist x x') :
    extrapUncertainty (perturbedClass P T) 𝒳 δ ≤ 2 * L * δ := by
  have h1 := thm_extrap_perturb_part_i P T h𝒳 hδ
  have h2 := etaT_le_of_lipschitz T h𝒳 hδ hL hLip
  linarith

end LipschitzTVBound

end Papers.arxiv_2605_04344
