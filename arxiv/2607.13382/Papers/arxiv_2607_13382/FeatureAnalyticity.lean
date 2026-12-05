module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.Basic
public import Papers.arxiv_2607_13382.ResidualOperator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Constant-Coefficient Differential Residuals and Feature-Level Analyticity

Formalizes constant-coefficient differential residual features, linearity on random-feature trial
combinations, complex affine images of Bernstein polyellipses, the general feature-level holomorphic
extension criterion for continuum residual kernels, and explicit analyticity verifications for sine
and hyperbolic tangent activations from Section 4.2 of Linghu and Wang (2026) under standard Lean
axioms.

## Main declarations

- Differential features: `coordDeriv`, `partialMultiIndex`, `multiIndexSupport`,
  `constCoeffDiffOp`, `singleLayerFeature`, `constCoeffResidualFeature`,
  `partialMultiIndex_singleLayerFeature`, `constCoeffDiffOp_singleLayerFeature`,
  `constCoeffDiffOp_trialEval`.
- Feature-level analyticity: `complexAffineImage`, `isBounded_complexAffineImage`,
  `constCoeffResidualFeature_continuous`, `constCoeffResidualFeature_bound_on_box`,
  `constCoeffResidualFeature_memLp`, `residualKernel_analytic_of_feature_analytic`,
  `iteratedDeriv_complex_eq_ofReal_of_isOpen`, `sin_residualKernel_analytic`,
  `cosh_eq_zero_iff`, `tanh_residualKernel_analytic`.

## Source correspondence

Section 4.2 (`\label{sec:effdim}`, lines 742–799) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:constant-coefficient-residual-feature}` and the complex-analyticity discussion on
lines 785–798.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory Filter TauCeti
open scoped InnerProductSpace ENNReal NNReal Topology Matrix

/-! ### 1. Constant-Coefficient Differential Operators and Single-Layer Residual Features -/

section ConstantCoeffDifferentialFeatures

/-- Coordinate partial derivative `∂_{x_i} f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordDeriv {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem coordDeriv_def {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem coordDeriv_apply {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Multi-index partial derivative `∂^α f` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialMultiIndex {d : ℕ} (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldr d (fun j g ↦ (coordDeriv j)^[α j] g) f

theorem partialMultiIndex_def {d : ℕ} (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialMultiIndex α f = Fin.foldr d (fun j g ↦ (coordDeriv j)^[α j] g) f := by rfl

/-- Multi-index support `{α : Fin d → ℕ | ∑ i, α i ≤ mL}` of order at most `mL`. -/
def multiIndexSupport (d mL : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (mL + 1)).filter fun α ↦ ∑ i : Fin d, α i ≤ mL

theorem multiIndexSupport_def (d mL : ℕ) :
    multiIndexSupport d mL = (Fintype.piFinset fun _ : Fin d ↦ Finset.range (mL + 1)).filter
      fun α ↦ ∑ i : Fin d, α i ≤ mL := by rfl

@[simp, grind =]
theorem mem_multiIndexSupport_iff {d mL : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexSupport d mL ↔ ∑ i : Fin d, α i ≤ mL := by
  rw [multiIndexSupport_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)), h⟩⟩

/-- Constant-coefficient differential operator `(L u)(x) = ∑ α ∈ S, a α * ∂^α u x`. -/
noncomputable def constCoeffDiffOp {d : ℕ} (a : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α ∈ S, a α * partialMultiIndex α u x

theorem constCoeffDiffOp_def {d : ℕ} (a : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    constCoeffDiffOp a S u x = ∑ α ∈ S, a α * partialMultiIndex α u x := by rfl

@[simp, grind =]
theorem constCoeffDiffOp_apply {d : ℕ} (a : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    constCoeffDiffOp a S u x = ∑ α ∈ S, a α * partialMultiIndex α u x := by rfl

/-- Single-layer random feature `φ(x; w, b) = σ(⟪w, x⟫_ℝ + b)`. -/
noncomputable def singleLayerFeature {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := σ (⟪w, x⟫_ℝ + b)

theorem singleLayerFeature_def {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : singleLayerFeature σ w b x = σ (⟪w, x⟫_ℝ + b) := by rfl

@[simp, grind =]
theorem singleLayerFeature_apply {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : singleLayerFeature σ w b x = σ (⟪w, x⟫_ℝ + b) := by rfl

/-- Constant-coefficient residual feature `ζ_θ(x) = L(φ(·; θ.1, θ.2))(x)`. -/
noncomputable def constCoeffResidualFeature {d : ℕ} (a : (Fin d → ℕ) → ℝ)
    (S : Finset (Fin d → ℕ)) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin d) × ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  constCoeffDiffOp a S (singleLayerFeature σ θ.1 θ.2) x

theorem constCoeffResidualFeature_def {d : ℕ} (a : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin d) × ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    constCoeffResidualFeature a S σ θ x =
      constCoeffDiffOp a S (singleLayerFeature σ θ.1 θ.2) x := by rfl

private lemma coordDeriv_comp_inner_add {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g (⟪w, x⟫_ℝ + b)) :
    coordDeriv i (fun y ↦ g (⟪w, y⟫_ℝ + b)) x = w i * deriv g (⟪w, x⟫_ℝ + b) := by
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b)
      (_root_.innerSL ℝ w) x := (_root_.innerSL ℝ w).hasFDerivAt.add_const b
  have hcomp := hg.hasDerivAt.comp_hasFDerivAt x hL
  change fderiv ℝ (g ∘ fun y ↦ ⟪w, y⟫_ℝ + b) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv, smul_apply, _root_.innerSL_apply_apply, show ⟪w, EuclideanSpace.single i 1⟫_ℝ =
      w i from by rw [PiLp.inner_apply, Finset.sum_eq_single i (fun _ _ h ↦ by simp [h])
        (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]; simp, smul_eq_mul, mul_comm]

private lemma iter_coordDeriv_comp_inner_add {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ k g → ∀ x : EuclideanSpace ℝ (Fin d),
      (coordDeriv i)^[k] (fun y ↦ g (⟪w, y⟫_ℝ + b)) x =
        w i ^ k * iteratedDeriv k g (⟪w, x⟫_ℝ + b)
  | 0, _, _, _ => by simp
  | k + 1, g, hg, x => by
    have hfun : (coordDeriv i)^[k] (fun y ↦ g (⟪w, y⟫_ℝ + b)) =
        fun y ↦ (fun t ↦ w i ^ k * iteratedDeriv k g t) (⟪w, y⟫_ℝ + b) :=
      funext (iter_coordDeriv_comp_inner_add i w b k (hg.of_le (by exact_mod_cast Nat.le_succ k)))
    rw [Function.iterate_succ_apply', hfun, coordDeriv_comp_inner_add i w b (x := x)
      ((hg.differentiable_iteratedDeriv' k _).const_mul _),
      deriv_const_mul _ (hg.differentiable_iteratedDeriv' k _), iteratedDeriv_succ,
      pow_succ', mul_assoc]

private lemma contDiff_iteratedDeriv_of_add {m n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + n) f) :
    ContDiff ℝ m (iteratedDeriv n f) := by
  have hiter (r : ℕ) : iteratedDeriv r (iteratedDeriv n f) = iteratedDeriv (r + n) f := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hiter r]
    exact hf.continuous_iteratedDeriv (r + n) (by exact_mod_cast Nat.add_le_add_right hr n)
  · rw [hiter r]
    exact hf.differentiable_iteratedDeriv (r + n) (by exact_mod_cast Nat.add_lt_add_right hr n)

private lemma foldr_coordDeriv_singleLayer {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : ∀ (k : ℕ) (ι : Fin k → Fin d) (α : Fin k → ℕ), ContDiff ℝ (∑ j : Fin k, α j) σ →
      ∀ x : EuclideanSpace ℝ (Fin d),
        Fin.foldr k (fun j g ↦ (coordDeriv (ι j))^[α j] g) (singleLayerFeature σ w b) x =
          (∏ j : Fin k, w (ι j) ^ α j) * iteratedDeriv (∑ j : Fin k, α j) σ (⟪w, x⟫_ℝ + b)
  | 0, _, _, _, _ => by simp
  | k + 1, ι, α, hσ, x => by
    have hsum_eq : ∑ j : Fin (k + 1), α j = α 0 + ∑ j : Fin k, α j.succ := Fin.sum_univ_succ α
    have hσ_nat : ContDiff ℝ (↑(∑ j : Fin (k + 1), α j)) σ := by simpa only [Nat.cast_sum] using hσ
    have hσ_add : ContDiff ℝ (↑(α 0 + ∑ j : Fin k, α j.succ)) σ := hsum_eq ▸ hσ_nat
    have ih : Fin.foldr k (fun j g ↦ (coordDeriv (ι j.succ))^[α j.succ] g)
        (singleLayerFeature σ w b) = fun y ↦ (fun t ↦ (∏ j : Fin k, w (ι j.succ) ^ α j.succ) *
          iteratedDeriv (∑ j : Fin k, α j.succ) σ t) (⟪w, y⟫_ℝ + b) :=
      funext (foldr_coordDeriv_singleLayer σ w b k (ι ∘ Fin.succ) (α ∘ Fin.succ)
        (by simpa only [Nat.cast_sum] using hσ_add.of_le (by exact_mod_cast Nat.le_add_left _ _)))
    have hcd : ContDiff ℝ (α 0) (fun t ↦ (∏ j : Fin k, w (ι j.succ) ^ α j.succ) *
        iteratedDeriv (∑ j : Fin k, α j.succ) σ t) :=
      contDiff_const.mul (contDiff_iteratedDeriv_of_add (by simpa only [Nat.cast_add] using hσ_add))
    rw [Fin.foldr_succ]
    change (coordDeriv (ι 0))^[α 0] (Fin.foldr k
      (fun j g ↦ (coordDeriv (ι j.succ))^[α j.succ] g) (singleLayerFeature σ w b)) x = _
    rw [ih, iter_coordDeriv_comp_inner_add (ι 0) w b (α 0) hcd x,
      iteratedDeriv_const_mul_field, hsum_eq, Fin.prod_univ_succ]
    have hcomp : iteratedDeriv (α 0) (iteratedDeriv (∑ j : Fin k, α j.succ) σ) =
        iteratedDeriv (α 0 + ∑ j : Fin k, α j.succ) σ := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply]
    rw [hcomp]; ring

/-- Closed-form derivative identity for `partialMultiIndex` on a single-layer feature. -/
theorem partialMultiIndex_singleLayerFeature {d : ℕ} (α : Fin d → ℕ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (∑ i : Fin d, α i) σ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialMultiIndex α (singleLayerFeature σ w b) x =
      (∏ i : Fin d, w i ^ α i) * iteratedDeriv (∑ i : Fin d, α i) σ (⟪w, x⟫_ℝ + b) :=
  foldr_coordDeriv_singleLayer σ w b d id α hσ x

/-- Closed-form identity for a constant-coefficient differential operator applied to a single-layer
feature: `(L φ)(x; w, b) = ∑ α ∈ S, a_α w^α σ^{(|α|)}(w · x + b)`. -/
theorem constCoeffDiffOp_singleLayerFeature {d : ℕ} (a : (Fin d → ℕ) → ℝ)
    (S : Finset (Fin d → ℕ)) {σ : ℝ → ℝ} (hσ : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) σ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    constCoeffDiffOp a S (singleLayerFeature σ w b) x =
      ∑ α ∈ S, a α * (∏ i : Fin d, w i ^ α i) *
        iteratedDeriv (∑ i : Fin d, α i) σ (⟪w, x⟫_ℝ + b) := by
  rw [constCoeffDiffOp_apply]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [partialMultiIndex_singleLayerFeature α (hσ α hα), mul_assoc]

private lemma contDiff_iter_coordDeriv {d m : ℕ} (i : Fin d) :
    ∀ (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (m + k : ℕ) f →
      ContDiff ℝ m ((coordDeriv i)^[k] f)
  | 0, _, hf => by simpa using hf
  | k + 1, f, hf => by
    rw [Function.iterate_succ_apply']
    have ih := contDiff_iter_coordDeriv i k ((by omega : m + (k + 1) = (m + 1) + k) ▸ hf)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
      (ih.fderiv_right (m := m) (by norm_cast))

private lemma iter_coordDeriv_finset_sum_smul {d M : ℕ} (i : Fin d) (c : Fin M → ℝ) :
    ∀ (k : ℕ) (ψ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ), (∀ m, ContDiff ℝ k (ψ m)) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        (coordDeriv i)^[k] (fun y ↦ ∑ m : Fin M, c m * ψ m y) x =
          ∑ m : Fin M, c m * (coordDeriv i)^[k] (ψ m) x
  | 0, _, _, _ => by simp
  | k + 1, ψ, hψ, x => by
    have ih := funext (iter_coordDeriv_finset_sum_smul i c k ψ
      (fun m ↦ (hψ m).of_le (by exact_mod_cast Nat.le_succ k)))
    have hdiff : ∀ m, Differentiable ℝ ((coordDeriv i)^[k] (ψ m)) := fun m ↦
      (contDiff_iter_coordDeriv (m := 1) i k (by simpa [add_comm] using hψ m)).differentiable
        one_ne_zero
    have hhas : HasFDerivAt (fun y ↦ ∑ m : Fin M, c m * (coordDeriv i)^[k] (ψ m) y)
        (∑ m : Fin M, c m • fderiv ℝ ((coordDeriv i)^[k] (ψ m)) x) x :=
      HasFDerivAt.fun_sum fun m _ ↦ ((hdiff m x).hasFDerivAt.const_mul (c m)).congr_fderiv rfl
    rw [Function.iterate_succ_apply', ih, coordDeriv_apply, hhas.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [smul_apply, smul_eq_mul, Function.iterate_succ_apply', coordDeriv_apply]

private lemma foldr_coordDeriv_finset_sum_smul {d M : ℕ} (c : Fin M → ℝ) :
    ∀ (k : ℕ) (ι : Fin k → Fin d) (α : Fin k → ℕ) (ψ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ m, ContDiff ℝ (∑ j : Fin k, α j : ℕ) (ψ m)) → ∀ x : EuclideanSpace ℝ (Fin d),
        Fin.foldr k (fun j g ↦ (coordDeriv (ι j))^[α j] g) (fun y ↦ ∑ m : Fin M, c m * ψ m y) x =
          ∑ m : Fin M, c m * Fin.foldr k (fun j g ↦ (coordDeriv (ι j))^[α j] g) (ψ m) x
  | 0, _, _, _, _, _ => by simp
  | k + 1, ι, α, ψ, hψ, x => by
    have hsum : (∑ i : Fin (k + 1), α i) = α 0 + ∑ i : Fin k, α i.succ := Fin.sum_univ_succ α
    have ih : Fin.foldr k (fun j g ↦ (coordDeriv (ι j.succ))^[α j.succ] g)
        (fun y ↦ ∑ m, c m * ψ m y) = fun y ↦ ∑ m, c m *
          Fin.foldr k (fun j g ↦ (coordDeriv (ι j.succ))^[α j.succ] g) (ψ m) y :=
      funext (foldr_coordDeriv_finset_sum_smul c k (ι ∘ Fin.succ) (α ∘ Fin.succ) ψ
        (fun m ↦ (hψ m).of_le (by exact_mod_cast (by rw [hsum]; exact Nat.le_add_left _ _))))
    have hcd : ∀ (r : ℕ) (ι' : Fin r → Fin d) (α' : Fin r → ℕ) {m₀ : ℕ}
        {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (m₀ + ∑ j, α' j : ℕ) f →
          ContDiff ℝ m₀ (Fin.foldr r (fun j g ↦ (coordDeriv (ι' j))^[α' j] g) f) := by
      intro r; induction r with
      | zero => intro _ _ _ f hf; simpa using hf
      | succ r ihr =>
        intro ι' α' m₀ f hf; rw [Fin.foldr_succ]
        have hs : m₀ + ∑ j : Fin (r + 1), α' j = (m₀ + α' 0) + ∑ j : Fin r, α' j.succ := by
          rw [Fin.sum_univ_succ]; omega
        exact contDiff_iter_coordDeriv (ι' 0) (α' 0) (ihr _ _ (hs ▸ hf))
    rw [Fin.foldr_succ]
    change (coordDeriv (ι 0))^[α 0] (Fin.foldr k
      (fun j g ↦ (coordDeriv (ι j.succ))^[α j.succ] g) (fun y ↦ ∑ m, c m * ψ m y)) x = _
    rw [ih, iter_coordDeriv_finset_sum_smul (ι 0) c (α 0) _ (fun m ↦ hcd k _ _ (by
      have hm : ContDiff ℝ (↑(∑ i : Fin (k + 1), α i)) (ψ m) := by
        simpa only [Nat.cast_sum] using hψ m
      simpa only [zero_add, ← hsum, Function.comp_apply] using hm)) x]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [Fin.foldr_succ]

/-- Linearity of `constCoeffDiffOp` on random-feature trial evaluations `trialEval φ c`. -/
theorem constCoeffDiffOp_trialEval {d M : ℕ} (a : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    {φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ m : Fin M, ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) (φ m)) (c : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    constCoeffDiffOp a S (trialEval φ c) x =
      ∑ m : Fin M, c m * constCoeffDiffOp a S (φ m) x := by
  simp only [constCoeffDiffOp_apply, partialMultiIndex_def, trialEval_def]
  calc ∑ α ∈ S, a α * Fin.foldr d (fun j g ↦ (coordDeriv j)^[α j] g)
        (fun y ↦ ∑ m : Fin M, c m * φ m y) x
      = ∑ α ∈ S, a α * ∑ m : Fin M, c m *
          Fin.foldr d (fun j g ↦ (coordDeriv j)^[α j] g) (φ m) x :=
        Finset.sum_congr rfl fun α hα ↦ by
          have h := foldr_coordDeriv_finset_sum_smul c d id α φ
            (fun m ↦ by simpa only [Nat.cast_sum] using hφ m α hα) x
          exact congrArg (a α * ·) (by simpa only [id_eq] using h)
    _ = ∑ m : Fin M, c m * ∑ α ∈ S, a α *
          Fin.foldr d (fun j g ↦ (coordDeriv j)^[α j] g) (φ m) x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Complex Affine Images and Residual-Kernel Analyticity -/

/-- Complex affine image `Z_ρ = {∑ i, w_i ξ_i + b_θ | ξ ∈ E_ρ([a, b]), (w, b_θ) ∈ supp}` of a
Bernstein polyellipse under parameter pairs `(w, b_θ) ∈ supp`. -/
def complexAffineImage {d : ℕ} (a b : Fin d → ℝ) (ρ_ell : ℝ)
    (supp : Set (EuclideanSpace ℝ (Fin d) × ℝ)) : Set ℂ :=
  {z : ℂ | ∃ (ξ : Fin d → ℂ) (θ : EuclideanSpace ℝ (Fin d) × ℝ),
    ξ ∈ Complex.bernsteinPolyellipse a b ρ_ell ∧ θ ∈ supp ∧
      z = (∑ i : Fin d, (θ.1 i : ℂ) * ξ i) + (θ.2 : ℂ)}

theorem complexAffineImage_def {d : ℕ} (a b : Fin d → ℝ) (ρ_ell : ℝ)
    (supp : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    complexAffineImage a b ρ_ell supp =
      {z : ℂ | ∃ (ξ : Fin d → ℂ) (θ : EuclideanSpace ℝ (Fin d) × ℝ),
        ξ ∈ Complex.bernsteinPolyellipse a b ρ_ell ∧ θ ∈ supp ∧
          z = (∑ i : Fin d, (θ.1 i : ℂ) * ξ i) + (θ.2 : ℂ)} := by rfl

@[simp, grind =]
theorem mem_complexAffineImage_iff {d : ℕ} {a b : Fin d → ℝ} {ρ_ell : ℝ}
    {supp : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {z : ℂ} :
    z ∈ complexAffineImage a b ρ_ell supp ↔
      ∃ (ξ : Fin d → ℂ) (θ : EuclideanSpace ℝ (Fin d) × ℝ),
        ξ ∈ Complex.bernsteinPolyellipse a b ρ_ell ∧ θ ∈ supp ∧
          z = (∑ i : Fin d, (θ.1 i : ℂ) * ξ i) + (θ.2 : ℂ) := Iff.rfl

private lemma norm_coord_le_of_mem_bernsteinPolyellipse {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {ρ_ell : ℝ} (hρ : 1 < ρ_ell) {ξ : Fin d → ℂ}
    (hξ : ξ ∈ Complex.bernsteinPolyellipse a b ρ_ell) (i : Fin d) :
    ‖ξ i‖ ≤ |Complex.boxMid a b i| +
      Complex.boxHalfWidth a b i * Complex.bernsteinSemiMajor ρ_ell := by
  have hmem := (Complex.mem_bernsteinEllipse_iff hρ).mp
    ((Complex.mem_bernsteinPolyellipse_iff hab).mp hξ i)
  have hA := Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hB := Complex.bernsteinSemiMinor_pos hρ
  have hBA : Complex.bernsteinSemiMinor ρ_ell ≤ Complex.bernsteinSemiMajor ρ_ell := by
    rw [Complex.bernsteinSemiMinor_def, Complex.bernsteinSemiMajor_def]
    linarith [inv_pos.mpr (zero_lt_one.trans hρ)]
  have hw_norm : ‖Complex.boxToCube a b ξ i‖ ≤ Complex.bernsteinSemiMajor ρ_ell := by
    have h1 : (Complex.boxToCube a b ξ i).re ^ 2 / Complex.bernsteinSemiMajor ρ_ell ^ 2 +
        (Complex.boxToCube a b ξ i).im ^ 2 / Complex.bernsteinSemiMajor ρ_ell ^ 2 ≤ 1 := by
      calc _ ≤ (Complex.boxToCube a b ξ i).re ^ 2 / Complex.bernsteinSemiMajor ρ_ell ^ 2 +
            (Complex.boxToCube a b ξ i).im ^ 2 / Complex.bernsteinSemiMinor ρ_ell ^ 2 :=
            add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hB)
              (pow_le_pow_left₀ hB.le hBA 2)) _
        _ ≤ 1 := by rw [← div_pow, ← div_pow]; exact hmem.le
    rw [← add_div, div_le_one (sq_pos_of_pos hA)] at h1
    have hnorm_sq : ‖Complex.boxToCube a b ξ i‖ ^ 2 =
        (Complex.boxToCube a b ξ i).re ^ 2 + (Complex.boxToCube a b ξ i).im ^ 2 := by
      rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, Real.sq_sqrt (by positivity)]
    exact le_of_sq_le_sq (hnorm_sq ▸ h1) hA.le
  rw [show ξ i = (Complex.boxMid a b i : ℂ) +
      (Complex.boxHalfWidth a b i : ℂ) * Complex.boxToCube a b ξ i from by
    simpa [Complex.cubeToBox_apply] using (congrFun (Complex.cubeToBox_boxToCube hab ξ) i).symm]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Complex.boxHalfWidth_pos hab i).le]
  gcongr; exact (Complex.boxHalfWidth_pos hab i).le

/-- Boundedness of `complexAffineImage` when `supp` is bounded. -/
theorem isBounded_complexAffineImage {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {ρ_ell : ℝ} (hρ : 1 < ρ_ell) {supp : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hsupp : Bornology.IsBounded supp) :
    Bornology.IsBounded (complexAffineImage a b ρ_ell supp) := by
  obtain ⟨R, hR⟩ := hsupp.subset_closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ)
  let Mξ : ℝ := ∑ i : Fin d,
    (|Complex.boxMid a b i| + Complex.boxHalfWidth a b i * Complex.bernsteinSemiMajor ρ_ell)
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨max R 0 * (Mξ + 1), fun z hz ↦ ?_⟩
  obtain ⟨ξ, θ, hξ, hθ, rfl⟩ := hz
  have hθ_norm := (mem_closedBall_zero_iff.mp (hR hθ)).trans (le_max_left R 0)
  have h1 : ∀ i : Fin d, ‖(θ.1 i : ℂ)‖ ≤ max R 0 := fun i ↦ by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le θ.1 i).trans
      ((le_max_left ‖θ.1‖ ‖θ.2‖).trans hθ_norm)
  have h2 : ‖(θ.2 : ℂ)‖ ≤ max R 0 := by
    rw [Complex.norm_real]; exact (le_max_right ‖θ.1‖ ‖θ.2‖).trans hθ_norm
  have hsum_norm : ‖∑ i : Fin d, (θ.1 i : ℂ) * ξ i‖ ≤ ∑ i : Fin d, ‖(θ.1 i : ℂ)‖ * ‖ξ i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  rw [mem_closedBall_zero_iff]
  calc ‖(∑ i : Fin d, (θ.1 i : ℂ) * ξ i) + (θ.2 : ℂ)‖
      ≤ (∑ i : Fin d, ‖(θ.1 i : ℂ)‖ * ‖ξ i‖) + ‖(θ.2 : ℂ)‖ := (norm_add_le _ _).trans (by gcongr)
    _ ≤ (∑ i : Fin d, max R 0 * (|Complex.boxMid a b i| +
          Complex.boxHalfWidth a b i * Complex.bernsteinSemiMajor ρ_ell)) + max R 0 :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul (h1 i)
          (norm_coord_le_of_mem_bernsteinPolyellipse hab hρ hξ i) (norm_nonneg _)
          (le_max_right _ _)) h2
    _ = max R 0 * (Mξ + 1) := by rw [← Finset.mul_sum]; ring

private lemma continuousOn_sum_finset {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E) {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_prod_finset {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [CommMonoid E] [ContinuousMul E] (s : Finset ι) (f : ι → X → E) {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_prod_ofReal_pow_le {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} {R₀ : ℝ}
    (hw : ∀ i : Fin d, ‖(w i : ℂ)‖ ≤ R₀) (α : Fin d → ℕ) :
    (∏ i : Fin d, ‖(w i : ℂ) ^ α i‖) ≤ R₀ ^ (∑ i : Fin d, α i) := by
  calc (∏ i : Fin d, ‖(w i : ℂ) ^ α i‖) = ∏ i : Fin d, ‖(w i : ℂ)‖ ^ α i :=
        Finset.prod_congr rfl fun i _ ↦ norm_pow _ _
    _ ≤ ∏ i : Fin d, R₀ ^ α i := by gcongr with i; exact hw i
    _ = R₀ ^ (∑ i : Fin d, α i) := Finset.prod_pow_eq_pow_sum _ _ _

/-- Joint continuity of `(θ, x) ↦ constCoeffResidualFeature a S σ θ x`. -/
theorem constCoeffResidualFeature_continuous {d : ℕ} (a : (Fin d → ℕ) → ℝ)
    (S : Finset (Fin d → ℕ)) {σ : ℝ → ℝ} (hσ : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) σ) :
    Continuous (Function.uncurry (constCoeffResidualFeature a S σ)) := by
  rw [show Function.uncurry (constCoeffResidualFeature a S σ) =
      fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        ∑ α ∈ S, a α * (∏ i : Fin d, p.1.1 i ^ α i) *
          iteratedDeriv (∑ i : Fin d, α i) σ (⟪p.1.1, p.2⟫_ℝ + p.1.2) from
    funext fun ⟨θ, x⟩ ↦ constCoeffDiffOp_singleLayerFeature a S hσ θ.1 θ.2 x, ← continuousOn_univ]
  refine continuousOn_sum_finset S _ fun α hα ↦ (continuousOn_const.mul
    (continuousOn_prod_finset Finset.univ _ fun i _ ↦ Continuous.continuousOn
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (continuous_fst.comp continuous_fst)).pow (α i)))).mul ?_
  have hσ_nat : ContDiff ℝ (↑(∑ i : Fin d, α i)) σ := by simpa only [Nat.cast_sum] using hσ α hα
  exact ((hσ_nat.continuous_iteratedDeriv' _).comp
    (((continuous_fst.comp continuous_fst).inner continuous_snd).add
      (continuous_snd.comp continuous_fst))).continuousOn

/-- Uniform bound on `constCoeffResidualFeature` over `supp × Ω` when `Ω` is box-contained and
`supp` is bounded. -/
theorem constCoeffResidualFeature_bound_on_box {d : ℕ} (a_box b_box : Fin d → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    (a_op : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ)) {σ : ℝ → ℝ}
    (hσ : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) σ)
    {supp : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hsupp : Bornology.IsBounded supp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ supp, ∀ x ∈ Ω, |constCoeffResidualFeature a_op S σ θ x| ≤ C := by
  let Bx : ℝ := ∑ i : Fin d, max |a_box i| |b_box i|
  have hx_bound : ∀ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Ω → |⟪w, x⟫_ℝ + b| ≤ ‖w‖ * Bx + |b| := fun w b x hx ↦ by
    have hxi : ∀ i : Fin d, |x i| ≤ max |a_box i| |b_box i| := fun i ↦ abs_le.mpr
      ⟨by linarith [(hΩ hx i).1, neg_abs_le (a_box i), le_max_left |a_box i| |b_box i|],
       by linarith [(hΩ hx i).2, le_abs_self (b_box i), le_max_right |a_box i| |b_box i|]⟩
    have hdot : |⟪w, x⟫_ℝ| ≤ ‖w‖ * Bx := by
      rw [PiLp.inner_apply]
      calc |∑ i : Fin d, x i * w i| ≤ ∑ i : Fin d, |x i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, max |a_box i| |b_box i| * ‖w‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hxi i) (PiLp.norm_apply_le w i) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hxi i))
        _ = ‖w‖ * Bx := by rw [← Finset.sum_mul, mul_comm]
    exact (abs_add_le _ _).trans (by gcongr)
  obtain ⟨R, hR⟩ := hsupp.subset_closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ)
  let R₀ : ℝ := max R 0; let M : ℝ := R₀ * Bx + R₀
  have hbd_α : ∀ α : {α // α ∈ S}, ∃ Bα : ℝ, ∀ t ∈ Set.Icc (-M) M,
      |iteratedDeriv (∑ i : Fin d, α.1 i) σ t| ≤ Bα := fun α ↦ by
    have hσ_nat : ContDiff ℝ (↑(∑ i : Fin d, α.1 i)) σ := by
      simpa only [Nat.cast_sum] using hσ α.1 α.2
    obtain ⟨Bα, hBα⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      (hσ_nat.continuous_iteratedDeriv' _).continuousOn
    exact ⟨Bα, fun t ht ↦ by simpa [Real.norm_eq_abs] using hBα t ht⟩
  choose Bα hBα using hbd_α
  let C : ℝ := ∑ α ∈ S.attach, |a_op α.1| * (R₀ ^ ∑ i : Fin d, α.1 i) * max (Bα α) 0
  refine ⟨max C 0, le_max_right _ _, fun θ hθ x hx ↦ ?_⟩
  have hθR : ‖θ‖ ≤ R₀ := (mem_closedBall_zero_iff.mp (hR hθ)).trans (le_max_left _ _)
  have h1 : ‖θ.1‖ ≤ R₀ := (le_max_left ‖θ.1‖ ‖θ.2‖).trans hθR
  have hxt : |⟪θ.1, x⟫_ℝ + θ.2| ≤ M := (hx_bound θ.1 θ.2 x hx).trans (add_le_add
    (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun i _ ↦
      le_trans (abs_nonneg _) (le_max_left _ _))) ((le_max_right ‖θ.1‖ ‖θ.2‖).trans hθR))
  rw [constCoeffResidualFeature_def, constCoeffDiffOp_singleLayerFeature a_op S hσ,
    ← Finset.sum_attach]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ ↦ ?_).trans
    (le_max_left C 0))
  rw [abs_mul, abs_mul, Finset.abs_prod]
  have hprod_le : (∏ i : Fin d, |θ.1 i ^ α.1 i|) ≤ R₀ ^ ∑ i : Fin d, α.1 i := by
    calc (∏ i : Fin d, |θ.1 i ^ α.1 i|) = ∏ i : Fin d, |θ.1 i| ^ α.1 i :=
          Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
      _ ≤ ∏ i : Fin d, R₀ ^ α.1 i := by gcongr with i; exact (PiLp.norm_apply_le θ.1 i).trans h1
      _ = R₀ ^ ∑ i : Fin d, α.1 i := Finset.prod_pow_eq_pow_sum _ _ _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _))
    ((hBα α _ (abs_le.mp hxt)).trans (le_max_left _ _)) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) _))

/-- Membership `MemLp (constCoeffResidualFeature a_op S σ θ) 2 μ` on box-supported finite `μ`. -/
theorem constCoeffResidualFeature_memLp {d : ℕ} (a_box b_box : Fin d → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμΩ : μ Ωᶜ = 0)
    (a_op : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ)) {σ : ℝ → ℝ}
    (hσ : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) σ) (θ : EuclideanSpace ℝ (Fin d) × ℝ) :
    MemLp (constCoeffResidualFeature a_op S σ θ) 2 μ := by
  obtain ⟨C, _, hC⟩ := constCoeffResidualFeature_bound_on_box a_box b_box hΩ a_op S hσ
    (Bornology.isBounded_singleton (x := θ))
  refine MemLp.of_bound ((constCoeffResidualFeature_continuous a_op S hσ).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr hμΩ] with x hx; simpa only [Real.norm_eq_abs] using hC θ rfl x hx

/-- **Feature-level analyticity criterion for residual kernels**: if each required derivative
`σ^{(|α|)}` extends holomorphically and boundedly across an open neighborhood of
`complexAffineImage a_box b_box ρ_ell ρ.support`, then `residualKernel` extends holomorphically and
uniformly boundedly in its first variable across `bernsteinPolyellipse`. -/
theorem residualKernel_analytic_of_feature_analytic {d : ℕ} (a_box b_box : Fin d → ℝ)
    (hab : ∀ i, a_box i < b_box i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure ρ]
    (hsupp_bdd : Bornology.IsBounded ρ.support) {ρ_ell : ℝ} (hρ_ell : 1 < ρ_ell)
    (a_op : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ)) {σ : ℝ → ℝ}
    (hσ : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) σ)
    (hfeat : ∀ α ∈ S, ∃ (U_α : Set ℂ) (Φ_α : ℂ → ℂ) (B_α : ℝ),
      IsOpen U_α ∧ complexAffineImage a_box b_box ρ_ell ρ.support ⊆ U_α ∧
        DifferentiableOn ℂ Φ_α U_α ∧
        (∀ t : ℝ, (t : ℂ) ∈ U_α →
          Φ_α (t : ℂ) = ((iteratedDeriv (∑ i : Fin d, α i) σ t : ℝ) : ℂ)) ∧
        (∀ z ∈ complexAffineImage a_box b_box ρ_ell ρ.support, ‖Φ_α z‖ ≤ B_α)) :
    let ζ := constCoeffResidualFeature a_op S σ
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k) := by
  classical
  intro ζ
  choose U_α Φ_α B_α hU_open hU_sub hΦ_diff hΦ_real hΦ_bd using
    fun α : {α // α ∈ S} ↦ hfeat α.1 α.2
  have hζ_cont := constCoeffResidualFeature_continuous a_op S hσ
  obtain ⟨C_ζ, hCζ_nn, hCζ⟩ :=
    constCoeffResidualFeature_bound_on_box a_box b_box hΩ a_op S hσ hsupp_bdd
  obtain ⟨R_θ, hR_θ⟩ := hsupp_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d) × ℝ)
  let R₀ : ℝ := max R_θ 0
  have hR₀_w : ∀ θ ∈ ρ.support, ∀ i : Fin d, ‖(θ.1 i : ℂ)‖ ≤ R₀ := fun θ hθ i ↦ by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le θ.1 i).trans ((le_max_left ‖θ.1‖ ‖θ.2‖).trans
      ((mem_closedBall_zero_iff.mp (hR_θ hθ)).trans (le_max_left _ _)))
  let aff : (Fin d → ℂ) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℂ :=
    fun ξ θ ↦ (∑ i : Fin d, (θ.1 i : ℂ) * ξ i) + (θ.2 : ℂ)
  have haff_cont : Continuous (Function.uncurry aff) := Continuous.add
    (continuousOn_univ.mp (continuousOn_sum_finset Finset.univ _ fun i _ ↦ Continuous.continuousOn
      ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (continuous_fst.comp continuous_snd))).mul ((continuous_apply i).comp continuous_fst))))
    (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd))
  let Z : (EuclideanSpace ℝ (Fin d) × ℝ) → (Fin d → ℂ) → ℂ := fun θ ξ ↦
    ∑ α ∈ S.attach, (a_op α.1 : ℂ) * (∏ i : Fin d, (θ.1 i : ℂ) ^ α.1 i) * Φ_α α (aff ξ θ)
  let C_k : ℝ := max ((∑ α ∈ S.attach, |a_op α.1| * R₀ ^ (∑ i : Fin d, α.1 i) *
    max (B_α α) 0) * C_ζ) 1
  have hae_supp : ∀ᵐ θ ∂ρ, θ ∈ ρ.support := ae_iff.mpr (Measure.measure_compl_support (μ := ρ))
  refine ⟨C_k, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x' hx' ↦ ?_⟩
  let F : (Fin d → ℂ) → ℂ := fun ξ ↦ ∫ θ, Z θ ξ * (ζ θ x' : ℂ) ∂ρ
  have hZ_meas : ∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell,
      AEStronglyMeasurable (fun θ ↦ Z θ ξ * (ζ θ x' : ℂ)) ρ := fun ξ hξ ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_supp]
    exact ContinuousOn.aestronglyMeasurable (ContinuousOn.mul
      (continuousOn_sum_finset S.attach _ fun α _ ↦ ContinuousOn.mul
        (continuousOn_const.mul (continuousOn_prod_finset Finset.univ _ fun i _ ↦
          Continuous.continuousOn ((Complex.continuous_ofReal.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst)).pow (α.1 i))))
        ((hΦ_diff α).continuousOn.comp
          (haff_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun θ hθ ↦ hU_sub α ⟨ξ, θ, hξ, hθ, rfl⟩))
      (Complex.continuous_ofReal.comp
        (hζ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn)
      Measure.isClosed_support.measurableSet
  have hZ_bd : ∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell,
      ∀ᵐ θ ∂ρ, ‖Z θ ξ * (ζ θ x' : ℂ)‖ ≤ C_k := fun ξ hξ ↦ hae_supp.mono fun θ hθ ↦ by
    have hZ_le : ‖Z θ ξ‖ ≤
        ∑ α ∈ S.attach, |a_op α.1| * R₀ ^ (∑ i : Fin d, α.1 i) * max (B_α α) 0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_prod_ofReal_pow_le (hR₀_w θ hθ) α.1)
        (abs_nonneg _)) ((hΦ_bd α _ ⟨ξ, θ, hξ, hθ, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) _))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hZ_le (hCζ θ hθ x' hx') (abs_nonneg _) (Finset.sum_nonneg fun α _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) _))
        (le_max_right _ _))).trans (le_max_left _ _)
  have hZ_int (ξ : Fin d → ℂ) (hξ : ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell) :
      Integrable (fun θ ↦ Z θ ξ * (ζ θ x' : ℂ)) ρ :=
    (integrable_const C_k).mono' (hZ_meas ξ hξ) (hZ_bd ξ hξ)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro ξ₀ hξ₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (Complex.isOpen_bernsteinPolyellipse hab hρ_ell) ξ₀ hξ₀
    have hK_img : IsCompact (Function.uncurry aff '' (Metric.closedBall ξ₀ (r / 2) ×ˢ ρ.support)) :=
      ((isCompact_closedBall _ _).prod (IsCompact.of_isClosed_subset
        (isCompact_closedBall 0 R_θ) Measure.isClosed_support hR_θ)).image haff_cont
    have hK_sub : Function.uncurry aff '' (Metric.closedBall ξ₀ (r / 2) ×ˢ ρ.support) ⊆
        complexAffineImage a_box b_box ρ_ell ρ.support := fun _ ⟨⟨_, _⟩, ⟨hξ, hθ⟩, h⟩ ↦
      ⟨_, _, hball (Metric.closedBall_subset_ball (by linarith) hξ), hθ, h.symm⟩
    have hderiv_cont : ∀ α : {α // α ∈ S}, ContinuousOn (deriv (Φ_α α)) (U_α α) := fun α ↦
      ((hΦ_diff α).analyticOnNhd (hU_open α)).deriv.continuousOn
    have hD_ex : ∀ α : {α // α ∈ S}, ∃ D : ℝ, 0 ≤ D ∧
        ∀ z ∈ Function.uncurry aff '' (Metric.closedBall ξ₀ (r / 2) ×ˢ ρ.support),
          ‖deriv (Φ_α α) z‖ ≤ D := fun α ↦ by
      obtain ⟨D, hD⟩ := hK_img.exists_bound_of_continuousOn
        ((hderiv_cont α).mono (hK_sub.trans (hU_sub α)))
      exact ⟨max D 0, le_max_right _ _, fun z hz ↦ (hD z hz).trans (le_max_left _ _)⟩
    choose D_α hD_nn hD_bd using hD_ex
    let affLin (w : EuclideanSpace ℝ (Fin d)) : (Fin d → ℂ) →L[ℂ] ℂ :=
      ∑ i : Fin d, (w i : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i
    let F' : (Fin d → ℂ) → (EuclideanSpace ℝ (Fin d) × ℝ) → (Fin d → ℂ) →L[ℂ] ℂ := fun ξ θ ↦
      (ζ θ x' : ℂ) • ∑ α ∈ S.attach, ((a_op α.1 : ℂ) * (∏ i : Fin d, (θ.1 i : ℂ) ^ α.1 i) *
        deriv (Φ_α α) (aff ξ θ)) • affLin θ.1
    let M_der : ℝ := C_ζ * (∑ α ∈ S.attach, |a_op α.1| * R₀ ^ (∑ i : Fin d, α.1 i) * D_α α) *
      ((d : ℝ) * R₀)
    have haffLin_bd : ∀ θ ∈ ρ.support, ‖affLin θ.1‖ ≤ (d : ℝ) * R₀ := fun θ hθ ↦
      (norm_sum_le _ _).trans (by
        calc ∑ i : Fin d, ‖(θ.1 i : ℂ) • ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : Fin d ↦ ℂ) i‖
            ≤ ∑ _i : Fin d, R₀ * 1 := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul]; exact mul_le_mul (hR₀_w θ hθ i) (ContinuousLinearMap.opNorm_le_bound _
                zero_le_one fun ξ ↦ by simp [norm_le_pi_norm]) (norm_nonneg _) (le_max_right _ _)
          _ = (d : ℝ) * R₀ := by simp [Finset.sum_const, nsmul_eq_mul])
    have hF'_meas : AEStronglyMeasurable (fun θ ↦ F' ξ₀ θ) ρ := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_supp]
      have haffLin_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) × ℝ ↦ affLin θ.1) := by
        rw [← continuousOn_univ]; exact continuousOn_sum_finset Finset.univ _ fun i _ ↦
          Continuous.continuousOn ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2
            (fun _ : Fin d ↦ ℝ) i).comp continuous_fst)).smul continuous_const)
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.smul (Complex.continuous_ofReal.comp
        (hζ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
        (continuousOn_sum_finset S.attach _ fun α _ ↦ (ContinuousOn.mul (continuousOn_const.mul
          (continuousOn_prod_finset Finset.univ _ fun i _ ↦ Continuous.continuousOn
            ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              continuous_fst)).pow (α.1 i)))) ((hderiv_cont α).comp
          (haff_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun θ hθ ↦ hU_sub α ⟨ξ₀, θ, hξ₀, hθ, rfl⟩)).smul haffLin_cont.continuousOn))
        Measure.isClosed_support.measurableSet
    have hasFDeriv : HasFDerivAt F (∫ θ, F' ξ₀ θ ∂ρ) ξ₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds ξ₀ (half_pos hr))
        (Filter.Eventually.mono (Metric.ball_mem_nhds ξ₀ (half_pos hr)) fun ξ hξ ↦
          hZ_meas ξ (hball (Metric.ball_subset_ball (by linarith) hξ)))
        (hZ_int ξ₀ hξ₀) hF'_meas ?_ (integrable_const M_der) ?_
      · filter_upwards [hae_supp] with θ hθ ξ hξ
        have hsum_le : ‖∑ α ∈ S.attach, ((a_op α.1 : ℂ) * (∏ i : Fin d, (θ.1 i : ℂ) ^ α.1 i) *
            deriv (Φ_α α) (aff ξ θ)) • affLin θ.1‖ ≤
            (∑ α ∈ S.attach, |a_op α.1| * R₀ ^ (∑ i : Fin d, α.1 i) * D_α α) * ((d : ℝ) * R₀) := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (norm_prod_ofReal_pow_le (hR₀_w θ hθ) α.1) (abs_nonneg _))
            (hD_bd α _ ⟨(ξ, θ), ⟨Metric.ball_subset_closedBall hξ, hθ⟩, rfl⟩)
            (norm_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg (le_max_right _ _) _)))
            (haffLin_bd θ hθ) (norm_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _)
              (pow_nonneg (le_max_right _ _) _)) (hD_nn α))
        dsimp only [F']; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hCζ θ hθ x' hx') hsum_le (norm_nonneg _) hCζ_nn).trans_eq (by ring)
      · filter_upwards [hae_supp] with θ hθ ξ hξ
        have haff_fderiv : HasFDerivAt (fun ξ' ↦ aff ξ' θ) (affLin θ.1) ξ := by
          rw [show (fun ξ' ↦ aff ξ' θ) = fun ξ' ↦ affLin θ.1 ξ' + (θ.2 : ℂ) from
            funext fun ξ' ↦ by simp [aff, affLin]]
          exact (affLin θ.1).hasFDerivAt.add_const (θ.2 : ℂ)
        have hsum_fderiv : HasFDerivAt (fun ξ' ↦ Z θ ξ')
            (∑ α ∈ S.attach, ((a_op α.1 : ℂ) * (∏ i : Fin d, (θ.1 i : ℂ) ^ α.1 i) *
              deriv (Φ_α α) (aff ξ θ)) • affLin θ.1) ξ := HasFDerivAt.fun_sum fun α _ ↦ by
          have hξ_mem := hball (Metric.ball_subset_ball (by linarith) hξ)
          have hΦ_at : HasDerivAt (Φ_α α) (deriv (Φ_α α) (aff ξ θ)) (aff ξ θ) :=
            ((hΦ_diff α).differentiableAt ((hU_open α).mem_nhds
              (hU_sub α ⟨ξ, θ, hξ_mem, hθ, rfl⟩))).hasDerivAt
          exact ((hΦ_at.comp_hasFDerivAt ξ haff_fderiv).const_mul ((a_op α.1 : ℂ) *
            ∏ i : Fin d, (θ.1 i : ℂ) ^ α.1 i)).congr_fderiv
            (by ext y; simp [smul_apply, smul_eq_mul, mul_assoc])
        exact (hsum_fderiv.mul_const (ζ θ x' : ℂ)).congr_fderiv
          (by ext y; simp [F', smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    exact hasFDeriv.differentiableAt.differentiableWithinAt
  · intro x hx
    have hξ_mem := Complex.ofRealVec_mem_bernsteinPolyellipse hab hρ_ell (hΩ hx)
    have hZ_ae : (fun θ ↦ Z θ (Complex.ofRealVec x) * (ζ θ x' : ℂ)) =ᵐ[ρ]
        fun θ ↦ ((ζ θ x * ζ θ x' : ℝ) : ℂ) := hae_supp.mono fun θ hθ ↦ by
      have haff_eq : aff (Complex.ofRealVec x) θ = ((⟪θ.1, x⟫_ℝ + θ.2 : ℝ) : ℂ) := by
        simp only [aff, Complex.ofRealVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hZ_eq : Z θ (Complex.ofRealVec x) = (ζ θ x : ℂ) := by
        dsimp only [Z]; rw [haff_eq]
        have hterm (α : {α // α ∈ S}) : (a_op α.1 : ℂ) * (∏ i : Fin d, (θ.1 i : ℂ) ^ α.1 i) *
            Φ_α α ((⟪θ.1, x⟫_ℝ + θ.2 : ℝ) : ℂ) = ((a_op α.1 * (∏ i : Fin d, θ.1 i ^ α.1 i) *
              iteratedDeriv (∑ i : Fin d, α.1 i) σ (⟪θ.1, x⟫_ℝ + θ.2) : ℝ) : ℂ) := by
          rw [hΦ_real α _ (haff_eq ▸ hU_sub α ⟨Complex.ofRealVec x, θ, hξ_mem, hθ, rfl⟩)]
          push_cast; rfl
        simp_rw [hterm, ← Complex.ofReal_sum, Finset.sum_attach S
          (fun α ↦ a_op α * (∏ i : Fin d, θ.1 i ^ α i) *
            iteratedDeriv (∑ i : Fin d, α i) σ (⟪θ.1, x⟫_ℝ + θ.2))]
        dsimp only [ζ]
        rw [← constCoeffDiffOp_singleLayerFeature a_op S hσ, constCoeffResidualFeature_def]
      dsimp only; rw [hZ_eq, Complex.ofReal_mul]
    have hbd_real : ∀ᵐ θ ∂ρ, ‖ζ θ x * ζ θ x'‖ ≤ C_ζ ^ 2 := hae_supp.mono fun θ hθ ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hCζ θ hθ x hx) (hCζ θ hθ x' hx') (abs_nonneg _) hCζ_nn
    have hint_real : Integrable (fun θ ↦ ζ θ x * ζ θ x') ρ :=
      (integrable_const (C_ζ ^ 2)).mono'
        (((hζ_cont.comp (continuous_id.prodMk continuous_const)).mul
          (hζ_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable) hbd_real
    change F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ); rw [residualKernel_def]
    calc F (Complex.ofRealVec x) = ∫ θ, ((ζ θ x * ζ θ x' : ℝ) : ℂ) ∂ρ := integral_congr_ae hZ_ae
      _ = ((∫ θ, ζ θ x * ζ θ x' ∂ρ : ℝ) : ℂ) := by
          simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real
  · intro ξ hξ
    calc ‖F ξ‖ ≤ ∫ θ, ‖Z θ ξ * (ζ θ x' : ℂ)‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d) × ℝ, C_k ∂ρ :=
          integral_mono_ae (hZ_int ξ hξ).norm (integrable_const C_k) (hZ_bd ξ hξ)
      _ = C_k := by simp

/-- On any open `U ⊆ ℂ` containing `ℝ`, if `f : ℂ → ℂ` is differentiable on `U` and restricts to
`f_R : ℝ → ℝ`, then all `iteratedDeriv q f` are differentiable on `U` and restrict to
`iteratedDeriv q f_R`, with `ContDiff ℝ q f_R`. -/
theorem iteratedDeriv_complex_eq_ofReal_of_isOpen {U : Set ℂ} (hU : IsOpen U)
    (hUR : ∀ t : ℝ, (t : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {f_R : ℝ → ℝ}
    (hfR : ∀ t : ℝ, f (t : ℂ) = (f_R t : ℂ)) (q : ℕ) :
    ContDiff ℝ q f_R ∧ DifferentiableOn ℂ (iteratedDeriv q f) U ∧
      ∀ t : ℝ, iteratedDeriv q f (t : ℂ) = ((iteratedDeriv q f_R t : ℝ) : ℂ) := by
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hsmooth : ContDiff ℝ ⊤ f_R := by
    rw [contDiff_iff_contDiffAt]; intro t
    rw [show f_R = fun x : ℝ ↦ Complex.reCLM (f (Complex.ofRealCLM x)) from
      funext fun x ↦ by change f_R x = (f (x : ℂ)).re; rw [hfR x, Complex.ofReal_re]]
    exact Complex.reCLM.contDiff.contDiffAt.comp t
      (((han (t : ℂ) (hUR t)).contDiffAt.restrict_scalars ℝ).comp t
        Complex.ofRealCLM.contDiff.contDiffAt)
  have hq : ∀ m : ℕ, AnalyticOnNhd ℂ (iteratedDeriv m f) U ∧
      ∀ t : ℝ, iteratedDeriv m f (t : ℂ) = ((iteratedDeriv m f_R t : ℝ) : ℂ) := by
    intro m; induction m with
    | zero => simpa only [iteratedDeriv_zero] using ⟨han, hfR⟩
    | succ m ih =>
      refine ⟨by rw [iteratedDeriv_succ]; exact ih.1.deriv, fun t ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact HasDerivAt.unique ((funext ih.2 : (fun x : ℝ ↦ iteratedDeriv m f (x : ℂ)) = _) ▸
        ((ih.1 (t : ℂ) (hUR t)).differentiableAt.hasDerivAt).comp_ofReal)
        (((hsmooth.differentiable_iteratedDeriv m (by simp) t).hasDerivAt).ofReal_comp)
  exact ⟨hsmooth.of_le (by simp), (hq q).1.differentiableOn, (hq q).2⟩

/-- **Sine activation residual-kernel analyticity**: for `σ = Real.sin`, any `ρ_ell > 1`, and any
probability measure `ρ` with bounded support,
`residualKernel (constCoeffResidualFeature a_op S Real.sin) ρ` satisfies uniform polyellipse
analyticity. -/
theorem sin_residualKernel_analytic {d : ℕ} (a_box b_box : Fin d → ℝ)
    (hab : ∀ i, a_box i < b_box i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure ρ]
    (hsupp_bdd : Bornology.IsBounded ρ.support) {ρ_ell : ℝ} (hρ_ell : 1 < ρ_ell)
    (a_op : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ)) :
    let ζ := constCoeffResidualFeature a_op S Real.sin
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k) := by
  have hstep (q : ℕ) := iteratedDeriv_complex_eq_ofReal_of_isOpen isOpen_univ
    (fun _ ↦ Set.mem_univ _) Complex.differentiable_sin.differentiableOn
    (fun t ↦ (Complex.ofReal_sin t).symm) q
  have hK := (isBounded_complexAffineImage hab hρ_ell hsupp_bdd).isCompact_closure
  refine residualKernel_analytic_of_feature_analytic a_box b_box hab Ω hΩ hsupp_bdd hρ_ell
    a_op S (fun α _ ↦ by simpa only [Nat.cast_sum] using (hstep (∑ i, α i)).1) fun α _ ↦ ?_
  obtain ⟨B_α, hB_α⟩ := hK.exists_bound_of_continuousOn
    ((hstep (∑ i, α i)).2.1.continuousOn.mono (Set.subset_univ _))
  exact ⟨Set.univ, iteratedDeriv (∑ i, α i) Complex.sin, B_α, isOpen_univ,
    Set.subset_univ _, (hstep (∑ i, α i)).2.1, fun t _ ↦ (hstep (∑ i, α i)).2.2 t,
    fun z hz ↦ hB_α z (subset_closure hz)⟩

/-- Exact characterization of complex zeros of `Complex.cosh`:
`Complex.cosh z = 0 ↔ ∃ k : ℤ, z = Complex.I * Real.pi * ((k : ℂ) + 1 / 2)`. -/
theorem cosh_eq_zero_iff {z : ℂ} :
    Complex.cosh z = 0 ↔ ∃ k : ℤ, z = Complex.I * Real.pi * ((k : ℂ) + 1 / 2) := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]; constructor
  · rintro ⟨k, hk⟩; refine ⟨-k - 1, ?_⟩
    have hmul := congrArg (· * (-Complex.I)) hk
    rw [show z * Complex.I * (-Complex.I) = z by
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]] at hmul
    rw [hmul]; push_cast; ring
  · rintro ⟨k, rfl⟩; refine ⟨-k - 1, ?_⟩; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **Hyperbolic tangent activation residual-kernel analyticity**: if
`complexAffineImage a_box b_box ρ_ell ρ.support` has positive distance from the pole set
`{i π (k + 1/2) | k ∈ ℤ}`, then `residualKernel (constCoeffResidualFeature a_op S Real.tanh) ρ`
satisfies uniform polyellipse analyticity. -/
theorem tanh_residualKernel_analytic {d : ℕ} (a_box b_box : Fin d → ℝ)
    (hab : ∀ i, a_box i < b_box i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    {ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure ρ]
    (hsupp_bdd : Bornology.IsBounded ρ.support) {ρ_ell : ℝ} (hρ_ell : 1 < ρ_ell)
    (a_op : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    (hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ complexAffineImage a_box b_box ρ_ell ρ.support,
      ∀ k : ℤ, ε ≤ ‖z - Complex.I * Real.pi * ((k : ℂ) + 1 / 2)‖) :
    let ζ := constCoeffResidualFeature a_op S Real.tanh
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k) := by
  let U : Set ℂ := {z : ℂ | Complex.cosh z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage Complex.continuous_cosh
  have hUR : ∀ t : ℝ, (t : ℂ) ∈ U := fun t ↦ by
    change Complex.cosh (t : ℂ) ≠ 0; rw [← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
    exact (Real.cosh_pos t).ne'
  have htanh_diff : DifferentiableOn ℂ Complex.tanh U := by
    rw [show Complex.tanh = fun z ↦ Complex.sinh z / Complex.cosh z from
      funext Complex.tanh_eq_sinh_div_cosh]
    exact fun z hz ↦
      (Complex.differentiableAt_sinh.div Complex.differentiableAt_cosh hz).differentiableWithinAt
  have htanh_real : ∀ t : ℝ, Complex.tanh (t : ℂ) = (Real.tanh t : ℂ) := fun t ↦ by
    rw [Complex.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, Complex.ofReal_div]
  have hstep (q : ℕ) :=
    iteratedDeriv_complex_eq_ofReal_of_isOpen hU_open hUR htanh_diff htanh_real q
  obtain ⟨ε, hε_pos, hε⟩ := hsep
  have hcl_sub : closure (complexAffineImage a_box b_box ρ_ell ρ.support) ⊆ U := by
    intro z hz hcosh0
    have hzS := (isClosed_iInter fun k : ℤ ↦ isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm).closure_subset_iff.mpr
      (fun w hw ↦ Set.mem_iInter.mpr (hε w hw)) hz
    obtain ⟨k, hk⟩ := cosh_eq_zero_iff.mp hcosh0
    have hdist : ε ≤ ‖z - Complex.I * Real.pi * ((k : ℂ) + 1 / 2)‖ := Set.mem_iInter.mp hzS k
    rw [hk, sub_self, norm_zero] at hdist; linarith
  have hK := (isBounded_complexAffineImage hab hρ_ell hsupp_bdd).isCompact_closure
  refine residualKernel_analytic_of_feature_analytic a_box b_box hab Ω hΩ hsupp_bdd hρ_ell
    a_op S (fun α _ ↦ by simpa only [Nat.cast_sum] using (hstep (∑ i, α i)).1) fun α _ ↦ ?_
  obtain ⟨B_α, hB_α⟩ := hK.exists_bound_of_continuousOn
    ((hstep (∑ i, α i)).2.1.continuousOn.mono hcl_sub)
  exact ⟨U, iteratedDeriv (∑ i, α i) Complex.tanh, B_α, hU_open,
    subset_closure.trans hcl_sub, (hstep (∑ i, α i)).2.1, fun t _ ↦ (hstep (∑ i, α i)).2.2 t,
    fun z hz ↦ hB_α z (subset_closure hz)⟩

end ConstantCoeffDifferentialFeatures

end Papers.arxiv_2607_13382
