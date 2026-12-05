module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Axis-Aligned Euclidean Boxes, Divergence, Laplacian, and Integration by Parts

This module formalizes axis-aligned rectangular domains `∏_{j=1}^d [a_j, b_j]` in
`EuclideanSpace ℝ (Fin d)` together with the Euclidean divergence, Laplacian, and multidimensional
divergence / integration-by-parts theorems under vanishing normal boundary flux used throughout
`arXiv:2607.07919` (`v1`, Sections 1 and 2.1--2.3).

## Main declarations

* `Papers.arxiv_2607_07919.euclideanBox`: closed axis-aligned rectangular box
  `∏_{j=1}^d [a_j, b_j] ⊆ EuclideanSpace ℝ (Fin d)` with topological, measurability, and Lebesgue
  volume formulas (`volume_euclideanBox`, `volume_real_euclideanBox`).
* `Papers.arxiv_2607_07919.euclideanDiv` and `Papers.arxiv_2607_07919.euclideanLaplacian`:
  Euclidean divergence `∇ · u = tr(Du)` and Laplacian `Δf = ∇ · (∇f)`, coordinate trace expansion
  (`euclideanDiv_eq_sum_fderiv`), linearity, and the Leibniz product rule (`euclideanDiv_smul`).
* `Papers.arxiv_2607_07919.integral_euclideanBox_euclideanDiv_eq_zero_of_normal_zero` and
  `Papers.arxiv_2607_07919.integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad`:
  multidimensional divergence theorem and integration by parts on `euclideanBox a b` under vanishing
  normal boundary flux.

## Source correspondence

* Tensor-product rectangular spatial domain `Ω = ∏_{j=1}^d [a_j, b_j]` and spatial divergence /
  integration-by-parts calculus (`arXiv:2607.07919`, `ws-m3as.tex`, Sections 2.1--2.3, line 273):
  `euclideanBox`, `euclideanDiv`, `euclideanLaplacian`,
  `integral_euclideanBox_euclideanDiv_eq_zero_of_normal_zero`,
  `integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix

/-! ### 1. Euclidean Box Domain, Divergence, Laplacian, and Integration by Parts -/

section EuclideanBox

variable {d : ℕ}

/-- Closed axis-aligned rectangular box `∏_{j=1}^d [a_j, b_j]` in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanBox (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, a j ≤ x j ∧ x j ≤ b j}

/-- Definitional expansion of `euclideanBox`. -/
theorem euclideanBox_def (a b : Fin d → ℝ) :
    euclideanBox a b = {x | ∀ j, a j ≤ x j ∧ x j ≤ b j} := by
  rfl

@[simp, grind =]
theorem mem_euclideanBox_iff {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanBox a b ↔ ∀ j, a j ≤ x j ∧ x j ≤ b j := by
  rfl

private lemma euclideanBox_eq_preimage_Icc (a b : Fin d → ℝ) :
    euclideanBox a b = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.Icc a b := by
  ext x
  simp only [mem_euclideanBox_iff, mem_preimage, mem_Icc, Pi.le_def, forall_and]
  rfl

/-- An axis-aligned Euclidean box `euclideanBox a b` is closed. -/
theorem isClosed_euclideanBox (a b : Fin d → ℝ) : IsClosed (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin d) ℝ).continuous

/-- An axis-aligned Euclidean box `euclideanBox a b` is compact. -/
theorem isCompact_euclideanBox (a b : Fin d → ℝ) : IsCompact (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- An axis-aligned Euclidean box `euclideanBox a b` is Borel measurable. -/
theorem measurableSet_euclideanBox (a b : Fin d → ℝ) : MeasurableSet (euclideanBox a b) :=
  (isClosed_euclideanBox a b).measurableSet

/-- When `a ≤ b` coordinatewise, `euclideanBox a b` is nonempty. -/
theorem nonempty_euclideanBox {a b : Fin d → ℝ} (hab : a ≤ b) : (euclideanBox a b).Nonempty :=
  ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm a, fun j ↦ ⟨le_rfl, hab j⟩⟩

/-- Topological interior of `euclideanBox a b`. -/
theorem interior_euclideanBox (a b : Fin d → ℝ) :
    interior (euclideanBox a b) = {x | ∀ j, a j < x j ∧ x j < b j} := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : interior (euclideanBox a b) = e ⁻¹' interior (Set.Icc a b) := by
    rw [euclideanBox_eq_preimage_Icc]
    exact (e.preimage_interior _).symm
  rw [hpre, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
  ext x
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, interior_Icc, mem_Ioo,
    Set.mem_ofPred_eq]
  rfl

/-- Lebesgue volume of `euclideanBox a b` in `ℝ≥0∞` as the product of side lengths. -/
theorem volume_euclideanBox (a b : Fin d → ℝ) :
    volume (euclideanBox a b) = ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    isClosed_Icc.measurableSet.nullMeasurableSet).trans Real.volume_Icc_pi

/-- Real-valued Lebesgue volume of `euclideanBox a b` when `a ≤ b`. -/
theorem volume_real_euclideanBox {a b : Fin d → ℝ} (hab : a ≤ b) :
    volume.real (euclideanBox a b) = ∏ j : Fin d, (b j - a j) := by
  rw [measureReal_def, volume_euclideanBox, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab j))

end EuclideanBox

section DivLaplacian

variable {d : ℕ}

/-- Spatial divergence `∇ · u` of a vector field `u` on `EuclideanSpace ℝ (Fin d)`, defined
coordinate-independently as the trace of its Fréchet derivative `fderiv ℝ u x`. -/
noncomputable def euclideanDiv
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Definitional formula for `euclideanDiv`. -/
theorem euclideanDiv_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Coordinate expansion of `euclideanDiv` as the sum of diagonal directional derivatives along the
standard orthonormal basis vectors `EuclideanSpace.single j 1`. -/
theorem euclideanDiv_eq_sum_fderiv
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv u x = ∑ j : Fin d, (fderiv ℝ u x (EuclideanSpace.single j 1)) j := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [euclideanDiv_def, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [b, LinearMap.toMatrix_apply]

@[simp, grind =]
theorem euclideanDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [euclideanDiv_def]

@[simp]
theorem euclideanDiv_const (c x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun _ ↦ c) x = 0 := by
  simp [euclideanDiv_def]

/-- Divergence of the sum `u + v` of two differentiable vector fields. -/
theorem euclideanDiv_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclideanDiv (u + v) x = euclideanDiv u x + euclideanDiv v x := by
  simp [euclideanDiv_def, fderiv_add hu hv]

/-- Pointwise lambda form of `euclideanDiv_add`. -/
theorem euclideanDiv_fun_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclideanDiv (fun y ↦ u y + v y) x = euclideanDiv u x + euclideanDiv v x :=
  euclideanDiv_add hu hv

/-- Divergence of the difference `u - v` of two differentiable vector fields. -/
theorem euclideanDiv_sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclideanDiv (u - v) x = euclideanDiv u x - euclideanDiv v x := by
  simp [euclideanDiv_def, fderiv_sub hu hv]

/-- Pointwise lambda form of `euclideanDiv_sub`. -/
theorem euclideanDiv_fun_sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclideanDiv (fun y ↦ u y - v y) x = euclideanDiv u x - euclideanDiv v x :=
  euclideanDiv_sub hu hv

@[simp]
theorem euclideanDiv_fun_neg (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun y ↦ -u y) x = -euclideanDiv u x := by
  simp [euclideanDiv_def]

/-- Divergence of `-u`. -/
theorem euclideanDiv_neg (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (-u) x = -euclideanDiv u x :=
  euclideanDiv_fun_neg u x

/-- Divergence commutes with constant real scalar multiplication. -/
theorem euclideanDiv_const_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (c • u) x = c * euclideanDiv u x := by
  have hf : fderiv ℝ (c • u) x = c • fderiv ℝ u x :=
    congrFun (fderiv_const_smul_field c) x
  simp [euclideanDiv_def, hf]

/-- Pointwise lambda form of `euclideanDiv_const_smul`. -/
theorem euclideanDiv_fun_const_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun y ↦ c • u y) x = c * euclideanDiv u x :=
  euclideanDiv_const_smul c u x

/-- **Leibniz product rule for Euclidean divergence**:
`∇ · (φ u) = φ (∇ · u) + ⟨∇φ, u⟩` for differentiable scalar `φ` and vector field `u`. -/
theorem euclideanDiv_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    euclideanDiv (fun y ↦ φ y • u y) x =
      φ x * euclideanDiv u x + inner ℝ (gradient φ x) (u x) := by
  rw [euclideanDiv_def, TauCeti.trace_fderiv_smul hφ hu, ← euclideanDiv_def, inner_gradient_left]

/-- Euclidean Laplacian `Δf = ∇ · (∇f)` of a scalar function `f` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanLaplacian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  euclideanDiv (gradient f) x

/-- Definitional formula for `euclideanLaplacian`. -/
theorem euclideanLaplacian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian f x = euclideanDiv (gradient f) x := by
  rfl

@[simp, grind =]
theorem euclideanLaplacian_zero (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have hgrad : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := gradient_fun_const' 0
  simp [euclideanLaplacian_def, hgrad]

@[simp]
theorem euclideanLaplacian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun _ ↦ c) x = 0 := by
  simp [euclideanLaplacian_def]

@[simp]
theorem euclideanLaplacian_fun_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun y ↦ -f y) x = -euclideanLaplacian f x := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ -f y) = fun y ↦ -gradient f y := by
    ext y j
    simp [gradient]
  rw [euclideanLaplacian_def, hgrad, euclideanDiv_fun_neg, ← euclideanLaplacian_def]

/-- Laplacian of `-f`. -/
theorem euclideanLaplacian_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (-f) x = -euclideanLaplacian f x :=
  euclideanLaplacian_fun_neg f x

/-- Laplacian commutes with constant real scalar multiplication. -/
theorem euclideanLaplacian_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (c • f) x = c * euclideanLaplacian f x := by
  have hgrad : gradient (c • f) = c • gradient f := by
    ext y j
    have hf : fderiv ℝ (c • f) y = c • fderiv ℝ f y :=
      congrFun (fderiv_const_smul_field c) y
    simp [gradient, hf]
  rw [euclideanLaplacian_def, hgrad, euclideanDiv_const_smul, ← euclideanLaplacian_def]

/-- Pointwise lambda form of `euclideanLaplacian_const_smul`. -/
theorem euclideanLaplacian_fun_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun y ↦ c * f y) x = c * euclideanLaplacian f x :=
  euclideanLaplacian_const_smul c f x

private lemma differentiableAt_gradient_of_contDiffAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.differentiable
    one_ne_zero (fderiv ℝ f x)).comp x hfd

/-- Laplacian of `f + g` at a point where `f` and `g` are `C²`. -/
theorem euclideanLaplacian_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanLaplacian (f + g) x = euclideanLaplacian f x + euclideanLaplacian g x := by
  have hfev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  have hgrad_ev : gradient (f + g) =ᶠ[𝓝 x] gradient f + gradient g := by
    filter_upwards [hfev, hgev] with y hfy hgy
    simp [gradient, fderiv_add hfy hgy]
  rw [euclideanLaplacian_def, euclideanDiv_def, hgrad_ev.fderiv_eq, ← euclideanDiv_def,
    euclideanDiv_add (differentiableAt_gradient_of_contDiffAt hf)
      (differentiableAt_gradient_of_contDiffAt hg),
    ← euclideanLaplacian_def, ← euclideanLaplacian_def]

/-- Laplacian of `f - g` at a point where `f` and `g` are `C²`. -/
theorem euclideanLaplacian_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanLaplacian (f - g) x = euclideanLaplacian f x - euclideanLaplacian g x := by
  have hng : ContDiffAt ℝ 2 (-g) x := hg.neg
  simpa [sub_eq_add_neg, euclideanLaplacian_neg] using euclideanLaplacian_add hf hng

end DivLaplacian

section BoxDivergenceTheorem

variable {d : ℕ}

private lemma mem_euclideanBox_of_insertNth {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {c : ℝ} (hc : a i ≤ c ∧ c ≤ b i) {y : Fin n → ℝ}
    (hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.insertNth (α := fun _ ↦ ℝ) i c y) ∈
      euclideanBox a b := by
  rw [mem_euclideanBox_iff]
  intro j
  by_cases hji : j = i
  · subst hji
    change a j ≤ Fin.insertNth (α := fun _ ↦ ℝ) j c y j ∧
      Fin.insertNth (α := fun _ ↦ ℝ) j c y j ≤ b j
    rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j c y]
    exact hc
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    change a (i.succAbove k) ≤ Fin.insertNth (α := fun _ ↦ ℝ) i c y (i.succAbove k) ∧
      Fin.insertNth (α := fun _ ↦ ℝ) i c y (i.succAbove k) ≤ b (i.succAbove k)
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i c y k]
    exact ⟨hy.1 k, hy.2 k⟩

/-- **Multidimensional divergence theorem on an axis-aligned box with vanishing normal flux**:
if `V` is continuous on `euclideanBox a b` (`a ≤ b`), differentiable on the open box
`{x | ∀ j, a j < x j ∧ x j < b j}`, `euclideanDiv V` is integrable on `euclideanBox a b`, and the
normal component `V x j` vanishes on both `j`-faces `x j = a j` and `x j = b j` for every
coordinate `j`, then `∫ x in euclideanBox a b, euclideanDiv V x = 0`. -/
theorem integral_euclideanBox_euclideanDiv_eq_zero_of_normal_zero
    {a b : Fin d → ℝ} (hab : a ≤ b)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV_cont : ContinuousOn V (euclideanBox a b))
    (hV_diff : DifferentiableOn ℝ V {x | ∀ j, a j < x j ∧ x j < b j})
    (hdiv_int : IntegrableOn (euclideanDiv V) (euclideanBox a b) volume)
    (hbdy : ∀ j : Fin d, ∀ x ∈ euclideanBox a b, (x j = a j ∨ x j = b j) → V x j = 0) :
    ∫ x in euclideanBox a b, euclideanDiv V x = 0 := by
  cases d with
  | zero =>
    simp [euclideanDiv_eq_sum_fderiv]
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc a b = euclideanBox a b :=
      (euclideanBox_eq_preimage_Icc a b).symm
    have hbox_eq' : Set.Icc a b = eL.symm ⁻¹' euclideanBox a b := by
      rw [← hbox_eq, eL.symm_preimage_preimage]
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y ↦ eL (V (eL.symm y))
    let f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      fun y ↦ eL.toContinuousLinearMap ∘L fderiv ℝ V (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have htr (x : EuclideanSpace ℝ (Fin (n + 1))) :
        euclideanDiv V x = ∑ i : Fin (n + 1), f' (eL x) (Pi.single i 1) i := by
      rw [euclideanDiv_eq_sum_fderiv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        eL.symm_apply_apply]
      rfl
    have hvol_eq : ∫ x in euclideanBox a b, euclideanDiv V x =
        ∫ y in Set.Icc a b, ∑ i : Fin (n + 1), f' y (Pi.single i 1) i := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      exact setIntegral_congr_fun (measurableSet_euclideanBox a b) fun x _ ↦ htr x
    rw [hvol_eq]
    have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable a b hab f f' ∅
      countable_empty
      (eL.continuous.comp_continuousOn (hV_cont.comp eL.symm.continuousOn hbox_eq'.subset))
      (fun y hy ↦ by
        have hy_int : eL.symm y ∈ {x | ∀ j, a j < x j ∧ x j < b j} := fun j ↦ hy.1 j (mem_univ j)
        have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, a j < x j ∧ x j < b j} := by
          rw [← interior_euclideanBox]
          exact isOpen_interior
        have hdV : DifferentiableAt ℝ V (eL.symm y) :=
          (hV_diff (eL.symm y) hy_int).differentiableAt (hopen.mem_nhds hy_int)
        exact eL.hasFDerivAt.comp y (hdV.hasFDerivAt.comp y eL.symm.hasFDerivAt))
      (by
        rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        exact hdiv_int.congr_fun (fun x _ ↦ htr x) (measurableSet_euclideanBox a b))
    rw [hdiv_thm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfront : ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        f (Fin.insertNth i (b i) y) i = 0 := fun y hy ↦ by
      have hx : eL.symm (Fin.insertNth (α := fun _ ↦ ℝ) i (b i) y) ∈ euclideanBox a b :=
        mem_euclideanBox_of_insertNth i ⟨hab i, le_rfl⟩ hy
      have hxi : (eL.symm (Fin.insertNth (α := fun _ ↦ ℝ) i (b i) y)) i = b i :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (b i) y
      exact hbdy i _ hx (Or.inr hxi)
    have hback : ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        f (Fin.insertNth i (a i) y) i = 0 := fun y hy ↦ by
      have hx : eL.symm (Fin.insertNth (α := fun _ ↦ ℝ) i (a i) y) ∈ euclideanBox a b :=
        mem_euclideanBox_of_insertNth i ⟨le_rfl, hab i⟩ hy
      have hxi : (eL.symm (Fin.insertNth (α := fun _ ↦ ℝ) i (a i) y)) i = a i :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (a i) y
      exact hbdy i _ hx (Or.inl hxi)
    rw [setIntegral_eq_zero_of_forall_eq_zero hfront,
      setIntegral_eq_zero_of_forall_eq_zero hback, sub_self]

/-- **Integration by parts on `euclideanBox a b`** under pointwise differentiability and continuous
gradient/divergence on the box, when `φ x * V x j = 0` on all faces `x j = a j` or `x j = b j`. -/
theorem integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_differentiableAt
    {a b : Fin d → ℝ} (hab : a ≤ b)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_diff : ∀ x ∈ euclideanBox a b, DifferentiableAt ℝ φ x)
    (hgrad_cont : ContinuousOn (gradient φ) (euclideanBox a b))
    (hV_diff : ∀ x ∈ euclideanBox a b, DifferentiableAt ℝ V x)
    (hdiv_cont : ContinuousOn (euclideanDiv V) (euclideanBox a b))
    (hbdy : ∀ j : Fin d, ∀ x ∈ euclideanBox a b, (x j = a j ∨ x j = b j) → φ x * V x j = 0) :
    ∫ x in euclideanBox a b, φ x * euclideanDiv V x =
      -∫ x in euclideanBox a b, inner ℝ (gradient φ x) (V x) := by
  have hφ_cont : ContinuousOn φ (euclideanBox a b) :=
    fun x hx ↦ (hφ_diff x hx).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn V (euclideanBox a b) :=
    fun x hx ↦ (hV_diff x hx).continuousAt.continuousWithinAt
  have hint_sub : {x : EuclideanSpace ℝ (Fin d) | ∀ j, a j < x j ∧ x j < b j} ⊆
      euclideanBox a b := fun x hx j ↦ ⟨(hx j).1.le, (hx j).2.le⟩
  have h_int1 : IntegrableOn (fun x ↦ φ x * euclideanDiv V x) (euclideanBox a b) volume :=
    (hφ_cont.mul hdiv_cont).integrableOn_compact (isCompact_euclideanBox a b)
  have h_int2 : IntegrableOn (fun x ↦ inner ℝ (gradient φ x) (V x)) (euclideanBox a b) volume :=
    (hgrad_cont.inner hV_cont).integrableOn_compact (isCompact_euclideanBox a b)
  have hprod_eq : ∀ x ∈ euclideanBox a b,
      euclideanDiv (fun y ↦ φ y • V y) x =
        φ x * euclideanDiv V x + inner ℝ (gradient φ x) (V x) :=
    fun x hx ↦ euclideanDiv_smul (hφ_diff x hx) (hV_diff x hx)
  have hzero : ∫ x in euclideanBox a b, euclideanDiv (fun y ↦ φ y • V y) x = 0 :=
    integral_euclideanBox_euclideanDiv_eq_zero_of_normal_zero hab (hφ_cont.smul hV_cont)
      (fun x hx ↦ ((hφ_diff x (hint_sub hx)).smul (hV_diff x (hint_sub hx))).differentiableWithinAt)
      ((h_int1.add h_int2).congr_fun (fun x hx ↦ (hprod_eq x hx).symm)
        (measurableSet_euclideanBox a b))
      (fun j x hx hface ↦ by simpa using hbdy j x hx hface)
  have hsum : (∫ x in euclideanBox a b, φ x * euclideanDiv V x) +
      (∫ x in euclideanBox a b, inner ℝ (gradient φ x) (V x)) = 0 := by
    rw [← integral_add h_int1 h_int2,
      ← setIntegral_congr_fun (measurableSet_euclideanBox a b) hprod_eq]
    exact hzero
  linarith

/-- **Integration by parts on `euclideanBox a b`** for `C¹` scalar field `φ` and `C¹` vector field
`V` whose product `φ x * V x j` vanishes on every face `x j = a j` or `x j = b j`:
`∫_{Ω} φ (∇ · V) dx = -∫_{Ω} ⟨∇φ, V⟩ dx`. -/
theorem integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad
    {a b : Fin d → ℝ} (hab : a ≤ b)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 1 V)
    (hbdy : ∀ j : Fin d, ∀ x ∈ euclideanBox a b, (x j = a j ∨ x j = b j) → φ x * V x j = 0) :
    ∫ x in euclideanBox a b, φ x * euclideanDiv V x =
      -∫ x in euclideanBox a b, inner ℝ (gradient φ x) (V x) := by
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hdiv_cont : Continuous (euclideanDiv V) := by
    have hfun : euclideanDiv V =
        fun x ↦ ∑ j : Fin d, (fderiv ℝ V x (EuclideanSpace.single j 1)) j :=
      funext (euclideanDiv_eq_sum_fderiv V)
    rw [hfun]
    have hcoord (j : Fin d) :
        Continuous (fun x ↦ (fderiv ℝ V x (EuclideanSpace.single j 1)) j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    fun_prop
  exact integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_differentiableAt hab
    (fun x _ ↦ hφ.differentiable one_ne_zero x) hgrad_cont.continuousOn
    (fun x _ ↦ hV.differentiable one_ne_zero x) hdiv_cont.continuousOn hbdy

/-- Integration by parts on `euclideanBox a b` under the no-flux boundary condition `V x j = 0` on
the faces `x j = a j` and `x j = b j`. -/
theorem integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_normal_zero
    {a b : Fin d → ℝ} (hab : a ≤ b)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 1 V)
    (hbdy : ∀ j : Fin d, ∀ x ∈ euclideanBox a b, (x j = a j ∨ x j = b j) → V x j = 0) :
    ∫ x in euclideanBox a b, φ x * euclideanDiv V x =
      -∫ x in euclideanBox a b, inner ℝ (gradient φ x) (V x) :=
  integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad hab hφ hV
    fun j x hx hface ↦ by rw [hbdy j x hx hface, mul_zero]

/-- Integration by parts on `euclideanBox a b` when the scalar test function `φ` vanishes on every
face `x j = a j` or `x j = b j`. -/
theorem integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_eq_zero_on_faces
    {a b : Fin d → ℝ} (hab : a ≤ b)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 1 V)
    (hbdy : ∀ j : Fin d, ∀ x ∈ euclideanBox a b, (x j = a j ∨ x j = b j) → φ x = 0) :
    ∫ x in euclideanBox a b, φ x * euclideanDiv V x =
      -∫ x in euclideanBox a b, inner ℝ (gradient φ x) (V x) :=
  integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad hab hφ hV
    fun j x hx hface ↦ by rw [hbdy j x hx hface, zero_mul]

end BoxDivergenceTheorem


end Papers.arxiv_2607_07919
