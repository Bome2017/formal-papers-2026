module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of solution of Kolmogorov flow", arXiv:2603.04447 (v1), https://arxiv.org/abs/2603.04447,
   DOI: https://doi.org/10.1134/S0040577926080039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04447.PeriodicHarmonic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial Symmetry Invariance of Solutions to the 2D Kolmogorov Flow

This module formalizes Sections 2 and 3 of Shijun Liao, *Spatial symmetry invariance of solution
of Kolmogorov flow* (`arXiv:2603.04447v1`):

1. The 2D rotational and translational coordinate transformations (`rot2D`, `trans2D`,
   `IsKolmogorovSymmetry2D`) and the biharmonic operator $\nabla^4 = \nabla^2 \nabla^2$.
2. **Lemma 1** (`kolmogorov2D_lemma1`): invariance of $\cos(n_K y)$ for even $n_K$, invariance of
   the Laplacian $\nabla^2$ and biharmonic operator $\nabla^4$, and invariance of the Jacobian
   products $\partial_x f \, \partial_y g$ for $T$-symmetric smooth functions $f, g$.
3. The 2D stream-function Kolmogorov flow PDE (`IsKolmogorovFlow2D`) under $2\pi$-periodic boundary
   conditions (`IsPeriodic2D`), together with its first-order and $n$-th-order temporal Taylor
   coefficient recurrences (`kolmogorov2D_eq_psi_A`, `kolmogorov2D_taylorCoeff_pde`).
4. **Lemma 2** (`kolmogorov2D_lemma2_base`, `kolmogorov2D_lemma2`): inductive preservation of
   spatial symmetry for all scaled temporal Taylor coefficients $\psi^{(m)}(\cdot, t_0)$ ($m \ge 1$)
   via periodic elliptic uniqueness on the 2D torus.
5. **Lemma 3** (`kolmogorov2D_lemma3`) and the **Theorem of spatial symmetry invariance**
   (`kolmogorov2D_spatial_symmetry_invariance`, `kolmogorov2D_spatial_symmetry_invariance_both`):
   local symmetry persistence on $[t_0, t_0 + \rho)$ and global persistence for all $t \ge 0$
   (and $t > 0$) whenever $\psi$ admits a locally convergent temporal Taylor series at every
   $t_0 \ge 0$.
6. Section 3 initial conditions (`kolmogorovInitCond1`, `kolmogorovInitCond2`), a steady laminar
   non-vacuity witness (`laminarKolmogorov2D`), and formal statements of **Conjecture A**
   (`KolmogorovFlowNonuniquenessConjectureA`) and **Conjecture B**
   (`NavierStokesNonuniquenessConjectureB`).

## Main declarations

* `rot2D`, `trans2D`, `IsKolmogorovSymmetry2D`: 2D rotation and translation transformations.
* `biharmonic`: the biharmonic operator $\nabla^4 \varphi = \Delta(\Delta \varphi)$.
* `cos_even_mul_symm2D`, `partialCoord_comp_rot2D`, `partialCoord_comp_trans2D`,
  `laplacian_comp_symm2D`, `biharmonic_comp_symm2D`, `kolmogorov2D_lemma1`: Lemma 1.
* `IsPeriodic2D`, `IsKolmogorovFlow2D`, `kolmogorov2D_eq_psi_A`, `kolmogorov2D_taylorCoeff_pde`:
  the 2D Kolmogorov flow PDE and its temporal Taylor hierarchy.
* `kolmogorov2D_lemma2_base`, `kolmogorov2D_lemma2`: Lemma 2 ($m = 1$ and arbitrary $m \ge 1$).
* `kolmogorov2D_lemma3`: Lemma 3 (local persistence on $[t_0, t_0 + \rho)$).
* `kolmogorov2D_spatial_symmetry_invariance`, `kolmogorov2D_spatial_symmetry_invariance_pos`,
  `kolmogorov2D_spatial_symmetry_invariance_both`: Theorem of spatial symmetry invariance.
* `kolmogorovInitCond1`, `kolmogorovInitCond2`, `laminarKolmogorov2D`: Remark 3 initial data and
  non-vacuity witness.
* `KolmogorovFlowNonuniquenessConjectureA`, `NavierStokesNonuniquenessConjectureB`: Conjectures A
  and B.

## Source correspondence

* `symmetry-NS-8.tex` (`arXiv:2603.04447v1`):
  - Governing equation and periodic boundary condition: Equations `\label{eq_psi}` and
    `\label{boundary_condition}` (lines 111–120).
  - Rotation and translation symmetries: Equations `\label{symmetry_psi:A}`, and
    `\label{x-y:translation}` (lines
    122–128, 151–158).
  - First-order Taylor equation: Equation `\label{eq_psi:A}` (lines 144–148).
  - Lemma 1: `\label{res:Lemma1}`, `\label{derivative:B}` (lines 172–224).
  - Lemma 2: base case `\label{symmetry:1}` (lines 231–260), recurrence `\label{eqn:psi:m:A}`
    (lines 270–273), and induction `\label{symmetry:arbitrary:m}` (lines 262–314).
  - Lemma 3: lines 317–331.
  - Theorem of spatial symmetry invariance: lines 334–353.
  - Remark 3 initial conditions `\label{IC:1}` and `\label{IC:2}`: lines 378–382.
  - Conjecture A and Conjecture B: lines 386–394.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04447

open EuclideanSpace InnerProductSpace Set
open scoped ContDiff Laplacian Topology

/-! ### 1. Spatial symmetry transformations and the biharmonic operator -/

section SymmetryTransformations

/-- Two-dimensional point reflection (rotation by $\pi$ about $(\pi, \pi)$):
$(x', y') = (2\pi - x, 2\pi - y)$. -/
@[expose] noncomputable def rot2D (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.pi - x 0, 2 * Real.pi - x 1]

/-- Evaluation formula for `rot2D`. -/
@[simp, grind =]
lemma rot2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D x = WithLp.toLp 2 ![2 * Real.pi - x 0, 2 * Real.pi - x 1] := rfl

/-- Unfolding formula for `rot2D`. -/
lemma rot2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D x = WithLp.toLp 2 ![2 * Real.pi - x 0, 2 * Real.pi - x 1] := rfl

/-- Two-dimensional half-period diagonal translation:
$(x', y') = (x + \pi, y + \pi)$. -/
@[expose] noncomputable def trans2D (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + Real.pi, x 1 + Real.pi]

/-- Evaluation formula for `trans2D`. -/
@[simp, grind =]
lemma trans2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    trans2D x = WithLp.toLp 2 ![x 0 + Real.pi, x 1 + Real.pi] := rfl

/-- Unfolding formula for `trans2D`. -/
lemma trans2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    trans2D x = WithLp.toLp 2 ![x 0 + Real.pi, x 1 + Real.pi] := rfl

/-- The two spatial symmetry transformations considered for the 2D Kolmogorov flow:
rotation `rot2D` or translation `trans2D`. -/
def IsKolmogorovSymmetry2D
    (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  T = rot2D ∨ T = trans2D

/-- Characterization of `IsKolmogorovSymmetry2D`. -/
@[simp, grind =]
lemma isKolmogorovSymmetry2D_iff
    (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsKolmogorovSymmetry2D T ↔ T = rot2D ∨ T = trans2D := Iff.rfl

/-- The biharmonic operator
$\nabla^4 \varphi = \nabla^2 (\nabla^2 \varphi) = \Delta(\Delta \varphi)$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def biharmonic (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Δ (Δ φ) x

/-- Evaluation formula for `biharmonic`. -/
@[simp, grind =]
lemma biharmonic_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonic φ x = Δ (Δ φ) x := rfl

/-- Unfolding formula for `biharmonic`. -/
lemma biharmonic_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonic φ x = Δ (Δ φ) x := rfl

private lemma contDiff_coord_eucl2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma contDiff_rot2D : ContDiff ℝ ∞ rot2D := by
  have hpi : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (![2 * Real.pi - x 0, 2 * Real.pi - x 1] : Fin 2 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.sub (contDiff_coord_eucl2 0)
    · exact contDiff_const.sub (contDiff_coord_eucl2 1)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff).comp hpi

private lemma contDiff_trans2D : ContDiff ℝ ∞ trans2D := by
  have hpi : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (![x 0 + Real.pi, x 1 + Real.pi] : Fin 2 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (contDiff_coord_eucl2 0).add contDiff_const
    · exact (contDiff_coord_eucl2 1).add contDiff_const
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff).comp hpi

private lemma contDiff_symm2D {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) : ContDiff ℝ ∞ T := by
  rcases hT with rfl | rfl
  · exact contDiff_rot2D
  · exact contDiff_trans2D

private lemma hasFDerivAt_rot2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt rot2D (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 2 * Real.pi]
  have hrot : rot2D = fun y ↦ c + (-y) := by
    ext y j
    fin_cases j <;> simp [rot2D, c, sub_eq_add_neg]
  rw [hrot]
  exact (hasFDerivAt_id x).neg.const_add c

private lemma trans2D_add_single (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    trans2D (x + s • single i 1) = trans2D x + s • single i 1 := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [trans2D] <;> ring

private lemma symm2D_add_two_pi_single
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ σ : ℤ, T (x + (2 * Real.pi) • single i 1) = T x + (σ * (2 * Real.pi)) • single i 1 := by
  rcases hT with rfl | rfl
  · refine ⟨-1, ?_⟩
    ext j
    fin_cases i <;> fin_cases j <;> simp [rot2D] <;> ring
  · refine ⟨1, ?_⟩
    ext j
    fin_cases i <;> fin_cases j <;> simp [trans2D] <;> ring

private lemma symm2D_involutive
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ k₀ k₁ : ℤ,
      T (T x) = (x + (k₀ * (2 * Real.pi)) • single 0 1) + (k₁ * (2 * Real.pi)) • single 1 1 := by
  rcases hT with rfl | rfl
  · refine ⟨0, 0, ?_⟩
    ext j
    fin_cases j <;> simp [rot2D]
  · refine ⟨1, 1, ?_⟩
    ext j
    fin_cases j <;> simp [trans2D] <;> ring

end SymmetryTransformations

/-! ### 2. Lemma 1: Differential and trigonometric invariance under `rot2D` and `trans2D` -/

section Lemma1

/-- **Lemma 1 (forcing invariance)**: for any even integer
$n_K \in \mathbb{Z}$ and $T \in \{\mathrm{rot2D}, \mathrm{trans2D}\}$,
$\cos(n_K y') = \cos(n_K y)$. -/
theorem cos_even_mul_symm2D {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.cos ((n_K : ℝ) * (T x 1)) = Real.cos ((n_K : ℝ) * (x 1)) := by
  obtain ⟨k, hk⟩ := hn_K
  rcases hT with rfl | rfl
  · simp only [rot2D_apply, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.toLp_apply]
    have harg : (n_K : ℝ) * (2 * Real.pi - x 1) =
        -((n_K : ℝ) * x 1) + (n_K : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  · simp only [trans2D_apply, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.toLp_apply]
    have hn_cast : (n_K : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
    have harg : (n_K : ℝ) * (x 1 + Real.pi) =
        (n_K : ℝ) * x 1 + (k : ℝ) * (2 * Real.pi) := by
      calc (n_K : ℝ) * (x 1 + Real.pi)
          = (n_K : ℝ) * x 1 + ((k : ℝ) + (k : ℝ)) * Real.pi := by
              rw [mul_add]; congr 1; rw [hn_cast]
        _ = (n_K : ℝ) * x 1 + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi]

/-- **Lemma 1 (first-order chain rule under rotation)**:
$\partial_i (f \circ \mathrm{rot2D})(x) = -\partial_i f(\mathrm{rot2D}(x))$. -/
theorem partialCoord_comp_rot2D (i : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (rot2D x)) :
    partialCoord i (fun y ↦ f (rot2D y)) x = - partialCoord i f (rot2D x) := by
  have hc : HasFDerivAt (f ∘ rot2D)
      ((fderiv ℝ f (rot2D x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_rot2D x)
  rw [partialCoord_apply, partialCoord_apply]
  change fderiv ℝ (f ∘ rot2D) x (single i 1) = - fderiv ℝ f (rot2D x) (single i 1)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- **Lemma 1 (first-order chain rule under translation)**:
$\partial_i (f \circ \mathrm{trans2D})(x) = \partial_i f(\mathrm{trans2D}(x))$. -/
theorem partialCoord_comp_trans2D (i : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (trans2D x)) :
    partialCoord i (fun y ↦ f (trans2D y)) x = partialCoord i f (trans2D x) := by
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ f (trans2D y)) x :=
    hf.comp x (contDiff_trans2D.differentiable (by simp) x)
  rw [partialCoord_eq_deriv_add_single hcomp_diff i, partialCoord_eq_deriv_add_single hf i]
  have hfun : (fun s : ℝ ↦ f (trans2D (x + s • single i 1))) =
      fun s : ℝ ↦ f (trans2D x + s • single i 1) := funext fun s ↦ by
    rw [trans2D_add_single]
  rw [hfun]

private lemma partialCoord_neg (i : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    partialCoord i (fun y ↦ - f y) x = - partialCoord i f x := by
  rw [partialCoord_apply, partialCoord_apply]
  have hfd : HasFDerivAt (fun y ↦ - f y) (- fderiv ℝ f x) x := hf.hasFDerivAt.neg
  rw [hfd.fderiv]
  rfl

private lemma partialCoord2_comp_symm2D (i j : Fin 2)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin 2)) :
    partialCoord2 i j (fun y ↦ f (T y)) x = partialCoord2 i j f (T x) := by
  have h1 : ContDiff ℝ 1 (partialCoord j f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1_diff : Differentiable ℝ (partialCoord j f) := h1.differentiable one_ne_zero
  rcases hT with rfl | rfl
  · have hinner : partialCoord j (fun y ↦ f (rot2D y)) =
        fun y ↦ - partialCoord j f (rot2D y) := funext fun y ↦
      partialCoord_comp_rot2D j (hf_diff (rot2D y))
    have hcomp_diff : DifferentiableAt ℝ (fun y ↦ partialCoord j f (rot2D y)) x :=
      (h1_diff (rot2D x)).comp x (contDiff_rot2D.differentiable (by simp) x)
    rw [partialCoord2_apply, hinner, partialCoord_neg i hcomp_diff,
      partialCoord_comp_rot2D i (h1_diff (rot2D x)), neg_neg, partialCoord2_apply]
  · have hinner : partialCoord j (fun y ↦ f (trans2D y)) =
        fun y ↦ partialCoord j f (trans2D y) := funext fun y ↦
      partialCoord_comp_trans2D j (hf_diff (trans2D y))
    rw [partialCoord2_apply, hinner,
      partialCoord_comp_trans2D i (h1_diff (trans2D x)), partialCoord2_apply]

/-- **Lemma 1 (Laplacian transformation)**:
$\Delta(f \circ T)(x) = (\Delta f)(T x)$ for $T \in \{\mathrm{rot2D}, \mathrm{trans2D}\}$. -/
theorem laplacian_comp_symm2D
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ f (T y)) x = Δ f (T x) := by
  have hfT : ContDiff ℝ 2 (fun y ↦ f (T y)) :=
    hf.comp ((contDiff_symm2D hT).of_le (by simp))
  rw [laplacian_vec2_eq ((hfT.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x),
    laplacian_vec2_eq ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (T x)),
    partialCoord2_comp_symm2D 0 0 hT hf x, partialCoord2_comp_symm2D 1 1 hT hf x]

private lemma contDiff_laplacian_of_contDiff4 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 4 f) : ContDiff ℝ 2 (Δ f) := by
  have hlap : Δ f = fun x ↦ partialCoord2 0 0 f x + partialCoord2 1 1 f x := funext fun x ↦
    laplacian_vec2_eq ((hf.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x)
  rw [hlap]
  have hpc2 : ∀ i : Fin 2, ContDiff ℝ 2 (partialCoord2 i i f) := fun i ↦ by
    have h1 : ContDiff ℝ 3 (partialCoord i f) :=
      (hf.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    exact (h1.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  exact (hpc2 0).add (hpc2 1)

/-- **Lemma 1 (biharmonic transformation)**:
$\nabla^4(f \circ T)(x) = (\nabla^4 f)(T x)$ for $T \in \{\mathrm{rot2D}, \mathrm{trans2D}\}$. -/
theorem biharmonic_comp_symm2D
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 4 f) (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonic (fun y ↦ f (T y)) x = biharmonic f (T x) := by
  rw [biharmonic_apply, biharmonic_apply]
  have hfun : (fun y ↦ Δ (fun z ↦ f (T z)) y) = fun y ↦ (Δ f) (T y) := funext fun y ↦
    laplacian_comp_symm2D hT (hf.of_le (by norm_num)) y
  change Δ (fun y ↦ Δ (fun z ↦ f (T z)) y) x = Δ (Δ f) (T x)
  rw [hfun]
  exact laplacian_comp_symm2D hT (contDiff_laplacian_of_contDiff4 hf) x

/-- **Lemma 1**: for an even integer $n_K$, $T \in \{\mathrm{rot2D},
\mathrm{trans2D}\}$, and smooth functions $f, g : \mathbb{R}^2 \to \mathbb{R}$ satisfying
$f(T x) = f(x)$ and $g(T x) = g(x)$ identically:
1. $\cos(n_K (T x)_1) = \cos(n_K x_1)$,
2. $\Delta(f \circ T)(x) = \Delta f(x)$ (and $\Delta f(T x) = \Delta f(x)$),
3. $\nabla^4(f \circ T)(x) = \nabla^4 f(x)$ (and $\nabla^4 f(T x) = \nabla^4 f(x)$),
4. $\partial_x f(T x) \, \partial_y g(T x) = \partial_x f(x) \, \partial_y g(x)$. -/
theorem kolmogorov2D_lemma1 {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfsym : ∀ x, f (T x) = f x) (hgsym : ∀ x, g (T x) = g x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Real.cos ((n_K : ℝ) * (T x 1)) = Real.cos ((n_K : ℝ) * (x 1)) ∧
    Δ (fun y ↦ f (T y)) x = Δ f x ∧
    biharmonic (fun y ↦ f (T y)) x = biharmonic f x ∧
    partialCoord 0 f (T x) * partialCoord 1 g (T x) =
      partialCoord 0 f x * partialCoord 1 g x := by
  have hf_eq : (fun y ↦ f (T y)) = f := funext hfsym
  have hg_eq : (fun y ↦ g (T y)) = g := funext hgsym
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨cos_even_mul_symm2D hn_K hT x, ?_, ?_, ?_⟩
  · rw [hf_eq]
  · rw [hf_eq]
  · rcases hT with rfl | rfl
    · have hfx : partialCoord 0 f (rot2D x) = - partialCoord 0 f x := by
        have h0 := partialCoord_comp_rot2D 0 (hf_diff (rot2D x))
        rw [hf_eq] at h0
        linarith
      have hgy : partialCoord 1 g (rot2D x) = - partialCoord 1 g x := by
        have h1 := partialCoord_comp_rot2D 1 (hg_diff (rot2D x))
        rw [hg_eq] at h1
        linarith
      rw [hfx, hgy]
      ring
    · have hfx : partialCoord 0 f (trans2D x) = partialCoord 0 f x := by
        have h0 := partialCoord_comp_trans2D 0 (hf_diff (trans2D x))
        rw [hf_eq] at h0
        exact h0.symm
      have hgy : partialCoord 1 g (trans2D x) = partialCoord 1 g x := by
        have h1 := partialCoord_comp_trans2D 1 (hg_diff (trans2D x))
        rw [hg_eq] at h1
        exact h1.symm
      rw [hfx, hgy]

end Lemma1

/-! ### 3. 2D Kolmogorov flow PDE and scaled temporal Taylor hierarchy -/

section KolmogorovPDE

/-- Spatial $2\pi$-periodicity in both horizontal and vertical coordinates
($\psi(x \pm 2\pi, y, t) = \psi(x, y \pm 2\pi, t) = \psi(x, y, t)$). -/
def IsPeriodic2D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    ψ (x + (2 * Real.pi) • single i 1) t = ψ x t

/-- Characterization of `IsPeriodic2D`. -/
@[simp, grind =]
lemma isPeriodic2D_iff (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsPeriodic2D ψ ↔
      ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        ψ (x + (2 * Real.pi) • single i 1) t = ψ x t := Iff.rfl

/-- Classical smooth $2\pi$-periodic solution of the 2D incompressible Kolmogorov flow
stream-function equation with nonzero
Reynolds number $Re \neq 0$:
$$\frac{\partial}{\partial t}(\nabla^2 \psi) + \psi_x \nabla^2 \psi_y - \psi_y \nabla^2 \psi_x
  - \frac{1}{Re} \nabla^4 \psi + n_K \cos(n_K y) = 0.$$ -/
def IsKolmogorovFlow2D (Re : ℝ) (n_K : ℤ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  Re ≠ 0 ∧
  ContDiff ℝ ∞ (Function.uncurry ψ) ∧
  IsPeriodic2D ψ ∧
  ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    deriv (fun s ↦ Δ (fun y ↦ ψ y s) x) t +
      partialCoord 0 (fun y ↦ ψ y t) x * partialCoord 1 (Δ (fun y ↦ ψ y t)) x -
      partialCoord 1 (fun y ↦ ψ y t) x * partialCoord 0 (Δ (fun y ↦ ψ y t)) x -
      Re⁻¹ * biharmonic (fun y ↦ ψ y t) x +
      (n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1) = 0

/-- Characterization of `IsKolmogorovFlow2D`. -/
@[grind =]
lemma isKolmogorovFlow2D_iff (Re : ℝ) (n_K : ℤ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsKolmogorovFlow2D Re n_K ψ ↔
      Re ≠ 0 ∧
      ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      IsPeriodic2D ψ ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        deriv (fun s ↦ Δ (fun y ↦ ψ y s) x) t +
          partialCoord 0 (fun y ↦ ψ y t) x * partialCoord 1 (Δ (fun y ↦ ψ y t)) x -
          partialCoord 1 (fun y ↦ ψ y t) x * partialCoord 0 (Δ (fun y ↦ ψ y t)) x -
          Re⁻¹ * biharmonic (fun y ↦ ψ y t) x +
          (n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1) = 0 := Iff.rfl

private lemma isKolmogorovFlow2D_smooth_space {Re : ℝ} {n_K : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ ψ y t) :=
  hψ.2.1.comp (contDiff_id.prodMk contDiff_const)

private lemma isKolmogorovFlow2D_smooth_taylorCoeff {Re : ℝ} {n_K : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ) (m : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ taylorCoeff m (ψ y) t) :=
  (contDiff_uncurry_taylorCoeff m hψ.2.1).comp (contDiff_id.prodMk contDiff_const)

private lemma isKolmogorovFlow2D_smooth_laplacian_taylorCoeff {Re : ℝ} {n_K : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ) (m : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (Δ (fun y ↦ taylorCoeff m (ψ y) t)) := by
  have hm := isKolmogorovFlow2D_smooth_taylorCoeff hψ m t
  have hlap : Δ (fun y ↦ taylorCoeff m (ψ y) t) =
      fun x ↦ partialCoord2 0 0 (fun y ↦ taylorCoeff m (ψ y) t) x +
        partialCoord2 1 1 (fun y ↦ taylorCoeff m (ψ y) t) x := funext fun x ↦
    laplacian_vec2_eq ((hm.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
  rw [hlap]
  have hpc2 : ∀ i : Fin 2, ContDiff ℝ ∞ (partialCoord2 i i (fun y ↦ taylorCoeff m (ψ y) t)) :=
    fun i ↦ by
      have h1 : ContDiff ℝ ∞ (partialCoord i (fun y ↦ taylorCoeff m (ψ y) t)) :=
        (hm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hpc2 0).add (hpc2 1)

private lemma contDiff_uncurry_laplacian_of_smooth
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Δ (fun y ↦ ψ y p.2) p.1) := by
  have hpc0 := contDiff_uncurry_partialCoord (0 : Fin 2)
    (contDiff_uncurry_partialCoord (0 : Fin 2) hψ)
  have hpc1 := contDiff_uncurry_partialCoord (1 : Fin 2)
    (contDiff_uncurry_partialCoord (1 : Fin 2) hψ)
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Δ (fun y ↦ ψ y p.2) p.1) =
      fun p ↦ partialCoord2 0 0 (fun y ↦ ψ y p.2) p.1 +
        partialCoord2 1 1 (fun y ↦ ψ y p.2) p.1 := funext fun p ↦ by
    have hs : ContDiff ℝ ∞ (fun y ↦ ψ y p.2) := hψ.comp (contDiff_id.prodMk contDiff_const)
    exact laplacian_vec2_eq ((hs.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero p.1)
  rw [heq]
  exact hpc0.add hpc1

private lemma periodic2D_shift_int {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hper : IsPeriodic2D ψ) (i : Fin 2) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ψ (x + (k * (2 * Real.pi)) • single i 1) t = ψ x t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have hstep : x + (((n : ℝ) + 1) * (2 * Real.pi)) • single i (1 : ℝ) =
        (x + ((n : ℝ) * (2 * Real.pi)) • single i 1) + (2 * Real.pi) • single i 1 := by
      rw [add_mul, one_mul, add_smul, add_assoc]
    rw [hstep, hper i, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have hstep : x + (-(n : ℝ) * (2 * Real.pi)) • single i (1 : ℝ) =
        (x + ((-(n : ℝ) - 1) * (2 * Real.pi)) • single i 1) +
          (2 * Real.pi) • single i 1 := by
      have hscalar : -(n : ℝ) * (2 * Real.pi) =
          (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi := by ring
      rw [hscalar, add_smul, add_assoc]
    have h0 := hper i (x + ((-(n : ℝ) - 1) * (2 * Real.pi)) • single i 1) t
    rw [← hstep, ih] at h0
    exact h0.symm

private lemma taylorCoeff_periodic2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hper : IsPeriodic2D ψ) (m : ℕ) (t : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    taylorCoeff m (ψ (x + (2 * Real.pi) • single i 1)) t = taylorCoeff m (ψ x) t := by
  have hfun : ψ (x + (2 * Real.pi) • single i 1) = ψ x := funext fun s ↦ hper i x s
  rw [hfun]

private lemma taylorCoeff_periodic2D_comp_symm2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hper : IsPeriodic2D ψ)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) (m : ℕ) (t : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    taylorCoeff m (ψ (T (x + (2 * Real.pi) • single i 1))) t =
      taylorCoeff m (ψ (T x)) t := by
  obtain ⟨σ, hσ⟩ := symm2D_add_two_pi_single hT i x
  have hfun : ψ (T (x + (2 * Real.pi) • single i 1)) = ψ (T x) := funext fun s ↦ by
    rw [hσ, periodic2D_shift_int hper i σ (T x) s]
  rw [hfun]

private lemma taylorCoeff_involutive2D_symm2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hper : IsPeriodic2D ψ)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T) (m : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    taylorCoeff m (ψ (T (T x))) t = taylorCoeff m (ψ x) t := by
  obtain ⟨k₀, k₁, hk⟩ := symm2D_involutive hT x
  have hfun : ψ (T (T x)) = ψ x := funext fun s ↦ by
    rw [hk, periodic2D_shift_int hper 1 k₁, periodic2D_shift_int hper 0 k₀]
  rw [hfun]

/-- First-order temporal Taylor form of the 2D Kolmogorov flow PDE:
$$\nabla^2 \psi^{(1)}(x, t) + \psi^{(0)}_x \nabla^2 \psi^{(0)}_y
  - \psi^{(0)}_y \nabla^2 \psi^{(0)}_x - \frac{1}{Re}\nabla^4 \psi^{(0)}
  + n_K \cos(n_K x_1) = 0.$$ -/
theorem kolmogorov2D_eq_psi_A {Re : ℝ} {n_K : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ taylorCoeff 1 (ψ y) t) x +
      partialCoord 0 (fun y ↦ taylorCoeff 0 (ψ y) t) x *
        partialCoord 1 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t)) x -
      partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t) x *
        partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t)) x -
      Re⁻¹ * biharmonic (fun y ↦ taylorCoeff 0 (ψ y) t) x +
      (n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1) = 0 := by
  have h0 : (fun y ↦ taylorCoeff 0 (ψ y) t) = fun y ↦ ψ y t := funext fun y ↦
    taylorCoeff_zero (ψ y) t
  have h1 : Δ (fun y ↦ taylorCoeff 1 (ψ y) t) x = deriv (fun s ↦ Δ (fun y ↦ ψ y s) x) t := by
    rw [← taylorCoeff_laplacian 1 hψ.2.1 x t, taylorCoeff_one]
  rw [h0, h1]
  exact hψ.2.2.2 x t

private lemma contDiff_time_laplacian {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Δ (fun y ↦ ψ y s) x) := by
  have heq : (fun s : ℝ ↦ Δ (fun y ↦ ψ y s) x) =
      fun s ↦ partialCoord2 0 0 (fun y ↦ ψ y s) x + partialCoord2 1 1 (fun y ↦ ψ y s) x :=
    funext fun s ↦ by
      have hs : ContDiff ℝ ∞ (fun y ↦ ψ y s) := hψ.comp (contDiff_id.prodMk contDiff_const)
      exact laplacian_vec2_eq
        ((hs.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
  rw [heq]
  have h0 := (contDiff_uncurry_partialCoord (0 : Fin 2)
    (contDiff_uncurry_partialCoord (0 : Fin 2) hψ)).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)
  have h1 := (contDiff_uncurry_partialCoord (1 : Fin 2)
    (contDiff_uncurry_partialCoord (1 : Fin 2) hψ)).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)
  exact h0.add h1

private lemma taylorCoeff_biharmonic_eq {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    taylorCoeff n (fun s ↦ biharmonic (fun y ↦ ψ y s) x) t =
      biharmonic (fun y ↦ taylorCoeff n (ψ y) t) x := by
  have hlap_psi : ContDiff ℝ ∞ (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) ↦
      Δ (fun z ↦ ψ z s) y) :=
    contDiff_uncurry_laplacian_of_smooth hψ
  simp only [biharmonic_apply]
  rw [taylorCoeff_laplacian n hlap_psi x t]
  have hlap_eq : (fun y ↦ taylorCoeff n (fun s ↦ Δ (fun z ↦ ψ z s) y) t) =
      Δ (fun y ↦ taylorCoeff n (ψ y) t) := funext fun y ↦
    taylorCoeff_laplacian n hψ y t
  rw [hlap_eq]

private lemma contDiffAt_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) :
    ContDiffAt ℝ n f t :=
  (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

private lemma contDiff_time_deriv_laplacian {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ deriv (fun r ↦ Δ (fun y ↦ ψ y r) x) s) := by
  have hline := contDiff_time_laplacian hψ x
  have hfun : (fun s : ℝ ↦ deriv (fun r ↦ Δ (fun y ↦ ψ y r) x) s) =
      fun s ↦ fderiv ℝ (fun r ↦ Δ (fun y ↦ ψ y r) x) s 1 := funext fun s ↦ by
    rw [fderiv_eq_smul_deriv, one_smul]
  rw [hfun]
  exact (hline.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_time_biharmonic {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ biharmonic (fun y ↦ ψ y s) x) := by
  have hlap_psi : ContDiff ℝ ∞ (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) ↦
      Δ (fun z ↦ ψ z s) y) :=
    contDiff_uncurry_laplacian_of_smooth hψ
  have heq : (fun s : ℝ ↦ biharmonic (fun y ↦ ψ y s) x) =
      fun s ↦ Δ (fun y ↦ Δ (fun z ↦ ψ z s) y) x := funext fun s ↦ biharmonic_apply _ x
  rw [heq]
  exact contDiff_time_laplacian hlap_psi x

/-- Higher-order scaled temporal Taylor recurrence for the 2D Kolmogorov flow PDE: for every $n
\ge 1$,
$$(n + 1)\nabla^2 \psi^{(n+1)} = \frac{1}{Re}\nabla^4 \psi^{(n)}
  - \sum_{i=0}^{n} \left[ \psi^{(i)}_x \nabla^2 \psi^{(n-i)}_y
    - \psi^{(i)}_y \nabla^2 \psi^{(n-i)}_x \right].$$ -/
theorem kolmogorov2D_taylorCoeff_pde {Re : ℝ} {n_K : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ((n + 1 : ℝ)) * Δ (fun y ↦ taylorCoeff (n + 1) (ψ y) t) x =
      Re⁻¹ * biharmonic (fun y ↦ taylorCoeff n (ψ y) t) x -
      ∑ i ∈ Finset.range (n + 1),
        (partialCoord 0 (fun y ↦ taylorCoeff i (ψ y) t) x *
           partialCoord 1 (Δ (fun y ↦ taylorCoeff (n - i) (ψ y) t)) x -
         partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t) x *
           partialCoord 0 (Δ (fun y ↦ taylorCoeff (n - i) (ψ y) t)) x) := by
  have hsmooth := hψ.2.1
  have hlap_psi : ContDiff ℝ ∞ (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) ↦
      Δ (fun z ↦ ψ z s) y) :=
    contDiff_uncurry_laplacian_of_smooth hsmooth
  have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ (x, s)) :=
    (contDiff_const (c := x)).prodMk contDiff_id
  have hdt_n : ContDiffAt ℝ n (fun s ↦ deriv (fun r ↦ Δ (fun y ↦ ψ y r) x) s) t :=
    contDiffAt_of_infty (contDiff_time_deriv_laplacian hsmooth x) n t
  have hpx_n : ContDiffAt ℝ n (fun s ↦ partialCoord 0 (fun y ↦ ψ y s) x) t :=
    contDiffAt_of_infty ((contDiff_uncurry_partialCoord 0 hsmooth).comp hmap) n t
  have hpy_n : ContDiffAt ℝ n (fun s ↦ partialCoord 1 (fun y ↦ ψ y s) x) t :=
    contDiffAt_of_infty ((contDiff_uncurry_partialCoord 1 hsmooth).comp hmap) n t
  have hlpx_n : ContDiffAt ℝ n (fun s ↦ partialCoord 0 (Δ (fun y ↦ ψ y s)) x) t :=
    contDiffAt_of_infty ((contDiff_uncurry_partialCoord 0 hlap_psi).comp hmap) n t
  have hlpy_n : ContDiffAt ℝ n (fun s ↦ partialCoord 1 (Δ (fun y ↦ ψ y s)) x) t :=
    contDiffAt_of_infty ((contDiff_uncurry_partialCoord 1 hlap_psi).comp hmap) n t
  have hbih_n : ContDiffAt ℝ n (fun s ↦ biharmonic (fun y ↦ ψ y s) x) t :=
    contDiffAt_of_infty (contDiff_time_biharmonic hsmooth x) n t
  let A : ℝ → ℝ := fun s ↦ deriv (fun r ↦ Δ (fun y ↦ ψ y r) x) s
  let B : ℝ → ℝ := fun s ↦ partialCoord 0 (fun y ↦ ψ y s) x
  let C : ℝ → ℝ := fun s ↦ partialCoord 1 (Δ (fun y ↦ ψ y s)) x
  let D : ℝ → ℝ := fun s ↦ partialCoord 1 (fun y ↦ ψ y s) x
  let E : ℝ → ℝ := fun s ↦ partialCoord 0 (Δ (fun y ↦ ψ y s)) x
  let F : ℝ → ℝ := fun s ↦ biharmonic (fun y ↦ ψ y s) x
  let K : ℝ → ℝ := fun _ ↦ (n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1)
  have hpde_fun : ((A + B * C) - D * E) - (fun s ↦ Re⁻¹ * F s) + K = 0 := by
    ext s
    exact hψ.2.2.2 x s
  have hpde_zero : taylorCoeff n (((A + B * C) - D * E) - (fun s ↦ Re⁻¹ * F s) + K) t = 0 := by
    rw [hpde_fun]
    exact taylorCoeff_const_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) 0 t
  have hm1_n : ContDiffAt ℝ n (B * C) t := hpx_n.mul hlpy_n
  have hm2_n : ContDiffAt ℝ n (D * E) t := hpy_n.mul hlpx_n
  have hs1_n : ContDiffAt ℝ n (A + B * C) t := hdt_n.add hm1_n
  have hs2_n : ContDiffAt ℝ n ((A + B * C) - D * E) t := hs1_n.sub hm2_n
  have hsb_n : ContDiffAt ℝ n (fun s ↦ Re⁻¹ * F s) t := contDiffAt_const.mul hbih_n
  have hs3_n : ContDiffAt ℝ n (((A + B * C) - D * E) - (fun s ↦ Re⁻¹ * F s)) t :=
    hs2_n.sub hsb_n
  rw [taylorCoeff_add hs3_n contDiffAt_const,
    taylorCoeff_const_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn), add_zero,
    taylorCoeff_sub hs2_n hsb_n,
    taylorCoeff_sub hs1_n hm2_n,
    taylorCoeff_add hdt_n hm1_n] at hpde_zero
  have hc_dt : taylorCoeff n A t =
      ((n + 1 : ℝ)) * Δ (fun y ↦ taylorCoeff (n + 1) (ψ y) t) x := by
    have hsucc := natSucc_smul_taylorCoeff_succ n (fun r ↦ Δ (fun y ↦ ψ y r) x) t
    rw [smul_eq_mul, taylorCoeff_laplacian (n + 1) hsmooth x t] at hsucc
    exact hsucc.symm
  have hc_mul1 : taylorCoeff n (B * C) t =
      ∑ i ∈ Finset.range (n + 1),
        partialCoord 0 (fun y ↦ taylorCoeff i (ψ y) t) x *
          partialCoord 1 (Δ (fun y ↦ taylorCoeff (n - i) (ψ y) t)) x := by
    rw [taylorCoeff_mul hpx_n hlpy_n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [taylorCoeff_partialCoord i 0 hsmooth x t,
      taylorCoeff_partialCoord (n - i) 1 hlap_psi x t]
    have hlap_eq : (fun y ↦ taylorCoeff (n - i) (fun s ↦ Δ (fun z ↦ ψ z s) y) t) =
        Δ (fun y ↦ taylorCoeff (n - i) (ψ y) t) := funext fun y ↦
      taylorCoeff_laplacian (n - i) hsmooth y t
    rw [hlap_eq]
  have hc_mul2 : taylorCoeff n (D * E) t =
      ∑ i ∈ Finset.range (n + 1),
        partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t) x *
          partialCoord 0 (Δ (fun y ↦ taylorCoeff (n - i) (ψ y) t)) x := by
    rw [taylorCoeff_mul hpy_n hlpx_n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [taylorCoeff_partialCoord i 1 hsmooth x t,
      taylorCoeff_partialCoord (n - i) 0 hlap_psi x t]
    have hlap_eq : (fun y ↦ taylorCoeff (n - i) (fun s ↦ Δ (fun z ↦ ψ z s) y) t) =
        Δ (fun y ↦ taylorCoeff (n - i) (ψ y) t) := funext fun y ↦
      taylorCoeff_laplacian (n - i) hsmooth y t
    rw [hlap_eq]
  have hc_bih : taylorCoeff n (fun s ↦ Re⁻¹ * F s) t =
      Re⁻¹ * biharmonic (fun y ↦ taylorCoeff n (ψ y) t) x := by
    have hsmul : (fun s : ℝ ↦ Re⁻¹ * F s) = Re⁻¹ • F := rfl
    rw [hsmul, taylorCoeff_const_smul, smul_eq_mul, taylorCoeff_biharmonic_eq hsmooth n x t]
  rw [hc_dt, hc_mul1, hc_mul2, hc_bih, add_sub_assoc, ← Finset.sum_sub_distrib] at hpde_zero
  linarith

end KolmogorovPDE

/-! ### 4. Lemma 2, Lemma 3, and the Theorem of Spatial Symmetry Invariance -/

section SymmetryInvariance

private lemma taylorCoeff_eq_comp_of_laplacian_eq {Re : ℝ} {n_K : ℤ}
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    (m : ℕ) (t₀ : ℝ)
    (hlap : ∀ x, Δ (fun y ↦ taylorCoeff m (ψ y) t₀) (T x) =
      Δ (fun y ↦ taylorCoeff m (ψ y) t₀) x) :
    ∀ x, taylorCoeff m (ψ (T x)) t₀ = taylorCoeff m (ψ x) t₀ := by
  have hm := isKolmogorovFlow2D_smooth_taylorCoeff hψ m t₀
  have hmT : ContDiff ℝ 2 (fun x ↦ taylorCoeff m (ψ (T x)) t₀) :=
    (hm.of_le (by simp)).comp ((contDiff_symm2D hT).of_le (by simp))
  refine eq_comp_of_laplacian_sub_eq_zero_of_involutive2D (hm.of_le (by simp)) hmT
    (taylorCoeff_periodic2D hψ.2.2.1 m t₀)
    (taylorCoeff_periodic2D_comp_symm2D hψ.2.2.1 hT m t₀)
    (taylorCoeff_involutive2D_symm2D hψ.2.2.1 hT m t₀)
    fun x ↦ ?_
  rw [laplacian_comp_symm2D hT (hm.of_le (by simp)) x, hlap x]

/-- **Lemma 2 (base case $m = 1$)**: if $\psi(\cdot, t_0)$ has spatial
symmetry $\psi(T x, t_0) = \psi(x, t_0)$ at $t_0 \ge 0$, then its first temporal Taylor
coefficient $\psi^{(1)}(\cdot, t_0)$ also satisfies $\psi^{(1)}(T x, t_0) = \psi^{(1)}(x, t_0)$. -/
theorem kolmogorov2D_lemma2_base {Re : ℝ} {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    {t₀ : ℝ} (_ht₀ : 0 ≤ t₀)
    (hsym₀ : ∀ x, ψ (T x) t₀ = ψ x t₀) :
    ∀ x, taylorCoeff 1 (ψ (T x)) t₀ = taylorCoeff 1 (ψ x) t₀ := by
  refine taylorCoeff_eq_comp_of_laplacian_eq hT hψ 1 t₀ fun x ↦ ?_
  have h0_sym : ∀ y, taylorCoeff 0 (ψ (T y)) t₀ = taylorCoeff 0 (ψ y) t₀ := fun y ↦ by
    rw [taylorCoeff_zero, taylorCoeff_zero, hsym₀ y]
  have h0_smooth := isKolmogorovFlow2D_smooth_taylorCoeff hψ 0 t₀
  have hlap0_smooth := isKolmogorovFlow2D_smooth_laplacian_taylorCoeff hψ 0 t₀
  have hlap0_sym : ∀ y, Δ (fun z ↦ taylorCoeff 0 (ψ z) t₀) (T y) =
      Δ (fun z ↦ taylorCoeff 0 (ψ z) t₀) y := fun y ↦ by
    have hL := (kolmogorov2D_lemma1 hn_K hT h0_smooth h0_smooth h0_sym h0_sym y).2.1
    rw [← laplacian_comp_symm2D hT (h0_smooth.of_le (by simp)) y, hL]
  have hL1 := kolmogorov2D_lemma1 hn_K hT h0_smooth hlap0_smooth h0_sym hlap0_sym x
  have hL2 := kolmogorov2D_lemma1 hn_K hT hlap0_smooth h0_smooth hlap0_sym h0_sym x
  have hbih : biharmonic (fun y ↦ taylorCoeff 0 (ψ y) t₀) (T x) =
      biharmonic (fun y ↦ taylorCoeff 0 (ψ y) t₀) x := by
    rw [← biharmonic_comp_symm2D hT (h0_smooth.of_le (by simp)) x, hL1.2.2.1]
  have hprod1 : partialCoord 0 (fun y ↦ taylorCoeff 0 (ψ y) t₀) (T x) *
      partialCoord 1 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) (T x) =
      partialCoord 0 (fun y ↦ taylorCoeff 0 (ψ y) t₀) x *
      partialCoord 1 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) x := hL1.2.2.2
  have hprod2 : partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t₀) (T x) *
      partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) (T x) =
      partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t₀) x *
      partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) x := by
    calc partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t₀) (T x) *
          partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) (T x)
        = partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) (T x) *
          partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t₀) (T x) := mul_comm _ _
      _ = partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) x *
          partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t₀) x := hL2.2.2.2
      _ = partialCoord 1 (fun y ↦ taylorCoeff 0 (ψ y) t₀) x *
          partialCoord 0 (Δ (fun y ↦ taylorCoeff 0 (ψ y) t₀)) x := mul_comm _ _
  have hpde_T := kolmogorov2D_eq_psi_A hψ (T x) t₀
  have hpde_x := kolmogorov2D_eq_psi_A hψ x t₀
  rw [hL1.1, hbih, hprod1, hprod2] at hpde_T
  linarith

/-- **Lemma 2**: if $\psi(\cdot, t_0)$ has spatial symmetry
$\psi(T x, t_0) = \psi(x, t_0)$ at $t_0 \ge 0$, then every scaled temporal Taylor coefficient
$\psi^{(m)}(\cdot, t_0)$ ($m \ge 1$) satisfies $\psi^{(m)}(T x, t_0) = \psi^{(m)}(x, t_0)$. -/
theorem kolmogorov2D_lemma2 {Re : ℝ} {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hsym₀ : ∀ x, ψ (T x) t₀ = ψ x t₀) :
    ∀ (m : ℕ), 1 ≤ m → ∀ x, taylorCoeff m (ψ (T x)) t₀ = taylorCoeff m (ψ x) t₀ := by
  have hall : ∀ m : ℕ, ∀ x, taylorCoeff m (ψ (T x)) t₀ = taylorCoeff m (ψ x) t₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | n
      · intro x
        rw [taylorCoeff_zero, taylorCoeff_zero, hsym₀ x]
      · rcases n with _ | k
        · exact kolmogorov2D_lemma2_base hn_K hT hψ ht₀ hsym₀
        · have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          refine taylorCoeff_eq_comp_of_laplacian_eq hT hψ (k + 2) t₀ fun x ↦ ?_
          have hih_le : ∀ i ≤ k + 1, ∀ y,
              taylorCoeff i (ψ (T y)) t₀ = taylorCoeff i (ψ y) t₀ := fun i hi ↦
            ih i (Nat.lt_succ_of_le hi)
          have hn_smooth := isKolmogorovFlow2D_smooth_taylorCoeff hψ (k + 1) t₀
          have hbih : biharmonic (fun y ↦ taylorCoeff (k + 1) (ψ y) t₀) (T x) =
              biharmonic (fun y ↦ taylorCoeff (k + 1) (ψ y) t₀) x := by
            have hL := (kolmogorov2D_lemma1 hn_K hT hn_smooth hn_smooth
              (hih_le (k + 1) le_rfl) (hih_le (k + 1) le_rfl) x).2.2.1
            rw [← biharmonic_comp_symm2D hT (hn_smooth.of_le (by simp)) x, hL]
          have hsum : (∑ i ∈ Finset.range (k + 2),
              (partialCoord 0 (fun y ↦ taylorCoeff i (ψ y) t₀) (T x) *
                 partialCoord 1 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) (T x) -
               partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) (T x) *
                 partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) (T x))) =
              ∑ i ∈ Finset.range (k + 2),
                (partialCoord 0 (fun y ↦ taylorCoeff i (ψ y) t₀) x *
                   partialCoord 1 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) x -
                 partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) x *
                   partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) x) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hni_le : k + 1 - i ≤ k + 1 := Nat.sub_le (k + 1) i
            have hi_sm := isKolmogorovFlow2D_smooth_taylorCoeff hψ i t₀
            have hni_sm := isKolmogorovFlow2D_smooth_taylorCoeff hψ (k + 1 - i) t₀
            have hlni_sm := isKolmogorovFlow2D_smooth_laplacian_taylorCoeff hψ (k + 1 - i) t₀
            have hlni_sym : ∀ y, Δ (fun z ↦ taylorCoeff (k + 1 - i) (ψ z) t₀) (T y) =
                Δ (fun z ↦ taylorCoeff (k + 1 - i) (ψ z) t₀) y := fun y ↦ by
              have hL := (kolmogorov2D_lemma1 hn_K hT hni_sm hni_sm
                (hih_le (k + 1 - i) hni_le) (hih_le (k + 1 - i) hni_le) y).2.1
              rw [← laplacian_comp_symm2D hT (hni_sm.of_le (by simp)) y, hL]
            have hL1 := kolmogorov2D_lemma1 hn_K hT hi_sm hlni_sm
              (hih_le i hi_le) hlni_sym x
            have hL2 := kolmogorov2D_lemma1 hn_K hT hlni_sm hi_sm
              hlni_sym (hih_le i hi_le) x
            have hp1 := hL1.2.2.2
            have hp2 : partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) (T x) *
                partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) (T x) =
                partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) x *
                partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) x := by
              calc partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) (T x) *
                    partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) (T x)
                  = partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) (T x) *
                    partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) (T x) := mul_comm _ _
                _ = partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) x *
                    partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) x := hL2.2.2.2
                _ = partialCoord 1 (fun y ↦ taylorCoeff i (ψ y) t₀) x *
                    partialCoord 0 (Δ (fun y ↦ taylorCoeff (k + 1 - i) (ψ y) t₀)) x := mul_comm _ _
            rw [hp1, hp2]
          have hpde_T := kolmogorov2D_taylorCoeff_pde hψ hn1 (T x) t₀
          have hpde_x := kolmogorov2D_taylorCoeff_pde hψ hn1 x t₀
          rw [hbih, hsum] at hpde_T
          have hmul_eq : (((k + 1 : ℕ) + 1 : ℝ)) *
              Δ (fun y ↦ taylorCoeff (k + 2) (ψ y) t₀) (T x) =
              (((k + 1 : ℕ) + 1 : ℝ)) *
              Δ (fun y ↦ taylorCoeff (k + 2) (ψ y) t₀) x := by
            linarith
          have hpos : (((k + 1 : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
          exact mul_left_cancel₀ hpos hmul_eq
  exact fun m _ x ↦ hall m x

/-- **Lemma 3**: if $\psi$ solves the 2D Kolmogorov flow with even $n_K$, satisfies the spatial
symmetry $\psi(T x, t_0) = \psi(x, t_0)$ at $t_0 \ge 0$, and its temporal Taylor series at $t_0$
converges on $|t - t_0| < \rho$ ($\rho > 0$), then $\psi(T x, t) = \psi(x, t)$ for all
$t \in [t_0, t_0 + \rho)$. -/
theorem kolmogorov2D_lemma3 {Re : ℝ} {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (_hρ : 0 < ρ)
    (hsym₀ : ∀ x, ψ (T x) t₀ = ψ x t₀)
    (htaylor : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), |t - t₀| < ρ →
      HasSum (fun m : ℕ ↦ (t - t₀) ^ m * taylorCoeff m (ψ x) t₀) (ψ x t)) :
    ∀ x, ∀ t ∈ Set.Ico t₀ (t₀ + ρ), ψ (T x) t = ψ x t := by
  have hcoeffs := kolmogorov2D_lemma2 hn_K hT hψ ht₀ hsym₀
  intro x t ht
  have habs : |t - t₀| < ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hf : HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (ψ (T x)) t₀) (ψ (T x) t) := by
    simpa [smul_eq_mul] using htaylor (T x) t habs
  have hg : HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m (ψ x) t₀) (ψ x t) := by
    simpa [smul_eq_mul] using htaylor x t habs
  refine eq_of_hasSum_taylorCoeff_eq hf hg fun m ↦ ?_
  rcases m with _ | k
  · rw [taylorCoeff_zero, taylorCoeff_zero, hsym₀ x]
  · exact hcoeffs (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) x

/-- **Theorem of spatial symmetry invariance** (Section 2): for a 2D Kolmogorov flow $\psi$
with even $n_K$, if the initial condition $\psi(\cdot, 0)$ possesses spatial symmetry
$\psi(T x, 0) = \psi(x, 0)$ ($T \in \{\mathrm{rot2D}, \mathrm{trans2D}\}$) and the temporal
Taylor series of $\psi$ converges with a positive radius $\rho(t_0) > 0$ at every $t_0 \ge 0$,
then $\psi(T x, t) = \psi(x, t)$ for all $t \ge 0$ and all $x \in \mathbb{R}^2$. -/
theorem kolmogorov2D_spatial_symmetry_invariance {Re : ℝ} {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    (hsym_init : ∀ x, ψ (T x) 0 = ψ x 0)
    (hanalytic : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦ (t - t₀) ^ m * taylorCoeff m (ψ x) t₀) (ψ x t)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, ψ (T x) t = ψ x t := by
  let P : ℝ → Prop := fun t ↦ ∀ x : EuclideanSpace ℝ (Fin 2), ψ (T x) t = ψ x t
  have hcont : Continuous (Function.uncurry ψ) := hψ.2.1.continuous
  have hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ P t} := by
    have heq : {t : ℝ | 0 ≤ t ∧ P t} =
        Set.Ici (0 : ℝ) ∩ ⋂ x : EuclideanSpace ℝ (Fin 2), {t : ℝ | ψ (T x) t = ψ x t} := by
      ext t
      simp [P]
    rw [heq]
    refine isClosed_Ici.inter (isClosed_iInter fun x ↦ ?_)
    have hc1 : Continuous fun t : ℝ ↦ ψ (T x) t :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous fun t : ℝ ↦ ψ x t :=
      hcont.comp (continuous_const.prodMk continuous_id)
    exact isClosed_eq hc1 hc2
  refine forall_nonneg_of_isClosed_of_local_right hsym_init hclosed fun t₀ ht₀ hPt₀ ↦ ?_
  obtain ⟨ρ, hρ, htaylor⟩ := hanalytic t₀ ht₀
  refine ⟨ρ, hρ, fun t ht_ge ht_lt x ↦ ?_⟩
  exact kolmogorov2D_lemma3 hn_K hT hψ ht₀ hρ hPt₀ htaylor x t ⟨ht_ge, ht_lt⟩

/-- Strict positive-time formulation ($t > 0$) of the **Theorem of spatial symmetry
invariance**. -/
theorem kolmogorov2D_spatial_symmetry_invariance_pos {Re : ℝ} {n_K : ℤ} (hn_K : Even n_K)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsKolmogorovSymmetry2D T)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    (hsym_init : ∀ x, ψ (T x) 0 = ψ x 0)
    (hanalytic : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦ (t - t₀) ^ m * taylorCoeff m (ψ x) t₀) (ψ x t)) :
    ∀ t : ℝ, 0 < t → ∀ x, ψ (T x) t = ψ x t := fun t ht ↦
  kolmogorov2D_spatial_symmetry_invariance hn_K hT hψ hsym_init hanalytic t (le_of_lt ht)

/-- Simultaneous rotational and translational spatial symmetry invariance ("rotation and/or
translation" in Section 2). -/
theorem kolmogorov2D_spatial_symmetry_invariance_both {Re : ℝ} {n_K : ℤ} (hn_K : Even n_K)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hψ : IsKolmogorovFlow2D Re n_K ψ)
    (hsym_rot : ∀ x, ψ (rot2D x) 0 = ψ x 0)
    (hsym_trans : ∀ x, ψ (trans2D x) 0 = ψ x 0)
    (hanalytic : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦ (t - t₀) ^ m * taylorCoeff m (ψ x) t₀) (ψ x t)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, ψ (rot2D x) t = ψ x t ∧ ψ (trans2D x) t = ψ x t := by
  have h1 := kolmogorov2D_spatial_symmetry_invariance hn_K (Or.inl rfl) hψ hsym_rot hanalytic
  have h2 := kolmogorov2D_spatial_symmetry_invariance hn_K (Or.inr rfl) hψ hsym_trans hanalytic
  exact fun t ht x ↦ ⟨h1 t ht x, h2 t ht x⟩

end SymmetryInvariance

/-! ### 5. Section 3: Remark 3 benchmark initial data, non-vacuity witness, and Conjectures A & B -/

section RemarksAndConjectures

/-- First initial condition in Remark 3:
$\psi_1(x, y, 0) = -\frac{1}{2} [\cos(x + y) + \cos(x - y)]$. -/
@[expose] noncomputable def kolmogorovInitCond1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * (Real.cos (x 0 + x 1) + Real.cos (x 0 - x 1))

/-- Evaluation formula for `kolmogorovInitCond1`. -/
@[simp, grind =]
lemma kolmogorovInitCond1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond1 x = -(1 / 2 : ℝ) * (Real.cos (x 0 + x 1) + Real.cos (x 0 - x 1)) := rfl

/-- Unfolding formula for `kolmogorovInitCond1`. -/
lemma kolmogorovInitCond1_def (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond1 x = -(1 / 2 : ℝ) * (Real.cos (x 0 + x 1) + Real.cos (x 0 - x 1)) := rfl

/-- Second (perturbed) initial condition in Remark 3:
$\psi_2(x, y, 0) = -\frac{1}{2} [\cos(x + y) + \cos(x - y)] + \delta' \sin(x + y)$. -/
@[expose] noncomputable def kolmogorovInitCond2 (δ' : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * (Real.cos (x 0 + x 1) + Real.cos (x 0 - x 1)) + δ' * Real.sin (x 0 + x 1)

/-- Evaluation formula for `kolmogorovInitCond2`. -/
@[simp, grind =]
lemma kolmogorovInitCond2_apply (δ' : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond2 δ' x =
      -(1 / 2 : ℝ) * (Real.cos (x 0 + x 1) + Real.cos (x 0 - x 1)) +
        δ' * Real.sin (x 0 + x 1) := rfl

/-- Unfolding formula for `kolmogorovInitCond2`. -/
lemma kolmogorovInitCond2_def (δ' : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond2 δ' x =
      -(1 / 2 : ℝ) * (Real.cos (x 0 + x 1) + Real.cos (x 0 - x 1)) +
        δ' * Real.sin (x 0 + x 1) := rfl

/-- Remark 3: $\psi_1(\cdot, 0)$ possesses rotational spatial symmetry `rot2D`. -/
theorem kolmogorovInitCond1_rot2D (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond1 (rot2D x) = kolmogorovInitCond1 x := by
  simp only [kolmogorovInitCond1_apply, rot2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : (2 * Real.pi - x 0) + (2 * Real.pi - x 1) =
      -(x 0 + x 1) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
  have hdiff : (2 * Real.pi - x 0) - (2 * Real.pi - x 1) = -(x 0 - x 1) := by ring
  rw [hsum, hdiff, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_neg]

/-- Remark 3: $\psi_1(\cdot, 0)$ possesses translational spatial symmetry `trans2D`. -/
theorem kolmogorovInitCond1_trans2D (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond1 (trans2D x) = kolmogorovInitCond1 x := by
  simp only [kolmogorovInitCond1_apply, trans2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : (x 0 + Real.pi) + (x 1 + Real.pi) = (x 0 + x 1) + 2 * Real.pi := by ring
  have hdiff : (x 0 + Real.pi) - (x 1 + Real.pi) = x 0 - x 1 := by ring
  rw [hsum, hdiff, Real.cos_add_two_pi]

/-- Remark 3: $\psi_2(\cdot, 0)$ preserves translational spatial symmetry `trans2D` for every
perturbation amplitude $\delta' \in \mathbb{R}$. -/
theorem kolmogorovInitCond2_trans2D (δ' : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovInitCond2 δ' (trans2D x) = kolmogorovInitCond2 δ' x := by
  have h1 := kolmogorovInitCond1_trans2D x
  simp only [kolmogorovInitCond1_apply, kolmogorovInitCond2_apply, trans2D_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
  have hsum : (x 0 + Real.pi) + (x 1 + Real.pi) = (x 0 + x 1) + 2 * Real.pi := by ring
  rw [h1, hsum, Real.sin_add_two_pi]

/-- Remark 3: for every $\delta' \neq 0$, the perturbation $\delta' \sin(x + y)$ breaks
rotational spatial symmetry `rot2D` for $\psi_2(\cdot, 0)$. -/
theorem not_kolmogorovInitCond2_rot2D {δ' : ℝ} (hδ' : δ' ≠ 0) :
    ¬ (∀ x, kolmogorovInitCond2 δ' (rot2D x) = kolmogorovInitCond2 δ' x) := by
  intro hall
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 4, Real.pi / 4]
  have h1 := kolmogorovInitCond1_rot2D x₀
  have h2 := hall x₀
  simp only [kolmogorovInitCond1_apply, kolmogorovInitCond2_apply] at h1 h2
  have hx₀0 : x₀ 0 = Real.pi / 4 := rfl
  have hx₀1 : x₀ 1 = Real.pi / 4 := rfl
  have hrot0 : rot2D x₀ 0 = 2 * Real.pi - Real.pi / 4 := rfl
  have hrot1 : rot2D x₀ 1 = 2 * Real.pi - Real.pi / 4 := rfl
  have hsin_x : Real.sin (x₀ 0 + x₀ 1) = 1 := by
    rw [hx₀0, hx₀1]
    have : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  have hsin_rot : Real.sin (rot2D x₀ 0 + rot2D x₀ 1) = -1 := by
    rw [hrot0, hrot1]
    have harg : (2 * Real.pi - Real.pi / 4) + (2 * Real.pi - Real.pi / 4) =
        -(Real.pi / 2) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  rw [hsin_rot, hsin_x] at h2
  have : δ' * -1 = δ' * 1 := by linarith
  exact hδ' (by linarith)

/-- Exact steady laminar solution
$\psi_{\mathrm{lam}}(x, y, t) = \frac{Re}{n_K^3} \cos(n_K y)$
of the 2D Kolmogorov flow for $Re \neq 0$ and even $n_K \neq 0$. -/
@[expose] noncomputable def laminarKolmogorov2D (Re : ℝ) (n_K : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : ℝ :=
  (Re / (n_K : ℝ) ^ 3) * Real.cos ((n_K : ℝ) * x 1)

/-- Evaluation formula for `laminarKolmogorov2D`. -/
@[simp, grind =]
lemma laminarKolmogorov2D_apply (Re : ℝ) (n_K : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    laminarKolmogorov2D Re n_K x t = (Re / (n_K : ℝ) ^ 3) * Real.cos ((n_K : ℝ) * x 1) := rfl

/-- Unfolding formula for `laminarKolmogorov2D`. -/
lemma laminarKolmogorov2D_def (Re : ℝ) (n_K : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    laminarKolmogorov2D Re n_K x t = (Re / (n_K : ℝ) ^ 3) * Real.cos ((n_K : ℝ) * x 1) := rfl

private lemma partialCoord_zero_cos_y (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialCoord 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) x :=
    ((Real.differentiable_cos.comp
      ((differentiable_const k).mul
        ((contDiff_coord_eucl2 1).differentiable (by simp)))).const_mul c) x
  rw [partialCoord_eq_deriv_add_single hdiff 0]
  have hconst : (fun _ : ℝ ↦ c * Real.cos (k * x 1)) =
      fun s : ℝ ↦ c * Real.cos (k * (x + s • (single 0 1 : EuclideanSpace ℝ (Fin 2))) 1) :=
    funext fun s ↦ by
      have h1 : (x + s • (single 0 1 : EuclideanSpace ℝ (Fin 2))) 1 = x 1 := by simp
      rw [h1]
  rw [← hconst, deriv_const]

private lemma partialCoord_one_cos_y (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialCoord 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) x =
      (- c * k) * Real.sin (k * x 1) := by
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) x :=
    ((Real.differentiable_cos.comp
      ((differentiable_const k).mul
        ((contDiff_coord_eucl2 1).differentiable (by simp)))).const_mul c) x
  rw [partialCoord_eq_deriv_add_single hdiff 1]
  have hline :
      (fun s : ℝ ↦ c * Real.cos (k * (x + s • (single 1 1 : EuclideanSpace ℝ (Fin 2))) 1)) =
      fun s : ℝ ↦ c * Real.cos (k * x 1 + k * s) := funext fun s ↦ by
    have h1 : (x + s • (single 1 1 : EuclideanSpace ℝ (Fin 2))) 1 = x 1 + s := by simp
    rw [h1, mul_add]
  rw [hline]
  have hlin : HasDerivAt (fun s : ℝ ↦ k * x 1 + k * s) k 0 := by
    have h0 := (hasDerivAt_id (0 : ℝ)).const_mul k
    simpa only [mul_one, id_eq] using h0.const_add (k * x 1)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (k * x 1 + k * s))
      (- Real.sin (k * x 1) * k) 0 := by
    simpa only [mul_zero, add_zero] using hlin.cos
  rw [(hcos.const_mul c).deriv]
  ring

private lemma partialCoord_one_sin_y (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialCoord 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (k * y 1)) x =
      c * k * Real.cos (k * x 1) := by
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (k * y 1)) x :=
    ((Real.differentiable_sin.comp
      ((differentiable_const k).mul
        ((contDiff_coord_eucl2 1).differentiable (by simp)))).const_mul c) x
  rw [partialCoord_eq_deriv_add_single hdiff 1]
  have hline :
      (fun s : ℝ ↦ c * Real.sin (k * (x + s • (single 1 1 : EuclideanSpace ℝ (Fin 2))) 1)) =
      fun s : ℝ ↦ c * Real.sin (k * x 1 + k * s) := funext fun s ↦ by
    have h1 : (x + s • (single 1 1 : EuclideanSpace ℝ (Fin 2))) 1 = x 1 + s := by simp
    rw [h1, mul_add]
  rw [hline]
  have hlin : HasDerivAt (fun s : ℝ ↦ k * x 1 + k * s) k 0 := by
    have h0 := (hasDerivAt_id (0 : ℝ)).const_mul k
    simpa only [mul_one, id_eq] using h0.const_add (k * x 1)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (k * x 1 + k * s))
      (Real.cos (k * x 1) * k) 0 := by
    simpa only [mul_zero, add_zero] using hlin.sin
  rw [(hsin.const_mul c).deriv]
  ring

private lemma laplacian_cos_y (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) x =
      (- c * k ^ 2) * Real.cos (k * x 1) := by
  have hsmooth : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_eucl2 1)))
  rw [laplacian_vec2_eq ((hsmooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x),
    partialCoord2_apply, partialCoord2_apply]
  have h0 : partialCoord 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) =
      fun _ ↦ 0 := funext (partialCoord_zero_cos_y c k)
  have h1 : partialCoord 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (k * y 1)) =
      fun y ↦ (- c * k) * Real.sin (k * y 1) := funext (partialCoord_one_cos_y c k)
  rw [h0, h1, partialCoord_apply, fderiv_const_apply]
  simp only [zero_apply, zero_add]
  rw [partialCoord_one_sin_y]
  ring

/-- **Non-vacuity witness**: for every $Re \neq 0$ and every even integer $n_K \neq 0$, the
steady laminar flow `laminarKolmogorov2D Re n_K` jointly satisfies every hypothesis of
`kolmogorov2D_spatial_symmetry_invariance` for both `rot2D` and `trans2D`. -/
theorem laminarKolmogorov2D_satisfies_hypotheses {Re : ℝ} (hRe : Re ≠ 0)
    {n_K : ℤ} (hn_K : Even n_K) (hn_ne : n_K ≠ 0) :
    IsKolmogorovFlow2D Re n_K (laminarKolmogorov2D Re n_K) ∧
    (∀ T, IsKolmogorovSymmetry2D T →
      ∀ x, laminarKolmogorov2D Re n_K (T x) 0 = laminarKolmogorov2D Re n_K x 0) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), |t - t₀| < ρ →
        HasSum (fun m : ℕ ↦
          (t - t₀) ^ m * taylorCoeff m (laminarKolmogorov2D Re n_K x) t₀)
          (laminarKolmogorov2D Re n_K x t)) := by
  let c : ℝ := Re / (n_K : ℝ) ^ 3
  let k : ℝ := (n_K : ℝ)
  have hk_ne : k ≠ 0 := Int.cast_ne_zero.mpr hn_ne
  have hsmooth : ContDiff ℝ ∞ (Function.uncurry (laminarKolmogorov2D Re n_K)) := by
    have heq : Function.uncurry (laminarKolmogorov2D Re n_K) =
        fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c * Real.cos (k * p.1 1) := rfl
    rw [heq]
    exact contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul ((contDiff_coord_eucl2 1).comp contDiff_fst)))
  have hper : IsPeriodic2D (laminarKolmogorov2D Re n_K) := by
    intro i x _t
    simp only [laminarKolmogorov2D_apply]
    fin_cases i
    · simp
    · have hcoord : (x + (2 * Real.pi) • (single 1 1 : EuclideanSpace ℝ (Fin 2))) 1 =
          x 1 + 2 * Real.pi := by simp
      have harg : (n_K : ℝ) * (x 1 + 2 * Real.pi) =
          (n_K : ℝ) * x 1 + (n_K : ℝ) * (2 * Real.pi) := by ring
      change Re / (n_K : ℝ) ^ 3 *
          Real.cos ((n_K : ℝ) * (x + (2 * Real.pi) • (single 1 1 : EuclideanSpace ℝ (Fin 2))) 1) =
        Re / (n_K : ℝ) ^ 3 * Real.cos ((n_K : ℝ) * x 1)
      rw [hcoord, harg, Real.cos_add_int_mul_two_pi]
  have hpde : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      deriv (fun s ↦ Δ (fun y ↦ laminarKolmogorov2D Re n_K y s) x) t +
        partialCoord 0 (fun y ↦ laminarKolmogorov2D Re n_K y t) x *
          partialCoord 1 (Δ (fun y ↦ laminarKolmogorov2D Re n_K y t)) x -
        partialCoord 1 (fun y ↦ laminarKolmogorov2D Re n_K y t) x *
          partialCoord 0 (Δ (fun y ↦ laminarKolmogorov2D Re n_K y t)) x -
        Re⁻¹ * biharmonic (fun y ↦ laminarKolmogorov2D Re n_K y t) x +
        (n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1) = 0 := by
    intro x t
    have hlap_fun : ∀ s : ℝ, Δ (fun y ↦ laminarKolmogorov2D Re n_K y s) =
        fun y ↦ (- c * k ^ 2) * Real.cos (k * y 1) := fun s ↦ funext fun y ↦
      laplacian_cos_y c k y
    have hdt : deriv (fun s ↦ Δ (fun y ↦ laminarKolmogorov2D Re n_K y s) x) t = 0 := by
      have hconst : (fun s : ℝ ↦ Δ (fun y ↦ laminarKolmogorov2D Re n_K y s) x) =
          fun _ ↦ (- c * k ^ 2) * Real.cos (k * x 1) := funext fun s ↦ by
        rw [hlap_fun s]
      rw [hconst, deriv_const]
    have hpx : partialCoord 0 (fun y ↦ laminarKolmogorov2D Re n_K y t) x = 0 :=
      partialCoord_zero_cos_y c k x
    have hlpx : partialCoord 0 (Δ (fun y ↦ laminarKolmogorov2D Re n_K y t)) x = 0 := by
      rw [hlap_fun t]
      exact partialCoord_zero_cos_y (- c * k ^ 2) k x
    have hbih : biharmonic (fun y ↦ laminarKolmogorov2D Re n_K y t) x =
        (- (- c * k ^ 2) * k ^ 2) * Real.cos (k * x 1) := by
      rw [biharmonic_apply, hlap_fun t]
      exact laplacian_cos_y (- c * k ^ 2) k x
    rw [hdt, hpx, hlpx, hbih]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
    dsimp [c, k]
    have hk3 : ((n_K : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 hk_ne
    have hsimp : - (Re⁻¹ * ((- (-(Re / (n_K : ℝ) ^ 3) * (n_K : ℝ) ^ 2) * (n_K : ℝ) ^ 2) *
          Real.cos ((n_K : ℝ) * x 1))) + (n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1) =
        (- (Re⁻¹ * Re) + 1) * ((n_K : ℝ) * Real.cos ((n_K : ℝ) * x 1)) := by
      field_simp
    rw [hsimp, inv_mul_cancel₀ hRe]
    norm_num
  refine ⟨⟨hRe, hsmooth, hper, hpde⟩, ?_, ?_⟩
  · intro T hT x
    simp only [laminarKolmogorov2D_apply]
    rw [cos_even_mul_symm2D hn_K hT x]
  · intro t₀ _ht₀
    refine ⟨1, zero_lt_one, fun x t _ht ↦ ?_⟩
    have hsingle : (fun m : ℕ ↦
        (t - t₀) ^ m * taylorCoeff m (laminarKolmogorov2D Re n_K x) t₀) =
        Pi.single 0 (laminarKolmogorov2D Re n_K x t) := funext fun m ↦ by
      rcases m with _ | k
      · simp [laminarKolmogorov2D_apply]
      · have hconst : laminarKolmogorov2D Re n_K x =
            fun _ : ℝ ↦ (Re / (n_K : ℝ) ^ 3) * Real.cos ((n_K : ℝ) * x 1) := rfl
        rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), hconst,
          taylorCoeff_const_of_pos (Nat.succ_pos k), mul_zero]
    rw [hsingle]
    exact hasSum_single 0 fun m hm ↦ Pi.single_eq_of_ne hm _

/-- **Conjecture A** (Section 3, Remark 3, `arXiv:2603.04447v1`):
In the turbulent regime, the 2D periodic Kolmogorov flow with even forcing wavenumber $n_K$ admits
distinct smooth global solutions $\psi_1$ and $\psi_2$ for $t > 0$ from arbitrarily close smooth
initial conditions with $|\psi_1(x, 0) - \psi_2(x, 0)| \le \delta$ for every $\delta > 0$, where
$\psi_1(\cdot, 0)$ possesses the spatial symmetry of rotation and/or translation. -/
def KolmogorovFlowNonuniquenessConjectureA : Prop :=
  ∃ (Re : ℝ) (n_K : ℤ),
    0 < Re ∧
    Even n_K ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
        IsKolmogorovFlow2D Re n_K ψ₁ ∧
        IsKolmogorovFlow2D Re n_K ψ₂ ∧
        (∃ T, IsKolmogorovSymmetry2D T ∧ ∀ x, ψ₁ (T x) 0 = ψ₁ x 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), |ψ₁ x 0 - ψ₂ x 0| ≤ δ) ∧
        (∃ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 < t ∧ ψ₁ x t ≠ ψ₂ x t)

/-- Unfolding formula for `KolmogorovFlowNonuniquenessConjectureA`. -/
lemma kolmogorovFlowNonuniquenessConjectureA_def :
    KolmogorovFlowNonuniquenessConjectureA ↔
      ∃ (Re : ℝ) (n_K : ℤ),
        0 < Re ∧
        Even n_K ∧
        ∀ δ : ℝ, 0 < δ →
          ∃ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
            IsKolmogorovFlow2D Re n_K ψ₁ ∧
            IsKolmogorovFlow2D Re n_K ψ₂ ∧
            (∃ T, IsKolmogorovSymmetry2D T ∧ ∀ x, ψ₁ (T x) 0 = ψ₁ x 0) ∧
            (∀ x : EuclideanSpace ℝ (Fin 2), |ψ₁ x 0 - ψ₂ x 0| ≤ δ) ∧
            (∃ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 < t ∧ ψ₁ x t ≠ ψ₂ x t) :=
  Iff.rfl

/-- **Conjecture B** (Section 3, Remark 3, `arXiv:2603.04447v1`):
In the turbulent regime, the 3D periodic incompressible Navier–Stokes equations admit distinct
smooth global solutions $(\mathbf{u}_1, p_1)$ and $(\mathbf{u}_2, p_2)$ on
$[0, \infty) \times \mathbb{R}^3$ from arbitrarily close initial velocity fields
$\|\mathbf{u}_1(0, \mathbf{r}) - \mathbf{u}_2(0, \mathbf{r})\| \le \delta$ for every
$\delta > 0$. -/
def NavierStokesNonuniquenessConjectureB : Prop :=
  ∃ (ν : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    0 < ν ∧
    ContDiff ℝ ∞ f ∧
    (∀ (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      f (t, x + (2 * Real.pi) • single i 1) = f (t, x)) ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ (u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ),
        ContDiff ℝ ∞ u₁ ∧ ContDiff ℝ ∞ u₂ ∧
        ContDiff ℝ ∞ p₁ ∧ ContDiff ℝ ∞ p₂ ∧
        (∀ (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          u₁ (t, x + (2 * Real.pi) • single i 1) = u₁ (t, x) ∧
          u₂ (t, x + (2 * Real.pi) • single i 1) = u₂ (t, x)) ∧
        TauCeti.PDE.IsClassicalNavierStokesOn ν f (Set.Ici 0) Set.univ u₁ p₁ ∧
        TauCeti.PDE.IsClassicalNavierStokesOn ν f (Set.Ici 0) Set.univ u₂ p₂ ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), ‖u₁ (0, x) - u₂ (0, x)‖ ≤ δ) ∧
        (∃ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 0 < t ∧ u₁ (t, x) ≠ u₂ (t, x))

/-- Unfolding formula for `NavierStokesNonuniquenessConjectureB`. -/
lemma navierStokesNonuniquenessConjectureB_def :
    NavierStokesNonuniquenessConjectureB ↔
      ∃ (ν : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        0 < ν ∧
        ContDiff ℝ ∞ f ∧
        (∀ (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          f (t, x + (2 * Real.pi) • single i 1) = f (t, x)) ∧
        ∀ δ : ℝ, 0 < δ →
          ∃ (u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
            (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ),
            ContDiff ℝ ∞ u₁ ∧ ContDiff ℝ ∞ u₂ ∧
            ContDiff ℝ ∞ p₁ ∧ ContDiff ℝ ∞ p₂ ∧
            (∀ (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
              u₁ (t, x + (2 * Real.pi) • single i 1) = u₁ (t, x) ∧
              u₂ (t, x + (2 * Real.pi) • single i 1) = u₂ (t, x)) ∧
            TauCeti.PDE.IsClassicalNavierStokesOn ν f (Set.Ici 0) Set.univ u₁ p₁ ∧
            TauCeti.PDE.IsClassicalNavierStokesOn ν f (Set.Ici 0) Set.univ u₂ p₂ ∧
            (∀ x : EuclideanSpace ℝ (Fin 3), ‖u₁ (0, x) - u₂ (0, x)‖ ≤ δ) ∧
            (∃ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 0 < t ∧ u₁ (t, x) ≠ u₂ (t, x)) :=
  Iff.rfl

end RemarksAndConjectures

end Papers.arxiv_2603_04447
