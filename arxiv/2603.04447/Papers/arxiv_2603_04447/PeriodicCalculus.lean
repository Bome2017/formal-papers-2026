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

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spatial Differential Operators and Scaled Temporal Taylor Calculus

This module establishes the coordinate differential calculus and temporal Taylor series machinery
used in `arXiv:2603.04447v1`:

1. First and second coordinate partial derivatives $\partial_i f$, $\partial_i \partial_j f$, and
   explicit coordinate expansions of `Laplacian.laplacian` ($\Delta$), `TauCeti.PDE.pointwiseDiv`
   ($\nabla \cdot$), and `TauCeti.PDE.directionalConvection` ($(u \cdot \nabla) v$) on
   `EuclideanSpace ℝ (Fin d)`.
2. Scaled temporal Taylor coefficients $f^{(m)}(t) = \frac{1}{m!} \partial_t^m f(t)$, their
   bilinear Leibniz convolution formula, commutation with spatial derivatives and $\Delta$, and
   connectedness-based continuation on $[0, \infty)$ from local Taylor series convergence.

## Main declarations

* `partialCoord`, `partialCoord2`: first and second coordinate partial derivatives on
  `EuclideanSpace ℝ (Fin d)`.
* `laplacian_eq_sum_partialCoord2`, `laplacian_vec2_eq`, `laplacian_vec3_eq`: coordinate formulas
  for $\Delta$ on `EuclideanSpace ℝ (Fin d)`.
* `pointwiseDiv_eq_sum_partialCoord`, `directionalConvection_apply_eq_sum_partialCoord`:
  coordinate formulas for $\nabla \cdot u$ and $(u \cdot \nabla) v$.
* `taylorCoeff`, `taylorCoeff_bilinear`, `taylorCoeff_mul`, `taylorCoeff_fderiv_apply`,
  `taylorCoeff_partialCoord`, `taylorCoeff_partialCoord2`, `taylorCoeff_laplacian`: scaled
  temporal Taylor coefficients and Leibniz/commutation laws.
* `eq_of_hasSum_taylorCoeff_eq`, `forall_nonneg_of_isClosed_of_local_right`: Taylor uniqueness and
  global continuation on $[0, \infty)$.

## Source correspondence

* `symmetry-NS-8.tex` (`arXiv:2603.04447v1`):
  - Scaled Taylor coefficients $\psi^{(m)}$, $\mathbf{u}^{(m)}$, $p^{(m)}$: Equations (5)–(6) and
    `\label{def:u[m]:p[m]}`.
  - Leibniz time-derivative hierarchy: Equations `\label{eqn:psi:m:A}`, and
    `\label{eq:p:m}`.
  - Global continuation from local convergence radius $\rho(t_0) > 0$: Theorem of spatial
    symmetry invariance (Section 2) and Theorem of Spatial Symmetry Invariance of 3D NS
    equations (Appendix).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04447

open EuclideanSpace InnerProductSpace Set
open scoped ContDiff Laplacian Topology

/-! ### 1. Coordinate partial derivatives and differential operators on `EuclideanSpace` -/

section CoordinateCalculus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First coordinate partial derivative $\partial_i f(x) = D f(x)(e_i)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def partialCoord (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (single i 1)

/-- Evaluation formula for `partialCoord`. -/
@[simp, grind =]
lemma partialCoord_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord i f x = fderiv ℝ f x (single i 1) := rfl

/-- Unfolding formula for `partialCoord`. -/
lemma partialCoord_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord i f x = fderiv ℝ f x (single i 1) := rfl

/-- Second coordinate partial derivative $\partial_i \partial_j f(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def partialCoord2 (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  partialCoord i (partialCoord j f) x

/-- Evaluation formula for `partialCoord2`. -/
@[simp, grind =]
lemma partialCoord2_apply (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord2 i j f x = partialCoord i (partialCoord j f) x := rfl

/-- Unfolding formula for `partialCoord2`. -/
lemma partialCoord2_def (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord2 i j f x = partialCoord i (partialCoord j f) x := rfl

/-- Symmetry of mixed second coordinate partial derivatives for $C^2$ functions. -/
theorem partialCoord2_comm {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialCoord2 i j f x = partialCoord2 j i f x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change (fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x) (single i 1) =
    (fderiv ℝ (fun y ↦ fderiv ℝ f y (single i 1)) x) (single j 1)
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp) (single i 1) (single j 1)

/-- Coordinate expansion of the Laplacian $\Delta f(x) = \sum_{i} \partial_i^2 f(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem laplacian_eq_sum_partialCoord2 {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i : Fin d, partialCoord2 i i f x := by
  let b := basisFun (Fin d) ℝ
  have hb : ∀ i : Fin d, b i = single i (1 : ℝ) := fun i ↦ by simp [b]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb]
  rfl

/-- Explicit 2D coordinate formula $\Delta f(x) = \partial_0^2 f(x) + \partial_1^2 f(x)$. -/
theorem laplacian_vec2_eq {f : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = partialCoord2 0 0 f x + partialCoord2 1 1 f x := by
  rw [laplacian_eq_sum_partialCoord2 hf, Fin.sum_univ_two]

/-- Explicit 3D coordinate formula
$\Delta f(x) = \partial_0^2 f(x) + \partial_1^2 f(x) + \partial_2^2 f(x)$. -/
theorem laplacian_vec3_eq {f : EuclideanSpace ℝ (Fin 3) → F} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = partialCoord2 0 0 f x + partialCoord2 1 1 f x + partialCoord2 2 2 f x := by
  rw [laplacian_eq_sum_partialCoord2 hf, Fin.sum_univ_three]

/-- Coordinate extraction for Fréchet derivatives into `EuclideanSpace ℝ (Fin d)`. -/
theorem fderiv_coord_apply {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ u y i) x v = (fderiv ℝ u x v) i := by
  have hcomp : (fun y ↦ u y i) = (proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ u := rfl
  rw [hcomp, fderiv_comp x (proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt hu,
    (proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).fderiv]
  rfl

/-- Coordinate expansion of pointwise divergence $\nabla \cdot u(x) = \sum_i \partial_i u_i(x)$. -/
theorem pointwiseDiv_eq_sum_partialCoord
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv u x = ∑ i : Fin d, partialCoord i (fun y ↦ u y i) x := by
  rw [TauCeti.PDE.pointwiseDiv_apply]
  let b := basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : b.toBasis i = single i (1 : ℝ) := by simp [b]
  rw [hb]
  simp [b, partialCoord_apply, fderiv_coord_apply hu i (single i 1)]

/-- Coordinate expansion of directional convection
$((u \cdot \nabla) v)(x)_j = \sum_i u_i(x) \partial_i v_j(x)$. -/
theorem directionalConvection_apply_eq_sum_partialCoord
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) (j : Fin d) :
    TauCeti.PDE.directionalConvection u v x j =
      ∑ i : Fin d, u x i * partialCoord i (fun y ↦ v y j) x := by
  rw [TauCeti.PDE.directionalConvection_apply, ← fderiv_coord_apply hv]
  have hx : u x = ∑ i : Fin d, u x i • single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialCoord_apply]

/-- Directional derivative along coordinate $i$ equals `deriv` along $s \mapsto x + s e_i$. -/
theorem partialCoord_eq_deriv_add_single {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialCoord i f x = deriv (fun s : ℝ ↦ f (x + s • single i 1)) 0 := by
  have hline : HasFDerivAt (fun s : ℝ ↦ x + s • single i 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (single i (1 : ℝ))) (0 : ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (single i (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • single i 1) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ fun s : ℝ ↦ x + s • single i 1)
      (fderiv ℝ f x (single i 1)) (0 : ℝ) := by
    simpa using (hf0.comp (0 : ℝ) hline).hasDerivAt
  exact hcomp.deriv.symm

/-- Second coordinate partial derivative equals second `deriv` along $s \mapsto x + s e_i$. -/
theorem partialCoord2_diag_eq_deriv_deriv {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    partialCoord2 i i f x = deriv (deriv (fun s : ℝ ↦ f (x + s • single i 1))) 0 := by
  have h1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ f (x + r • single i 1)) s =
      partialCoord i f (x + s • single i 1) := fun s ↦ by
    have hshift : (fun r : ℝ ↦ f (x + r • single i 1)) =
        fun r ↦ f ((x + s • single i 1) + (r - s) • single i 1) := by
      ext r
      congr 1
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hshift]
    have hcomp : deriv (fun r : ℝ ↦ f ((x + s • single i 1) + (r - s) • single i 1)) s =
        deriv (fun u : ℝ ↦ f ((x + s • single i 1) + u • single i 1)) (s - s) := by
      simpa using deriv_comp_sub_const
        (f := fun u : ℝ ↦ f ((x + s • single i 1) + u • single i 1)) s s
    rw [hcomp, sub_self,
      ← partialCoord_eq_deriv_add_single (hf.differentiable (by norm_num) _) i]
  have h1_fun : deriv (fun r : ℝ ↦ f (x + r • single i 1)) =
      fun s ↦ partialCoord i f (x + s • single i 1) := funext h1
  rw [h1_fun]
  have hpc : ContDiff ℝ 1 (partialCoord i f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [← partialCoord_eq_deriv_add_single (hpc.differentiable one_ne_zero x) i,
    partialCoord2_apply]

end CoordinateCalculus

/-! ### 2. Scaled temporal Taylor coefficients and continuation on `[0, ∞)` -/

section TaylorAndContinuation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scaled $m$-th temporal Taylor coefficient $f^{(m)}(t) = \frac{1}{m!} \partial_t^m f(t)$. -/
@[expose] noncomputable def taylorCoeff (m : ℕ) (f : ℝ → F) (t : ℝ) : F :=
  ((m.factorial : ℝ)⁻¹) • iteratedDeriv m f t

/-- Evaluation formula for `taylorCoeff`. -/
@[simp, grind =]
lemma taylorCoeff_apply (m : ℕ) (f : ℝ → F) (t : ℝ) :
    taylorCoeff m f t = ((m.factorial : ℝ)⁻¹) • iteratedDeriv m f t := rfl

/-- Unfolding formula for `taylorCoeff`. -/
lemma taylorCoeff_def (m : ℕ) (f : ℝ → F) (t : ℝ) :
    taylorCoeff m f t = ((m.factorial : ℝ)⁻¹) • iteratedDeriv m f t := rfl

/-- The zeroth scaled Taylor coefficient equals the function value $f^{(0)}(t) = f(t)$. -/
theorem taylorCoeff_zero (f : ℝ → F) (t : ℝ) : taylorCoeff 0 f t = f t := by
  simp [taylorCoeff_apply]

/-- The first scaled Taylor coefficient equals the first derivative
$f^{(1)}(t) = \partial_t f(t)$. -/
theorem taylorCoeff_one (f : ℝ → F) (t : ℝ) : taylorCoeff 1 f t = deriv f t := by
  simp [taylorCoeff_apply]

/-- Higher-order scaled Taylor coefficients of a constant function vanish for $m \ge 1$. -/
theorem taylorCoeff_const_of_pos {m : ℕ} (hm : 0 < m) (c : F) (t : ℝ) :
    taylorCoeff m (fun _ : ℝ ↦ c) t = 0 := by
  simp [taylorCoeff_apply, iteratedDeriv_const, Nat.ne_of_gt hm]

/-- Linearity of `taylorCoeff` under addition. -/
theorem taylorCoeff_add {m : ℕ} {f g : ℝ → F} {t : ℝ}
    (hf : ContDiffAt ℝ m f t) (hg : ContDiffAt ℝ m g t) :
    taylorCoeff m (f + g) t = taylorCoeff m f t + taylorCoeff m g t := by
  simp only [taylorCoeff_apply]
  rw [iteratedDeriv_add hf hg, smul_add]

/-- Linearity of `taylorCoeff` under subtraction. -/
theorem taylorCoeff_sub {m : ℕ} {f g : ℝ → F} {t : ℝ}
    (hf : ContDiffAt ℝ m f t) (hg : ContDiffAt ℝ m g t) :
    taylorCoeff m (f - g) t = taylorCoeff m f t - taylorCoeff m g t := by
  simp only [taylorCoeff_apply]
  rw [iteratedDeriv_sub hf hg, smul_sub]

/-- Linearity of `taylorCoeff` under scalar multiplication. -/
theorem taylorCoeff_const_smul (m : ℕ) (c : ℝ) (f : ℝ → F) (t : ℝ) :
    taylorCoeff m (c • f) t = c • taylorCoeff m f t := by
  simp only [taylorCoeff_apply]
  rw [iteratedDeriv_const_smul_field, smul_comm]

/-- Relation $(m + 1) f^{(m+1)}(t) = \frac{1}{m!} \partial_t^m (\partial_t f)(t)$. -/
theorem natSucc_smul_taylorCoeff_succ (m : ℕ) (f : ℝ → F) (t : ℝ) :
    ((m + 1 : ℝ)) • taylorCoeff (m + 1) f t = taylorCoeff m (deriv f) t := by
  simp only [taylorCoeff_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, iteratedDeriv_succ', smul_smul]
  congr 1
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Relation $(m + 1) f^{(m+1)}(t) = \partial_t (f^{(m)})(t)$. -/
theorem natSucc_smul_taylorCoeff_succ_eq_deriv (m : ℕ) (f : ℝ → F) (t : ℝ) :
    ((m + 1 : ℝ)) • taylorCoeff (m + 1) f t = deriv (taylorCoeff m f) t := by
  have hfun : taylorCoeff m f = ((m.factorial : ℝ)⁻¹) • iteratedDeriv m f := funext fun s ↦ rfl
  rw [hfun, deriv_const_smul_field, ← iteratedDeriv_succ]
  simp only [taylorCoeff_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, smul_smul]
  congr 1
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Leibniz rule for scaled Taylor coefficients of scalar products:
$(f \cdot g)^{(n)}(t) = \sum_{i=0}^n f^{(i)}(t) g^{(n-i)}(t)$. -/
theorem taylorCoeff_mul {n : ℕ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    taylorCoeff n (f * g) t =
      ∑ i ∈ Finset.range (n + 1), taylorCoeff i f t * taylorCoeff (n - i) g t := by
  simp only [taylorCoeff_apply, smul_eq_mul]
  rw [iteratedDeriv_mul hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfac_ni : ((n - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hch : (n.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hcoeff : (n.choose i : ℝ) * (n.factorial : ℝ)⁻¹ =
      (i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹ := by
    rw [← hchoose]
    field_simp
  calc (n.factorial : ℝ)⁻¹ *
        ((n.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (n - i) g t)
      = ((n.choose i : ℝ) * (n.factorial : ℝ)⁻¹) *
          (iteratedDeriv i f t * iteratedDeriv (n - i) g t) := by ring
    _ = ((i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹) *
          (iteratedDeriv i f t * iteratedDeriv (n - i) g t) := by rw [hcoeff]
    _ = ((i.factorial : ℝ)⁻¹ * iteratedDeriv i f t) *
          (((n - i).factorial : ℝ)⁻¹ * iteratedDeriv (n - i) g t) := by ring

/-- Leibniz rule for iterated derivatives of a continuous bilinear pairing. -/
theorem iteratedDeriv_bilinear {F₁ F₂ G : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (n : ℕ) {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (t : ℝ) :
    iteratedDeriv n (fun s ↦ B (f s) (g s)) t =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) • B (iteratedDeriv i f t) (iteratedDeriv (n - i) g t) := by
  induction n generalizing f g with
  | zero => simp
  | succ k ih =>
    have hf_k : ContDiff ℝ k f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hg_k : ContDiff ℝ k g := hg.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hdf : ContDiff ℝ k (deriv f) := hf.deriv'
    have hdg : ContDiff ℝ k (deriv g) := hg.deriv'
    have hderiv_B : deriv (fun s ↦ B (f s) (g s)) =
        fun s ↦ B (deriv f s) (g s) + B (f s) (deriv g s) := by
      ext s
      have h1 : HasDerivAt (fun u ↦ B (f u)) (B (deriv f s)) s :=
        B.hasFDerivAt.comp_hasDerivAt s (hf.differentiable (by norm_num) s).hasDerivAt
      have h2 : HasDerivAt g (deriv g s) s := (hg.differentiable (by norm_num) s).hasDerivAt
      exact (h1.clm_apply h2).deriv
    rw [iteratedDeriv_succ', hderiv_B]
    have hB1 : ContDiff ℝ k (fun s ↦ B (deriv f s) (g s)) :=
      B.isBoundedBilinearMap.contDiff.comp (hdf.prodMk hg_k)
    have hB2 : ContDiff ℝ k (fun s ↦ B (f s) (deriv g s)) :=
      B.isBoundedBilinearMap.contDiff.comp (hf_k.prodMk hdg)
    rw [iteratedDeriv_fun_add hB1.contDiffAt hB2.contDiffAt, ih hdf hg_k, ih hf_k hdg]
    simp_rw [← iteratedDeriv_succ']
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul, Nat.choose_zero_right,
      Nat.sub_zero]
    have hgroup :
        (∑ x ∈ Finset.range k,
          (k.choose x : ℝ) • B (iteratedDeriv (x + 1) f t) (iteratedDeriv (k - x) g t)) +
        B (iteratedDeriv (k + 1) f t) (iteratedDeriv 0 g t) +
        ((∑ x ∈ Finset.range k,
          (k.choose (x + 1) : ℝ) •
            B (iteratedDeriv (x + 1) f t) (iteratedDeriv (k - (x + 1) + 1) g t)) +
         B (iteratedDeriv 0 f t) (iteratedDeriv (k + 1) g t)) =
        ((∑ x ∈ Finset.range k,
          (k.choose x : ℝ) • B (iteratedDeriv (x + 1) f t) (iteratedDeriv (k - x) g t)) +
         (∑ x ∈ Finset.range k,
          (k.choose (x + 1) : ℝ) •
            B (iteratedDeriv (x + 1) f t) (iteratedDeriv (k - (x + 1) + 1) g t))) +
        B (iteratedDeriv 0 f t) (iteratedDeriv (k + 1) g t) +
        B (iteratedDeriv (k + 1) f t) (iteratedDeriv 0 g t) := by abel
    rw [hgroup, ← Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul, Nat.choose_zero_right,
      Nat.sub_zero]
    refine congrArg (· + B (iteratedDeriv (k + 1) f t) (iteratedDeriv 0 g t))
      (congrArg (· + B (iteratedDeriv 0 f t) (iteratedDeriv (k + 1) g t)) ?_)
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hsub : k - i = (k - (i + 1)) + 1 := by omega
    have hsub2 : k + 1 - (i + 1) = k - i := by omega
    rw [hsub, hsub2, Nat.choose_succ_succ, Nat.cast_add, add_smul, ← hsub, add_comm]

/-- Leibniz rule for scaled Taylor coefficients of a continuous bilinear pairing:
$(B(f, g))^{(n)}(t) = \sum_{i=0}^n B(f^{(i)}(t), g^{(n-i)}(t))$. -/
theorem taylorCoeff_bilinear {F₁ F₂ G : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (n : ℕ) {f : ℝ → F₁} {g : ℝ → F₂}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (t : ℝ) :
    taylorCoeff n (fun s ↦ B (f s) (g s)) t =
      ∑ i ∈ Finset.range (n + 1), B (taylorCoeff i f t) (taylorCoeff (n - i) g t) := by
  simp only [taylorCoeff_apply]
  rw [iteratedDeriv_bilinear B n hf hg t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfac_ni : ((n - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hch : (n.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]
  congr 1
  rw [← hchoose]
  field_simp

private lemma contDiff_uncurry_iteratedDeriv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → ℝ → G} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ iteratedDeriv k (ψ p.1) p.2) := by
  induction k with
  | zero => exact hψ
  | succ r ih =>
    have hd : (fun p : E × ℝ ↦ iteratedDeriv (r + 1) (ψ p.1) p.2) =
        fun p : E × ℝ ↦
          fderiv ℝ (fun w : E × ℝ ↦ iteratedDeriv r (ψ w.1) w.2) p (0, (1 : ℝ)) := by
      ext p
      rw [iteratedDeriv_succ]
      have hline : HasFDerivAt (fun s : ℝ ↦ (p.1, p.2 + s))
          (ContinuousLinearMap.inr ℝ E ℝ) (0 : ℝ) :=
        (hasFDerivAt_const p.1 (0 : ℝ)).prodMk ((hasFDerivAt_id (0 : ℝ)).const_add p.2)
      have hfd0 : HasFDerivAt (fun w : E × ℝ ↦ iteratedDeriv r (ψ w.1) w.2)
          (fderiv ℝ (fun w : E × ℝ ↦ iteratedDeriv r (ψ w.1) w.2) p) (p.1, p.2 + (0 : ℝ)) := by
        simpa using (ih.differentiable (by simp) p).hasFDerivAt
      have hcomp := (hfd0.comp (0 : ℝ) hline).hasDerivAt
      have hshift : deriv (fun s : ℝ ↦ iteratedDeriv r (ψ p.1) s) p.2 =
          deriv (fun s : ℝ ↦ iteratedDeriv r (ψ p.1) (p.2 + s)) 0 := by
        have := deriv_comp_const_add (f := fun s ↦ iteratedDeriv r (ψ p.1) s) p.2 0
        simpa using this.symm
      rw [hshift]
      have hd1 :
          deriv ((fun w : E × ℝ ↦ iteratedDeriv r (ψ w.1) w.2) ∘ fun s : ℝ ↦ (p.1, p.2 + s)) 0 =
          (fderiv ℝ (fun w : E × ℝ ↦ iteratedDeriv r (ψ w.1) w.2) p) (0, (1 : ℝ)) := by
        simpa [ContinuousLinearMap.inr_apply] using hcomp.deriv
      exact hd1
    rw [hd]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Joint smoothness of `taylorCoeff m (ψ ·) ·` for smooth `ψ : E → ℝ → F`. -/
theorem contDiff_uncurry_taylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {ψ : E → ℝ → F} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ taylorCoeff m (ψ p.1) p.2) := by
  have hfun : (fun p : E × ℝ ↦ taylorCoeff m (ψ p.1) p.2) =
      fun p ↦ ((m.factorial : ℝ)⁻¹) • iteratedDeriv m (ψ p.1) p.2 := funext fun _ ↦ rfl
  rw [hfun]
  exact contDiff_const.smul (contDiff_uncurry_iteratedDeriv hψ m)

/-- Joint smoothness of `partialCoord i (fun y ↦ ψ y ·) ·` for smooth `ψ`. -/
theorem contDiff_uncurry_partialCoord {d : ℕ} (i : Fin d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) ↦
      partialCoord i (fun z ↦ ψ z s) y) := by
  have hd : (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) ↦
      partialCoord i (fun z ↦ ψ z s) y) =
      fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p (single i 1, 0) := by
    ext p
    have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hc := (hψ.differentiable (by simp) p).hasFDerivAt.comp p.1 hinj
    have hcomp := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] F ↦ L (single i 1)) hc.fderiv
    have hsimp : (fderiv ℝ (Function.uncurry ψ ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ (y, p.2)) p.1)
        (single i 1) = (fderiv ℝ (Function.uncurry ψ) p) (single i 1, 0) := by
      simpa [ContinuousLinearMap.inl_apply] using hcomp
    exact hsimp
  rw [hd]
  exact (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Commutation of `taylorCoeff m` with spatial Fréchet differentiation along direction $v$. -/
theorem taylorCoeff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {ψ : E → ℝ → F} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : E) (v : E) (t : ℝ) :
    taylorCoeff m (fun s ↦ fderiv ℝ (fun y ↦ ψ y s) x v) t =
      fderiv ℝ (fun y ↦ taylorCoeff m (ψ y) t) x v := by
  have hcomm : ∀ k : ℕ, iteratedDeriv k (fun s ↦ fderiv ℝ (fun y ↦ ψ y s) x v) t =
      fderiv ℝ (fun y ↦ iteratedDeriv k (ψ y) t) x v := by
    intro k
    induction k generalizing t with
    | zero => simp
    | succ r ih =>
      have ih_fun : iteratedDeriv r (fun s ↦ fderiv ℝ (fun y ↦ ψ y s) x v) =
          fun s ↦ fderiv ℝ (fun y ↦ iteratedDeriv r (ψ y) s) x v := funext ih
      rw [iteratedDeriv_succ, ih_fun]
      have hsmooth_r := contDiff_uncurry_iteratedDeriv hψ r
      have hfd_mix : fderiv ℝ (fun s : ℝ ↦ fderiv ℝ (fun y ↦ iteratedDeriv r (ψ y) s) x v) t 1 =
          fderiv ℝ (fun y ↦ fderiv ℝ (fun s ↦ iteratedDeriv r (ψ y) s) t 1) x v := by
        let G : E × ℝ → F := fun p ↦ iteratedDeriv r (ψ p.1) p.2
        have h1 : ∀ s : ℝ, fderiv ℝ (fun y ↦ iteratedDeriv r (ψ y) s) x v =
            fderiv ℝ G (x, s) (v, (0 : ℝ)) := fun s ↦ by
          have hinj : HasFDerivAt (fun y : E ↦ (y, s))
              (ContinuousLinearMap.inl ℝ E ℝ) x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
          have hc := (hsmooth_r.differentiable (by simp) (x, s)).hasFDerivAt.comp x hinj
          have hcomp := congrArg (fun L : E →L[ℝ] F ↦ L v) hc.fderiv
          have hsimp : (fderiv ℝ (G ∘ fun y : E ↦ (y, s)) x) v =
              (fderiv ℝ G (x, s)) (v, (0 : ℝ)) := by
            simpa [ContinuousLinearMap.inl_apply] using hcomp
          exact hsimp
        have h2 : ∀ y : E, fderiv ℝ (fun s : ℝ ↦ iteratedDeriv r (ψ y) s) t 1 =
            fderiv ℝ G (y, t) ((0 : E), (1 : ℝ)) := fun y ↦ by
          have hinj : HasFDerivAt (fun s : ℝ ↦ (y, s))
              (ContinuousLinearMap.inr ℝ E ℝ) t :=
            (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
          have hc := (hsmooth_r.differentiable (by simp) (y, t)).hasFDerivAt.comp t hinj
          have hcomp := congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) hc.fderiv
          have hsimp : (fderiv ℝ (G ∘ fun s : ℝ ↦ (y, s)) t) 1 =
              (fderiv ℝ G (y, t)) ((0 : E), (1 : ℝ)) := by
            simpa [ContinuousLinearMap.inr_apply] using hcomp
          exact hsimp
        simp_rw [h1, h2]
        have hG' : DifferentiableAt ℝ (fderiv ℝ G) (x, t) :=
          (hsmooth_r.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (x, t)
        have hinj_l : HasFDerivAt (fun s : ℝ ↦ (x, s)) (ContinuousLinearMap.inr ℝ E ℝ) t :=
          (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
        have hinj_r : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
        have hc1 : HasFDerivAt (fun s : ℝ ↦ fderiv ℝ G (x, s))
            ((fderiv ℝ (fderiv ℝ G) (x, t)).comp (ContinuousLinearMap.inr ℝ E ℝ)) t :=
          hG'.hasFDerivAt.comp t hinj_l
        have hc2 : HasFDerivAt (fun y : E ↦ fderiv ℝ G (y, t))
            ((fderiv ℝ (fderiv ℝ G) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
          hG'.hasFDerivAt.comp x hinj_r
        rw [fderiv_clm_apply hc1.differentiableAt (differentiableAt_const _),
          fderiv_clm_apply hc2.differentiableAt (differentiableAt_const _),
          hc1.fderiv, hc2.fderiv]
        simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
        exact hsmooth_r.contDiffAt (x := (x, t)).isSymmSndFDerivAt (by simp)
          ((0 : E), (1 : ℝ)) (v, (0 : ℝ))
      have hd_one : ∀ g : ℝ → F, deriv g t = fderiv ℝ g t 1 := fun g ↦ by
        rw [fderiv_eq_smul_deriv, one_smul]
      rw [hd_one, hfd_mix]
      have hfun_y : (fun y : E ↦ iteratedDeriv (r + 1) (ψ y) t) =
          fun y : E ↦ fderiv ℝ (fun s ↦ iteratedDeriv r (ψ y) s) t 1 := funext fun y ↦ by
        rw [iteratedDeriv_succ, hd_one]
      rw [hfun_y]
  simp only [taylorCoeff_apply]
  rw [hcomm m]
  have hfun_smul : (fun y : E ↦ ((m.factorial : ℝ)⁻¹) • iteratedDeriv m (ψ y) t) =
      ((m.factorial : ℝ)⁻¹) • fun y : E ↦ iteratedDeriv m (ψ y) t := rfl
  rw [hfun_smul, fderiv_const_smul_field]
  rfl

/-- Commutation of `taylorCoeff m` with `partialCoord i` on `EuclideanSpace ℝ (Fin d)`. -/
theorem taylorCoeff_partialCoord {d : ℕ} (m : ℕ) (i : Fin d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    taylorCoeff m (fun s ↦ partialCoord i (fun y ↦ ψ y s) x) t =
      partialCoord i (fun y ↦ taylorCoeff m (ψ y) t) x :=
  taylorCoeff_fderiv_apply m hψ x (single i 1) t

/-- Commutation of `taylorCoeff m` with `partialCoord2 i j` on `EuclideanSpace ℝ (Fin d)`. -/
theorem taylorCoeff_partialCoord2 {d : ℕ} (m : ℕ) (i j : Fin d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    taylorCoeff m (fun s ↦ partialCoord2 i j (fun y ↦ ψ y s) x) t =
      partialCoord2 i j (fun y ↦ taylorCoeff m (ψ y) t) x := by
  have h1 := taylorCoeff_partialCoord m i (contDiff_uncurry_partialCoord j hψ) x t
  have hfun : (fun y ↦ taylorCoeff m (fun s ↦ partialCoord j (fun z ↦ ψ z s) y) t) =
      fun y ↦ partialCoord j (fun z ↦ taylorCoeff m (ψ z) t) y := funext fun y ↦
    taylorCoeff_partialCoord m j hψ y t
  rw [hfun] at h1
  exact h1

/-- Commutation of `taylorCoeff m` with `Laplacian.laplacian` ($\Delta$) on
`EuclideanSpace ℝ (Fin d)`. -/
theorem taylorCoeff_laplacian {d : ℕ} (m : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → F}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    taylorCoeff m (fun s ↦ Δ (fun y ↦ ψ y s) x) t =
      Δ (fun y ↦ taylorCoeff m (ψ y) t) x := by
  have hspace_s : ∀ s : ℝ, ContDiff ℝ ∞ (fun y ↦ ψ y s) := fun s ↦
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have htaylor_smooth : ContDiff ℝ ∞ (fun y ↦ taylorCoeff m (ψ y) t) :=
    (contDiff_uncurry_taylorCoeff m hψ).comp (contDiff_id.prodMk contDiff_const)
  have hpc2_smooth : ∀ i : Fin d, ContDiff ℝ ∞ (fun s ↦ partialCoord2 i i (fun y ↦ ψ y s) x) :=
    fun i ↦ ((contDiff_uncurry_partialCoord i (contDiff_uncurry_partialCoord i hψ)).comp
      (contDiff_const.prodMk contDiff_id))
  have hlap_s : (fun s : ℝ ↦ Δ (fun y ↦ ψ y s) x) =
      fun s ↦ ∑ i : Fin d, partialCoord2 i i (fun y ↦ ψ y s) x := funext fun s ↦
    laplacian_eq_sum_partialCoord2
      (((hspace_s s).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
  rw [hlap_s, taylorCoeff_apply,
    iteratedDeriv_fun_sum fun i _ ↦
      ((hpc2_smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    Finset.smul_sum]
  rw [laplacian_eq_sum_partialCoord2
    ((htaylor_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← taylorCoeff_apply, taylorCoeff_partialCoord2 m i i hψ x t]

/-- Equality of two functions at $t$ from identical scaled Taylor coefficients at $t_0$. -/
theorem eq_of_hasSum_taylorCoeff_eq {f g : ℝ → F} {t₀ t : ℝ}
    (hf : HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m f t₀) (f t))
    (hg : HasSum (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m g t₀) (g t))
    (hcoeff : ∀ m : ℕ, taylorCoeff m f t₀ = taylorCoeff m g t₀) :
    f t = g t := by
  have heq : (fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m f t₀) =
      fun m : ℕ ↦ ((t - t₀) ^ m) • taylorCoeff m g t₀ := funext fun m ↦ by
    rw [hcoeff m]
  rw [heq] at hf
  exact hf.unique hg

/-- Global continuation on $[0, \infty)$: if $P(0)$ holds, $\{t \ge 0 \mid P(t)\}$ is closed, and
every $t_0 \ge 0$ with $P(t_0)$ extends to $[t_0, t_0 + \rho)$ for some $\rho > 0$, then $P(t)$
holds for all $t \ge 0$. -/
theorem forall_nonneg_of_isClosed_of_local_right {P : ℝ → Prop}
    (h0 : P 0)
    (hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ P t})
    (hloc : ∀ t₀ : ℝ, 0 ≤ t₀ → P t₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, t₀ ≤ t → t < t₀ + ρ → P t) :
    ∀ t : ℝ, 0 ≤ t → P t := by
  let S : Set ℝ := {T : ℝ | 0 ≤ T ∧ ∀ t : ℝ, 0 ≤ t → t ≤ T → P t}
  have hS0 : 0 ∈ S := ⟨le_rfl, fun t ht0 ht1 ↦ by
    have : t = 0 := le_antisymm ht1 ht0
    simpa [this] using h0⟩
  intro t ht0
  by_cases hbdd : BddAbove S
  · exfalso
    let T := sSup S
    have hT0 : 0 ≤ T := le_csSup hbdd hS0
    have : (𝓝[S] T).NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
      have hempty : (∅ : Set ℝ) ∈ 𝓝[S] T := by rw [hbot]; exact Filter.mem_bot
      obtain ⟨U, hU_open, hTU, hUS⟩ := mem_nhdsWithin.mp hempty
      rcases Metric.mem_nhds_iff.mp (hU_open.mem_nhds hTU) with ⟨ε, hε, hball⟩
      obtain ⟨s, hsS, hsgt⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ (sub_lt_self T hε)
      have hsle : s ≤ T := le_csSup hbdd hsS
      have hsU : s ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsle)]
        linarith)
      exact Set.notMem_empty s (hUS ⟨hsU, hsS⟩)
    have hT_mem : T ∈ {s : ℝ | 0 ≤ s ∧ P s} := by
      refine hclosed.mem_of_tendsto (b := nhdsWithin T S) nhdsWithin_le_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with s hsS
      exact ⟨hsS.1, hsS.2 s hsS.1 le_rfl⟩
    obtain ⟨ρ, hρ, hstep⟩ := hloc T hT0 hT_mem.2
    have hT_all : ∀ s : ℝ, 0 ≤ s → s ≤ T → P s := by
      intro s hs0 hsT
      by_cases heq : s = T
      · simpa [heq] using hT_mem.2
      · obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ (lt_of_le_of_ne hsT heq)
        exact huS.2 s hs0 (le_of_lt hsu)
    have hmem_ext : T + ρ / 2 ∈ S := by
      refine ⟨by linarith, fun s hs0 hsle ↦ ?_⟩
      by_cases hsT : s ≤ T
      · exact hT_all s hs0 hsT
      · push Not at hsT
        exact hstep s (le_of_lt hsT) (by linarith)
    have hle := le_csSup hbdd hmem_ext
    linarith
  · rw [not_bddAbove_iff] at hbdd
    obtain ⟨T, hTS, hTt⟩ := hbdd t
    exact hTS.2 t ht0 (le_of_lt hTt)

end TaylorAndContinuation

end Papers.arxiv_2603_04447
