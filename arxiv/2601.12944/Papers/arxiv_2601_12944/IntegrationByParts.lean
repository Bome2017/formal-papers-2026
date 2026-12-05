module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.MomentBounds

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Basis Calculus Identities and Global Integration by Parts

Orthonormal-basis expansions for gradients, Laplacians, and the Euclidean Bochner identity,
followed by the global integration-by-parts identities of Proposition 1 from
Section 3 of Lukang Sun, *Concavity of Tsallis Entropy and Tsallis Entropy
Power along Heat Flow* (`arXiv:2601.12944v3`), both for $\delta \in (-1, 1]$ and for general
$\delta > -1$ whenever $u_{2t}^2 \in L^1(E)$:
- $\int_E u_t \Delta u_t\,dx = -\int_E \|\nabla u_t\|^2\,dx$;
- $\int_E \Delta \|\nabla u_t\|^2\,dx = 0$;
- $\int_E \langle \nabla \Delta u_t, \nabla u_t \rangle\,dx = -\int_E (\Delta u_t)^2\,dx$;
- $\int_E \Delta u_t \|\nabla \sqrt{u_t}\|^2\,dx =
  -\int_E \langle \nabla u_t, \nabla \|\nabla \sqrt{u_t}\|^2 \rangle\,dx =
  \int_E u_t \Delta \|\nabla \sqrt{u_t}\|^2\,dx$.

## Main declarations

- `inner_gradient_eq_sum_fderiv`, `norm_gradient_sq_eq_sum_fderiv_sq`,
  `fderiv_norm_gradient_sq_apply`, `iteratedFDeriv_two_norm_gradient_sq_apply`,
  `half_laplacian_norm_gradient_sq_eq`.
- `integrable_transformedDensity_sq_of_two_mul`.
- `integral_transformedDensity_mul_laplacian_of_integrable`,
  `integral_transformedDensity_mul_laplacian`.
- `integral_laplacian_norm_grad_sq_transformedDensity_of_integrable`,
  `integral_laplacian_norm_grad_sq_transformedDensity`.
- `integral_inner_grad_laplacian_grad_transformedDensity_of_integrable`,
  `integral_inner_grad_laplacian_grad_transformedDensity`.
- `integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner_of_integrable`,
  `integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner`.
- Generalized and $\delta \le 1$ variants of the fourth identity second equality
  (`integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_integral_mul_laplacian`).

## Source correspondence

- `mm.tex`, Section 3 & Section 4:
  - Proposition 1: `integral_transformedDensity_mul_laplacian_of_integrable`,
    `integral_laplacian_norm_grad_sq_transformedDensity_of_integrable`,
    `integral_inner_grad_laplacian_grad_transformedDensity_of_integrable`,
    `integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner_of_integrable`, and
    the corresponding `_eq_integral_mul_laplacian_of_integrable` and $\delta \le 1$ specializations.
  - Bochner identity: `half_laplacian_norm_gradient_sq_eq`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Module Real Set TauCeti
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section BasisCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inner product of gradients in the standard orthonormal basis of $E$:
$\langle \nabla f(x), \nabla g(x) \rangle = \sum_i \partial_i f(x) \partial_i g(x)$. -/
theorem inner_gradient_eq_sum_fderiv (f g : E → ℝ) (x : E) :
    ⟪∇ f x, ∇ g x⟫_ℝ =
      ∑ i : Fin (finrank ℝ E),
        fderiv ℝ f x (stdOrthonormalBasis ℝ E i) * fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := by
  set b := stdOrthonormalBasis ℝ E
  rw [← b.sum_inner_mul_inner (∇ f x) (∇ g x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gradient]
  rw [real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]

/-- Squared Euclidean norm of the gradient in the standard orthonormal basis:
$\|\nabla f(x)\|^2 = \sum_i (\partial_i f(x))^2$. -/
theorem norm_gradient_sq_eq_sum_fderiv_sq (f : E → ℝ) (x : E) :
    ‖∇ f x‖ ^ 2 =
      ∑ i : Fin (finrank ℝ E), (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum_fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [FiniteDimensional ℝ E] in
private lemma fderiv_apply_eq_iteratedFDeriv_two {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (x v₁ v₂ : E) :
    fderiv ℝ (fun z : E ↦ fderiv ℝ w z v₂) x v₁ = iteratedFDeriv ℝ 2 w x ![v₁, v₂] := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hd2 (differentiableAt_const v₂), iteratedFDeriv_two_apply]
  simp

omit [FiniteDimensional ℝ E] in
private lemma fderiv_iteratedFDeriv_two_apply_eq_three {w : E → ℝ} (hw : ContDiff ℝ 3 w)
    (x v₁ v₂ v₃ : E) :
    fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₂, v₃]) x v₁ =
      iteratedFDeriv ℝ 3 w x ![v₁, v₂, v₃] := by
  have hd3_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 w) := hw.iteratedFDeriv_right (by norm_num)
  have hd3 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 w) x := hd3_cd.differentiable one_ne_zero x
  change fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, v₃]) ∘
    iteratedFDeriv ℝ 2 w) x v₁ = _
  rw [((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
    ![v₂, v₃]).hasFDerivAt.comp x hd3.hasFDerivAt).fderiv, iteratedFDeriv_succ_apply_left]
  have htail : Fin.tail (![v₁, v₂, v₃] : Fin 3 → E) = ![v₂, v₃] := by
    ext i
    fin_cases i <;> rfl
  have hhead : (![v₁, v₂, v₃] : Fin 3 → E) 0 = v₁ := rfl
  simp [htail, hhead]

omit [FiniteDimensional ℝ E] in
private lemma iteratedFDeriv_three_apply_eq_two_fderiv {w : E → ℝ} (hw : ContDiff ℝ 3 w)
    (x v₁ v₂ v₃ : E) :
    iteratedFDeriv ℝ 3 w x ![v₁, v₂, v₃] =
      iteratedFDeriv ℝ 2 (fun y : E ↦ fderiv ℝ w y v₃) x ![v₁, v₂] := by
  have hf2 : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  rw [iteratedFDeriv_succ_apply_right]
  have hcomp : iteratedFDeriv ℝ 2 (fun y : E ↦ fderiv ℝ w y v₃) x =
      (ContinuousLinearMap.apply ℝ ℝ v₃).compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 (fderiv ℝ w) x) :=
    (ContinuousLinearMap.apply ℝ ℝ v₃).iteratedFDeriv_comp_left hf2.contDiffAt le_rfl
  have hinit : Fin.init (![v₁, v₂, v₃] : Fin 3 → E) = ![v₁, v₂] := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp]
  simp [hinit]

omit [FiniteDimensional ℝ E] in
private lemma iteratedFDeriv_three_swap13 {w : E → ℝ} (hw : ContDiff ℝ 3 w)
    (x v₁ v₂ v₃ : E) :
    iteratedFDeriv ℝ 3 w x ![v₁, v₂, v₃] = iteratedFDeriv ℝ 3 w x ![v₃, v₂, v₁] := by
  have h12 : iteratedFDeriv ℝ 3 w x ![v₁, v₂, v₃] = iteratedFDeriv ℝ 3 w x ![v₁, v₃, v₂] := by
    rw [← fderiv_iteratedFDeriv_two_apply_eq_three hw x v₁ v₂ v₃,
      ← fderiv_iteratedFDeriv_two_apply_eq_three hw x v₁ v₃ v₂]
    have hfun : (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₂, v₃]) =
        fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₃, v₂] :=
      funext fun z ↦ (hw.contDiffAt.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
    rw [hfun]
  have h23 : iteratedFDeriv ℝ 3 w x ![v₁, v₃, v₂] = iteratedFDeriv ℝ 3 w x ![v₃, v₁, v₂] := by
    rw [iteratedFDeriv_three_apply_eq_two_fderiv hw x v₁ v₃ v₂,
      iteratedFDeriv_three_apply_eq_two_fderiv hw x v₃ v₁ v₂]
    have hcd_v2 : ContDiff ℝ 2 (fun y : E ↦ fderiv ℝ w y v₂) :=
      (ContinuousLinearMap.apply ℝ ℝ v₂).contDiff.comp
        (hw.fderiv_right (by norm_num) : ContDiff ℝ 2 _)
    exact (hcd_v2.contDiffAt.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have h34 : iteratedFDeriv ℝ 3 w x ![v₃, v₁, v₂] = iteratedFDeriv ℝ 3 w x ![v₃, v₂, v₁] := by
    rw [← fderiv_iteratedFDeriv_two_apply_eq_three hw x v₃ v₁ v₂,
      ← fderiv_iteratedFDeriv_two_apply_eq_three hw x v₃ v₂ v₁]
    have hfun : (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₁, v₂]) =
        fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₂, v₁] :=
      funext fun z ↦ (hw.contDiffAt.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
    rw [hfun]
  rw [h12, h23, h34]

/-- First-order directional derivative of $z \mapsto \|\nabla w(z)\|^2$ for $C^2$ $w$:
$\partial_v \|\nabla w(x)\|^2 = 2 \sum_j \partial_j w(x) \, \mathrm{D}^2 w(x)[v, e_j]$. -/
theorem fderiv_norm_gradient_sq_apply {w : E → ℝ} (hw : ContDiff ℝ 2 w) (x v : E) :
    fderiv ℝ (fun z : E ↦ ‖∇ w z‖ ^ 2) x v =
      ∑ j : Fin (finrank ℝ E),
        2 * fderiv ℝ w x (stdOrthonormalBasis ℝ E j) *
          iteratedFDeriv ℝ 2 w x ![v, stdOrthonormalBasis ℝ E j] := by
  set b := stdOrthonormalBasis ℝ E
  have heq : (fun z : E ↦ ‖∇ w z‖ ^ 2) =
      fun z : E ↦ ∑ j : Fin (finrank ℝ E), (fderiv ℝ w z (b j)) ^ 2 :=
    funext fun z ↦ norm_gradient_sq_eq_sum_fderiv_sq w z
  have hd2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero
  have hterm_diff : ∀ j : Fin (finrank ℝ E),
      DifferentiableAt ℝ (fun z : E ↦ (fderiv ℝ w z (b j)) ^ 2) x := fun j ↦
    ((hd2 x).clm_apply (differentiableAt_const (b j))).pow 2
  have hsum_fd : HasFDerivAt (fun z : E ↦ ∑ j : Fin (finrank ℝ E), (fderiv ℝ w z (b j)) ^ 2)
      (∑ j : Fin (finrank ℝ E), fderiv ℝ (fun z : E ↦ (fderiv ℝ w z (b j)) ^ 2) x) x :=
    HasFDerivAt.fun_sum fun j _ ↦ (hterm_diff j).hasFDerivAt
  rw [heq, hsum_fd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun z : E ↦ fderiv ℝ w z (b j)) x :=
    (hd2 x).clm_apply (differentiableAt_const (b j))
  rw [fderiv_fun_pow 2 h1, smul_apply, smul_eq_mul,
    fderiv_apply_eq_iteratedFDeriv_two hw x v (b j)]
  ring

/-- Second-order Fréchet derivative of $z \mapsto \|\nabla w(z)\|^2$ for $C^3$ $w$. -/
theorem iteratedFDeriv_two_norm_gradient_sq_apply {w : E → ℝ} (hw : ContDiff ℝ 3 w)
    (x v₁ v₂ : E) :
    iteratedFDeriv ℝ 2 (fun z : E ↦ ‖∇ w z‖ ^ 2) x ![v₁, v₂] =
      ∑ j : Fin (finrank ℝ E),
        2 * (iteratedFDeriv ℝ 2 w x ![v₁, stdOrthonormalBasis ℝ E j] *
            iteratedFDeriv ℝ 2 w x ![v₂, stdOrthonormalBasis ℝ E j] +
          fderiv ℝ w x (stdOrthonormalBasis ℝ E j) *
            iteratedFDeriv ℝ 3 w x ![v₁, v₂, stdOrthonormalBasis ℝ E j]) := by
  set b := stdOrthonormalBasis ℝ E
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero
  have hd3_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 w) := hw.iteratedFDeriv_right (by norm_num)
  have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 w) := hd3_cd.differentiable one_ne_zero
  have hnorm_cd : ContDiff ℝ 2 (fun z : E ↦ ‖∇ w z‖ ^ 2) := by
    have heq : (fun z : E ↦ ‖∇ w z‖ ^ 2) =
        fun z : E ↦ ∑ j : Fin (finrank ℝ E), (fderiv ℝ w z (b j)) ^ 2 :=
      funext fun z ↦ norm_gradient_sq_eq_sum_fderiv_sq w z
    rw [heq]
    refine ContDiff.sum fun j _ ↦ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      (hw.fderiv_right (by norm_num) : ContDiff ℝ 2 _)).pow 2
  have h1 : (fun z : E ↦ fderiv ℝ (fun y : E ↦ ‖∇ w y‖ ^ 2) z v₂) =
      fun z : E ↦ ∑ j : Fin (finrank ℝ E),
        2 * fderiv ℝ w z (b j) * iteratedFDeriv ℝ 2 w z ![v₂, b j] :=
    funext fun z ↦ fderiv_norm_gradient_sq_apply hw2 z v₂
  have hterm_diff : ∀ j : Fin (finrank ℝ E),
      DifferentiableAt ℝ
        (fun z : E ↦ 2 * fderiv ℝ w z (b j) * iteratedFDeriv ℝ 2 w z ![v₂, b j]) x := by
    intro j
    have ha : DifferentiableAt ℝ (fun z : E ↦ 2 * fderiv ℝ w z (b j)) x :=
      ((hd2 x).clm_apply (differentiableAt_const (b j))).const_mul 2
    have hb : DifferentiableAt ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₂, b j]) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, b j]).differentiableAt.comp
        x (hd3 x)
    exact ha.mul hb
  have hstep : iteratedFDeriv ℝ 2 (fun z : E ↦ ‖∇ w z‖ ^ 2) x ![v₁, v₂] =
      fderiv ℝ (fun z : E ↦ fderiv ℝ (fun y : E ↦ ‖∇ w y‖ ^ 2) z v₂) x v₁ :=
    (fderiv_apply_eq_iteratedFDeriv_two hnorm_cd x v₁ v₂).symm
  have hsum_fd : HasFDerivAt
      (fun z : E ↦ ∑ j : Fin (finrank ℝ E),
        2 * fderiv ℝ w z (b j) * iteratedFDeriv ℝ 2 w z ![v₂, b j])
      (∑ j : Fin (finrank ℝ E),
        fderiv ℝ (fun z : E ↦ 2 * fderiv ℝ w z (b j) * iteratedFDeriv ℝ 2 w z ![v₂, b j]) x) x :=
    HasFDerivAt.fun_sum fun j _ ↦ (hterm_diff j).hasFDerivAt
  rw [hstep, h1, hsum_fd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : DifferentiableAt ℝ (fun z : E ↦ 2 * fderiv ℝ w z (b j)) x :=
    ((hd2 x).clm_apply (differentiableAt_const (b j))).const_mul 2
  have hb : DifferentiableAt ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![v₂, b j]) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₂, b j]).differentiableAt.comp
      x (hd3 x)
  rw [fderiv_fun_mul ha hb, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_const_mul ((hd2 x).clm_apply (differentiableAt_const (b j))),
    smul_apply, smul_eq_mul,
    fderiv_apply_eq_iteratedFDeriv_two hw2 x v₁ (b j),
    fderiv_iteratedFDeriv_two_apply_eq_three hw x v₁ v₂ (b j)]
  ring

/-- **Euclidean Bochner formula**: for every $C^3$ function
$w : E \to \mathbb{R}$,
$$\frac{1}{2} \Delta \|\nabla w(x)\|^2 =
  \|\nabla^2 w(x)\|^2 + \langle \nabla \Delta w(x), \nabla w(x) \rangle.$$ -/
theorem half_laplacian_norm_gradient_sq_eq {w : E → ℝ} (hw : ContDiff ℝ 3 w) (x : E) :
    (1 / 2 : ℝ) * Δ (fun z : E ↦ ‖∇ w z‖ ^ 2) x =
      hessianFrobNormSq w x + ⟪∇ (Δ w) x, ∇ w x⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ E
  have hlap_grad : Δ (fun z : E ↦ ‖∇ w z‖ ^ 2) x =
      ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        2 * (iteratedFDeriv ℝ 2 w x ![b i, b j] * iteratedFDeriv ℝ 2 w x ![b i, b j] +
          fderiv ℝ w x (b j) * iteratedFDeriv ℝ 3 w x ![b i, b i, b j]) := by
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact iteratedFDeriv_two_norm_gradient_sq_apply hw x (b i) (b i)
  have hinner : ⟪∇ (Δ w) x, ∇ w x⟫_ℝ =
      ∑ j : Fin (finrank ℝ E), ∑ i : Fin (finrank ℝ E),
        fderiv ℝ w x (b j) * iteratedFDeriv ℝ 3 w x ![b i, b i, b j] := by
    rw [inner_gradient_eq_sum_fderiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlap_fn : Δ w = fun z : E ↦
        ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 w z ![b i, b i] := by
      ext z
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    have hd3_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 w) := hw.iteratedFDeriv_right (by norm_num)
    have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 w) := hd3_cd.differentiable one_ne_zero
    have hdiff_i : ∀ i : Fin (finrank ℝ E),
        DifferentiableAt ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![b i, b i]) x := fun i ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).differentiableAt.comp
        x (hd3 x)
    have hsum_lap : HasFDerivAt
        (fun z : E ↦ ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 w z ![b i, b i])
        (∑ i : Fin (finrank ℝ E),
          fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![b i, b i]) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hdiff_i i).hasFDerivAt
    rw [hlap_fn, hsum_lap.fderiv, sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_iteratedFDeriv_two_apply_eq_three hw x (b j) (b i) (b i),
      iteratedFDeriv_three_swap13 hw x (b j) (b i) (b i), mul_comm]
  rw [hlap_grad, hessianFrobNormSq_def, hinner, Finset.sum_comm]
  simp only [Finset.mul_sum, sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [b]
  have hsym : iteratedFDeriv ℝ 2 w x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j] =
      iteratedFDeriv ℝ 2 w x ![stdOrthonormalBasis ℝ E j, stdOrthonormalBasis ℝ E i] :=
    (hw.contDiffAt.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  rw [hsym]
  ring

end BasisCalculus

section PropositionEleven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma heatKernel_le_two_mul {t : ℝ} (ht : 0 < t) (z : E) :
    heatKernel t z ≤ (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (2 * t) z := by
  rw [heatKernel_apply, heatKernel_apply]
  set d := (finrank ℝ E : ℝ)
  have hpref : (4 * π * t) ^ (-d / 2) =
      (2 : ℝ) ^ (d / 2) * (4 * π * (2 * t)) ^ (-d / 2) := by
    have h4pi : 0 < 4 * π * t := by positivity
    rw [show 4 * π * (2 * t) = 2 * (4 * π * t) by ring,
      Real.mul_rpow (by positivity) h4pi.le, ← mul_assoc, ← Real.rpow_add zero_lt_two]
    have hzero : d / 2 + -d / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  have hexp : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ Real.exp (-‖z‖ ^ 2 / (4 * (2 * t))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : -‖z‖ ^ 2 / (4 * (2 * t)) - (-‖z‖ ^ 2 / (4 * t)) = ‖z‖ ^ 2 / (8 * t) := by
      field_simp [ht.ne']
      ring
    exact sub_nonneg.mp (hdiff ▸ by positivity)
  rw [hpref, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)

private lemma heatFlow_le_two_mul {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) (x : E) :
    heatFlow φ₀ t x ≤ (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * heatFlow φ₀ (2 * t) x := by
  rw [heatFlow_apply, heatFlow_apply, ← integral_const_mul]
  have h2t : 0 < 2 * t := by positivity
  set c : ℝ := (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2)
  set M : ℝ := c * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2)
  have hint2 : Integrable (fun y : E ↦ c * (heatKernel (2 * t) (x - y) * φ₀ y)) volume := by
    refine Integrable.mono' (hφ.integrable.const_mul M) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact (((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφ.integrable.aestronglyMeasurable).const_mul c
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (heatKernel_pos h2t _).le (hφ.nonneg y)))]
      calc c * (heatKernel (2 * t) (x - y) * φ₀ y)
          ≤ c * ((4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (heatKernel_le h2t _) (hφ.nonneg y)) (by positivity)
        _ = M * φ₀ y := by dsimp only [M]; ring
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y))
    hint2 (Eventually.of_forall fun y ↦ ?_)
  calc heatKernel t (x - y) * φ₀ y
      ≤ (c * heatKernel (2 * t) (x - y)) * φ₀ y :=
        mul_le_mul_of_nonneg_right (heatKernel_le_two_mul ht (x - y)) (hφ.nonneg y)
    _ = c * (heatKernel (2 * t) (x - y) * φ₀ y) := by ring

/-- Doubled-time $L^2$ transfer for $u_t = \phi_t^{1/(1+\delta)}$: for $\delta > -1$ and $t > 0$,
if $u_{2t}^2 \in L^1(E)$, then $u_t^2 \in L^1(E)$. -/
theorem integrable_transformedDensity_sq_of_two_mul {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume) :
    Integrable (fun x : E ↦ (transformedDensity δ φ₀ t x) ^ 2) volume := by
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hmeas : AEStronglyMeasurable (fun x : E ↦ (transformedDensity δ φ₀ t x) ^ 2) volume :=
    (hu_cd.continuous.pow 2).aestronglyMeasurable
  set c : ℝ := (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2)
  have hr : 0 < (2 : ℝ) / (1 + δ) := div_pos zero_lt_two (by linarith)
  have h2t : 0 < 2 * t := by positivity
  refine Integrable.mono' (hint.const_mul (c ^ ((2 : ℝ) / (1 + δ)))) hmeas
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hpow_t : (transformedDensity δ φ₀ t x) ^ 2 =
      (heatFlow φ₀ t x) ^ ((2 : ℝ) / (1 + δ)) := by
    rw [transformedDensity_apply, ← Real.rpow_natCast,
      ← Real.rpow_mul (heatFlow_nonneg hφ ht x)]
    congr 1
    norm_num
    ring
  have hpow_2t : (transformedDensity δ φ₀ (2 * t) x) ^ 2 =
      (heatFlow φ₀ (2 * t) x) ^ ((2 : ℝ) / (1 + δ)) := by
    rw [transformedDensity_apply, ← Real.rpow_natCast,
      ← Real.rpow_mul (heatFlow_nonneg hφ h2t x)]
    congr 1
    norm_num
    ring
  rw [hpow_t, hpow_2t]
  calc (heatFlow φ₀ t x) ^ ((2 : ℝ) / (1 + δ))
      ≤ (c * heatFlow φ₀ (2 * t) x) ^ ((2 : ℝ) / (1 + δ)) :=
        Real.rpow_le_rpow (heatFlow_nonneg hφ ht x) (heatFlow_le_two_mul hφ ht x) hr.le
    _ = c ^ ((2 : ℝ) / (1 + δ)) * (heatFlow φ₀ (2 * t) x) ^ ((2 : ℝ) / (1 + δ)) :=
        Real.mul_rpow (by positivity) (heatFlow_nonneg hφ h2t x)

private lemma integrable_transformedDensity_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    Integrable (fun x : E ↦ (transformedDensity δ φ₀ t x) ^ 2) volume := by
  rcases h2t with hδ1 | hint
  · have heq : (fun x : E ↦ (transformedDensity δ φ₀ t x) ^ 2) =
        fun x : E ↦ (heatFlow φ₀ t x) ^ ((2 : ℝ) / (1 + δ)) := by
      ext x
      simp only [transformedDensity_apply, ← Real.rpow_natCast,
        ← Real.rpow_mul (heatFlow_nonneg hφ ht x)]
      congr 1
      norm_num
      ring
    rw [heq]
    have hr : 1 ≤ (2 : ℝ) / (1 + δ) := by
      rw [one_le_div (by linarith)]
      linarith
    exact integrable_heatFlow_rpow hφ ht hr
  · exact integrable_transformedDensity_sq_of_two_mul hφ hδ0 ht hint

private lemma integrable_norm_iteratedFDeriv_transformedDensity_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable
      (fun x : E ↦ ‖iteratedFDeriv ℝ m (transformedDensity δ φ₀ t) x‖ ^ (2 : ℝ)) volume := by
  rcases h2t with hδ1 | hint
  · exact integrable_norm_iteratedFDeriv_transformedDensity_rpow hφ hδ0 ht
      (p := 2) (by linarith) hm1 hm3
  · rcases le_or_gt δ 1 with hδ1 | hδ_gt
    · exact integrable_norm_iteratedFDeriv_transformedDensity_rpow hφ hδ0 ht
        (p := 2) (by linarith) hm1 hm3
    · exact integrable_norm_iteratedFDeriv_transformedDensity_rpow_of_integrable hφ
        (by linarith : 0 < δ) ht (p := 2) (by norm_num) hm1 hm3
        (hint.congr (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))

private lemma integrable_norm_iteratedFDeriv_sqrt_transformedDensity_four {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ (4 : ℝ))
      volume := by
  rcases h2t with hδ1 | hint
  · exact integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow hφ hδ0 ht
      (p := 4) (by linarith) hm1 hm3
  · rcases le_or_gt δ 1 with hδ1 | hδ_gt
    · exact integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow hφ hδ0 ht
        (p := 4) (by linarith) hm1 hm3
    · exact integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow_of_integrable hφ
        (by linarith : -(1 / 2 : ℝ) < δ) ht (p := 4) (by norm_num) hm1 hm3
        (hint.congr (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))

private lemma integrable_partial1_transformedDensity_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦ (fderiv ℝ (transformedDensity δ φ₀ t) x v) ^ 2) volume := by
  set u := transformedDensity δ φ₀ t
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hint := (integrable_norm_iteratedFDeriv_transformedDensity_sq hφ hδ0 h2t ht
    le_rfl (by norm_num)).const_mul (‖v‖ ^ 2)
  refine Integrable.mono' hint
    ((((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [u]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_iteratedFDeriv_one, mul_comm,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hle : |fderiv ℝ (transformedDensity δ φ₀ t) x v| ≤
      ‖fderiv ℝ (transformedDensity δ φ₀ t) x‖ * ‖v‖ :=
    (fderiv ℝ (transformedDensity δ φ₀ t) x).le_opNorm v
  calc (fderiv ℝ (transformedDensity δ φ₀ t) x v) ^ 2
      = |fderiv ℝ (transformedDensity δ φ₀ t) x v| ^ 2 := (sq_abs _).symm
    _ ≤ (‖fderiv ℝ (transformedDensity δ φ₀ t) x‖ * ‖v‖) ^ 2 := by gcongr
    _ = ‖fderiv ℝ (transformedDensity δ φ₀ t) x‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2

private lemma integrable_partial2_transformedDensity_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v₁ v₂ : E) :
    Integrable (fun x : E ↦
      (iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x ![v₁, v₂]) ^ 2) volume := by
  set u := transformedDensity δ φ₀ t
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hint := (integrable_norm_iteratedFDeriv_transformedDensity_sq hφ hδ0 h2t ht
    (m := 2) (by norm_num) (by norm_num)).const_mul ((‖v₁‖ * ‖v₂‖) ^ 2)
  refine Integrable.mono' hint ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hc : Continuous (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![v₁, v₂]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₁, v₂]).continuous.comp
        (hu_cd.continuous_iteratedFDeriv (m := 2)
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    exact (hc.pow 2).aestronglyMeasurable
  · dsimp only [u]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : |iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x ![v₁, v₂]| ≤
        ‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x‖ * (‖v₁‖ * ‖v₂‖) := by
      simpa [Fin.prod_univ_two] using
        (iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x).le_opNorm ![v₁, v₂]
    calc (iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x ![v₁, v₂]) ^ 2
        = |iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x ![v₁, v₂]| ^ 2 := (sq_abs _).symm
      _ ≤ (‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x‖ * (‖v₁‖ * ‖v₂‖)) ^ 2 := by gcongr
      _ = ‖iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x‖ ^ 2 * (‖v₁‖ * ‖v₂‖) ^ 2 :=
          mul_pow _ _ 2

private lemma integrable_partial3_transformedDensity_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v₁ v₂ v₃ : E) :
    Integrable (fun x : E ↦
      (iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x ![v₁, v₂, v₃]) ^ 2) volume := by
  set u := transformedDensity δ φ₀ t
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hint := (integrable_norm_iteratedFDeriv_transformedDensity_sq hφ hδ0 h2t ht
    (by norm_num) le_rfl).const_mul ((‖v₁‖ * (‖v₂‖ * ‖v₃‖)) ^ 2)
  refine Integrable.mono' hint ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hc : Continuous (fun x : E ↦ iteratedFDeriv ℝ 3 u x ![v₁, v₂, v₃]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ ![v₁, v₂, v₃]).continuous.comp
        (hu_cd.continuous_iteratedFDeriv (m := 3)
          (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))
    exact (hc.pow 2).aestronglyMeasurable
  · dsimp only [u]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : |iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x ![v₁, v₂, v₃]| ≤
        ‖iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x‖ * (‖v₁‖ * (‖v₂‖ * ‖v₃‖)) := by
      simpa [Fin.prod_univ_three, mul_assoc] using
        (iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x).le_opNorm ![v₁, v₂, v₃]
    calc (iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x ![v₁, v₂, v₃]) ^ 2
        = |iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x ![v₁, v₂, v₃]| ^ 2 := (sq_abs _).symm
      _ ≤ (‖iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x‖ *
            (‖v₁‖ * (‖v₂‖ * ‖v₃‖))) ^ 2 := by gcongr
      _ = ‖iteratedFDeriv ℝ 3 (transformedDensity δ φ₀ t) x‖ ^ 2 *
            (‖v₁‖ * (‖v₂‖ * ‖v₃‖)) ^ 2 := mul_pow _ _ 2

private lemma integrable_partial1_sqrt_transformedDensity_four {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦
      (fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x v) ^ 4) volume := by
  set w := fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)
  have hw_cd := contDiff_sqrt_transformedDensity hφ δ ht
  have hint := (integrable_norm_iteratedFDeriv_sqrt_transformedDensity_four hφ hδ0 h2t ht
    le_rfl (by norm_num)).const_mul (‖v‖ ^ 4)
  refine Integrable.mono' hint
    ((((hw_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 4).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [w]
  rw [Real.norm_eq_abs,
    abs_of_nonneg (by positivity :
      0 ≤ (fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x v) ^ 4),
    norm_iteratedFDeriv_one, mul_comm,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hle : |fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x v| ≤
      ‖fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ * ‖v‖ :=
    (fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x).le_opNorm v
  calc (fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x v) ^ 4
      = |fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x v| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    _ ≤ (‖fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ * ‖v‖) ^ 4 := by
        gcongr
    _ = ‖fderiv ℝ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 4 * ‖v‖ ^ 4 :=
        mul_pow _ _ 4

private lemma integrable_partial2_sqrt_transformedDensity_four {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v₁ v₂ : E) :
    Integrable (fun x : E ↦
      (iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x ![v₁, v₂]) ^ 4)
      volume := by
  set w := fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)
  have hw_cd := contDiff_sqrt_transformedDensity hφ δ ht
  have hint := (integrable_norm_iteratedFDeriv_sqrt_transformedDensity_four hφ hδ0 h2t ht
    (m := 2) (by norm_num) (by norm_num)).const_mul ((‖v₁‖ * ‖v₂‖) ^ 4)
  refine Integrable.mono' hint ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hc : Continuous (fun x : E ↦ iteratedFDeriv ℝ 2 w x ![v₁, v₂]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v₁, v₂]).continuous.comp
        (hw_cd.continuous_iteratedFDeriv (m := 2)
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    exact (hc.pow 4).aestronglyMeasurable
  · dsimp only [w]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity :
        0 ≤ (iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
          ![v₁, v₂]) ^ 4), mul_comm,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle :
        |iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x ![v₁, v₂]| ≤
        ‖iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ *
          (‖v₁‖ * ‖v₂‖) := by
      simpa [Fin.prod_univ_two] using
        (iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x).le_opNorm
          ![v₁, v₂]
    calc (iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x ![v₁, v₂]) ^ 4
        = |iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
            ![v₁, v₂]| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (‖iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ *
            (‖v₁‖ * ‖v₂‖)) ^ 4 := by gcongr
      _ = ‖iteratedFDeriv ℝ 2 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 4 *
            (‖v₁‖ * ‖v₂‖) ^ 4 := mul_pow _ _ 4

private lemma integrable_partial3_sqrt_transformedDensity_four {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v₁ v₂ v₃ : E) :
    Integrable (fun x : E ↦
      (iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
        ![v₁, v₂, v₃]) ^ 4) volume := by
  set w := fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)
  have hw_cd := contDiff_sqrt_transformedDensity hφ δ ht
  have hint := (integrable_norm_iteratedFDeriv_sqrt_transformedDensity_four hφ hδ0 h2t ht
    (by norm_num) le_rfl).const_mul ((‖v₁‖ * (‖v₂‖ * ‖v₃‖)) ^ 4)
  refine Integrable.mono' hint ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hc : Continuous (fun x : E ↦ iteratedFDeriv ℝ 3 w x ![v₁, v₂, v₃]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ ![v₁, v₂, v₃]).continuous.comp
        (hw_cd.continuous_iteratedFDeriv (m := 3)
          (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))
    exact (hc.pow 4).aestronglyMeasurable
  · dsimp only [w]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity :
        0 ≤ (iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
          ![v₁, v₂, v₃]) ^ 4), mul_comm,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle :
        |iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
          ![v₁, v₂, v₃]| ≤
        ‖iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ *
          (‖v₁‖ * (‖v₂‖ * ‖v₃‖)) := by
      simpa [Fin.prod_univ_three, mul_assoc] using
        (iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x).le_opNorm
          ![v₁, v₂, v₃]
    calc (iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
            ![v₁, v₂, v₃]) ^ 4
        = |iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x
            ![v₁, v₂, v₃]| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (‖iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ *
            (‖v₁‖ * (‖v₂‖ * ‖v₃‖))) ^ 4 := by gcongr
      _ = ‖iteratedFDeriv ℝ 3 (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 4 *
            (‖v₁‖ * (‖v₂‖ * ‖v₃‖)) ^ 4 := mul_pow _ _ 4

private lemma integrable_mul_of_sq_integrable {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume)
    (hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume) :
    Integrable (fun x : E ↦ f x * g x) volume := by
  refine Integrable.mono' ((hf2.add hg2).const_mul (1 / 2 : ℝ)) (hf_meas.mul hg_meas)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma sq_sum_univ_le_card_mul_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) f
  simpa using h

private lemma integral_mul_iteratedFDeriv_two_diag_eq_neg {f w : E → ℝ}
    (hf_diff : Differentiable ℝ f) (hw_cd : ContDiff ℝ 2 w) (v : E)
    (h1 : Integrable (fun x : E ↦ fderiv ℝ f x v * fderiv ℝ w x v) volume)
    (h2 : Integrable (fun x : E ↦ f x * iteratedFDeriv ℝ 2 w x ![v, v]) volume)
    (h3 : Integrable (fun x : E ↦ f x * fderiv ℝ w x v) volume) :
    ∫ x : E, f x * iteratedFDeriv ℝ 2 w x ![v, v] =
      -∫ x : E, fderiv ℝ f x v * fderiv ℝ w x v := by
  have hd1_diff : Differentiable ℝ (fun x : E ↦ fderiv ℝ w x v) :=
    ((hw_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable
      one_ne_zero).clm_apply (differentiable_const v)
  have hrew : (fun x : E ↦ f x * fderiv ℝ (fun z : E ↦ fderiv ℝ w z v) x v) =
      fun x : E ↦ f x * iteratedFDeriv ℝ 2 w x ![v, v] := by
    ext x
    rw [fderiv_apply_eq_iteratedFDeriv_two hw_cd x v v]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    h1 (hrew ▸ h2) h3 (fun x _ ↦ hf_diff x) (fun x _ ↦ hd1_diff x)
  rwa [hrew] at hibp

/-- **Proposition 1 (`\label{prop:11}`, first identity, $L^2$ transfer version)**: for $\delta > -1$
and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E u_t(x) \Delta u_t(x)\,dx = -\int_E \|\nabla u_t(x)\|^2\,dx.$$ -/
theorem integral_transformedDensity_mul_laplacian_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, transformedDensity δ φ₀ t x * Δ (transformedDensity δ φ₀ t) x =
      -∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 := by
  set u := transformedDensity δ φ₀ t
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 := integrable_transformedDensity_sq hφ hδ0 h2t ht
  have hd1_sq := fun i ↦ integrable_partial1_transformedDensity_sq hφ hδ0 h2t ht (b i)
  have hd2_sq := fun i ↦ integrable_partial2_transformedDensity_sq hφ hδ0 h2t ht (b i) (b i)
  have hu_meas : AEStronglyMeasurable u volume := hu_cd.continuous.aestronglyMeasurable
  have hd1_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ u x (b i)) volume := fun i ↦
    ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hd2_meas : ∀ i, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i]) volume := fun i ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
      (hu_cd.continuous_iteratedFDeriv (m := 2)
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable
  have hlhs_eq : (fun x : E ↦ u x * Δ u x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), u x * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    ext x
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b, Finset.mul_sum]
  have hrhs_eq : (fun x : E ↦ ‖∇ u x‖ ^ 2) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), (fderiv ℝ u x (b i)) ^ 2 :=
    funext fun x ↦ norm_gradient_sq_eq_sum_fderiv_sq u x
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum _ fun i _ ↦
      integrable_mul_of_sq_integrable hu_meas (hd2_meas i) hu2 (hd2_sq i),
    integral_finsetSum _ fun i _ ↦ hd1_sq i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_mul_iteratedFDeriv_two_diag_eq_neg
    (hu_cd.differentiable (by simp)) (hu_cd.of_le (by norm_num)) (b i)
    (by simpa [sq] using hd1_sq i)
    (integrable_mul_of_sq_integrable hu_meas (hd2_meas i) hu2 (hd2_sq i))
    (integrable_mul_of_sq_integrable hu_meas (hd1_meas i) hu2 (hd1_sq i))
  simpa only [sq] using hibp

/-- **Proposition 1 (`\label{prop:11}`, first identity)**: for $-1 < \delta \le 1$ and $t > 0$,
$$\int_E u_t(x) \Delta u_t(x)\,dx = -\int_E \|\nabla u_t(x)\|^2\,dx.$$ -/
theorem integral_transformedDensity_mul_laplacian {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, transformedDensity δ φ₀ t x * Δ (transformedDensity δ φ₀ t) x =
      -∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 :=
  integral_transformedDensity_mul_laplacian_of_integrable hφ hδ0 (Or.inl hδ1) ht

/-- **Proposition 1 (`\label{prop:11}`, second identity, $L^2$ transfer version)**:
for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \Delta \left(z \mapsto \|\nabla u_t(z)\|^2\right)(x)\,dx = 0.$$ -/
theorem integral_laplacian_norm_grad_sq_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, Δ (fun z : E ↦ ‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2) x = 0 := by
  set u := transformedDensity δ φ₀ t
  set h : E → ℝ := fun z ↦ ‖∇ u z‖ ^ 2
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu3 : ContDiff ℝ 3 u := hu_cd.of_le (by norm_num)
  have hd1_sq := fun j ↦ integrable_partial1_transformedDensity_sq hφ hδ0 h2t ht (b j)
  have hd2_sq := fun i j ↦ integrable_partial2_transformedDensity_sq hφ hδ0 h2t ht (b i) (b j)
  have hd3_sq := fun i j ↦
    integrable_partial3_transformedDensity_sq hφ hδ0 h2t ht (b i) (b i) (b j)
  have hd1_meas : ∀ j, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ u x (b j)) volume := fun j ↦
    ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hd2_meas : ∀ i j, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b j]) volume := fun i j ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
      (hu_cd.continuous_iteratedFDeriv (m := 2)
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable
  have hd3_meas : ∀ i j, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 3 u x ![b i, b i, b j]) volume := fun i j ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ ![b i, b i, b j]).continuous.comp
      (hu_cd.continuous_iteratedFDeriv (m := 3)
        (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable
  have hh_cd : ContDiff ℝ 3 h := by
    have heq : h = fun z : E ↦ ∑ j : Fin (finrank ℝ E), (fderiv ℝ u z (b j)) ^ 2 :=
      funext fun z ↦ norm_gradient_sq_eq_sum_fderiv_sq u z
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
        (hu_cd.fderiv_right (by simp) : ContDiff ℝ 3 _)).pow 2
  have hd1_h_int : ∀ i, Integrable (fun x : E ↦ fderiv ℝ h x (b i)) volume := by
    intro i
    have heq : (fun x : E ↦ fderiv ℝ h x (b i)) = fun x : E ↦
        ∑ j : Fin (finrank ℝ E), 2 * (fderiv ℝ u x (b j) * iteratedFDeriv ℝ 2 u x ![b i, b j]) := by
      ext x
      rw [fderiv_norm_gradient_sq_apply hu2 x (b i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_mul_of_sq_integrable (hd1_meas j) (hd2_meas i j)
        (hd1_sq j) (hd2_sq i j)).const_mul 2
  have hd2_h_int : ∀ i, Integrable (fun x : E ↦ iteratedFDeriv ℝ 2 h x ![b i, b i]) volume := by
    intro i
    have heq : (fun x : E ↦ iteratedFDeriv ℝ 2 h x ![b i, b i]) = fun x : E ↦
        ∑ j : Fin (finrank ℝ E),
          2 * ((iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2 +
            fderiv ℝ u x (b j) * iteratedFDeriv ℝ 3 u x ![b i, b i, b j]) := by
      ext x
      rw [iteratedFDeriv_two_norm_gradient_sq_apply hu3 x (b i) (b i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((hd2_sq i j).add (integrable_mul_of_sq_integrable (hd1_meas j) (hd3_meas i j)
      (hd1_sq j) (hd3_sq i j))).const_mul 2
  have hlap_eq : (fun x : E ↦ Δ h x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 h x ![b i, b i] := by
    ext x
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b]
  rw [hlap_eq, integral_finsetSum Finset.univ fun i _ ↦ hd2_h_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hg_diff : Differentiable ℝ (fun x : E ↦ fderiv ℝ h x (b i)) :=
    ((hh_cd.fderiv_right (by norm_num) : ContDiff ℝ 2 _).differentiable
      (by norm_num)).clm_apply (differentiable_const (b i))
  have hrew : (fun x : E ↦ (1 : ℝ) * fderiv ℝ (fun z : E ↦ fderiv ℝ h z (b i)) x (b i)) =
      fun x : E ↦ iteratedFDeriv ℝ 2 h x ![b i, b i] := by
    ext x
    rw [one_mul, fderiv_apply_eq_iteratedFDeriv_two (hh_cd.of_le (by norm_num)) x (b i) (b i)]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
    (f := fun _ : E ↦ (1 : ℝ)) (g := fun x : E ↦ fderiv ℝ h x (b i))
    (by simp) (hrew ▸ hd2_h_int i) (by simpa using hd1_h_int i)
    (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hg_diff x)
  rw [hrew] at hibp
  simpa using hibp

/-- **Proposition 1 (`\label{prop:11}`, second identity)**: for $-1 < \delta \le 1$ and $t > 0$,
$$\int_E \Delta \left(z \mapsto \|\nabla u_t(z)\|^2\right)(x)\,dx = 0.$$ -/
theorem integral_laplacian_norm_grad_sq_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, Δ (fun z : E ↦ ‖∇ (transformedDensity δ φ₀ t) z‖ ^ 2) x = 0 :=
  integral_laplacian_norm_grad_sq_transformedDensity_of_integrable hφ hδ0 (Or.inl hδ1) ht

/-- **Proposition 1 (`\label{prop:11}`, third identity, $L^2$ transfer version)**: for $\delta > -1$
and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \langle \nabla \Delta u_t(x), \nabla u_t(x) \rangle\,dx =
  -\int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_inner_grad_laplacian_grad_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, ⟪∇ (Δ (transformedDensity δ φ₀ t)) x, ∇ (transformedDensity δ φ₀ t) x⟫_ℝ =
      -∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 := by
  set u := transformedDensity δ φ₀ t
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu3 : ContDiff ℝ 3 u := hu_cd.of_le (by norm_num)
  have hd1_sq := fun i ↦ integrable_partial1_transformedDensity_sq hφ hδ0 h2t ht (b i)
  have hd2_sq := fun i ↦ integrable_partial2_transformedDensity_sq hφ hδ0 h2t ht (b i) (b i)
  have hd3_sq := fun i j ↦
    integrable_partial3_transformedDensity_sq hφ hδ0 h2t ht (b i) (b j) (b j)
  have hd1_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ u x (b i)) volume := fun i ↦
    ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hd2_meas : ∀ i, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i]) volume := fun i ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
      (hu_cd.continuous_iteratedFDeriv (m := 2)
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable
  have hlap_cd : ContDiff ℝ 2 (Δ u) := by
    have heq : Δ u = fun x : E ↦ ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u x ![b j, b j] := by
      ext x
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).contDiff.comp
        (hu_cd.iteratedFDeriv_right (m := 2) (by simp) : ContDiff ℝ 2 _)
  have hlap_sq : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume := by
    have hdom := (integrable_finsetSum Finset.univ fun j _ ↦ hd2_sq j).const_mul (finrank ℝ E : ℝ)
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (hlap_cd.continuous.pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), laplacian_eq_traceL_iteratedFDeriv]
      simp only [sum_apply, ContinuousMultilinearMap.apply_apply, b]
      exact sq_sum_univ_le_card_mul_sum_sq
        (fun j : Fin (finrank ℝ E) ↦ iteratedFDeriv ℝ 2 u x ![b j, b j])
  have hlap_meas : AEStronglyMeasurable (Δ u) volume := hlap_cd.continuous.aestronglyMeasurable
  have hd1_lap_eq : ∀ i, ∀ x : E, fderiv ℝ (Δ u) x (b i) =
      ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 3 u x ![b i, b j, b j] := by
    intro i x
    have heq : Δ u = fun z : E ↦ ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u z ![b j, b j] := by
      ext z
      rw [laplacian_eq_traceL_iteratedFDeriv]
      simp [b]
    have hd3_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 u) := hu_cd.iteratedFDeriv_right (by simp)
    have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 u) := hd3_cd.differentiable (by norm_num)
    have hsum_lap : HasFDerivAt
        (fun z : E ↦ ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u z ![b j, b j])
        (∑ j : Fin (finrank ℝ E),
          fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 u z ![b j, b j]) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]).differentiableAt.comp
          x (hd3 x)).hasFDerivAt
    rw [heq, hsum_lap.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact fderiv_iteratedFDeriv_two_apply_eq_three hu3 x (b i) (b j) (b j)
  have hd1_lap_sq : ∀ i, Integrable (fun x : E ↦ (fderiv ℝ (Δ u) x (b i)) ^ 2) volume := by
    intro i
    simp_rw [hd1_lap_eq i]
    have hdom :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hd3_sq i j).const_mul (finrank ℝ E : ℝ)
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((continuous_finsetSum Finset.univ fun j _ ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ ![b i, b j, b j]).continuous.comp
          (hu_cd.continuous_iteratedFDeriv (m := 3)
            (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_sum_univ_le_card_mul_sum_sq
        (fun j : Fin (finrank ℝ E) ↦ iteratedFDeriv ℝ 3 u x ![b i, b j, b j])
  have hd1_lap_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ (Δ u) x (b i)) volume :=
    fun i ↦
      ((hlap_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
  have hlhs_eq : (fun x : E ↦ ⟪∇ (Δ u) x, ∇ u x⟫_ℝ) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), fderiv ℝ (Δ u) x (b i) * fderiv ℝ u x (b i) :=
    funext fun x ↦ inner_gradient_eq_sum_fderiv (Δ u) u x
  have hrhs_eq : (fun x : E ↦ (Δ u x) ^ 2) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), Δ u x * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    ext x
    rw [sq, laplacian_eq_traceL_iteratedFDeriv]
    simp [b, Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_mul_of_sq_integrable (hd1_lap_meas i) (hd1_meas i) (hd1_lap_sq i) (hd1_sq i),
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_mul_of_sq_integrable hlap_meas (hd2_meas i) hlap_sq (hd2_sq i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1_diff : Differentiable ℝ (fun x : E ↦ fderiv ℝ u x (b i)) :=
    ((hu_cd.fderiv_right (by simp) : ContDiff ℝ 1 _).differentiable
      (by norm_num)).clm_apply (differentiable_const (b i))
  have hrew : (fun x : E ↦ Δ u x * fderiv ℝ (fun z : E ↦ fderiv ℝ u z (b i)) x (b i)) =
      fun x : E ↦ Δ u x * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    ext x
    rw [fderiv_apply_eq_iteratedFDeriv_two hu2 x (b i) (b i)]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
    (f := Δ u) (g := fun x : E ↦ fderiv ℝ u x (b i))
    (integrable_mul_of_sq_integrable (hd1_lap_meas i) (hd1_meas i) (hd1_lap_sq i) (hd1_sq i))
    (hrew ▸ integrable_mul_of_sq_integrable hlap_meas (hd2_meas i) hlap_sq (hd2_sq i))
    (integrable_mul_of_sq_integrable hlap_meas (hd1_meas i) hlap_sq (hd1_sq i))
    (fun x _ ↦ (hlap_cd.differentiable (by norm_num)) x)
    (fun x _ ↦ hd1_diff x)
  rw [hrew] at hibp
  linarith

/-- **Proposition 1 (`\label{prop:11}`, third identity)**: for $-1 < \delta \le 1$ and $t > 0$,
$$\int_E \langle \nabla \Delta u_t(x), \nabla u_t(x) \rangle\,dx =
  -\int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_inner_grad_laplacian_grad_transformedDensity {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, ⟪∇ (Δ (transformedDensity δ φ₀ t)) x, ∇ (transformedDensity δ φ₀ t) x⟫_ℝ =
      -∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 :=
  integral_inner_grad_laplacian_grad_transformedDensity_of_integrable hφ hδ0 (Or.inl hδ1) ht

private lemma contDiff_norm_grad_sq_sqrt {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 3
      (fun z : E ↦ ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) z‖ ^ 2) := by
  set w : E → ℝ := fun y ↦ Real.sqrt (transformedDensity δ φ₀ t y)
  set b := stdOrthonormalBasis ℝ E
  have hw_cd := contDiff_sqrt_transformedDensity hφ δ ht
  have heq : (fun z : E ↦ ‖∇ w z‖ ^ 2) =
      fun z : E ↦ ∑ j : Fin (finrank ℝ E), (fderiv ℝ w z (b j)) ^ 2 :=
    funext fun z ↦ norm_gradient_sq_eq_sum_fderiv_sq w z
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
      (hw_cd.fderiv_right (by simp) : ContDiff ℝ 3 _)).pow 2

private lemma integrable_fderiv_norm_grad_sq_sqrt_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) (v : E) :
    Integrable (fun x : E ↦
      (fderiv ℝ (fun z : E ↦
        ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) z‖ ^ 2) x v) ^ 2) volume := by
  set w : E → ℝ := fun y ↦ Real.sqrt (transformedDensity δ φ₀ t y)
  set h : E → ℝ := fun z ↦ ‖∇ w z‖ ^ 2
  set b := stdOrthonormalBasis ℝ E
  have hw_cd := contDiff_sqrt_transformedDensity hφ δ ht
  have hw2 : ContDiff ℝ 2 w := hw_cd.of_le (by norm_num)
  have hw_d1_4 := fun j ↦ integrable_partial1_sqrt_transformedDensity_four hφ hδ0 h2t ht (b j)
  have hw_d2_4 := fun j ↦ integrable_partial2_sqrt_transformedDensity_four hφ hδ0 h2t ht v (b j)
  have heq : ∀ x : E, fderiv ℝ h x v =
      ∑ j : Fin (finrank ℝ E), 2 * fderiv ℝ w x (b j) * iteratedFDeriv ℝ 2 w x ![v, b j] :=
    fun x ↦ fderiv_norm_gradient_sq_apply hw2 x v
  simp_rw [heq]
  have hdom := (integrable_finsetSum Finset.univ fun j _ ↦
    ((hw_d1_4 j).add (hw_d2_4 j)).const_mul 2).const_mul (finrank ℝ E : ℝ)
  refine Integrable.mono' hdom ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul ((hw_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, b j]).continuous.comp
          (hw_cd.continuous_iteratedFDeriv (m := 2)
            (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))))).pow 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := sq_sum_univ_le_card_mul_sum_sq
      (fun j : Fin (finrank ℝ E) ↦ 2 * fderiv ℝ w x (b j) * iteratedFDeriv ℝ 2 w x ![v, b j])
    refine hcs.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _))
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((fderiv ℝ w x (b j)) ^ 2 - (iteratedFDeriv ℝ 2 w x ![v, b j]) ^ 2)]

/-- **Proposition 1 (`\label{prop:11}`, fourth identity, first equality, $L^2$ transfer version)**:
for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \Delta u_t(x) \|\nabla \sqrt{u_t}(x)\|^2\,dx =
  -\int_E \langle \nabla u_t(x), \nabla \|\nabla \sqrt{u_t}\|^2(x) \rangle\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner_of_integrable
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 2 =
      -∫ x : E, ⟪∇ (transformedDensity δ φ₀ t) x,
        ∇ (fun z : E ↦ ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) z‖ ^ 2) x⟫_ℝ := by
  set u := transformedDensity δ φ₀ t
  set w : E → ℝ := fun y ↦ Real.sqrt (u y)
  set h : E → ℝ := fun z ↦ ‖∇ w z‖ ^ 2
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_d1_sq := fun i ↦ integrable_partial1_transformedDensity_sq hφ hδ0 h2t ht (b i)
  have hu_d2_sq := fun i ↦ integrable_partial2_transformedDensity_sq hφ hδ0 h2t ht (b i) (b i)
  have hw_d1_4 := fun j ↦ integrable_partial1_sqrt_transformedDensity_four hφ hδ0 h2t ht (b j)
  have hh_cd : ContDiff ℝ 2 h := (contDiff_norm_grad_sq_sqrt hφ δ ht).of_le (by norm_num)
  have hh_sq : Integrable (fun x : E ↦ (h x) ^ 2) volume := by
    have hdom := (integrable_finsetSum Finset.univ fun j _ ↦ hw_d1_4 j).const_mul (finrank ℝ E : ℝ)
    refine Integrable.mono' hdom (hh_cd.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [h]
    rw [norm_gradient_sq_eq_sum_fderiv_sq w x]
    have hsq := sq_sum_univ_le_card_mul_sum_sq
      (fun j : Fin (finrank ℝ E) ↦ (fderiv ℝ w x (b j)) ^ 2)
    refine hsq.trans_eq (congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
    dsimp only [w, u]
    ring
  have hd1_h_sq := fun i ↦ integrable_fderiv_norm_grad_sq_sqrt_sq hφ hδ0 h2t ht (b i)
  have hh_meas : AEStronglyMeasurable h volume := hh_cd.continuous.aestronglyMeasurable
  have hd1_h_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ h x (b i)) volume := fun i ↦
    ((hh_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
  have hu_d1_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ u x (b i)) volume := fun i ↦
    ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hu_d2_meas : ∀ i, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i]) volume := fun i ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
      (hu_cd.continuous_iteratedFDeriv (m := 2)
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).aestronglyMeasurable
  have hlhs_eq : (fun x : E ↦ Δ u x * h x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u x ![b i, b i] * h x := by
    ext x
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b, Finset.sum_mul]
  have hrhs_eq : (fun x : E ↦ ⟪∇ u x, ∇ h x⟫_ℝ) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), fderiv ℝ u x (b i) * fderiv ℝ h x (b i) :=
    funext fun x ↦ inner_gradient_eq_sum_fderiv u h x
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_mul_of_sq_integrable (hu_d2_meas i) hh_meas (hu_d2_sq i) hh_sq,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_mul_of_sq_integrable (hu_d1_meas i) (hd1_h_meas i) (hu_d1_sq i) (hd1_h_sq i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1_diff : Differentiable ℝ (fun x : E ↦ fderiv ℝ u x (b i)) :=
    ((hu_cd.fderiv_right (by simp) : ContDiff ℝ 1 _).differentiable
      (by norm_num)).clm_apply (differentiable_const (b i))
  have hrew : (fun x : E ↦ h x * fderiv ℝ (fun z : E ↦ fderiv ℝ u z (b i)) x (b i)) =
      fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b i] * h x := by
    ext x
    rw [fderiv_apply_eq_iteratedFDeriv_two hu2 x (b i) (b i), mul_comm]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
    (f := h) (g := fun x : E ↦ fderiv ℝ u x (b i))
    (integrable_mul_of_sq_integrable (hd1_h_meas i) (hu_d1_meas i) (hd1_h_sq i) (hu_d1_sq i))
    (hrew ▸ integrable_mul_of_sq_integrable (hu_d2_meas i) hh_meas (hu_d2_sq i) hh_sq)
    (integrable_mul_of_sq_integrable hh_meas (hu_d1_meas i) hh_sq (hu_d1_sq i))
    (fun x _ ↦ (hh_cd.differentiable (by norm_num)) x) (fun x _ ↦ hd1_diff x)
  rw [hrew] at hibp
  have hcomm : (fun x : E ↦ fderiv ℝ h x (b i) * fderiv ℝ u x (b i)) =
      fun x : E ↦ fderiv ℝ u x (b i) * fderiv ℝ h x (b i) := funext fun x ↦ mul_comm _ _
  rwa [hcomm] at hibp

/-- **Proposition 1 (`\label{prop:11}`, fourth identity, first equality)**: for $-1 < \delta \le 1$
and $t > 0$,
$$\int_E \Delta u_t(x) \|\nabla \sqrt{u_t}(x)\|^2\,dx =
  -\int_E \langle \nabla u_t(x), \nabla \|\nabla \sqrt{u_t}\|^2(x) \rangle\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 2 =
      -∫ x : E, ⟪∇ (transformedDensity δ φ₀ t) x,
        ∇ (fun z : E ↦ ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) z‖ ^ 2) x⟫_ℝ :=
  integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner_of_integrable
    hφ hδ0 (Or.inl hδ1) ht

/-- **Proposition 1 (`\label{prop:11}`, fourth identity, second equality, $L^2$ transfer version)**:
for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \Delta u_t(x) \|\nabla \sqrt{u_t}(x)\|^2\,dx =
  \int_E u_t(x) \Delta \|\nabla \sqrt{u_t}\|^2(x)\,dx.$$ -/
theorem
integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_integral_mul_laplacian_of_integrable
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 2 =
      ∫ x : E, transformedDensity δ φ₀ t x *
        Δ (fun z : E ↦ ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) z‖ ^ 2) x := by
  rw [integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_neg_inner_of_integrable
    hφ hδ0 h2t ht]
  set u := transformedDensity δ φ₀ t
  set w : E → ℝ := fun y ↦ Real.sqrt (u y)
  set h : E → ℝ := fun z ↦ ‖∇ w z‖ ^ 2
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hw_cd := contDiff_sqrt_transformedDensity hφ δ ht
  have hw3 : ContDiff ℝ 3 w := hw_cd.of_le (by norm_num)
  have hu_sq := integrable_transformedDensity_sq hφ hδ0 h2t ht
  have hu_d1_sq := fun i ↦ integrable_partial1_transformedDensity_sq hφ hδ0 h2t ht (b i)
  have hw_d1_4 := fun j ↦ integrable_partial1_sqrt_transformedDensity_four hφ hδ0 h2t ht (b j)
  have hw_d2_4 := fun i j ↦
    integrable_partial2_sqrt_transformedDensity_four hφ hδ0 h2t ht (b i) (b j)
  have hw_d3_4 := fun i j ↦
    integrable_partial3_sqrt_transformedDensity_four hφ hδ0 h2t ht (b i) (b i) (b j)
  have hh_cd : ContDiff ℝ 3 h := contDiff_norm_grad_sq_sqrt hφ δ ht
  have hd1_h_sq := fun i ↦ integrable_fderiv_norm_grad_sq_sqrt_sq hφ hδ0 h2t ht (b i)
  have hd2_h_sq : ∀ i,
      Integrable (fun x : E ↦ (iteratedFDeriv ℝ 2 h x ![b i, b i]) ^ 2) volume := by
    intro i
    have heq : ∀ x : E, iteratedFDeriv ℝ 2 h x ![b i, b i] =
        ∑ j : Fin (finrank ℝ E),
          2 * (iteratedFDeriv ℝ 2 w x ![b i, b j] * iteratedFDeriv ℝ 2 w x ![b i, b j] +
            fderiv ℝ w x (b j) * iteratedFDeriv ℝ 3 w x ![b i, b i, b j]) :=
      fun x ↦ iteratedFDeriv_two_norm_gradient_sq_apply hw3 x (b i) (b i)
    simp_rw [heq]
    have hdom := (integrable_finsetSum Finset.univ fun j _ ↦
      ((hw_d2_4 i j).const_mul 8).add
        (((hw_d1_4 j).add (hw_d3_4 i j)).const_mul 4)).const_mul (finrank ℝ E : ℝ)
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
              (hw_cd.continuous_iteratedFDeriv (m := 2)
                (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).mul
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
              (hw_cd.continuous_iteratedFDeriv (m := 2)
                (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))))).add
          (((hw_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ E) ℝ
                ![b i, b i, b j]).continuous.comp
              (hw_cd.continuous_iteratedFDeriv (m := 3)
                (WithTop.coe_le_coe.mpr
                  (le_top : (3 : ℕ∞) ≤ ⊤))))))).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hcs := sq_sum_univ_le_card_mul_sum_sq
        (fun j : Fin (finrank ℝ E) ↦
          2 * (iteratedFDeriv ℝ 2 w x ![b i, b j] * iteratedFDeriv ℝ 2 w x ![b i, b j] +
            fderiv ℝ w x (b j) * iteratedFDeriv ℝ 3 w x ![b i, b i, b j]))
      refine hcs.trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _))
      set a₂ := iteratedFDeriv ℝ 2 w x ![b i, b j]
      set a₁ := fderiv ℝ w x (b j)
      set a₃ := iteratedFDeriv ℝ 3 w x ![b i, b i, b j]
      have h1 : (2 * (a₂ * a₂ + a₁ * a₃)) ^ 2 ≤ 8 * a₂ ^ 4 + 8 * (a₁ * a₃) ^ 2 := by
        nlinarith [sq_nonneg (a₂ ^ 2 - a₁ * a₃)]
      have h2 : (a₁ * a₃) ^ 2 ≤ (a₁ ^ 4 + a₃ ^ 4) / 2 := by
        nlinarith [sq_nonneg (a₁ ^ 2 - a₃ ^ 2)]
      simp only [Pi.add_apply]
      linarith
  have hu_meas : AEStronglyMeasurable u volume := hu_cd.continuous.aestronglyMeasurable
  have hu_d1_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ u x (b i)) volume := fun i ↦
    ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hd1_h_meas : ∀ i, AEStronglyMeasurable (fun x : E ↦ fderiv ℝ h x (b i)) volume := fun i ↦
    ((hh_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable
  have hd2_h_meas : ∀ i, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 2 h x ![b i, b i]) volume := fun i ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.comp
      (hh_cd.continuous_iteratedFDeriv (m := 2) (by norm_num))).aestronglyMeasurable
  have hlhs_eq : (fun x : E ↦ ⟪∇ u x, ∇ h x⟫_ℝ) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), fderiv ℝ u x (b i) * fderiv ℝ h x (b i) :=
    funext fun x ↦ inner_gradient_eq_sum_fderiv u h x
  have hrhs_eq : (fun x : E ↦ u x * Δ h x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), u x * iteratedFDeriv ℝ 2 h x ![b i, b i] := by
    ext x
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b, Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum _ fun i _ ↦
      integrable_mul_of_sq_integrable (hu_d1_meas i) (hd1_h_meas i) (hu_d1_sq i) (hd1_h_sq i),
    integral_finsetSum _ fun i _ ↦
      integrable_mul_of_sq_integrable hu_meas (hd2_h_meas i) hu_sq (hd2_h_sq i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1_diff : Differentiable ℝ (fun x : E ↦ fderiv ℝ h x (b i)) :=
    ((hh_cd.fderiv_right (by norm_num) : ContDiff ℝ 2 _).differentiable
      (by norm_num)).clm_apply (differentiable_const (b i))
  have hrew : (fun x : E ↦ u x * fderiv ℝ (fun z : E ↦ fderiv ℝ h z (b i)) x (b i)) =
      fun x : E ↦ u x * iteratedFDeriv ℝ 2 h x ![b i, b i] := by
    ext x
    rw [fderiv_apply_eq_iteratedFDeriv_two (hh_cd.of_le (by norm_num)) x (b i) (b i)]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
    (f := u) (g := fun x : E ↦ fderiv ℝ h x (b i))
    (integrable_mul_of_sq_integrable (hu_d1_meas i) (hd1_h_meas i) (hu_d1_sq i) (hd1_h_sq i))
    (hrew ▸ integrable_mul_of_sq_integrable hu_meas (hd2_h_meas i) hu_sq (hd2_h_sq i))
    (integrable_mul_of_sq_integrable hu_meas (hd1_h_meas i) hu_sq (hd1_h_sq i))
    (fun x _ ↦ (hu_cd.differentiable (by simp)) x)
    (fun x _ ↦ hd1_diff x)
  rw [hrew] at hibp
  linarith

/-- **Proposition 1 (`\label{prop:11}`, fourth identity, second equality)**: for $-1 < \delta \le 1$
and $t > 0$,
$$\int_E \Delta u_t(x) \|\nabla \sqrt{u_t}(x)\|^2\,dx =
  \int_E u_t(x) \Delta \|\nabla \sqrt{u_t}\|^2(x)\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_integral_mul_laplacian
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ 2 =
      ∫ x : E, transformedDensity δ φ₀ t x *
        Δ (fun z : E ↦ ‖∇ (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) z‖ ^ 2) x :=
  (
integral_laplacian_mul_norm_grad_sq_sqrt_transformedDensity_eq_integral_mul_laplacian_of_integrable
    hφ hδ0 (Or.inl hδ1) ht)

end PropositionEleven

end Papers.arxiv_2601_12944
