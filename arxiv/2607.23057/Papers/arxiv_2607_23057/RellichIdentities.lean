module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23057.WeightedIdentities

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Second-Order Weighted Rellich Identities on the Flat Torus

Formalization of the weighted Bochner identity (`Huang-Ye.tex` lines 332–345) and the
second-order weighted Hardy–Rellich identities (`\eqref{hardy2F}` and `\eqref{rellich}` of
Lemma 2.1, `Huang-Ye.tex` lines 288–310 and 321–346) on $\mathbb{T}^d = [-\pi, \pi]^d$.

Notice that `Huang-Ye.tex` Lemma 2.1 assumes $V \in C^2(\mathbb{T}^d)$ and
$\varphi \in C^2(\mathbb{T}^d)$ while the intermediate integration-by-parts steps in lines
338–345 formally differentiate $\varphi_{x_i x_j}$ and $\Delta \varphi$, implicitly invoking a
$C^3$ (or smooth) density approximation on $\mathbb{T}^d$. We prove the Bochner identity first for
$C^3(\mathbb{T}^d)$ and then pass to general $C^2(\mathbb{T}^d)$ by periodic mollification with a
normalized smooth bump function (`ContDiffBump.normed`), so Lemma 2.1 holds with exact
$C^2$ regularity hypotheses.

## Main declarations

* `Papers.arxiv_2607_23057.torusHessNormSq`: the squared Frobenius norm
  $|\nabla^2 \varphi|^2 = \sum_{i,j=1}^d (\partial_{x_i} \partial_{x_j} \varphi)^2$.
* `Papers.arxiv_2607_23057.torusMatVecTensorNormSq`: the squared Frobenius norm
  $|\nabla^2 \varphi + \vec{F} \otimes \nabla \varphi|^2 =
  \sum_{i,j=1}^d (\partial_{x_i} \partial_{x_j} \varphi + F_i \partial_{x_j} \varphi)^2$.
* `Papers.arxiv_2607_23057.weighted_bochner`: weighted Bochner identity on $\mathbb{T}^d$ for
  $V \in C^2(\mathbb{T}^d)$ and $\varphi \in C^2(\mathbb{T}^d)$.
* `Papers.arxiv_2607_23057.weighted_rellich_vectorField`: second-order Rellich identity with
  general vector field (`\eqref{hardy2F}`).
* `Papers.arxiv_2607_23057.weighted_rellich_positive_weight`: second-order Rellich identity
  for $\vec{F} = -\nabla f / f$ with $f \in C^2(\mathbb{T}^d)$ and
  $\mathrm{supp}(\varphi) \subset\subset \{f \neq 0\}$ (`\eqref{rellich}`).

## Source correspondence

* Weighted Bochner identity (`Huang-Ye.tex` lines 332–345).
* Lemma 2.1 (`\label{HardyF}`, `\eqref{hardy2F}`, `\eqref{rellich}`): `Huang-Ye.tex` lines
  288–310 and 321–346.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23057

open scoped ContDiff Convolution
open ContinuousLinearMap Filter MeasureTheory Topology

section MatrixDefs

/-- The squared Frobenius norm $|\nabla^2 \varphi(x)|^2 =
\sum_{i,j=1}^d (\partial_{x_i} \partial_{x_j} \varphi(x))^2$ of the Hessian on $\mathbb{T}^d$. -/
@[expose] noncomputable def torusHessNormSq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (torusPartial i (torusPartial j φ) x) ^ 2

theorem torusHessNormSq_def (d : ℕ) :
    (torusHessNormSq (d := d)) = fun φ x ↦
      ∑ i : Fin d, ∑ j : Fin d, (torusPartial i (torusPartial j φ) x) ^ 2 :=
  rfl

@[simp]
theorem torusHessNormSq_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHessNormSq φ x =
      ∑ i : Fin d, ∑ j : Fin d, (torusPartial i (torusPartial j φ) x) ^ 2 :=
  rfl

theorem torusHessNormSq_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ torusHessNormSq φ x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm $|\nabla^2 \varphi(x) + \vec{F}(x) \otimes \nabla \varphi(x)|^2 =
\sum_{i,j=1}^d (\partial_{x_i} \partial_{x_j} \varphi(x) + F_i(x)\,\partial_{x_j}\varphi(x))^2$.
-/
@[expose] noncomputable def torusMatVecTensorNormSq (d : ℕ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2

theorem torusMatVecTensorNormSq_def (d : ℕ) :
    torusMatVecTensorNormSq d = fun F φ x ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2 :=
  rfl

@[simp]
theorem torusMatVecTensorNormSq_apply (d : ℕ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusMatVecTensorNormSq d F φ x =
      ∑ i : Fin d, ∑ j : Fin d,
        (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2 :=
  rfl

theorem torusMatVecTensorNormSq_nonneg (d : ℕ)
    (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ torusMatVecTensorNormSq d F φ x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end MatrixDefs

section Helpers

private theorem isTorusSmooth_torusPartial_two {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 2 f) :
    IsTorusSmooth d 1 (torusPartial j f) :=
  hf.torusPartial (k := 1) j

private theorem isTorusSmooth_torusPartial_three {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 3 f) :
    IsTorusSmooth d 2 (torusPartial j f) :=
  hf.torusPartial (k := 2) j

private theorem isTorusSmooth_torusLaplacian_of_three {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 3 f) :
    IsTorusSmooth d 1 (torusLaplacian f) := by
  refine ⟨?_, fun x i ↦ ?_⟩
  · refine ContDiff.sum fun j _ ↦ ?_
    exact ((isTorusSmooth_torusPartial_three j hf).torusPartial (k := 1) j).1
  · simp only [torusLaplacian_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ((isTorusSmooth_torusPartial_three j hf).torusPartial (k := 1) j).2 x i

private theorem continuous_torusPartial_two {d : ℕ} (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 2 f) :
    Continuous (torusPartial i (torusPartial j f)) :=
  ((isTorusSmooth_torusPartial_two j hf).torusPartial (k := 0) i).continuous

private theorem continuous_finset_sum'' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_torusLaplacian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 2 f) :
    Continuous (torusLaplacian f) :=
  continuous_finset_sum'' Finset.univ fun j _ ↦ continuous_torusPartial_two j j hf

private theorem continuous_torusGradSq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 1 f) :
    Continuous (torusGradSq f) :=
  continuous_finset_sum'' Finset.univ fun j _ ↦
    ((hf.torusPartial (k := 0) j).continuous).pow 2

private theorem continuous_torusHessNormSq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 2 f) :
    Continuous (torusHessNormSq f) :=
  continuous_finset_sum'' Finset.univ fun i _ ↦
    continuous_finset_sum'' Finset.univ fun j _ ↦
      (continuous_torusPartial_two i j hf).pow 2

private theorem integrableOn_torusCube_cont {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusCube d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_torusCube d)

private theorem integrableOn_torusCube_finset_sum' {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (torusCube d) volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (torusCube d) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_torusCube_finset_sum' {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (torusCube d) volume) :
    ∫ x in torusCube d, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in torusCube d, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsplit, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_torusCube_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem tendsto_finset_sum' {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {b : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsplit, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

section WeightedBochner

/-- Weighted Bochner identity for $V \in C^2(\mathbb{T}^d)$ and $\varphi \in C^3(\mathbb{T}^d)$
(`Huang-Ye.tex` lines 334–345). -/
private theorem weighted_bochner_smooth3 {d : ℕ}
    {V φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsTorusSmooth d 2 V) (hφ : IsTorusSmooth d 3 φ) :
    ∫ x in torusCube d, V x * torusHessNormSq φ x =
      (∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2) -
        (∑ i : Fin d, ∑ j : Fin d,
          ∫ x in torusCube d,
            torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) +
        ∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x := by
  have hV1 : IsTorusSmooth d 1 V := hV.of_le (by decide)
  have hφ2 : IsTorusSmooth d 2 φ := hφ.of_le (by decide)
  have hφ1 : IsTorusSmooth d 1 φ := hφ.of_le (by decide)
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hVi_diff : ∀ i : Fin d, Differentiable ℝ (torusPartial i V) := fun i ↦
    (isTorusSmooth_torusPartial_two i hV).differentiable le_rfl
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hφi_diff : ∀ i : Fin d, Differentiable ℝ (torusPartial i φ) := fun i ↦
    (isTorusSmooth_torusPartial_three i hφ).differentiable (by decide)
  have hφij_diff : ∀ i j : Fin d, Differentiable ℝ (torusPartial i (torusPartial j φ)) :=
    fun i j ↦
      ((isTorusSmooth_torusPartial_three j hφ).torusPartial (k := 1) i).differentiable le_rfl
  have hstep1 : ∀ i j : Fin d,
      ∫ x in torusCube d, V x * (torusPartial i (torusPartial j φ) x) ^ 2 =
        (- ∫ x in torusCube d,
            torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) -
          ∫ x in torusCube d,
            V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x := by
    intro i j
    have hVφ_sm : IsTorusSmooth d 1 (fun y ↦ V y * torusPartial i (torusPartial j φ) y) :=
      hV1.mul ((isTorusSmooth_torusPartial_three j hφ).torusPartial (k := 1) i)
    have hφj_sm : IsTorusSmooth d 1 (torusPartial j φ) := isTorusSmooth_torusPartial_two j hφ2
    have hprod : (fun x ↦ torusPartial i (fun y ↦ V y * torusPartial i (torusPartial j φ) y) x *
          torusPartial j φ x) =
        fun x ↦ torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x +
          V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x := by
      ext x
      rw [torusPartial_mul i hV_diff (hφij_diff i j) x]
      ring
    have hibp := integral_mul_torusPartial i hVφ_sm hφj_sm
    have hcomm : (fun x ↦ (V x * torusPartial i (torusPartial j φ) x) *
          torusPartial i (torusPartial j φ) x) =
        fun x ↦ V x * (torusPartial i (torusPartial j φ) x) ^ 2 := by
      ext x; ring
    have hintA : IntegrableOn
        (fun x ↦ torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x)
        (torusCube d) volume :=
      integrableOn_torusCube_cont
        (((isTorusSmooth_torusPartial_two i hV).continuous.mul
          (isTorusSmooth_torusPartial_two j hφ2).continuous).mul
          (continuous_torusPartial_two i j hφ2))
    have hintB : IntegrableOn
        (fun x ↦ V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x)
        (torusCube d) volume :=
      integrableOn_torusCube_cont
        ((hV.continuous.mul (isTorusSmooth_torusPartial_two j hφ2).continuous).mul
          (((isTorusSmooth_torusPartial_three j hφ).torusPartial (k := 1) i).torusPartial
            (k := 0) i).continuous)
    rw [hcomm] at hibp
    rw [hprod, integral_add hintA hintB] at hibp
    linarith
  have hstep2_comm : ∀ i j : Fin d,
      torusPartial i (torusPartial i (torusPartial j φ)) =
        torusPartial j (torusPartial i (torusPartial i φ)) := by
    intro i j
    ext x
    have h1 : torusPartial i (torusPartial j φ) = torusPartial j (torusPartial i φ) := by
      ext y; exact torusPartial_comm i j hφ2.1 y
    rw [h1]
    exact torusPartial_comm i j (isTorusSmooth_torusPartial_three i hφ).1 x
  have hstep2_sum :
      (∑ j : Fin d, ∑ i : Fin d,
        ∫ x in torusCube d,
          V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x) =
      - ∫ x in torusCube d, torusLaplacian φ x *
          torusDiv d (fun j y ↦ V y * torusPartial j φ y) x := by
    have hterm : ∀ j : Fin d,
        (∑ i : Fin d, ∫ x in torusCube d,
          V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x) =
        ∫ x in torusCube d,
          (V x * torusPartial j φ x) * torusPartial j (torusLaplacian φ) x := by
      intro j
      have hcomm : (fun x ↦ (V x * torusPartial j φ x) * torusPartial j (torusLaplacian φ) x) =
          fun x ↦ ∑ i : Fin d,
            V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x := by
        ext x
        rw [torusLaplacian_def, torusPartial_sum j Finset.univ
          (fun i _ ↦ hφij_diff i i) x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc := congr_fun (hstep2_comm i j) x
        change V x * torusPartial j φ x * torusPartial j (torusPartial i (torusPartial i φ)) x =
          V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x
        rw [hc]
      rw [hcomm, setIntegral_torusCube_finset_sum' Finset.univ]
      intro i _
      exact integrableOn_torusCube_cont
        ((hV.continuous.mul (isTorusSmooth_torusPartial_two j hφ2).continuous).mul
          (((isTorusSmooth_torusPartial_three j hφ).torusPartial (k := 1) i).torusPartial
            (k := 0) i).continuous)
    simp_rw [hterm]
    have hibp_div := integral_torusDiv_mul
      (fun j ↦ hV1.mul (isTorusSmooth_torusPartial_two j hφ2))
      (isTorusSmooth_torusLaplacian_of_three hφ)
    have hcomm_div : (fun x ↦ torusDiv d (fun j y ↦ V y * torusPartial j φ y) x *
          torusLaplacian φ x) =
        fun x ↦ torusLaplacian φ x * torusDiv d (fun j y ↦ V y * torusPartial j φ y) x :=
      funext fun x ↦ mul_comm _ _
    rw [hcomm_div] at hibp_div
    linarith
  have hstep3 :
      ∫ x in torusCube d,
        torusLaplacian φ x * torusDiv d (fun j y ↦ V y * torusPartial j φ y) x =
      (∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2) +
        ∑ j : Fin d,
          ∫ x in torusCube d, torusPartial j V x * torusPartial j φ x * torusLaplacian φ x := by
    have hpt : (fun x ↦ torusLaplacian φ x *
          torusDiv d (fun j y ↦ V y * torusPartial j φ y) x) =
        fun x ↦ V x * (torusLaplacian φ x) ^ 2 +
          ∑ j : Fin d, torusPartial j V x * torusPartial j φ x * torusLaplacian φ x := by
      ext x
      rw [torusDiv_apply]
      have hsub : ∀ j : Fin d, torusPartial j (fun y ↦ V y * torusPartial j φ y) x =
          torusPartial j V x * torusPartial j φ x + V x * torusPartial j (torusPartial j φ) x :=
        fun j ↦ torusPartial_mul j hV_diff (hφi_diff j) x
      simp_rw [hsub, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      have hl : (∑ j : Fin d, torusLaplacian φ x * (V x * torusPartial j (torusPartial j φ) x)) =
          V x * (torusLaplacian φ x) ^ 2 := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, torusLaplacian_apply]
        ring
      have hr : (∑ j : Fin d, torusLaplacian φ x * (torusPartial j V x * torusPartial j φ x)) =
          ∑ j : Fin d, torusPartial j V x * torusPartial j φ x * torusLaplacian φ x := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hl, hr, add_comm]
    have hint1 : IntegrableOn (fun x ↦ V x * (torusLaplacian φ x) ^ 2) (torusCube d) volume :=
      integrableOn_torusCube_cont (hV.continuous.mul ((continuous_torusLaplacian hφ2).pow 2))
    have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
        (fun x ↦ torusPartial j V x * torusPartial j φ x * torusLaplacian φ x)
        (torusCube d) volume := fun j _ ↦
      integrableOn_torusCube_cont
        (((isTorusSmooth_torusPartial_two j hV).continuous.mul
          (isTorusSmooth_torusPartial_two j hφ2).continuous).mul
          (continuous_torusLaplacian hφ2))
    rw [hpt, integral_add hint1 (integrableOn_torusCube_finset_sum' Finset.univ hint2),
      setIntegral_torusCube_finset_sum' Finset.univ hint2]
  have hstep4 : ∀ j : Fin d,
      ∫ x in torusCube d, torusPartial j V x * torusPartial j φ x * torusLaplacian φ x =
        ∑ i : Fin d,
          (- ∫ x in torusCube d,
              torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) -
          ∑ i : Fin d,
            ∫ x in torusCube d,
              torusPartial j V x * torusPartial i (torusPartial j φ) x * torusPartial i φ x := by
    intro j
    have hpt : (fun x ↦ torusPartial j V x * torusPartial j φ x * torusLaplacian φ x) =
        fun x ↦ ∑ i : Fin d,
          (torusPartial j V x * torusPartial j φ x) * torusPartial i (torusPartial i φ) x := by
      ext x
      rw [torusLaplacian_apply, Finset.mul_sum]
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
        (fun x ↦ (torusPartial j V x * torusPartial j φ x) * torusPartial i (torusPartial i φ) x)
        (torusCube d) volume := fun i _ ↦
      integrableOn_torusCube_cont
        (((isTorusSmooth_torusPartial_two j hV).continuous.mul
          (isTorusSmooth_torusPartial_two j hφ2).continuous).mul
          (continuous_torusPartial_two i i hφ2))
    rw [hpt, setIntegral_torusCube_finset_sum' Finset.univ hint_i]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hibp := integral_mul_torusPartial i
      ((isTorusSmooth_torusPartial_two j hV).mul (isTorusSmooth_torusPartial_two j hφ2))
      (isTorusSmooth_torusPartial_two i hφ2)
    have hprod : (fun x ↦ torusPartial i (fun y ↦ torusPartial j V y * torusPartial j φ y) x *
          torusPartial i φ x) =
        fun x ↦ torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x +
          torusPartial j V x * torusPartial i (torusPartial j φ) x * torusPartial i φ x := by
      ext x
      rw [torusPartial_mul i (hVi_diff j) (hφi_diff j) x]
      ring
    have hintA : IntegrableOn
        (fun x ↦ torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x)
        (torusCube d) volume :=
      integrableOn_torusCube_cont
        (((continuous_torusPartial_two i j hV).mul
          (isTorusSmooth_torusPartial_two i hφ2).continuous).mul
          (isTorusSmooth_torusPartial_two j hφ2).continuous)
    have hintB : IntegrableOn
        (fun x ↦ torusPartial j V x * torusPartial i (torusPartial j φ) x * torusPartial i φ x)
        (torusCube d) volume :=
      integrableOn_torusCube_cont
        (((isTorusSmooth_torusPartial_two j hV).continuous.mul
          (continuous_torusPartial_two i j hφ2)).mul
          (isTorusSmooth_torusPartial_two i hφ2).continuous)
    rw [hprod, integral_add hintA hintB] at hibp
    linarith
  have hhess_symm :
      (∑ j : Fin d, ∑ i : Fin d,
        ∫ x in torusCube d,
          torusPartial j V x * torusPartial i (torusPartial j φ) x * torusPartial i φ x) =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x in torusCube d,
          torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun x ↦ torusPartial i V x * torusPartial j (torusPartial i φ) x *
          torusPartial j φ x) =
        fun x ↦ torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x := by
      ext x
      rw [torusPartial_comm j i hφ2.1 x]
      ring
    exact congrArg (fun f ↦ ∫ x in torusCube d, f x) heq
  have hgrad_ibp :
      (2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        ∫ x in torusCube d,
          torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) =
      - ∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x := by
    have hgrad_sum :
        (2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          ∫ x in torusCube d,
            torusPartial i V x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) =
        ∑ i : Fin d,
          ∫ x in torusCube d, torusPartial i V x * torusPartial i (torusGradSq φ) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgrad_i : (fun x ↦ torusPartial i V x * torusPartial i (torusGradSq φ) x) =
          fun x ↦ ∑ j : Fin d,
            2 * (torusPartial i V x * torusPartial j φ x *
              torusPartial i (torusPartial j φ) x) := by
        ext x
        have hgs : torusGradSq φ = fun y ↦ ∑ j : Fin d, (torusPartial j φ y) ^ 2 :=
          funext (torusGradSq_apply φ)
        rw [hgs, torusPartial_sum (f := fun j y ↦ (torusPartial j φ y) ^ 2)
          i Finset.univ (fun j _ y ↦ (hφi_diff j y).pow 2) x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [torusPartial_pow i (hφi_diff j) 2 x]
        simp only [Nat.cast_ofNat]
        ring
      have hint_ij : ∀ j ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
          (fun x ↦ 2 * (torusPartial i V x * torusPartial j φ x *
            torusPartial i (torusPartial j φ) x))
          (torusCube d) volume := fun j _ ↦
        integrableOn_torusCube_cont
          (continuous_const.mul
            (((isTorusSmooth_torusPartial_two i hV).continuous.mul
              (isTorusSmooth_torusPartial_two j hφ2).continuous).mul
              (continuous_torusPartial_two i j hφ2)))
      rw [hgrad_i, setIntegral_torusCube_finset_sum' Finset.univ hint_ij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
    have hgrad_sm : IsTorusSmooth d 1 (torusGradSq φ) := by
      refine ⟨?_, fun x i ↦ ?_⟩
      · refine ContDiff.sum fun j _ ↦ ?_
        exact (isTorusSmooth_torusPartial_two j hφ2).1.pow 2
      · simp only [torusGradSq_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(isTorusSmooth_torusPartial_two j hφ2).2 x i]
    have hdiv_step :
        (∑ i : Fin d, ∫ x in torusCube d, torusPartial i V x * torusPartial i (torusGradSq φ) x) =
        - ∑ i : Fin d, ∫ x in torusCube d,
            torusPartial i (torusPartial i V) x * torusGradSq φ x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_mul_torusPartial i (isTorusSmooth_torusPartial_two i hV) hgrad_sm
    have hlap_eq :
        (∑ i : Fin d, ∫ x in torusCube d,
            torusPartial i (torusPartial i V) x * torusGradSq φ x) =
        ∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x := by
      have hpt : (fun x ↦ torusLaplacian V x * torusGradSq φ x) =
          fun x ↦ ∑ i : Fin d, torusPartial i (torusPartial i V) x * torusGradSq φ x := by
        ext x; rw [torusLaplacian_apply, Finset.sum_mul]
      rw [hpt, setIntegral_torusCube_finset_sum' Finset.univ]
      intro i _
      exact integrableOn_torusCube_cont
        ((continuous_torusPartial_two i i hV).mul (continuous_torusGradSq hφ1))
    rw [hgrad_sum, hdiv_step, hlap_eq]
  have hlhs_expand :
      ∫ x in torusCube d, V x * torusHessNormSq φ x =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x in torusCube d, V x * (torusPartial i (torusPartial j φ) x) ^ 2 := by
    have hpt : (fun x ↦ V x * torusHessNormSq φ x) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, V x * (torusPartial i (torusPartial j φ) x) ^ 2 := by
      ext x
      rw [torusHessNormSq_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hpt, setIntegral_torusCube_finset_sum' Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ setIntegral_torusCube_finset_sum' Finset.univ ?_
      intro j _
      exact integrableOn_torusCube_cont
        (hV.continuous.mul ((continuous_torusPartial_two i j hφ2).pow 2))
    · intro i _
      refine integrableOn_torusCube_finset_sum' Finset.univ fun j _ ↦ ?_
      exact integrableOn_torusCube_cont
        (hV.continuous.mul ((continuous_torusPartial_two i j hφ2).pow 2))
  rw [hlhs_expand]
  simp_rw [hstep1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hswap1 :
      (∑ i : Fin d, ∑ j : Fin d,
        ∫ x in torusCube d,
          V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x) =
      ∑ j : Fin d, ∑ i : Fin d,
        ∫ x in torusCube d,
          V x * torusPartial j φ x * torusPartial i (torusPartial i (torusPartial j φ)) x :=
    Finset.sum_comm
  rw [hswap1, hstep2_sum, hstep3]
  simp_rw [hstep4, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hhess_symm]
  have hswap2 :
      (∑ j : Fin d, ∑ i : Fin d,
        ∫ x in torusCube d,
          torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x in torusCube d,
          torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x :=
    Finset.sum_comm
  rw [hswap2]
  linarith

section Mollification

private noncomputable def stdBump (d : ℕ) (r : ℝ) (hr : 0 < r) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨r / 2, r, div_pos hr two_pos, half_lt_self hr⟩

private noncomputable def torusMollify {d : ℕ} (n : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  ((stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).normed volume ⋆[lsmul ℝ ℝ, volume] φ)

private lemma isTorusSmooth_torusMollify {d : ℕ} (n : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 2 φ) :
    IsTorusSmooth d 3 (torusMollify n φ) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    (stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).normed volume
  have hψ_supp : HasCompactSupport ψ := ContDiffBump.hasCompactSupport_normed _
  have hψ_cd : ContDiff ℝ 3 ψ := ContDiffBump.contDiff_normed _
  have hφ_loc : LocallyIntegrable φ volume := hφ.continuous.locallyIntegrable
  refine ⟨hψ_supp.contDiff_convolution_left (lsmul ℝ ℝ) hψ_cd hφ_loc, fun x j ↦ ?_⟩
  dsimp only [torusMollify, convolution, lsmul_apply, smul_eq_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have harg : x + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1) - t =
      (x - t) + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1) := by abel
  change ψ t * φ (x + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1) - t) = ψ t * φ (x - t)
  rw [harg, hφ.2 (x - t) j]

private lemma hasFDerivAt_torusMollify {d : ℕ} (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (torusMollify n f)
      (∫ t, ((stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)).normed volume t) •
        fderiv ℝ f (x₀ - t))
      x₀ := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x t ↦ ψ t * f (x - t)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x t ↦ ψ t • fderiv ℝ f (x - t)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 b.rOut
  have hK : IsCompact K := isCompact_closedBall 0 b.rOut
  have hψ_supp : ∀ t ∉ K, ψ t = 0 := fun t ht ↦ by
    rw [← Function.notMem_support, ContDiffBump.support_normed_eq]
    exact fun hball ↦ ht (Metric.ball_subset_closedBall hball)
  have hbound : ∃ C : ℝ, ∀ x ∈ Metric.ball x₀ 1, ∀ t : EuclideanSpace ℝ (Fin d),
      ‖F' x t‖ ≤ K.indicator (fun _ ↦ C) t := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖ψ p.2‖ * ‖fderiv ℝ f (p.1 - p.2)‖) :=
      b.continuous_normed.norm.comp continuous_snd |>.mul
        ((hf.continuous_fderiv one_ne_zero).comp (continuous_fst.sub continuous_snd)).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ 1 |>.prod hK).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 0, fun x hx t ↦ ?_⟩
    by_cases ht : t ∈ K
    · rw [Set.indicator_of_mem ht]
      dsimp only [F']
      have h1 : ‖ψ t • fderiv ℝ f (x - t)‖ = ‖ψ t‖ * ‖fderiv ℝ f (x - t)‖ := norm_smul _ _
      rw [h1]
      have hmem : (x, t) ∈ Metric.closedBall x₀ 1 ×ˢ K :=
        ⟨Metric.ball_subset_closedBall hx, ht⟩
      have hle := hC (x, t) hmem
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hle
      exact hle.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem ht]
      dsimp only [F']
      rw [hψ_supp t ht, zero_smul, norm_zero]
  obtain ⟨C, hC⟩ := hbound
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
    refine .of_forall fun x ↦ ?_
    exact (b.continuous_normed.mul
      (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hsupp : HasCompactSupport (F x₀) := by
      refine HasCompactSupport.of_support_subset_isCompact hK fun t ht ↦ ?_
      by_contra hnt
      apply ht
      simp [F, hψ_supp t hnt]
    exact (b.continuous_normed.mul
      (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hsupp
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (b.continuous_normed.smul ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound_int : Integrable (K.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ C)) volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  have hdiff : ∀ᵐ t ∂volume, ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (F · t) (F' x t) x := .of_forall fun t x _ ↦ by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).sub_const t
    have hf_sub : HasFDerivAt (fun y ↦ f (y - t)) (fderiv ℝ f (x - t)) x := by
      have hc := ((hf.differentiable one_ne_zero (x - t)).hasFDerivAt).comp x hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
    exact hf_sub.const_mul (ψ t)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas (.of_forall fun t x hx ↦ hC x hx t) hbound_int hdiff
  have hconv_eq : torusMollify n f = fun x ↦ ∫ t, F x t := by
    ext x
    simp only [torusMollify, convolution, lsmul_apply, smul_eq_mul, F, ψ, b]
  rw [hconv_eq]
  exact hres

private lemma torusPartial_torusMollify {d : ℕ} (n : ℕ) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    torusPartial j (torusMollify n f) = torusMollify n (torusPartial j f) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j 1)
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b.rOut) :=
    isCompact_closedBall 0 b.rOut
  have hψ_supp : ∀ t ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b.rOut, ψ t = 0 :=
    fun t ht ↦ by
      rw [← Function.notMem_support, ContDiffBump.support_normed_eq]
      exact fun hball ↦ ht (Metric.ball_subset_closedBall hball)
  ext x
  have hfd := hasFDerivAt_torusMollify n hf x
  rw [torusPartial_apply, hfd.fderiv]
  have hint : Integrable (fun t ↦ ψ t • fderiv ℝ f (x - t)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact b.continuous_normed.smul
        ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
    · refine HasCompactSupport.of_support_subset_isCompact hK fun t ht ↦ ?_
      by_contra hnt
      apply ht
      simp [hψ_supp t hnt]
  rw [ContinuousLinearMap.integral_apply hint ej]
  simp only [torusMollify, convolution, lsmul_apply, smul_eq_mul,
    smul_apply, torusPartial_apply, ej]
  rfl

private lemma tendsto_torusMollify_pt {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ torusMollify n g x) atTop (𝓝 (g x)) := by
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  have hb_lim : Tendsto (fun n : ℕ ↦ (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ContDiffBump.convolution_tendsto_right_of_continuous hb_lim hg x

private lemma torusMollify_le_bound {d : ℕ} (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    |torusMollify n g x| ≤ C := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    stdBump d ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hmul : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖b.normed volume t * g (x - t)‖ ≤ b.normed volume t * C := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hC (x - t)) (b.nonneg_normed t)
  have hint_const : Integrable (fun t ↦ b.normed volume t * C) volume :=
    (b.integrable_normed).mul_const C
  have hconv_le : ‖∫ t, b.normed volume t * g (x - t)‖ ≤
      ∫ t, b.normed volume t * C :=
    norm_integral_le_of_norm_le hint_const (.of_forall hmul)
  have hint_eq : ∫ t, b.normed volume t * C = C := by
    rw [integral_mul_const, b.integral_normed, one_mul]
  rw [hint_eq] at hconv_le
  simpa only [torusMollify, convolution, lsmul_apply, smul_eq_mul, Real.norm_eq_abs] using hconv_le

private lemma isPeriodicTorus_add_int_smul {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsPeriodicTorus d g)
    (s : Finset (Fin d)) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    g (x + ∑ j ∈ s, ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)) = g x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← add_assoc]
    have hstep : ∀ (m : ℤ) (y : EuclideanSpace ℝ (Fin d)),
        g (y + ((m : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)) = g y := by
      intro m y
      induction m using Int.induction_on with
      | zero => simp
      | succ a iha =>
        have hrew : y + ((((a : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) •
            WithLp.toLp 2 (Pi.single j 1) =
            (y + (((a : ℤ) : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)) +
              (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1) := by
          push_cast; module
        rw [hrew, hg _ j]
        exact iha
      | pred a iha =>
        have hrew : y + (((-(a : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) •
            WithLp.toLp 2 (Pi.single j 1) + (2 * Real.pi) • WithLp.toLp 2 (Pi.single j 1) =
            y + (((-(a : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1) := by
          push_cast; module
        have hper := hg (y + (((-(a : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) •
          WithLp.toLp 2 (Pi.single j 1)) j
        rw [hrew] at hper
        exact hper.symm.trans iha
    rw [ih, hstep]

private lemma periodic_bounded {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : IsPeriodicTorus d g) (hg_cont : Continuous g) :
    ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d), |g y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨C, fun y ↦ ?_⟩
  let k : Fin d → ℤ := fun j ↦ ⌊(y.ofLp j + Real.pi) / (2 * Real.pi)⌋
  let z : EuclideanSpace ℝ (Fin d) :=
    y + ∑ j : Fin d, (((-k j : ℤ) : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)
  have hz_eq : z = WithLp.toLp 2 (fun j ↦ y.ofLp j - (k j : ℝ) * (2 * Real.pi)) := by
    ext j
    simp only [z, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]; ring
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hz_cube : z ∈ torusCube d := by
    rw [hz_eq]
    intro j
    simp only [Set.mem_Icc]
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hfl := Int.floor_le ((y.ofLp j + Real.pi) / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one ((y.ofLp j + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    constructor <;> linarith
  have hgz : g z = g y := isPeriodicTorus_add_int_smul hg_per Finset.univ (fun j ↦ -k j) y
  rw [← hgz]
  simpa only [Real.norm_eq_abs] using hC z hz_cube

end Mollification

/-- **Weighted Bochner identity on $\mathbb{T}^d$** (`Huang-Ye.tex` lines 332–345):
for $V \in C^2(\mathbb{T}^d)$ and $\varphi \in C^2(\mathbb{T}^d)$,
$$\int_{\mathbb{T}^d} V |\nabla^2 \varphi|^2\,dx =
\int_{\mathbb{T}^d} V |\Delta \varphi|^2\,dx -
\sum_{i,j=1}^d \int_{\mathbb{T}^d} V_{x_i x_j}\varphi_{x_i}\varphi_{x_j}\,dx +
\int_{\mathbb{T}^d} \Delta V |\nabla \varphi|^2\,dx.$$ -/
theorem weighted_bochner {d : ℕ}
    {V φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsTorusSmooth d 2 V) (hφ : IsTorusSmooth d 2 φ) :
    ∫ x in torusCube d, V x * torusHessNormSq φ x =
      (∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2) -
        (∑ i : Fin d, ∑ j : Fin d,
          ∫ x in torusCube d,
            torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) +
        ∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x := by
  let φₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ torusMollify n φ
  have hφₙ_sm : ∀ n, IsTorusSmooth d 3 (φₙ n) := fun n ↦ isTorusSmooth_torusMollify n hφ
  have hboch : ∀ n,
      ∫ x in torusCube d, V x * torusHessNormSq (φₙ n) x =
        (∫ x in torusCube d, V x * (torusLaplacian (φₙ n) x) ^ 2) -
          (∑ i : Fin d, ∑ j : Fin d,
            ∫ x in torusCube d,
              torusPartial i (torusPartial j V) x * torusPartial i (φₙ n) x *
                torusPartial j (φₙ n) x) +
          ∫ x in torusCube d, torusLaplacian V x * torusGradSq (φₙ n) x :=
    fun n ↦ weighted_bochner_smooth3 hV (hφₙ_sm n)
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.1.of_le (by decide)
  have hpart1 : ∀ (n : ℕ) (i : Fin d), torusPartial i (φₙ n) = torusMollify n (torusPartial i φ) :=
    fun n i ↦ torusPartial_torusMollify n i hφ_cd1
  have hpart2 : ∀ (n : ℕ) (i j : Fin d),
      torusPartial i (torusPartial j (φₙ n)) = torusMollify n (torusPartial i (torusPartial j φ)) :=
    fun n i j ↦ by
      rw [hpart1 n j]
      exact torusPartial_torusMollify n i (isTorusSmooth_torusPartial_two j hφ).1
  obtain ⟨CV, hCV⟩ := periodic_bounded hV.2 hV.continuous
  obtain ⟨CLV, hCLV⟩ := periodic_bounded
    ((fun x k ↦ by
      simp only [torusLaplacian_apply]
      exact Finset.sum_congr rfl fun j _ ↦
        ((isTorusSmooth_torusPartial_two j hV).torusPartial (k := 0) j).2 x k))
    (continuous_torusLaplacian hV)
  have hCH_ij : ∀ i j : Fin d, ∃ C : ℝ, ∀ y, |torusPartial i (torusPartial j V) y| ≤ C :=
    fun i j ↦ periodic_bounded
      ((isTorusSmooth_torusPartial_two j hV).torusPartial (k := 0) i).2
      (continuous_torusPartial_two i j hV)
  choose CV_ij hCV_ij using hCH_ij
  have hCφ_i : ∀ i : Fin d, ∃ C : ℝ, ∀ y, |torusPartial i φ y| ≤ C := fun i ↦
    periodic_bounded (isTorusSmooth_torusPartial_two i hφ).2
      (isTorusSmooth_torusPartial_two i hφ).continuous
  choose Cφ_i hCφ_i using hCφ_i
  have hCφ_ij : ∀ i j : Fin d, ∃ C : ℝ, ∀ y, |torusPartial i (torusPartial j φ) y| ≤ C :=
    fun i j ↦ periodic_bounded
      ((isTorusSmooth_torusPartial_two j hφ).torusPartial (k := 0) i).2
      (continuous_torusPartial_two i j hφ)
  choose Cφ_ij hCφ_ij using hCφ_ij
  have hlim_part1 : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ torusPartial i (φₙ n) x) atTop (𝓝 (torusPartial i φ x)) := by
    intro i x
    simpa only [hpart1 _ i] using
      tendsto_torusMollify_pt (isTorusSmooth_torusPartial_two i hφ).continuous x
  have hlim_part2 : ∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n ↦ torusPartial i (torusPartial j (φₙ n)) x) atTop
        (𝓝 (torusPartial i (torusPartial j φ) x)) := by
    intro i j x
    simpa only [hpart2 _ i j] using tendsto_torusMollify_pt (continuous_torusPartial_two i j hφ) x
  have hbound_part1 : ∀ (n : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      |torusPartial i (φₙ n) x| ≤ Cφ_i i := fun n i x ↦ by
    rw [hpart1 n i]
    exact torusMollify_le_bound n (hCφ_i i) x
  have hbound_part2 : ∀ (n : ℕ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      |torusPartial i (torusPartial j (φₙ n)) x| ≤ Cφ_ij i j := fun n i j x ↦ by
    rw [hpart2 n i j]
    exact torusMollify_le_bound n (hCφ_ij i j) x
  have hmeas_cube : volume (torusCube d) ≠ ⊤ := (isCompact_torusCube d).measure_lt_top.ne
  have hlim_lhs :
      Tendsto (fun n ↦ ∫ x in torusCube d, V x * torusHessNormSq (φₙ n) x) atTop
        (𝓝 (∫ x in torusCube d, V x * torusHessNormSq φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ |CV| * ∑ i : Fin d, ∑ j : Fin d, (Cφ_ij i j) ^ 2) ?_
      (integrableOn_const (C := |CV| * ∑ i : Fin d, ∑ j : Fin d, (Cφ_ij i j) ^ 2) hmeas_cube)
      ?_ ?_
    · intro n
      exact (hV.continuous.mul
        (continuous_torusHessNormSq ((hφₙ_sm n).of_le (by decide)))).aestronglyMeasurable
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hCV' : |V x| ≤ |CV| := (hCV x).trans (le_abs_self CV)
      have hh_abs : |torusHessNormSq (φₙ n) x| = torusHessNormSq (φₙ n) x :=
        abs_of_nonneg (torusHessNormSq_nonneg (φₙ n) x)
      rw [hh_abs, torusHessNormSq_apply]
      refine mul_le_mul hCV' ?_ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _) (abs_nonneg _)
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound_part2 n i j x) 2
    · refine .of_forall fun x ↦ ?_
      refine tendsto_const_nhds.mul ?_
      simp only [torusHessNormSq_apply]
      exact tendsto_finset_sum' Finset.univ fun i _ ↦
        tendsto_finset_sum' Finset.univ fun j _ ↦ (hlim_part2 i j x).pow 2
  have hlim_lap :
      Tendsto (fun n ↦ ∫ x in torusCube d, V x * (torusLaplacian (φₙ n) x) ^ 2) atTop
        (𝓝 (∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ |CV| * (∑ j : Fin d, |Cφ_ij j j|) ^ 2) ?_
      (integrableOn_const (C := |CV| * (∑ j : Fin d, |Cφ_ij j j|) ^ 2) hmeas_cube) ?_ ?_
    · intro n
      exact (hV.continuous.mul
        ((continuous_torusLaplacian ((hφₙ_sm n).of_le (by decide))).pow 2)).aestronglyMeasurable
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (torusLaplacian (φₙ n) x))]
      refine mul_le_mul ((hCV x).trans (le_abs_self CV)) ?_ (sq_nonneg _) (abs_nonneg _)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [torusLaplacian_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ (hbound_part2 n j j x).trans (le_abs_self _))
    · refine .of_forall fun x ↦ ?_
      refine tendsto_const_nhds.mul ?_
      simp only [torusLaplacian_apply]
      exact (tendsto_finset_sum' Finset.univ fun j _ ↦ hlim_part2 j j x).pow 2
  have hlim_hess_ij : ∀ i j : Fin d,
      Tendsto (fun n ↦ ∫ x in torusCube d,
          torusPartial i (torusPartial j V) x * torusPartial i (φₙ n) x *
            torusPartial j (φₙ n) x)
        atTop
        (𝓝 (∫ x in torusCube d,
          torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x)) := by
    intro i j
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ |CV_ij i j| * |Cφ_i i| * |Cφ_i j|) ?_
      (integrableOn_const (C := |CV_ij i j| * |Cφ_i i| * |Cφ_i j|) hmeas_cube) ?_ ?_
    · intro n
      have hsm1 := (isTorusSmooth_torusPartial_two i ((hφₙ_sm n).of_le (by decide))).continuous
      have hsm2 := (isTorusSmooth_torusPartial_two j ((hφₙ_sm n).of_le (by decide))).continuous
      exact (((continuous_torusPartial_two i j hV).mul hsm1).mul hsm2).aestronglyMeasurable
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul ((hCV_ij i j x).trans (le_abs_self _))
        ((hbound_part1 n i x).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
        ((hbound_part1 n j x).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
    · refine .of_forall fun x ↦ ?_
      exact (tendsto_const_nhds.mul (hlim_part1 i x)).mul (hlim_part1 j x)
  have hlim_grad :
      Tendsto (fun n ↦ ∫ x in torusCube d, torusLaplacian V x * torusGradSq (φₙ n) x) atTop
        (𝓝 (∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ |CLV| * ∑ i : Fin d, (Cφ_i i) ^ 2) ?_
      (integrableOn_const (C := |CLV| * ∑ i : Fin d, (Cφ_i i) ^ 2) hmeas_cube) ?_ ?_
    · intro n
      exact ((continuous_torusLaplacian hV).mul
        (continuous_torusGradSq ((hφₙ_sm n).of_le (by decide)))).aestronglyMeasurable
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusGradSq_nonneg (φₙ n) x),
        torusGradSq_apply]
      refine mul_le_mul ((hCLV x).trans (le_abs_self _)) ?_
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (abs_nonneg _)
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound_part1 n i x) 2
    · refine .of_forall fun x ↦ ?_
      refine tendsto_const_nhds.mul ?_
      simp only [torusGradSq_apply]
      exact tendsto_finset_sum' Finset.univ fun i _ ↦ (hlim_part1 i x).pow 2
  have hlim_rhs :
      Tendsto (fun n ↦
        (∫ x in torusCube d, V x * (torusLaplacian (φₙ n) x) ^ 2) -
          (∑ i : Fin d, ∑ j : Fin d,
            ∫ x in torusCube d,
              torusPartial i (torusPartial j V) x * torusPartial i (φₙ n) x *
                torusPartial j (φₙ n) x) +
          ∫ x in torusCube d, torusLaplacian V x * torusGradSq (φₙ n) x) atTop
        (𝓝 ((∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2) -
          (∑ i : Fin d, ∑ j : Fin d,
            ∫ x in torusCube d,
              torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) +
          ∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x)) :=
    ((hlim_lap.sub (tendsto_finset_sum' Finset.univ fun i _ ↦
      tendsto_finset_sum' Finset.univ fun j _ ↦ hlim_hess_ij i j)).add hlim_grad)
  have heq : (fun n ↦ ∫ x in torusCube d, V x * torusHessNormSq (φₙ n) x) =
      fun n ↦
        (∫ x in torusCube d, V x * (torusLaplacian (φₙ n) x) ^ 2) -
          (∑ i : Fin d, ∑ j : Fin d,
            ∫ x in torusCube d,
              torusPartial i (torusPartial j V) x * torusPartial i (φₙ n) x *
                torusPartial j (φₙ n) x) +
          ∫ x in torusCube d, torusLaplacian V x * torusGradSq (φₙ n) x :=
    funext hboch
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end WeightedBochner

section SecondOrderRellich

/-- **Second-order weighted Rellich identity with general vector field**
(`Huang-Ye.tex` Lemma 2.1, `\eqref{hardy2F}`, lines 288–295 and 321–331):
for $V \in C^2(\mathbb{T}^d)$, $\vec{F} \in C^1(\mathbb{T}^d, \mathbb{R}^d)$, and
$\varphi \in C^2(\mathbb{T}^d)$,
$$\int_{\mathbb{T}^d} V |\Delta \varphi|^2\,dx =
\int_{\mathbb{T}^d} (\mathrm{div}(V \vec{F}) - V |\vec{F}|^2 - \Delta V) |\nabla \varphi|^2\,dx
+ \sum_{i,j=1}^d \int_{\mathbb{T}^d} V_{x_i x_j} \varphi_{x_i} \varphi_{x_j}\,dx
+ \int_{\mathbb{T}^d} V |\nabla^2 \varphi + \vec{F} \otimes \nabla \varphi|^2\,dx.$$ -/
theorem weighted_rellich_vectorField {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsTorusSmooth d 2 V) (hF : ∀ j : Fin d, IsTorusSmooth d 1 (F j))
    (hφ : IsTorusSmooth d 2 φ) :
    ∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2 =
      (∫ x in torusCube d,
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x -
          torusLaplacian V x) * torusGradSq φ x) +
      (∑ i : Fin d, ∑ j : Fin d,
        ∫ x in torusCube d,
          torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) +
      ∫ x in torusCube d, V x * torusMatVecTensorNormSq d F φ x := by
  have hV1 : IsTorusSmooth d 1 V := hV.of_le (by decide)
  have hφ1 : IsTorusSmooth d 1 φ := hφ.of_le (by decide)
  have hφi_diff : ∀ j : Fin d, Differentiable ℝ (torusPartial j φ) := fun j ↦
    (isTorusSmooth_torusPartial_two j hφ).differentiable le_rfl
  have hgrad_sm : IsTorusSmooth d 1 (torusGradSq φ) := by
    refine ⟨?_, fun x i ↦ ?_⟩
    · refine ContDiff.sum fun j _ ↦ (isTorusSmooth_torusPartial_two j hφ).1.pow 2
    · simp only [torusGradSq_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(isTorusSmooth_torusPartial_two j hφ).2 x i]
  have hibp_grad :
      ∑ i : Fin d, ∫ x in torusCube d,
          (V x * F i x) * torusPartial i (torusGradSq φ) x =
        - ∫ x in torusCube d,
            torusDiv d (fun i y ↦ V y * F i y) x * torusGradSq φ x := by
    have hdiv := integral_torusDiv_mul (fun i ↦ hV1.mul (hF i)) hgrad_sm
    linarith
  have hcross_expand :
      ∫ x in torusCube d,
        ∑ i : Fin d, ∑ j : Fin d,
          2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x =
      ∑ i : Fin d, ∫ x in torusCube d,
        (V x * F i x) * torusPartial i (torusGradSq φ) x := by
    have hpt :
        (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) =
        fun x ↦ ∑ i : Fin d, (V x * F i x) * torusPartial i (torusGradSq φ) x := by
      ext x
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgs : torusGradSq φ = fun y ↦ ∑ j : Fin d, (torusPartial j φ y) ^ 2 :=
        funext (torusGradSq_apply φ)
      rw [hgs, torusPartial_sum (f := fun j y ↦ (torusPartial j φ y) ^ 2)
        i Finset.univ (fun j _ y ↦ (hφi_diff j y).pow 2) x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [torusPartial_pow i (hφi_diff j) 2 x]
      simp only [Nat.cast_ofNat]
      ring
    rw [hpt, setIntegral_torusCube_finset_sum' Finset.univ]
    intro i _
    exact integrableOn_torusCube_cont
      ((hV.continuous.mul (hF i).continuous).mul
        ((hgrad_sm.torusPartial (k := 0) i).continuous))
  have htensor_expand :
      ∫ x in torusCube d, V x * torusMatVecTensorNormSq d F φ x =
        (∫ x in torusCube d, V x * torusHessNormSq φ x) +
        (∫ x in torusCube d,
          ∑ i : Fin d, ∑ j : Fin d,
            2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) +
        ∫ x in torusCube d, V x * torusVecNormSq d F x * torusGradSq φ x := by
    have hpt : (fun x ↦ V x * torusMatVecTensorNormSq d F φ x) =
        fun x ↦ (V x * torusHessNormSq φ x +
          ∑ i : Fin d, ∑ j : Fin d,
            2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) +
          V x * torusVecNormSq d F x * torusGradSq φ x := by
      ext x
      simp only [torusMatVecTensorNormSq_apply, torusHessNormSq_apply, torusVecNormSq_apply,
        torusGradSq_apply]
      have hinner : ∀ i : Fin d,
          V x * (∑ j : Fin d,
              (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2) =
          (∑ j : Fin d, V x * (torusPartial i (torusPartial j φ) x) ^ 2 +
            ∑ j : Fin d,
              2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) +
            V x * (F i x) ^ 2 * ∑ j : Fin d, (torusPartial j φ x) ^ 2 := by
        intro i
        rw [Finset.mul_sum]
        have hsq : ∀ j : Fin d,
            V x * (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2 =
            (V x * (torusPartial i (torusPartial j φ) x) ^ 2 +
              2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) +
              V x * (F i x) ^ 2 * (torusPartial j φ x) ^ 2 := fun j ↦ by ring
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        V x * ∑ i : Fin d, ∑ j : Fin d,
            (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2
            = ∑ i : Fin d, V x * ∑ j : Fin d,
                (torusPartial i (torusPartial j φ) x + F i x * torusPartial j φ x) ^ 2 :=
              Finset.mul_sum _ _ _
        _ = (∑ i : Fin d, ∑ j : Fin d, V x * (torusPartial i (torusPartial j φ) x) ^ 2 +
              ∑ i : Fin d, ∑ j : Fin d,
                2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) +
              ∑ i : Fin d, V x * (F i x) ^ 2 * ∑ j : Fin d, (torusPartial j φ x) ^ 2 := by
            simp_rw [hinner, Finset.sum_add_distrib]
        _ = (V x * ∑ i : Fin d, ∑ j : Fin d, (torusPartial i (torusPartial j φ) x) ^ 2 +
              ∑ i : Fin d, ∑ j : Fin d,
                2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x) +
              V x * (∑ i : Fin d, (F i x) ^ 2) * ∑ j : Fin d, (torusPartial j φ x) ^ 2 := by
            congr 1
            · congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
            · rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hint1 : IntegrableOn (fun x ↦ V x * torusHessNormSq φ x) (torusCube d) volume :=
      integrableOn_torusCube_cont (hV.continuous.mul (continuous_torusHessNormSq hφ))
    have hint2 : IntegrableOn
        (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          2 * V x * F i x * torusPartial j φ x * torusPartial i (torusPartial j φ) x)
        (torusCube d) volume := by
      refine integrableOn_torusCube_finset_sum' Finset.univ fun i _ ↦
        integrableOn_torusCube_finset_sum' Finset.univ fun j _ ↦
          integrableOn_torusCube_cont ?_
      exact (((((continuous_const.mul hV.continuous).mul (hF i).continuous).mul
        (isTorusSmooth_torusPartial_two j hφ).continuous).mul
        (continuous_torusPartial_two i j hφ)))
    have hint3 : IntegrableOn (fun x ↦ V x * torusVecNormSq d F x * torusGradSq φ x)
        (torusCube d) volume := by
      refine integrableOn_torusCube_cont ((hV.continuous.mul ?_).mul (continuous_torusGradSq hφ1))
      exact continuous_finset_sum'' Finset.univ fun i _ ↦ (hF i).continuous.pow 2
    rw [hpt]
    exact (integral_add (hint1.add hint2) hint3).trans
      (congrArg (· + _) (integral_add hint1 hint2))
  have hboch := weighted_bochner hV hφ
  have hsplit_main :
      ∫ x in torusCube d,
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x -
          torusLaplacian V x) * torusGradSq φ x =
      (∫ x in torusCube d, torusDiv d (fun j y ↦ V y * F j y) x * torusGradSq φ x) -
        (∫ x in torusCube d, V x * torusVecNormSq d F x * torusGradSq φ x) -
        ∫ x in torusCube d, torusLaplacian V x * torusGradSq φ x := by
    have hpt : (fun x ↦ (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x -
          torusLaplacian V x) * torusGradSq φ x) =
        fun x ↦ (torusDiv d (fun j y ↦ V y * F j y) x * torusGradSq φ x -
          V x * torusVecNormSq d F x * torusGradSq φ x) -
          torusLaplacian V x * torusGradSq φ x := funext fun x ↦ by ring
    have hintA : IntegrableOn
        (fun x ↦ torusDiv d (fun j y ↦ V y * F j y) x * torusGradSq φ x)
        (torusCube d) volume := by
      refine integrableOn_torusCube_cont (Continuous.mul ?_ (continuous_torusGradSq hφ1))
      exact continuous_finset_sum'' Finset.univ fun j _ ↦
        ((hV1.mul (hF j)).torusPartial (k := 0) j).continuous
    have hintB : IntegrableOn (fun x ↦ V x * torusVecNormSq d F x * torusGradSq φ x)
        (torusCube d) volume := by
      refine integrableOn_torusCube_cont ((hV.continuous.mul ?_).mul (continuous_torusGradSq hφ1))
      exact continuous_finset_sum'' Finset.univ fun i _ ↦ (hF i).continuous.pow 2
    have hintC : IntegrableOn (fun x ↦ torusLaplacian V x * torusGradSq φ x)
        (torusCube d) volume :=
      integrableOn_torusCube_cont ((continuous_torusLaplacian hV).mul (continuous_torusGradSq hφ1))
    rw [hpt]
    exact (integral_sub (hintA.sub hintB) hintC).trans
      (congrArg (· - _) (integral_sub hintA hintB))
  rw [htensor_expand, hcross_expand, hibp_grad, hboch, hsplit_main]
  ring

/-- **Second-order weighted Rellich identity for $\vec{F} = -\nabla f / f$**
(`Huang-Ye.tex` Lemma 2.1, `\eqref{rellich}`, lines 304–310):
for $V, f, \varphi \in C^2(\mathbb{T}^d)$ with $\mathrm{supp}(\varphi) \subset\subset \{f \neq 0\}$,
$$\int_{\mathbb{T}^d} V |\Delta \varphi|^2\,dx =
-\int_{\mathbb{T}^d} \left[\frac{\mathrm{div}(V \nabla f)}{f} + \Delta V\right]
|\nabla \varphi|^2\,dx +
\sum_{i,j=1}^d \int_{\mathbb{T}^d} V_{x_i x_j} \varphi_{x_i} \varphi_{x_j}\,dx +
\int_{\mathbb{T}^d} V \left|\nabla^2 \varphi -
\frac{\nabla f \otimes \nabla \varphi}{f}\right|^2\,dx.$$ -/
theorem weighted_rellich_positive_weight {d : ℕ}
    {V f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsTorusSmooth d 2 V) (hf : IsTorusSmooth d 2 f)
    (hsupp : tsupport φ ⊆ {x | f x ≠ 0})
    (hφ : IsTorusSmooth d 2 φ) :
    ∫ x in torusCube d, V x * (torusLaplacian φ x) ^ 2 =
      (- ∫ x in torusCube d,
          (torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x +
            torusLaplacian V x) * torusGradSq φ x) +
      (∑ i : Fin d, ∑ j : Fin d,
        ∫ x in torusCube d,
          torusPartial i (torusPartial j V) x * torusPartial i φ x * torusPartial j φ x) +
      ∫ x in torusCube d,
        V x * torusMatVecTensorNormSq d
          (fun j y ↦ -(torusPartial j f y / f y)) φ x := by
  obtain ⟨F, hF, hF_eq⟩ := exists_torusSmooth_neg_grad_div_on_tsupport hf hφ.2 hsupp
  have hV1 : IsTorusSmooth d 1 V := hV.of_le (by decide)
  have hf1 : IsTorusSmooth d 1 f := hf.of_le (by decide)
  have hmain := weighted_rellich_vectorField hV hF hφ
  have hcoeff : ∀ x ∈ tsupport φ,
      torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x =
        -(torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x) := by
    intro x hx
    have hfx : f x ≠ 0 := hsupp hx
    have hterm : ∀ j : Fin d,
        torusPartial j (fun y ↦ V y * F j y) x =
          -(torusPartial j (fun y ↦ V y * torusPartial j f y) x / f x) +
            V x * (F j x) ^ 2 := by
      intro j
      have hFx : F j x = -(torusPartial j f x / f x) := (hF_eq x hx j).eq_of_nhds
      have hfun : (fun y ↦ V y * F j y) =ᶠ[𝓝 x]
          fun y ↦ -((V y * torusPartial j f y) / f y) :=
        (hF_eq x hx j).mono fun y hy ↦ by
          dsimp only at hy ⊢
          rw [hy]
          ring
      have hnum_diff : Differentiable ℝ (fun y ↦ V y * torusPartial j f y) :=
        (hV1.differentiable le_rfl).mul
          ((isTorusSmooth_torusPartial_two j hf).differentiable le_rfl)
      have hderiv_eq : torusPartial j (fun y ↦ V y * F j y) x =
          torusPartial j (fun y ↦ -((V y * torusPartial j f y) / f y)) x := by
        simp only [torusPartial_apply, hfun.fderiv_eq]
      rw [hderiv_eq, torusPartial_neg,
        torusPartial_div j hnum_diff (hf1.differentiable le_rfl) x hfx, hFx]
      field_simp
      ring
    simp only [torusDiv_apply, torusVecNormSq_apply, hterm, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
    ring
  have h1 :
      ∫ x in torusCube d,
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x -
          torusLaplacian V x) * torusGradSq φ x =
      - ∫ x in torusCube d,
          (torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x +
            torusLaplacian V x) * torusGradSq φ x := by
    have hpt : (fun x ↦
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x -
          torusLaplacian V x) * torusGradSq φ x) =
        fun x ↦ -((torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x +
          torusLaplacian V x) * torusGradSq φ x) := by
      ext x
      by_cases hx : x ∈ tsupport φ
      · rw [hcoeff x hx]
        ring
      · have hgrad0 : torusGradSq φ x = 0 := by
          rw [torusGradSq_apply]
          simp_rw [torusPartial_eq_zero_of_notMem_tsupport _ hx]
          simp
        rw [hgrad0]
        ring
    rw [hpt, integral_neg]
  have h2 :
      ∫ x in torusCube d, V x * torusMatVecTensorNormSq d F φ x =
      ∫ x in torusCube d,
        V x * torusMatVecTensorNormSq d (fun j y ↦ -(torusPartial j f y / f y)) φ x := by
    congr 1
    ext x
    congr 1
    simp only [torusMatVecTensorNormSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ tsupport φ
    · have hFi : F i x = -(torusPartial i f x / f x) := (hF_eq x hx i).eq_of_nhds
      rw [hFi]
    · have hd0 : torusPartial j φ x = 0 := torusPartial_eq_zero_of_notMem_tsupport j hx
      rw [hd0]
      simp
  exact hmain.trans (by rw [h1, h2])

end SecondOrderRellich

end Papers.arxiv_2607_23057
