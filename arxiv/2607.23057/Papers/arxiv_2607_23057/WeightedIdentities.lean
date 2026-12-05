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

public import Papers.arxiv_2607_23057.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted Hardy–Rellich Identities and Weight Calculus on the Torus

Pointwise differential calculus for the anisotropic weights $\omega$ and $\rho$, periodic
integration by parts on $\mathbb{T}^d = [-\pi, \pi]^d$, and the first- and second-order
weighted Hardy–Rellich identities of Huang and Ye (`arXiv:2607.23057v1`).

## Main declarations

* `Papers.arxiv_2607_23057.torusPartial_torusWeight`, `torusGradSq_torusWeight`,
  `torusGradSq_torusWeight_le`, `torusPartial_second_torusWeight`, `torusLaplacian_torusWeight`,
  `normTorusWeight_mem_Icc`, `torusGradSq_normTorusWeight_le`, `torusLaplacian_normTorusWeight`:
  pointwise gradient and Laplacian identities and bounds for $\omega$ and $\rho$.
* `Papers.arxiv_2607_23057.torusDiv`, `torusVecNormSq`, `integral_torusPartial_eq_zero`,
  `integral_mul_torusPartial`, `integral_torusDiv_mul`: divergence, vector-field norm squared,
  and periodic integration by parts on $[-\pi, \pi]^d$.
* `Papers.arxiv_2607_23057.weighted_hardy_vectorField`,
  `Papers.arxiv_2607_23057.weighted_hardy_positive_weight`: first-order weighted Hardy
  identities (`\eqref{hardy1F}` and `\eqref{hardy1}` of Lemma 2.1).
* `Papers.arxiv_2607_23057.torusHessian_torusWeight_pow_bound`: pointwise Hessian quadratic
  form bound for $\omega^\gamma$ ($\gamma \ge 1$).

## Source correspondence

* Pointwise estimates for $\omega$ and $\rho$: `Huang-Ye.tex` lines 399–408 (`\eqref{estomega}`,
  `\eqref{estrho}`) and lines 594–618.
* First-order weighted Hardy identities (`\label{HardyF,hardy1F}`, `\eqref{hardy1}`):
  `Huang-Ye.tex` lines 281–287 and 298–302.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23057

open scoped ContDiff

section TorusCalculus

/-- The divergence $\mathrm{div}\,G(x) = \sum_{j=1}^d \partial_{x_j} G_j(x)$ of a vector field
$G : \mathbb{R}^d \to \mathbb{R}^d$. -/
@[expose] noncomputable def torusDiv (d : ℕ) (G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, torusPartial j (G j) x

theorem torusDiv_def (d : ℕ) :
    torusDiv d = fun G x ↦ ∑ j : Fin d, torusPartial j (G j) x :=
  rfl

@[simp]
theorem torusDiv_apply (d : ℕ) (G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusDiv d G x = ∑ j : Fin d, torusPartial j (G j) x :=
  rfl

/-- The squared Euclidean norm $|F(x)|^2 = \sum_{j=1}^d (F_j(x))^2$ of a vector field
$F : \mathbb{R}^d \to \mathbb{R}^d$. -/
@[expose] def torusVecNormSq (d : ℕ) (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, (F j x) ^ 2

theorem torusVecNormSq_def (d : ℕ) :
    torusVecNormSq d = fun F x ↦ ∑ j : Fin d, (F j x) ^ 2 :=
  rfl

@[simp]
theorem torusVecNormSq_apply (d : ℕ) (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusVecNormSq d F x = ∑ j : Fin d, (F j x) ^ 2 :=
  rfl

theorem torusVecNormSq_nonneg (d : ℕ) (F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ torusVecNormSq d F x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem IsTorusSmooth.add {d : ℕ} {k : ℕ∞ω}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusSmooth d k f) (hg : IsTorusSmooth d k g) :
    IsTorusSmooth d k (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun x j ↦ ?_⟩
  simp only [hf.2 x j, hg.2 x j]

theorem IsTorusSmooth.sub {d : ℕ} {k : ℕ∞ω}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusSmooth d k f) (hg : IsTorusSmooth d k g) :
    IsTorusSmooth d k (fun x ↦ f x - g x) := by
  refine ⟨hf.1.sub hg.1, fun x j ↦ ?_⟩
  simp only [hf.2 x j, hg.2 x j]

theorem IsTorusSmooth.neg {d : ℕ} {k : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d k f) :
    IsTorusSmooth d k (fun x ↦ -f x) := by
  refine ⟨hf.1.neg, fun x j ↦ ?_⟩
  simp only [hf.2 x j]

theorem IsTorusSmooth.mul {d : ℕ} {k : ℕ∞ω}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusSmooth d k f) (hg : IsTorusSmooth d k g) :
    IsTorusSmooth d k (fun x ↦ f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun x j ↦ ?_⟩
  simp only [hf.2 x j, hg.2 x j]

theorem IsTorusSmooth.const_mul {d : ℕ} {k : ℕ∞ω} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d k f) :
    IsTorusSmooth d k (fun x ↦ c * f x) := by
  refine ⟨contDiff_const.mul hf.1, fun x j ↦ ?_⟩
  simp only [hf.2 x j]

theorem IsTorusSmooth.div {d : ℕ} {k : ℕ∞ω}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusSmooth d k f) (hg : IsTorusSmooth d k g)
    (hg_ne : ∀ x, g x ≠ 0) :
    IsTorusSmooth d k (fun x ↦ f x / g x) := by
  refine ⟨hf.1.div hg.1 hg_ne, fun x j ↦ ?_⟩
  simp only [hf.2 x j, hg.2 x j]

theorem IsTorusSmooth.pow {d : ℕ} {k : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d k f) (n : ℕ) :
    IsTorusSmooth d k (fun x ↦ (f x) ^ n) := by
  refine ⟨hf.1.pow n, fun x j ↦ ?_⟩
  simp only [hf.2 x j]

theorem IsTorusSmooth.of_le {d : ℕ} {m n : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d n f) (hmn : m ≤ n) :
    IsTorusSmooth d m f :=
  ⟨hf.1.of_le hmn, hf.2⟩

theorem IsTorusSmooth.differentiable {d : ℕ} {k : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d k f) (hk : 1 ≤ k) :
    Differentiable ℝ f :=
  hf.1.differentiable (ne_of_gt (lt_of_lt_of_le (by decide) hk))

theorem IsTorusSmooth.continuous {d : ℕ} {k : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d k f) :
    Continuous f :=
  hf.1.continuous

theorem IsTorusSmooth.torusPartial {d : ℕ} {k : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d (k + 1) f) :
    IsTorusSmooth d k (torusPartial j f) := by
  refine ⟨?_, fun x i ↦ ?_⟩
  · have hfd : ContDiff ℝ k (fderiv ℝ f) := hf.1.fderiv_right le_rfl
    exact hfd.clm_apply contDiff_const
  · simp only [torusPartial_apply]
    have heq : (fun y ↦ f (y + (2 * Real.pi) • WithLp.toLp 2 (Pi.single i 1))) = f :=
      funext fun y ↦ hf.2 y i
    have hcomp :=
      fderiv_comp_add_right (𝕜 := ℝ) (f := f)
        ((2 * Real.pi) • WithLp.toLp 2 (Pi.single i 1)) (x := x)
    rw [heq] at hcomp
    exact (DFunLike.congr_fun hcomp _).symm

theorem torusPartial_add {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ f y + g y) x = torusPartial j f x + torusPartial j g x := by
  simp only [torusPartial_apply]
  rw [fderiv_fun_add (hf x) (hg x)]
  rfl

theorem torusPartial_sub {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ f y - g y) x = torusPartial j f x - torusPartial j g x := by
  simp only [torusPartial_apply]
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

theorem torusPartial_neg {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ -f y) x = -torusPartial j f x := by
  simp only [torusPartial_apply]
  rw [fderiv_fun_neg]
  rfl

theorem torusPartial_const_mul {d : ℕ} (j : Fin d) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ c * f y) x = c * torusPartial j f x := by
  simp only [torusPartial_apply]
  rw [fderiv_const_mul (hf x) c]
  rfl

theorem torusPartial_mul {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ f y * g y) x =
      torusPartial j f x * g x + f x * torusPartial j g x := by
  simp only [torusPartial_apply]
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem torusPartial_div {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin d)) (hg_ne : g x ≠ 0) :
    torusPartial j (fun y ↦ f y / g y) x =
      (torusPartial j f x * g x - f x * torusPartial j g x) / (g x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x := (hg x).inv hg_ne
  have hinv_fderiv : fderiv ℝ (fun y ↦ (g y)⁻¹) x = (-(g x ^ 2)⁻¹) • fderiv ℝ g x := by
    have h1 := ((hasFDerivAt_inv hg_ne).comp x (hg x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ (g y)⁻¹) x = _ at h1
    rw [h1]
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hdiv : fderiv ℝ (fun y ↦ f y / g y) x =
      f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x := by
    have hfun : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by
      ext y; exact div_eq_mul_inv (f y) (g y)
    rw [hfun, fderiv_fun_mul (hf x) hinv, hinv_fderiv]
  simp only [torusPartial_apply, hdiv, add_apply, smul_apply, smul_eq_mul]
  field_simp [hg_ne]
  ring

theorem torusPartial_pow {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ (f y) ^ n) x =
      (n : ℝ) * (f x) ^ (n - 1) * torusPartial j f x := by
  induction n with
  | zero =>
    simp [torusPartial_apply]
  | succ n ih =>
    have hpow : (fun y ↦ (f y) ^ (n + 1)) = fun y ↦ f y * (f y) ^ n := by
      ext y
      ring
    have hf_pow : Differentiable ℝ (fun y ↦ (f y) ^ n) := hf.pow n
    rw [hpow, torusPartial_mul j hf hf_pow x, ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem torusPartial_comm {d : ℕ} (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial i (torusPartial j f) x = torusPartial j (torusPartial i f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt).isSymmSndFDerivAt (by simp)
  let ei : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i 1)
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j 1)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
  have h1 : torusPartial i (torusPartial j f) x = fderiv ℝ (fderiv ℝ f) x ei ej := by
    have hfun : torusPartial j f = fun y ↦ fderiv ℝ f y ej := rfl
    have hclm := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ej x)).fderiv
    rw [torusPartial_apply, hfun, hclm]
    simp [ContinuousLinearMap.flip_apply, ei]
  have h2 : torusPartial j (torusPartial i f) x = fderiv ℝ (fderiv ℝ f) x ej ei := by
    have hfun : torusPartial i f = fun y ↦ fderiv ℝ f y ei := rfl
    have hclm := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ei x)).fderiv
    rw [torusPartial_apply, hfun, hclm]
    simp [ContinuousLinearMap.flip_apply, ej]
  rw [h1, h2]
  exact hsymm.eq ei ej

theorem torusPartial_sum {ι : Type*} {d : ℕ} (j : Fin d) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i))
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, torusPartial j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hsplit : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y
      exact Finset.sum_insert ha
    have hfa : Differentiable ℝ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Differentiable ℝ (fun y ↦ ∑ i ∈ s, f i y) := fun y ↦
      DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) y
    rw [hsplit, torusPartial_add j hfa hfs x, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end TorusCalculus

section PeriodicIBP

private theorem continuous_torusPartial_of_isTorusSmooth {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 1 f) :
    Continuous (torusPartial j f) := by
  have hf' : IsTorusSmooth d ((0 : ℕ) + 1) f := hf
  exact (hf'.torusPartial j).continuous

private theorem integrableOn_torusCube_of_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f (torusCube d) MeasureTheory.volume :=
  hf.continuousOn.integrableOn_compact (isCompact_torusCube d)

/-- The integral over $[-\pi, \pi]^d$ of any partial derivative of a $2\pi$-periodic $C^1$
function vanishes. -/
theorem integral_torusPartial_eq_zero {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 1 f) :
    ∫ x in torusCube d, torusPartial j f x = 0 := by
  rcases d with _ | n
  · exact Fin.elim0 j
  · have hmp1 : MeasureTheory.MeasurePreserving (WithLp.toLp 2)
        MeasureTheory.volume MeasureTheory.volume :=
      PiLp.volume_preserving_toLp (Fin (n + 1))
    have hemb1 : MeasurableEmbedding (WithLp.toLp 2 :
        (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
      (PiLp.homeomorph 2 (fun _ : Fin (n + 1) ↦ ℝ)).symm.measurableEmbedding
    let cubePi : Set (Fin (n + 1) → ℝ) :=
      Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-Real.pi) Real.pi
    have hpre1 : (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
        torusCube (n + 1) = cubePi := by
      ext y
      simp only [Set.mem_preimage, mem_torusCube_iff, Set.mem_pi,
        Set.mem_univ, forall_true_left, cubePi]
    have hcube1 : ∫ x in torusCube (n + 1), torusPartial j f x =
        ∫ y in cubePi, torusPartial j f (WithLp.toLp 2 y) := by
      rw [← hpre1, ← hmp1.setIntegral_preimage_emb hemb1 (torusPartial j f) (torusCube (n + 1))]
    rw [hcube1]
    let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have hmp2 : MeasureTheory.MeasurePreserving eSplit.symm
        (MeasureTheory.volume.prod MeasureTheory.volume) MeasureTheory.volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
    have hemb2 : MeasurableEmbedding eSplit.symm := eSplit.symm.measurableEmbedding
    let cubeRest : Set (Fin n → ℝ) :=
      Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-Real.pi) Real.pi
    have hpre2 : eSplit.symm ⁻¹' cubePi = Set.Icc (-Real.pi) Real.pi ×ˢ cubeRest := by
      ext ⟨t, z⟩
      simp only [Set.mem_preimage, cubePi, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, cubeRest, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
      constructor
      · intro h
        refine ⟨?_, fun k ↦ ?_⟩
        · simpa using h j
        · simpa using h (j.succAbove k)
      · rintro ⟨ht, hz⟩ i
        refine Fin.succAboveCases j ?_ ?_ i
        · simpa using ht
        · intro k
          simpa using hz k
    have hcube2 : ∫ y in cubePi, torusPartial j f (WithLp.toLp 2 y) =
        ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ cubeRest,
          torusPartial j f (WithLp.toLp 2 (eSplit.symm p)) := by
      have h := hmp2.setIntegral_preimage_emb hemb2
        (fun y : Fin (n + 1) → ℝ ↦ torusPartial j f (WithLp.toLp 2 y)) cubePi
      rw [hpre2] at h
      exact h.symm
    rw [hcube2]
    let H : (Fin n → ℝ) × ℝ → ℝ := fun p ↦
      torusPartial j f (WithLp.toLp 2 (j.insertNth p.2 p.1))
    have hH_cont : Continuous H := by
      refine (continuous_torusPartial_of_isTorusSmooth j hf).comp ?_
      refine (PiLp.homeomorph 2 (fun _ : Fin (n + 1) ↦ ℝ)).symm.continuous.comp ?_
      rw [continuous_pi_iff]
      intro i
      refine Fin.succAboveCases j ?_ ?_ i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_snd
      · intro k
        simp only [Fin.insertNth_apply_succAbove]
        exact (continuous_apply k).comp (continuous_fst : Continuous fun p : (Fin n → ℝ) × ℝ ↦ p.1)
    have hcomp_rest : IsCompact cubeRest := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hInt : MeasureTheory.IntegrableOn H (cubeRest ×ˢ Set.Icc (-Real.pi) Real.pi)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hH_cont.continuousOn.integrableOn_compact (hcomp_rest.prod isCompact_Icc)
    have hswap := MeasureTheory.setIntegral_prod_swap cubeRest (Set.Icc (-Real.pi) Real.pi) H
      (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
    have heq_swap : (fun p : ℝ × (Fin n → ℝ) ↦ H p.swap) =
        fun p : ℝ × (Fin n → ℝ) ↦ torusPartial j f (WithLp.toLp 2 (eSplit.symm p)) := by
      ext ⟨t, z⟩
      rfl
    rw [← heq_swap, MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ), hswap,
      MeasureTheory.setIntegral_prod H hInt]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
    let g : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 (j.insertNth t z))
    let ej : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Pi.single j 1)
    have hline : ∀ t : ℝ,
        WithLp.toLp 2 (j.insertNth t z) = WithLp.toLp 2 (j.insertNth 0 z) + t • ej := by
      intro t
      ext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ej]
      refine Fin.succAboveCases j ?_ ?_ i
      · simp
      · intro k
        simp [Fin.succAbove_ne]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (H (z, t)) t := by
      intro t
      have hcurve : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (j.insertNth s z)) ej t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (j.insertNth 0 z) + s • ej) ej t := by
          simpa using ((hasDerivAt_id t).smul_const ej).const_add
            (WithLp.toLp 2 (j.insertNth 0 z))
        have hfun : (fun s : ℝ ↦ WithLp.toLp 2 (j.insertNth s z)) =
            fun s : ℝ ↦ WithLp.toLp 2 (j.insertNth 0 z) + s • ej := funext hline
        rwa [hfun]
      have hf_at : HasFDerivAt f (fderiv ℝ f (WithLp.toLp 2 (j.insertNth t z)))
          (WithLp.toLp 2 (j.insertNth t z)) :=
        (hf.differentiable le_rfl _).hasFDerivAt
      simpa only [g, H, torusPartial_apply, ej, Function.comp_def] using
        hf_at.comp_hasDerivAt t hcurve
    have hH_eq : ∀ t : ℝ, H (z, t) = deriv g t := fun t ↦ (hg_deriv t).deriv.symm
    have hderiv_cont : Continuous (deriv g) := by
      have heq : deriv g = fun t ↦ H (z, t) := funext fun t ↦ (hg_deriv t).deriv
      rw [heq]
      exact hH_cont.comp (continuous_const.prodMk continuous_id)
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    calc
      ∫ t in Set.Icc (-Real.pi) Real.pi, H (z, t)
          = ∫ t in Set.Icc (-Real.pi) Real.pi, deriv g t :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ hH_eq t
      _ = ∫ t in (-Real.pi)..Real.pi, deriv g t := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              intervalIntegral.integral_of_le hpi_le]
      _ = g Real.pi - g (-Real.pi) :=
            intervalIntegral.integral_deriv_eq_sub
              (fun t _ ↦ (hg_deriv t).differentiableAt)
              (hderiv_cont.intervalIntegrable _ _)
      _ = 0 := by
            have hshift : WithLp.toLp 2 (j.insertNth Real.pi z) =
                WithLp.toLp 2 (j.insertNth (-Real.pi) z) + (2 * Real.pi) • ej := by
              rw [hline Real.pi, hline (-Real.pi)]
              module
            have hper : g Real.pi = g (-Real.pi) := by
              dsimp only [g]
              rw [hshift]
              exact hf.2 _ j
            linarith

/-- Periodic integration by parts on $[-\pi, \pi]^d$:
$\int_{\mathbb{T}^d} f \partial_{x_j} g \, dx = -\int_{\mathbb{T}^d} (\partial_{x_j} f) g \, dx$. -/
theorem integral_mul_torusPartial {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusSmooth d 1 f) (hg : IsTorusSmooth d 1 g) :
    ∫ x in torusCube d, f x * torusPartial j g x =
      - ∫ x in torusCube d, torusPartial j f x * g x := by
  have h0 : ∫ x in torusCube d, torusPartial j (fun y ↦ f y * g y) x = 0 :=
    integral_torusPartial_eq_zero j (hf.mul hg)
  have hprod : (fun x ↦ torusPartial j (fun y ↦ f y * g y) x) =
      fun x ↦ torusPartial j f x * g x + f x * torusPartial j g x :=
    funext fun x ↦ torusPartial_mul j (hf.differentiable le_rfl) (hg.differentiable le_rfl) x
  have hint1 : MeasureTheory.IntegrableOn (fun x ↦ torusPartial j f x * g x)
      (torusCube d) MeasureTheory.volume :=
    integrableOn_torusCube_of_continuous
      ((continuous_torusPartial_of_isTorusSmooth j hf).mul hg.continuous)
  have hint2 : MeasureTheory.IntegrableOn (fun x ↦ f x * torusPartial j g x)
      (torusCube d) MeasureTheory.volume :=
    integrableOn_torusCube_of_continuous
      (hf.continuous.mul (continuous_torusPartial_of_isTorusSmooth j hg))
  rw [hprod, MeasureTheory.integral_add hint1 hint2] at h0
  linarith

private theorem integrableOn_torusCube_finset_sum {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (torusCube d) MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun x ↦ ∑ i ∈ s, f i x)
      (torusCube d) MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_torusCube_finset_sum {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (torusCube d) MeasureTheory.volume) :
    ∫ x in torusCube d, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in torusCube d, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsplit, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_torusCube_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Periodic divergence theorem on $[-\pi, \pi]^d$:
$\int_{\mathbb{T}^d} (\mathrm{div}\,G)\,\psi \, dx =
-\sum_{j=1}^d \int_{\mathbb{T}^d} G_j \partial_{x_j}\psi \, dx$. -/
theorem integral_torusDiv_mul {d : ℕ}
    {G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ j : Fin d, IsTorusSmooth d 1 (G j)) (hψ : IsTorusSmooth d 1 ψ) :
    ∫ x in torusCube d, torusDiv d G x * ψ x =
      - ∑ j : Fin d, ∫ x in torusCube d, G j x * torusPartial j ψ x := by
  have hexp : (fun x ↦ torusDiv d G x * ψ x) =
      fun x ↦ ∑ j : Fin d, torusPartial j (G j) x * ψ x := by
    ext x
    rw [torusDiv_apply, Finset.sum_mul]
  have hterm : ∀ j : Fin d,
      ∫ x in torusCube d, torusPartial j (G j) x * ψ x =
        - ∫ x in torusCube d, G j x * torusPartial j ψ x := fun j ↦ by
    have h1 : (fun x ↦ torusPartial j (G j) x * ψ x) =
        fun x ↦ ψ x * torusPartial j (G j) x := funext fun x ↦ mul_comm _ _
    have h2 : (fun x ↦ torusPartial j ψ x * G j x) =
        fun x ↦ G j x * torusPartial j ψ x := funext fun x ↦ mul_comm _ _
    rw [h1, integral_mul_torusPartial j hψ (hG j), h2]
  rw [hexp, setIntegral_torusCube_finset_sum Finset.univ]
  · simp_rw [hterm, Finset.sum_neg_distrib]
  · intro j _
    exact integrableOn_torusCube_of_continuous
      ((continuous_torusPartial_of_isTorusSmooth j (hG j)).mul hψ.continuous)

end PeriodicIBP

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section FirstOrderHardy

private theorem continuous_torusGradSq_of_isTorusSmooth {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 1 φ) :
    Continuous (torusGradSq φ) :=
  continuous_finset_sum' Finset.univ fun j _ ↦
    (continuous_torusPartial_of_isTorusSmooth j hφ).pow 2

/-- First-order weighted Hardy identity with an arbitrary vector field $F$
(`Huang-Ye.tex` Lemma 2.1, `\eqref{hardy1F}`):
$\int_{\mathbb{T}^d} V |\nabla \varphi|^2 \, dx =
\int_{\mathbb{T}^d} (\mathrm{div}(VF) - V |F|^2) \varphi^2 \, dx +
\int_{\mathbb{T}^d} V |\nabla \varphi + \varphi F|^2 \, dx$. -/
theorem weighted_hardy_vectorField {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsTorusSmooth d 1 V) (hF : ∀ j : Fin d, IsTorusSmooth d 1 (F j))
    (hφ : IsTorusSmooth d 1 φ) :
    ∫ x in torusCube d, V x * torusGradSq φ x =
      (∫ x in torusCube d,
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x) * (φ x) ^ 2) +
      ∫ x in torusCube d,
        V x * torusVecNormSq d (fun j y ↦ torusPartial j φ y + φ y * F j y) x := by
  have hIBP : ∀ j : Fin d,
      ∫ x in torusCube d, (V x * F j x) * torusPartial j (fun y ↦ (φ y) ^ 2) x =
        - ∫ x in torusCube d, torusPartial j (fun y ↦ V y * F j y) x * (φ x) ^ 2 :=
    fun j ↦ integral_mul_torusPartial j (hV.mul (hF j)) (hφ.pow 2)
  have hdiv_int :
      ∫ x in torusCube d, torusDiv d (fun j y ↦ V y * F j y) x * (φ x) ^ 2 =
        ∑ j : Fin d,
          ∫ x in torusCube d, torusPartial j (fun y ↦ V y * F j y) x * (φ x) ^ 2 := by
    have heq : (fun x ↦ torusDiv d (fun j y ↦ V y * F j y) x * (φ x) ^ 2) =
        fun x ↦ ∑ j : Fin d, torusPartial j (fun y ↦ V y * F j y) x * (φ x) ^ 2 := by
      ext x
      rw [torusDiv_apply, Finset.sum_mul]
    rw [heq, setIntegral_torusCube_finset_sum Finset.univ]
    intro j _
    exact integrableOn_torusCube_of_continuous
      ((continuous_torusPartial_of_isTorusSmooth j (hV.mul (hF j))).mul (hφ.continuous.pow 2))
  have hexp :
      (fun x ↦ V x * torusVecNormSq d (fun j y ↦ torusPartial j φ y + φ y * F j y) x) =
        fun x ↦ (V x * torusGradSq φ x + V x * torusVecNormSq d F x * (φ x) ^ 2) +
          ∑ j : Fin d, (V x * F j x) * torusPartial j (fun y ↦ (φ y) ^ 2) x := by
    ext x
    simp only [torusVecNormSq_apply, torusGradSq_apply]
    calc
      V x * ∑ j : Fin d, (torusPartial j φ x + φ x * F j x) ^ 2
          = ∑ j : Fin d, ((V x * (torusPartial j φ x) ^ 2 + V x * (F j x) ^ 2 * (φ x) ^ 2) +
              (V x * F j x) * torusPartial j (fun y ↦ (φ y) ^ 2) x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [torusPartial_pow j (hφ.differentiable le_rfl) 2 x]
            simp only [Nat.cast_ofNat]
            change V x * (torusPartial j φ x + φ x * F j x) ^ 2 =
              (V x * torusPartial j φ x ^ 2 + V x * F j x ^ 2 * φ x ^ 2) +
                V x * F j x * (2 * φ x ^ 1 * torusPartial j φ x)
            ring
      _ = (V x * ∑ j : Fin d, (torusPartial j φ x) ^ 2 +
              V x * (∑ j : Fin d, (F j x) ^ 2) * (φ x) ^ 2) +
            ∑ j : Fin d, (V x * F j x) * torusPartial j (fun y ↦ (φ y) ^ 2) x := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hint_main : MeasureTheory.IntegrableOn
      (fun x ↦ V x * torusGradSq φ x + V x * torusVecNormSq d F x * (φ x) ^ 2)
      (torusCube d) MeasureTheory.volume := by
    refine integrableOn_torusCube_of_continuous ?_
    refine (hV.continuous.mul (continuous_torusGradSq_of_isTorusSmooth hφ)).add ?_
    refine (hV.continuous.mul ?_).mul (hφ.continuous.pow 2)
    exact continuous_finset_sum' Finset.univ fun j _ ↦ ((hF j).continuous.pow 2)
  have hint_cross : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      MeasureTheory.IntegrableOn
        (fun x ↦ (V x * F j x) * torusPartial j (fun y ↦ (φ y) ^ 2) x)
        (torusCube d) MeasureTheory.volume := by
    intro j _
    exact integrableOn_torusCube_of_continuous
      ((hV.continuous.mul (hF j).continuous).mul
        (continuous_torusPartial_of_isTorusSmooth j (hφ.pow 2)))
  have hint_grad : MeasureTheory.IntegrableOn (fun x ↦ V x * torusGradSq φ x)
      (torusCube d) MeasureTheory.volume :=
    integrableOn_torusCube_of_continuous
      (hV.continuous.mul (continuous_torusGradSq_of_isTorusSmooth hφ))
  have hint_norm : MeasureTheory.IntegrableOn
      (fun x ↦ V x * torusVecNormSq d F x * (φ x) ^ 2)
      (torusCube d) MeasureTheory.volume := by
    refine integrableOn_torusCube_of_continuous ((hV.continuous.mul ?_).mul (hφ.continuous.pow 2))
    exact continuous_finset_sum' Finset.univ fun j _ ↦ ((hF j).continuous.pow 2)
  have hint_div_term : MeasureTheory.IntegrableOn
      (fun x ↦ torusDiv d (fun j y ↦ V y * F j y) x * (φ x) ^ 2)
      (torusCube d) MeasureTheory.volume := by
    refine integrableOn_torusCube_of_continuous (Continuous.mul ?_ (hφ.continuous.pow 2))
    exact continuous_finset_sum' Finset.univ fun j _ ↦
      continuous_torusPartial_of_isTorusSmooth j (hV.mul (hF j))
  have hsub :
      (∫ x in torusCube d,
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x) * (φ x) ^ 2) =
      (∫ x in torusCube d, torusDiv d (fun j y ↦ V y * F j y) x * (φ x) ^ 2) -
        ∫ x in torusCube d, V x * torusVecNormSq d F x * (φ x) ^ 2 := by
    have hfun : (fun x ↦
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x) * (φ x) ^ 2) =
        fun x ↦ torusDiv d (fun j y ↦ V y * F j y) x * (φ x) ^ 2 -
          V x * torusVecNormSq d F x * (φ x) ^ 2 := by
      ext x
      ring
    rw [hfun]
    exact MeasureTheory.integral_sub hint_div_term hint_norm
  have hright :
      ∫ x in torusCube d,
        V x * torusVecNormSq d (fun j y ↦ torusPartial j φ y + φ y * F j y) x =
      (∫ x in torusCube d, V x * torusGradSq φ x) +
        (∫ x in torusCube d, V x * torusVecNormSq d F x * (φ x) ^ 2) -
        ∫ x in torusCube d, torusDiv d (fun j y ↦ V y * F j y) x * (φ x) ^ 2 := by
    rw [hexp, MeasureTheory.integral_add hint_main
      (integrableOn_torusCube_finset_sum Finset.univ hint_cross),
      MeasureTheory.integral_add hint_grad hint_norm,
      setIntegral_torusCube_finset_sum Finset.univ hint_cross]
    simp_rw [hIBP, Finset.sum_neg_distrib]
    rw [hdiv_int]
    ring
  rw [hsub, hright]
  ring

theorem torusPartial_eq_zero_of_notMem_tsupport {d : ℕ} (j : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ tsupport φ) :
    torusPartial j φ x = 0 := by
  have h0 : φ =ᶠ[nhds x] (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx) fun _ hy ↦
      image_eq_zero_of_notMem_tsupport hy
  rw [torusPartial_apply, h0.fderiv_eq]
  simp

private theorem isPeriodicTorus_add_int_smul' {d : ℕ}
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

private theorem exists_torusShift_mem_cube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℤ,
      (x + ∑ j : Fin d, ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)) ∈
        torusCube d := by
  let k : Fin d → ℤ := fun j ↦ -⌊(x.ofLp j + Real.pi) / (2 * Real.pi)⌋
  refine ⟨k, ?_⟩
  let z : EuclideanSpace ℝ (Fin d) :=
    x + ∑ j : Fin d, ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)
  have hz_eq : z =
      WithLp.toLp 2 (fun j ↦ x.ofLp j - (⌊(x.ofLp j + Real.pi) / (2 * Real.pi)⌋ : ℝ) *
        (2 * Real.pi)) := by
    ext j
    simp only [z, k, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
      ring
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  change z ∈ torusCube d
  rw [hz_eq]
  intro j
  simp only [Set.mem_Icc]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl := Int.floor_le ((x.ofLp j + Real.pi) / (2 * Real.pi))
  have hlt := Int.lt_floor_add_one ((x.ofLp j + Real.pi) / (2 * Real.pi))
  rw [le_div_iff₀ h2pi] at hfl
  rw [div_lt_iff₀ h2pi] at hlt
  constructor <;> linarith

private theorem mem_tsupport_add_torusShift {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsPeriodicTorus d φ)
    (k : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tsupport φ) :
    (x + ∑ j : Fin d, ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)) ∈
      tsupport φ := by
  let v : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin d, ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)
  change x + v ∈ tsupport φ
  rw [tsupport, mem_closure_iff] at hx ⊢
  intro U hU hzv
  obtain ⟨y, hyU, hyφ⟩ :=
    hx ((fun y ↦ y + v) ⁻¹' U) (hU.preimage (continuous_id.add continuous_const)) hzv
  refine ⟨y + v, hyU, ?_⟩
  rw [Function.mem_support] at hyφ ⊢
  rwa [isPeriodicTorus_add_int_smul' hφ Finset.univ k y]

theorem exists_torusSmooth_neg_grad_div_on_tsupport {d : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusSmooth d 2 f) (hφ_per : IsPeriodicTorus d φ)
    (hsupp : tsupport φ ⊆ {x | f x ≠ 0}) :
    ∃ F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ j : Fin d, IsTorusSmooth d 1 (F j)) ∧
      ∀ x ∈ tsupport φ, ∀ j : Fin d,
        F j =ᶠ[nhds x] fun y ↦ -(torusPartial j f y / f y) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport φ ∩ torusCube d
  have hK_compact : IsCompact K := (isCompact_torusCube d).inter_left (isClosed_tsupport φ)
  by_cases hK : K.Nonempty
  · obtain ⟨x₀, hx₀, hx₀_min⟩ :=
      hK_compact.exists_isMinOn hK (hf.continuous.pow 2).continuousOn
    let m : ℝ := (f x₀) ^ 2
    have hm_pos : 0 < m := sq_pos_of_ne_zero (hsupp hx₀.1)
    have hm_le : ∀ x ∈ tsupport φ, m ≤ (f x) ^ 2 := by
      intro x hx
      obtain ⟨k, hk⟩ := exists_torusShift_mem_cube x
      have hz_supp : (x + ∑ j : Fin d,
          ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1)) ∈ K :=
        ⟨mem_tsupport_add_torusShift hφ_per k hx, hk⟩
      have hmin : (f x₀) ^ 2 ≤
          (f (x + ∑ j : Fin d,
            ((k j : ℝ) * (2 * Real.pi)) • WithLp.toLp 2 (Pi.single j 1))) ^ 2 :=
        hx₀_min hz_supp
      dsimp only [m]
      rwa [isPeriodicTorus_add_int_smul' hf.2 Finset.univ k x] at hmin
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let D : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (f y) ^ 2 + (m / 2) * b ((f y) ^ 2 / m)
    have hD_sm2 : IsTorusSmooth d 2 D := by
      refine ⟨?_, fun y j ↦ ?_⟩
      · have hb : ContDiff ℝ 2 (b : ℝ → ℝ) := b.contDiff (n := (2 : ℕ∞))
        have hf2 : ContDiff ℝ 2 (fun y ↦ (f y) ^ 2) := hf.1.pow 2
        exact hf2.add (contDiff_const.mul (hb.comp (hf2.div_const m)))
      · dsimp only [D]
        rw [hf.2 y j]
    have hD_pos : ∀ y, 0 < D y := by
      intro y
      by_cases hy : m / 4 < (f y) ^ 2
      · have hbn : 0 ≤ (m / 2) * b ((f y) ^ 2 / m) :=
          mul_nonneg (by positivity) b.nonneg
        dsimp only [D]
        linarith
      · push Not at hy
        have hmem : (f y) ^ 2 / m ∈ Metric.closedBall (0 : ℝ) b.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
            abs_of_nonneg (div_nonneg (sq_nonneg _) hm_pos.le)]
          dsimp only [b]
          rw [div_le_iff₀ hm_pos]
          linarith
        dsimp only [D]
        rw [b.one_of_mem_closedBall hmem, mul_one]
        nlinarith [sq_nonneg (f y)]
    have hD_ne : ∀ y, D y ≠ 0 := fun y ↦ (hD_pos y).ne'
    let F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun j y ↦ -((f y * torusPartial j f y) / D y)
    have hF : ∀ j : Fin d, IsTorusSmooth d 1 (F j) := by
      have hf1 : IsTorusSmooth d 1 f := hf.of_le (by decide)
      have hD1 : IsTorusSmooth d 1 D := hD_sm2.of_le (by decide)
      exact fun j ↦ ((hf1.mul (hf.torusPartial (k := 1) j)).div hD1 hD_ne).neg
    refine ⟨F, hF, fun x hx j ↦ ?_⟩
    let U : Set (EuclideanSpace ℝ (Fin d)) := {y | m / 2 < (f y) ^ 2}
    have hU_open : IsOpen U := isOpen_lt continuous_const (hf.continuous.pow 2)
    have hxU : x ∈ U := by
      change m / 2 < (f x) ^ 2
      linarith [hm_le x hx]
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
    change m / 2 < (f y) ^ 2 at hy
    have hfy : f y ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow two_ne_zero] at hy
      linarith
    have hdist : b.rOut ≤ dist ((f y) ^ 2 / m) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hm_pos.le)]
      dsimp only [b]
      rw [le_div_iff₀ hm_pos]
      linarith
    have hDy : D y = (f y) ^ 2 := by
      dsimp only [D]
      rw [b.zero_of_le_dist hdist, mul_zero, add_zero]
    dsimp only [F]
    rw [hDy]
    field_simp
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ ⟨contDiff_const, fun _ _ ↦ rfl⟩, fun x hx _ ↦ ?_⟩
    exfalso
    apply hK
    obtain ⟨k, hk⟩ := exists_torusShift_mem_cube x
    exact ⟨_, mem_tsupport_add_torusShift hφ_per k hx, hk⟩

/-- First-order weighted Hardy identity for $\vec{F} = -\nabla f / f$ with
$\mathrm{supp}(\varphi) \subset\subset \{f \neq 0\}$ (`Huang-Ye.tex` Lemma 2.1, `\eqref{hardy1}`):
$\int_{\mathbb{T}^d} V |\nabla \varphi|^2 \, dx =
-\int_{\mathbb{T}^d} \frac{\mathrm{div}(V \nabla f)}{f} \varphi^2 \, dx +
\int_{\mathbb{T}^d} V \left|\nabla \varphi - \frac{\nabla f}{f} \varphi\right|^2 \, dx$. -/
theorem weighted_hardy_positive_weight {d : ℕ}
    {V f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsTorusSmooth d 1 V) (hf : IsTorusSmooth d 2 f)
    (hsupp : tsupport φ ⊆ {x | f x ≠ 0})
    (hφ : IsTorusSmooth d 1 φ) :
    ∫ x in torusCube d, V x * torusGradSq φ x =
      (- ∫ x in torusCube d,
          (torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x) * (φ x) ^ 2) +
      ∫ x in torusCube d,
        V x * torusVecNormSq d
          (fun j y ↦ torusPartial j φ y - torusPartial j f y / f y * φ y) x := by
  obtain ⟨F, hF, hF_eq⟩ := exists_torusSmooth_neg_grad_div_on_tsupport hf hφ.2 hsupp
  have hf1 : IsTorusSmooth d 1 f := hf.of_le (by decide)
  have hmain := weighted_hardy_vectorField hV hF hφ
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
      have hfun : (fun y ↦ V y * F j y) =ᶠ[nhds x]
          fun y ↦ -((V y * torusPartial j f y) / f y) :=
        (hF_eq x hx j).mono fun y hy ↦ by
          dsimp only at hy ⊢
          rw [hy]
          ring
      have hnum_diff : Differentiable ℝ (fun y ↦ V y * torusPartial j f y) :=
        (hV.differentiable le_rfl).mul ((hf.torusPartial (k := 1) j).differentiable le_rfl)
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
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x) * (φ x) ^ 2 =
      - ∫ x in torusCube d,
        (torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x) * (φ x) ^ 2 := by
    have hfun : (fun x ↦
        (torusDiv d (fun j y ↦ V y * F j y) x - V x * torusVecNormSq d F x) * (φ x) ^ 2) =
        fun x ↦ -((torusDiv d (fun j y ↦ V y * torusPartial j f y) x / f x) * (φ x) ^ 2) := by
      ext x
      by_cases hx : x ∈ tsupport φ
      · rw [hcoeff x hx]
        ring
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hφ0]
    rw [hfun, MeasureTheory.integral_neg]
  have h2 :
      ∫ x in torusCube d,
        V x * torusVecNormSq d (fun j y ↦ torusPartial j φ y + φ y * F j y) x =
      ∫ x in torusCube d,
        V x * torusVecNormSq d
          (fun j y ↦ torusPartial j φ y - torusPartial j f y / f y * φ y) x := by
    congr 1
    ext x
    congr 1
    simp only [torusVecNormSq_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ tsupport φ
    · have hFx : F j x = -(torusPartial j f x / f x) := (hF_eq x hx j).eq_of_nhds
      rw [hFx]
      ring
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hφ0]
  exact hmain.trans (congrArg₂ (· + ·) h1 h2)

end FirstOrderHardy

section WeightCalculus

private theorem torusPartial_sin_half {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i / 2)) x =
      if j = i then Real.cos (x.ofLp i / 2) * (1 / 2) else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (1 / 2 : ℝ) • EuclideanSpace.proj i
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i / 2)) = Real.sin ∘ L := by
    ext y
    simp [L, EuclideanSpace.proj, div_eq_inv_mul]
  have hfderiv : fderiv ℝ (Real.sin ∘ L) x = (Real.cos (L x)) • L :=
    ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [torusPartial_apply, hcomp, hfderiv, smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    simp [L, EuclideanSpace.proj, div_eq_inv_mul, mul_comm]
  · simp [L, EuclideanSpace.proj, hji]

/-- First partial derivative of the torus weight $\omega(x) = \sum_{i=1}^d \sin^2(x_i / 2)$:
$\partial_{x_j} \omega(x) = \frac{1}{2} \sin x_j$. -/
theorem torusPartial_torusWeight (d : ℕ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (torusWeight d) x = Real.sin (x.ofLp j) / 2 := by
  have hdiff : ∀ i : Fin d,
      Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (Real.sin (y.ofLp i / 2)) ^ 2) := by
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (1 / 2 : ℝ) • EuclideanSpace.proj i
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (Real.sin (y.ofLp i / 2)) ^ 2) =
        fun y ↦ (Real.sin (L y)) ^ 2 := by
      ext y
      simp [L, EuclideanSpace.proj, div_eq_inv_mul]
    rw [hfun]
    exact (Real.differentiable_sin.comp L.differentiable).pow 2
  rw [torusWeight_def, torusPartial_sum j Finset.univ (fun i _ ↦ hdiff i) x]
  rw [Finset.sum_eq_single j]
  · have hsin_diff :
        Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp j / 2)) := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (1 / 2 : ℝ) • EuclideanSpace.proj j
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp j / 2)) = Real.sin ∘ L := by
        ext y
        simp [L, EuclideanSpace.proj, div_eq_inv_mul]
      rw [hfun]
      exact Real.differentiable_sin.comp L.differentiable
    rw [torusPartial_pow j hsin_diff 2 x, torusPartial_sin_half j j x]
    simp only [↓reduceIte, Nat.cast_ofNat]
    have htwo : x.ofLp j = 2 * (x.ofLp j / 2) := by ring
    conv_rhs => rw [htwo, Real.sin_two_mul]
    ring
  · intro i _ hij
    have hsin_diff :
        Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i / 2)) := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (1 / 2 : ℝ) • EuclideanSpace.proj i
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i / 2)) = Real.sin ∘ L := by
        ext y
        simp [L, EuclideanSpace.proj, div_eq_inv_mul]
      rw [hfun]
      exact Real.differentiable_sin.comp L.differentiable
    rw [torusPartial_pow j hsin_diff 2 x, torusPartial_sin_half i j x]
    simp [Ne.symm hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Exact formula for $|\nabla \omega(x)|^2$ (`Huang-Ye.tex` line 402, `\eqref{estomega}`):
$|\nabla \omega(x)|^2 = \omega(x) - \sum_{j=1}^d \sin^4(x_j / 2)$. -/
theorem torusGradSq_torusWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusGradSq (torusWeight d) x =
      torusWeight d x - ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 4 := by
  rw [torusGradSq_apply, torusWeight_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [torusPartial_torusWeight]
  have htwo : x.ofLp j = 2 * (x.ofLp j / 2) := by ring
  have hpyth := Real.sin_sq_add_cos_sq (x.ofLp j / 2)
  conv_lhs => rw [htwo, Real.sin_two_mul]
  calc
    (2 * Real.sin (x.ofLp j / 2) * Real.cos (x.ofLp j / 2) / 2) ^ 2
        = (Real.sin (x.ofLp j / 2)) ^ 2 * (Real.cos (x.ofLp j / 2)) ^ 2 := by ring
    _ = (Real.sin (x.ofLp j / 2)) ^ 2 * (1 - (Real.sin (x.ofLp j / 2)) ^ 2) := by
        linear_combination (Real.sin (x.ofLp j / 2)) ^ 2 * hpyth
    _ = (Real.sin (x.ofLp j / 2)) ^ 2 - (Real.sin (x.ofLp j / 2)) ^ 4 := by ring

/-- Pointwise gradient bound for $\omega$ (`Huang-Ye.tex` line 402, `\eqref{estomega}`):
$d |\nabla \omega(x)|^2 \le d \omega(x) - \omega(x)^2$. -/
theorem torusGradSq_torusWeight_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * torusGradSq (torusWeight d) x ≤
      (d : ℝ) * torusWeight d x - (torusWeight d x) ^ 2 := by
  have hcs :
      (∑ j : Fin d, (1 : ℝ) * (Real.sin (x.ofLp j / 2)) ^ 2) ^ 2 ≤
        (∑ _j : Fin d, (1 : ℝ) ^ 2) *
          (∑ j : Fin d, ((Real.sin (x.ofLp j / 2)) ^ 2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
      (fun j ↦ (Real.sin (x.ofLp j / 2)) ^ 2)
  have hcs' : (torusWeight d x) ^ 2 ≤
      (d : ℝ) * ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 4 := by
    simpa [torusWeight_apply, ← pow_mul] using hcs
  rw [torusGradSq_torusWeight]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- Second partial derivatives of $\omega$ (`Huang-Ye.tex` line 599):
$\partial_{x_i} \partial_{x_j} \omega(x) = \frac{1}{2} \cos(x_i) \delta_{ij}$. -/
theorem torusPartial_second_torusWeight (d : ℕ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial i (torusPartial j (torusWeight d)) x =
      if i = j then Real.cos (x.ofLp i) / 2 else 0 := by
  have hfirst : torusPartial j (torusWeight d) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * Real.sin (y.ofLp j) := by
    ext y
    rw [torusPartial_torusWeight]
    ring
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hsin_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp j)) :=
    Real.differentiable_sin.comp L.differentiable
  have hfderiv : fderiv ℝ (Real.sin ∘ L) x = (Real.cos (L x)) • L :=
    ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [hfirst, torusPartial_const_mul i (1 / 2 : ℝ) hsin_diff x, torusPartial_apply]
  change (1 / 2 : ℝ) * fderiv ℝ (Real.sin ∘ L) x (WithLp.toLp 2 (Pi.single i 1)) = _
  rw [hfderiv, smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [L, EuclideanSpace.proj, div_eq_inv_mul, mul_comm]
  · simp [L, EuclideanSpace.proj, hij]

/-- Exact formula for $\Delta \omega(x)$ (`Huang-Ye.tex` line 402, `\eqref{estomega}`):
$\Delta \omega(x) = \frac{d}{2} - \omega(x)$. -/
theorem torusLaplacian_torusWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (torusWeight d) x = (d : ℝ) / 2 - torusWeight d x := by
  rw [torusLaplacian_apply, torusWeight_apply]
  simp_rw [torusPartial_second_torusWeight]
  simp only [↓reduceIte]
  have hhalf : (d : ℝ) / 2 = ∑ _j : Fin d, (1 / 2 : ℝ) := by
    simp [div_eq_mul_inv]
  rw [hhalf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htwo : x.ofLp j = 2 * (x.ofLp j / 2) := by ring
  have hpyth := Real.sin_sq_add_cos_sq (x.ofLp j / 2)
  conv_lhs => rw [htwo, Real.cos_two_mul]
  linarith

/-- Range bound $\rho(x) \in [0, 2]$ (`Huang-Ye.tex` line 407, `\eqref{estrho}`). -/
theorem normTorusWeight_mem_Icc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    normTorusWeight d x ∈ Set.Icc 0 2 :=
  ⟨normTorusWeight_nonneg d x, normTorusWeight_le_two d x⟩

/-- Pointwise gradient bound for $\rho = \frac{2}{d}\omega$ (`Huang-Ye.tex` line 407,
`\eqref{estrho}`): $d |\nabla \rho(x)|^2 \le 2 \rho(x) - \rho(x)^2$. -/
theorem torusGradSq_normTorusWeight_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * torusGradSq (normTorusWeight d) x ≤
      2 * normTorusWeight d x - (normTorusWeight d x) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [normTorusWeight_apply, torusGradSq_apply, torusPartial_apply]
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have hpart : ∀ j : Fin d,
        torusPartial j (normTorusWeight d) x =
          (2 / (d : ℝ)) * torusPartial j (torusWeight d) x :=
      fun j ↦ torusPartial_const_mul j (2 / (d : ℝ))
        ((contDiff_torusWeight d 1).differentiable (by decide)) x
    have hgrad : torusGradSq (normTorusWeight d) x =
        (2 / (d : ℝ)) ^ 2 * torusGradSq (torusWeight d) x := by
      simp only [torusGradSq_apply, hpart, mul_pow, ← Finset.mul_sum]
    have hbase := torusGradSq_torusWeight_le d x
    have hmul : (4 / (d : ℝ) ^ 2) * ((d : ℝ) * torusGradSq (torusWeight d) x) ≤
        (4 / (d : ℝ) ^ 2) * ((d : ℝ) * torusWeight d x - (torusWeight d x) ^ 2) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    have hlhs : (4 / (d : ℝ) ^ 2) * ((d : ℝ) * torusGradSq (torusWeight d) x) =
        (d : ℝ) * torusGradSq (normTorusWeight d) x := by
      rw [hgrad]
      field_simp
      ring
    have hrhs : (4 / (d : ℝ) ^ 2) * ((d : ℝ) * torusWeight d x - (torusWeight d x) ^ 2) =
        2 * normTorusWeight d x - (normTorusWeight d x) ^ 2 := by
      rw [normTorusWeight_apply]
      field_simp
      ring
    linarith

/-- Exact formula for $\Delta \rho(x)$ (`Huang-Ye.tex` line 407, `\eqref{estrho}`):
$\Delta \rho(x) = 1 - \rho(x)$ for $d \ge 1$. -/
theorem torusLaplacian_normTorusWeight {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (normTorusWeight d) x = 1 - normTorusWeight d x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff1 : Differentiable ℝ (torusWeight d) :=
    (contDiff_torusWeight d 1).differentiable (by decide)
  have hdiff2 : ∀ j : Fin d, Differentiable ℝ (torusPartial j (torusWeight d)) := by
    intro j
    have hs : IsTorusSmooth d ((1 : ℕ) + 1) (torusWeight d) := isTorusSmooth_torusWeight d 2
    exact (hs.torusPartial j).differentiable le_rfl
  have hlap : torusLaplacian (normTorusWeight d) x =
      (2 / (d : ℝ)) * torusLaplacian (torusWeight d) x := by
    simp only [torusLaplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : torusPartial j (normTorusWeight d) =
        fun y ↦ (2 / (d : ℝ)) * torusPartial j (torusWeight d) y :=
      funext fun y ↦ torusPartial_const_mul j (2 / (d : ℝ)) hdiff1 y
    rw [hinner, torusPartial_const_mul j (2 / (d : ℝ)) (hdiff2 j) x]
  rw [hlap, torusLaplacian_torusWeight, normTorusWeight_apply]
  field_simp

/-- Pointwise quadratic form bound for the Hessian of $\omega^\gamma$ (`Huang-Ye.tex` lines
594–618): for $\gamma \ge 1$,
$\left|\sum_{i,j=1}^d (\omega^\gamma)_{x_i x_j} \varphi_{x_i} \varphi_{x_j}\right| \le
\frac{2\gamma^2 - \gamma}{2} \omega^{\gamma - 1} |\nabla \varphi|^2$. -/
theorem torusHessian_torusWeight_pow_bound {d γ : ℕ} (hγ : 1 ≤ γ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |∑ i : Fin d, ∑ j : Fin d,
      torusPartial i (torusPartial j (fun y ↦ (torusWeight d y) ^ γ)) x *
        torusPartial i φ x * torusPartial j φ x| ≤
      ((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) * (torusWeight d x) ^ (γ - 1) * torusGradSq φ x := by
  have hw_diff : Differentiable ℝ (torusWeight d) :=
    (contDiff_torusWeight d 1).differentiable (by decide)
  have hw_part_diff : ∀ j : Fin d, Differentiable ℝ (torusPartial j (torusWeight d)) := by
    intro j
    have hs : IsTorusSmooth d ((1 : ℕ) + 1) (torusWeight d) := isTorusSmooth_torusWeight d 2
    exact (hs.torusPartial j).differentiable le_rfl
  rcases eq_or_lt_of_le hγ with rfl | hγ2
  · simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, mul_one,
      torusPartial_second_torusWeight]
    have hsum : (∑ i : Fin d, ∑ j : Fin d,
        (if i = j then Real.cos (x.ofLp i) / 2 else 0) *
          torusPartial i φ x * torusPartial j φ x) =
        ∑ i : Fin d, (Real.cos (x.ofLp i) / 2) * (torusPartial i φ x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [sq, mul_assoc]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    calc
      |∑ i : Fin d, (Real.cos (x.ofLp i) / 2) * (torusPartial i φ x) ^ 2|
          ≤ ∑ i : Fin d, |(Real.cos (x.ofLp i) / 2) * (torusPartial i φ x) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, (|Real.cos (x.ofLp i)| / 2) * (torusPartial i φ x) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (torusPartial i φ x))]
            norm_num
      _ ≤ ∑ i : Fin d, (1 / 2 : ℝ) * (torusPartial i φ x) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) zero_le_two) (sq_nonneg _)
      _ = ((2 * (1 : ℝ) ^ 2 - 1) / 2) * torusGradSq φ x := by
            rw [torusGradSq_apply, ← Finset.mul_sum]
            ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, γ = k + 2 := ⟨γ - 2, by omega⟩
    have hhess : ∀ i j : Fin d,
        torusPartial i (torusPartial j (fun y ↦ (torusWeight d y) ^ (k + 2))) x =
          (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
            Real.sin (x.ofLp i) * Real.sin (x.ofLp j) +
          (((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) *
            (if i = j then Real.cos (x.ofLp i) else 0) := by
      intro i j
      have h1 : torusPartial j (fun y ↦ (torusWeight d y) ^ (k + 2)) =
          fun y ↦ ((k + 2 : ℕ) : ℝ) * ((torusWeight d y) ^ (k + 1) *
            torusPartial j (torusWeight d) y) := by
        ext y
        rw [torusPartial_pow j hw_diff (k + 2) y]
        change ((k + 2 : ℕ) : ℝ) * (torusWeight d y) ^ (k + 1) *
          torusPartial j (torusWeight d) y = _
        ring
      have hpow_diff : Differentiable ℝ (fun y ↦ (torusWeight d y) ^ (k + 1)) :=
        hw_diff.pow (k + 1)
      have hprod_diff : Differentiable ℝ
          (fun y ↦ (torusWeight d y) ^ (k + 1) * torusPartial j (torusWeight d) y) :=
        hpow_diff.mul (hw_part_diff j)
      rw [h1, torusPartial_const_mul i _ hprod_diff x,
        torusPartial_mul i hpow_diff (hw_part_diff j) x,
        torusPartial_pow i hw_diff (k + 1) x, torusPartial_torusWeight d i,
        torusPartial_torusWeight d j, torusPartial_second_torusWeight d i j x]
      change ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k *
        (Real.sin (x.ofLp i) / 2) * (Real.sin (x.ofLp j) / 2) +
        (torusWeight d x) ^ (k + 1) * (if i = j then Real.cos (x.ofLp i) / 2 else 0)) = _
      split_ifs <;> ring
    have hexp :
        (∑ i : Fin d, ∑ j : Fin d,
          torusPartial i (torusPartial j (fun y ↦ (torusWeight d y) ^ (k + 2))) x *
            torusPartial i φ x * torusPartial j φ x) =
        (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 +
        (((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) *
          ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2 := by
      simp_rw [hhess, add_mul, Finset.sum_add_distrib]
      congr 1
      · have hsq : (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d,
              (Real.sin (x.ofLp i) * torusPartial i φ x) *
                (Real.sin (x.ofLp j) * torusPartial j φ x) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          ring
        · intro j _ hji
          simp [Ne.symm hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    have hsin_sq :
        (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 ≤
          4 * torusWeight d x * torusGradSq φ x := by
      have hcs :
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 ≤
            (∑ i : Fin d, (Real.sin (x.ofLp i)) ^ 2) * torusGradSq φ x := by
        simpa [torusGradSq_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i : Fin d ↦ Real.sin (x.ofLp i)) (fun i : Fin d ↦ torusPartial i φ x)
      have hsin_sum : ∑ i : Fin d, (Real.sin (x.ofLp i)) ^ 2 ≤ 4 * torusWeight d x := by
        rw [torusWeight_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htwo : x.ofLp i = 2 * (x.ofLp i / 2) := by ring
        conv_lhs => rw [htwo, Real.sin_two_mul]
        have hcos_sq : (Real.cos (x.ofLp i / 2)) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (x.ofLp i / 2), sq_nonneg (Real.sin (x.ofLp i / 2))]
        nlinarith [sq_nonneg (Real.sin (x.ofLp i / 2))]
      exact hcs.trans (mul_le_mul_of_nonneg_right hsin_sum (torusGradSq_nonneg φ x))
    have hc1 : 0 ≤ (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k := by
      positivity [torusWeight_nonneg d x]
    have hterm1 :
        |(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2| ≤
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ (k + 1) *
          torusGradSq φ x := by
      have hnonneg : 0 ≤ (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) *
          (torusWeight d x) ^ k * (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 :=
        mul_nonneg hc1 (sq_nonneg _)
      rw [abs_of_nonneg hnonneg]
      calc
        (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
            (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2
            ≤ (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
                (4 * torusWeight d x * torusGradSq φ x) :=
              mul_le_mul_of_nonneg_left hsin_sq hc1
        _ = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ (k + 1) *
              torusGradSq φ x := by
              rw [pow_succ]
              ring
    have hc2 : 0 ≤ (((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) := by
      positivity [torusWeight_nonneg d x]
    have hterm2 :
        |(((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) *
          ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| ≤
        (((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) * torusGradSq φ x := by
      rw [abs_mul, abs_of_nonneg hc2]
      refine mul_le_mul_of_nonneg_left ?_ hc2
      calc
        |∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2|
            ≤ ∑ i : Fin d, |Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |Real.cos (x.ofLp i)| * (torusPartial i φ x) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have habs : |Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| =
                  |Real.cos (x.ofLp i)| * |(torusPartial i φ x) ^ 2| := abs_mul _ _
              rw [habs, abs_of_nonneg (sq_nonneg (torusPartial i φ x))]
        _ ≤ ∑ i : Fin d, 1 * (torusPartial i φ x) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)
        _ = torusGradSq φ x := by simp [torusGradSq_apply]
    rw [hexp]
    calc
      |(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 +
        (((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) *
          ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2|
          ≤ |(((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 4) * (torusWeight d x) ^ k *
              (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2| +
            |(((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) *
              ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| :=
            abs_add_le _ _
      _ ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ (k + 1) *
              torusGradSq φ x +
            (((k + 2 : ℕ) : ℝ) / 2) * (torusWeight d x) ^ (k + 1) * torusGradSq φ x :=
            add_le_add hterm1 hterm2
      _ = ((2 * ((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 2 : ℕ) : ℝ)) / 2) *
            (torusWeight d x) ^ (k + 2 - 1) * torusGradSq φ x := by
            change _ = ((2 * ((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 2 : ℕ) : ℝ)) / 2) *
              (torusWeight d x) ^ (k + 1) * torusGradSq φ x
            simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
            ring

end WeightCalculus

end Papers.arxiv_2607_23057
