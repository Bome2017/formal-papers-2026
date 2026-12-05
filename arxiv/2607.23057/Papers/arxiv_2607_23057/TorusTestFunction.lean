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

public import Papers.arxiv_2607_23057.DegenerateWeight
public import Papers.arxiv_2607_23057.WeightedIdentities

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Torus Iterated Laplacian Regularity and Test Function Estimates

Regularity and zero-mean preservation for iterated Laplacians $\Delta^r \varphi$ on
$\mathbb{T}^d = [-\pi, \pi]^d$, parity identities for $|D^\ell \varphi|^2$, and the explicit
test-function calculation for $\phi_1(x) = \sin(x_1)$ (`Huang-Ye.tex` Section 4.1,
`arXiv:2607.23057v1`).

## Main declarations

* `Papers.arxiv_2607_23057.IsTorusSmooth.torusLaplacian`,
  `Papers.arxiv_2607_23057.IsTorusSmooth.torusLaplacianIter`: regularity preservation for
  $\Delta$ and $\Delta^r$ on $C^k(\mathbb{T}^d)$.
* `Papers.arxiv_2607_23057.integral_torusLaplacian_eq_zero`,
  `Papers.arxiv_2607_23057.isZeroMeanTorusSmooth_torusLaplacianIter`: vanishing of
  $\int_{\mathbb{T}^d} \Delta\varphi\,dx$ and preservation of $\dot{C}^k(\mathbb{T}^d)$ under
  $\Delta^r$.
* `Papers.arxiv_2607_23057.torusHighGradNormSq_even_succ`,
  `Papers.arxiv_2607_23057.torusHighGradNormSq_odd_eq`,
  `Papers.arxiv_2607_23057.torusHighGradNormSq_odd_succ`: parity identities relating
  $|D^\ell\varphi|^2$ and $|D^{\ell+1}\varphi|^2$ via $\Delta^{\ell/2}\varphi$.
* `Papers.arxiv_2607_23057.torusSinTestFn`,
  `Papers.arxiv_2607_23057.isZeroMeanTorusSmooth_torusSinTestFn`,
  `Papers.arxiv_2607_23057.torusHighGradNormSq_torusSinTestFn`: smoothness, zero-mean, and
  explicit derivative norm squared of $\phi_1(x) = \sin(x_1)$.
* `Papers.arxiv_2607_23057.torusSinTestFn_weighted_energy_bound`,
  `Papers.arxiv_2607_23057.torusSinTestFn_weighted_energy_ratio`,
  `Papers.arxiv_2607_23057.torusHardyRellichConst_upper_bound`: quantitative and asymptotic
  energy formula `\eqref{phi1}` for $\phi_1$ and the upper bound `\eqref{upper}` on
  $C_{d, \ell+m, \ell, \gamma} / d^m$.

## Source correspondence

* Iterated Laplacian reductions and test-function calculation (`\eqref{phi1}`, `\eqref{upper}`):
  `Huang-Ye.tex` Section 4.1 (lines 653–712).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2607_23057

/-! ### Iterated Laplacian Regularity and Parity Identities -/

section IteratedLaplacian

private theorem isTorusSmooth_zero (d : ℕ) (k : ℕ∞ω) :
    IsTorusSmooth d k (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
  ⟨contDiff_const, fun _ _ ↦ rfl⟩

private theorem isTorusSmooth_finset_sum {ι : Type*} {d : ℕ} {k : ℕ∞ω} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, IsTorusSmooth d k (f i)) :
    IsTorusSmooth d k (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isTorusSmooth_zero d k
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isTorusSmooth_torusLaplacian {d k : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d (k + 2) φ) :
    IsTorusSmooth d k (torusLaplacian φ) := by
  have hcast : ((k + 1 : ℕ) : ℕ∞ω) + 1 = (k : ℕ∞ω) + 2 := by
    norm_cast
  have hφ' : IsTorusSmooth d ((k + 1 : ℕ) + 1 : ℕ∞ω) φ := by
    rwa [hcast]
  have heq : torusLaplacian φ = fun x ↦ ∑ j : Fin d, torusPartial j (torusPartial j φ) x :=
    funext (torusLaplacian_apply φ)
  rw [heq]
  exact isTorusSmooth_finset_sum Finset.univ fun j _ ↦
    (hφ'.torusPartial (k := k + 1) j).torusPartial (k := k) j

/-- If $\varphi \in C^{k+2}(\mathbb{T}^d)$, then $\Delta\varphi \in C^k(\mathbb{T}^d)$. -/
theorem IsTorusSmooth.torusLaplacian {d k : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d (k + 2) φ) :
    IsTorusSmooth d k (torusLaplacian φ) :=
  isTorusSmooth_torusLaplacian hφ

private theorem isTorusSmooth_torusLaplacianIter {d k r : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d (k + 2 * r) φ) :
    IsTorusSmooth d k (torusLaplacianIter r φ) := by
  induction r generalizing k with
  | zero =>
    simpa using hφ
  | succ r ih =>
    have hcast : ((k + 2 : ℕ) : ℕ∞ω) + 2 * (r : ℕ∞ω) = (k : ℕ∞ω) + 2 * ((r + 1 : ℕ) : ℕ∞ω) := by
      norm_cast
      ring
    have hφ' : IsTorusSmooth d ((k + 2 : ℕ) + 2 * r) φ := by
      rwa [hcast]
    have hr : IsTorusSmooth d (k + 2) (torusLaplacianIter r φ) := ih hφ'
    rw [torusLaplacianIter_succ]
    exact isTorusSmooth_torusLaplacian hr

/-- If $\varphi \in C^{k + 2r}(\mathbb{T}^d)$, then $\Delta^r\varphi \in C^k(\mathbb{T}^d)$. -/
theorem IsTorusSmooth.torusLaplacianIter {d k r : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d (k + 2 * r) φ) :
    IsTorusSmooth d k (torusLaplacianIter r φ) :=
  isTorusSmooth_torusLaplacianIter hφ

/-- The integral over $[-\pi, \pi]^d$ of $\Delta\varphi$ vanishes for every
$\varphi \in C^2(\mathbb{T}^d)$. -/
theorem integral_torusLaplacian_eq_zero {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 2 φ) :
    ∫ x in torusCube d, torusLaplacian φ x = 0 := by
  have h1 : ∀ j : Fin d, IsTorusSmooth d 1 (torusPartial j φ) := fun j ↦
    hφ.torusPartial (k := 1) j
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x ↦ torusPartial j (torusPartial j φ) x)
        (volume.restrict (torusCube d)) := by
    intro j _
    have h0 : IsTorusSmooth d 0 (torusPartial j (torusPartial j φ)) :=
      (h1 j).torusPartial (k := 0) j
    exact h0.continuous.continuousOn.integrableOn_compact (isCompact_torusCube d)
  have heq : (fun x ↦ torusLaplacian φ x) =
      fun x ↦ ∑ j : Fin d, torusPartial j (torusPartial j φ) x := by
    ext x
    exact torusLaplacian_apply φ x
  rw [heq, MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact integral_torusPartial_eq_zero j (h1 j)

/-- Iterated Laplacians preserve the zero-mean periodic smooth space: if
$\varphi \in \dot{C}^{k + 2r}(\mathbb{T}^d)$, then
$\Delta^r \varphi \in \dot{C}^k(\mathbb{T}^d)$. -/
theorem isZeroMeanTorusSmooth_torusLaplacianIter {d k r : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsZeroMeanTorusSmooth d (k + 2 * r) φ) :
    IsZeroMeanTorusSmooth d k (torusLaplacianIter r φ) := by
  refine ⟨hφ.1.torusLaplacianIter, ?_⟩
  cases r with
  | zero =>
    simpa using hφ.2
  | succ r =>
    have hle : ((2 + 2 * r : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) + 2 * ((r + 1 : ℕ) : ℕ∞ω) := by
      norm_cast
      omega
    have h2 : IsTorusSmooth d 2 (torusLaplacianIter r φ) :=
      (hφ.1.of_le hle).torusLaplacianIter
    rw [torusLaplacianIter_succ]
    exact integral_torusLaplacian_eq_zero h2

/-- When $\ell$ is even, $|D^{\ell+1}\varphi(x)|^2 = |\nabla(\Delta^{\ell/2}\varphi)(x)|^2$. -/
theorem torusHighGradNormSq_even_succ {d l : ℕ} (hl : Even l)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq (l + 1) φ x = torusGradSq (torusLaplacianIter (l / 2) φ) x := by
  rw [torusHighGradNormSq_odd hl.add_one, Nat.add_sub_cancel]

/-- When $\ell$ is odd, $|D^\ell\varphi(x)|^2 = |\nabla(\Delta^{\ell/2}\varphi)(x)|^2$. -/
theorem torusHighGradNormSq_odd_eq {d l : ℕ} (hl : Odd l)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l φ x = torusGradSq (torusLaplacianIter (l / 2) φ) x := by
  obtain ⟨r, rfl⟩ := hl
  rw [torusHighGradNormSq_odd ⟨r, rfl⟩]
  have hdiv : (2 * r + 1 - 1) / 2 = (2 * r + 1) / 2 := by omega
  rw [hdiv]

/-- When $\ell$ is odd, $|D^{\ell+1}\varphi(x)|^2 = (\Delta(\Delta^{\ell/2}\varphi)(x))^2$. -/
theorem torusHighGradNormSq_odd_succ {d l : ℕ} (hl : Odd l)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq (l + 1) φ x =
      (torusLaplacian (torusLaplacianIter (l / 2) φ) x) ^ 2 := by
  obtain ⟨r, rfl⟩ := hl
  have hev : Even (2 * r + 1 + 1) := Odd.add_one ⟨r, rfl⟩
  rw [torusHighGradNormSq_even hev]
  have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  have h2 : (2 * r + 1) / 2 = r := by omega
  rw [h1, h2, torusLaplacianIter_succ]

end IteratedLaplacian

/-! ### Test Function $\phi_1(x) = \sin(x_1)$ and Basic Calculus -/

section TestFunction

/-- The test function $\phi_1(x) = \sin(x_1)$ on the flat torus $\mathbb{T}^d$ for $d \ge 1$
(`Huang-Ye.tex` line 674). -/
noncomputable def torusSinTestFn {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ Real.sin (x.ofLp ⟨0, hd⟩)

/-- Definitional unfolding of `torusSinTestFn`. -/
theorem torusSinTestFn_def {d : ℕ} (hd : 1 ≤ d) :
    torusSinTestFn hd = fun x ↦ Real.sin (x.ofLp ⟨0, hd⟩) := by
  rfl

/-- Pointwise evaluation of `torusSinTestFn`. -/
@[simp]
theorem torusSinTestFn_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    torusSinTestFn hd x = Real.sin (x.ofLp ⟨0, hd⟩) := by
  rfl

/-- For every $d \ge 1$ and $k \in \mathbb{N} \cup \{\infty, \omega\}$, the test function
$\phi_1(x) = \sin(x_1)$ belongs to $\dot{C}^k(\mathbb{T}^d)$. -/
theorem isZeroMeanTorusSmooth_torusSinTestFn {d : ℕ} (hd : 1 ≤ d) (k : ℕ∞ω) :
    IsZeroMeanTorusSmooth d k (torusSinTestFn hd) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcont : ContDiff ℝ k (torusSinTestFn hd) := by
    rw [torusSinTestFn_def]
    exact Real.contDiff_sin.comp L.contDiff
  have hper : IsPeriodicTorus d (torusSinTestFn hd) := by
    intro x j
    simp only [torusSinTestFn_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hji : i₀ = j
    · subst hji
      simp [i₀, Real.sin_add_two_pi]
    · simp [i₀, Pi.single_eq_of_ne hji]
  have hmean : ∫ x in torusCube d, torusSinTestFn hd x = 0 := by
    let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))
    have hmp : MeasurePreserving negE volume volume := negE.measurePreserving
    have hemb : MeasurableEmbedding negE := negE.toHomeomorph.measurableEmbedding
    have hpre : negE ⁻¹' torusCube d = torusCube d := by
      ext x
      simp only [Set.mem_preimage, mem_torusCube_iff, negE, LinearIsometryEquiv.coe_neg,
        WithLp.ofLp_neg, Pi.neg_apply, Set.mem_Icc]
      constructor
      · intro hx j
        exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
      · intro hx j
        exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
    have hneg_int :
        ∫ x in torusCube d, torusSinTestFn hd x =
          ∫ x in torusCube d, torusSinTestFn hd (-x) := by
      have h1 := hmp.setIntegral_preimage_emb hemb (torusSinTestFn hd) (torusCube d)
      rw [hpre] at h1
      exact h1.symm
    have hneg_val : (fun x ↦ torusSinTestFn hd (-x)) = fun x ↦ -torusSinTestFn hd x := by
      ext x
      simp [torusSinTestFn_apply, Real.sin_neg]
    rw [hneg_val, MeasureTheory.integral_neg] at hneg_int
    linarith
  exact ⟨⟨hcont, hper⟩, hmean⟩

private theorem torusPartial_sin_coord {d : ℕ} (i₀ j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) x =
      if j = i₀ then Real.cos (x.ofLp i₀) else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) = Real.sin ∘ L := rfl
  have hfderiv : fderiv ℝ (Real.sin ∘ L) x = (Real.cos (L x)) • L :=
    ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [torusPartial_apply, hcomp, hfderiv, smul_apply, smul_eq_mul]
  by_cases hji : j = i₀
  · subst hji
    simp [L, EuclideanSpace.proj]
  · simp [L, EuclideanSpace.proj, hji]

private theorem torusPartial_cos_coord {d : ℕ} (i₀ j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y.ofLp i₀)) x =
      if j = i₀ then -Real.sin (x.ofLp i₀) else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y.ofLp i₀)) = Real.cos ∘ L := rfl
  have hfderiv : fderiv ℝ (Real.cos ∘ L) x = (-Real.sin (L x)) • L :=
    ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  rw [torusPartial_apply, hcomp, hfderiv, smul_apply, smul_eq_mul]
  by_cases hji : j = i₀
  · subst hji
    simp [L, EuclideanSpace.proj]
  · simp [L, EuclideanSpace.proj, hji]

private theorem torusLaplacianIter_torusSinTestFn {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    torusLaplacianIter r (torusSinTestFn hd) =
      fun x ↦ (-1 : ℝ) ^ r * Real.sin (x.ofLp ⟨0, hd⟩) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hsin_diff :
      Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp ⟨0, hd⟩)) :=
    Real.differentiable_sin.comp L.differentiable
  have hcos_diff :
      Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y.ofLp ⟨0, hd⟩)) :=
    Real.differentiable_cos.comp L.differentiable
  induction r with
  | zero =>
    ext x
    simp [torusSinTestFn_apply]
  | succ r ih =>
    ext x
    rw [torusLaplacianIter_succ, ih, torusLaplacian_apply]
    have hstep1 : ∀ j : Fin d,
        torusPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦
            (-1 : ℝ) ^ r * Real.sin (y.ofLp ⟨0, hd⟩)) =
          fun y ↦ if j = ⟨0, hd⟩ then (-1 : ℝ) ^ r * Real.cos (y.ofLp ⟨0, hd⟩) else 0 := by
      intro j
      ext y
      rw [torusPartial_const_mul j _ hsin_diff y, torusPartial_sin_coord]
      split_ifs <;> ring
    simp_rw [hstep1]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp only [↓reduceIte]
      rw [torusPartial_const_mul ⟨0, hd⟩ _ hcos_diff x, torusPartial_cos_coord]
      simp [pow_succ]
    · intro j _ hji
      simp only [hji, ↓reduceIte]
      exact torusPartial_zero j x
    · intro hi₀
      exact absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) hi₀

/-- Pointwise squared higher-order gradient of $\phi_1(x) = \sin(x_1)$:
$|D^\ell\phi_1(x)|^2 = \sin^2(x_1)$ for even $\ell$ and $\cos^2(x_1)$ for odd $\ell$. -/
theorem torusHighGradNormSq_torusSinTestFn {d : ℕ} (hd : 1 ≤ d) (l : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHighGradNormSq l (torusSinTestFn hd) x =
      if Even l then (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 else (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  rw [torusHighGradNormSq_apply]
  split_ifs with hl
  · rw [torusLaplacianIter_torusSinTestFn hd]
    have hsq : ((-1 : ℝ) ^ (l / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℝ) ^ (l / 2) * Real.sin (x.ofLp i₀)) ^ 2 =
          ((-1 : ℝ) ^ (l / 2)) ^ 2 * (Real.sin (x.ofLp i₀)) ^ 2 := by ring
      _ = (Real.sin (x.ofLp i₀)) ^ 2 := by rw [hsq, one_mul]
  · rw [torusLaplacianIter_torusSinTestFn hd, torusGradSq_apply]
    have hsin_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y.ofLp i₀)) :=
      Real.differentiable_sin.comp L.differentiable
    rw [Finset.sum_eq_single i₀]
    · rw [torusPartial_const_mul i₀ _ hsin_diff x, torusPartial_sin_coord]
      simp only [↓reduceIte]
      have hsq : ((-1 : ℝ) ^ ((l - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc
        ((-1 : ℝ) ^ ((l - 1) / 2) * Real.cos (x.ofLp i₀)) ^ 2 =
            ((-1 : ℝ) ^ ((l - 1) / 2)) ^ 2 * (Real.cos (x.ofLp i₀)) ^ 2 := by ring
        _ = (Real.cos (x.ofLp i₀)) ^ 2 := by rw [hsq, one_mul]
    · intro j _ hji
      rw [torusPartial_const_mul j _ hsin_diff x, torusPartial_sin_coord]
      simp [hji]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀

end TestFunction

/-! ### Quantitative Energy Estimate and Upper Bound (`\eqref{phi1}`, `\eqref{upper}`) -/

section EnergyAsymptotics

private lemma continuous_sin_coord_sq {d : ℕ} (j : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.sin (x.ofLp j)) ^ 2) := by
  have h : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (x.ofLp j)) :=
    Real.continuous_sin.comp (EuclideanSpace.proj j).continuous
  fun_prop

private lemma continuous_cos_coord_sq {d : ℕ} (j : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (x.ofLp j)) ^ 2) := by
  have h : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j)) :=
    Real.continuous_cos.comp (EuclideanSpace.proj j).continuous
  fun_prop

private lemma integrable_torusProbMeasure_of_continuous {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable g (torusProbMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
  exact hC x hx

private lemma measurePreserving_coord_torusProbMeasure {d : ℕ} (j : Fin d) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j)
      (torusProbMeasure d) (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])
  have hofLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      (torusProbMeasure d)
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) := by
    refine ⟨WithLp.measurable_ofLp 2 (Fin d → ℝ), ?_⟩
    rw [torusProbMeasure_def, Measure.uniformCube_def,
      Measure.map_map (WithLp.measurable_ofLp 2 (Fin d → ℝ)) (WithLp.measurable_toLp 2 _)]
    have hid : ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ WithLp.toLp 2) = id :=
      rfl
    rw [hid, Measure.map_id]
  exact (measurePreserving_eval _ j).comp hofLp

private lemma integral_coord_comp_torusProbMeasure {d : ℕ} (j : Fin d) (h : ℝ → ℝ)
    (hh : Continuous h := by fun_prop) :
    ∫ x, h (x.ofLp j) ∂torusProbMeasure d =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, h t := by
  have hmp := measurePreserving_coord_torusProbMeasure j
  have h1 : ∫ x, h (x.ofLp j) ∂torusProbMeasure d =
      ∫ t, h t ∂TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi := by
    rw [← hmp.map_eq]
    exact (MeasureTheory.integral_map hmp.measurable.aemeasurable
      hh.aestronglyMeasurable).symm
  rw [h1, TauCeti.Probability.integral_uniformMeasure (by linarith [Real.pi_pos]),
    show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul]

private lemma intervalIntegral_cos_sq :
    ∫ t in (-Real.pi)..Real.pi, (Real.cos t) ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * t) / 4
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt F ((Real.cos t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4) (Real.cos (2 * t) * 2 / 4) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      exact ((Real.hasDerivAt_sin (2 * t)).comp t hm).div_const 4
    have hsum := h1.add h2
    convert hsum using 1
    rw [Real.cos_two_mul]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.cos t) ^ 2) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦ (Real.cos t) ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_neg, Real.sin_neg, Real.sin_two_mul, Real.sin_pi]
  ring

private lemma intervalIntegral_sin_sq :
    ∫ t in (-Real.pi)..Real.pi, (Real.sin t) ^ 2 = Real.pi := by
  have heq : (fun t : ℝ ↦ (Real.sin t) ^ 2) = fun t ↦ 1 - (Real.cos t) ^ 2 := by
    ext t
    linarith [Real.sin_sq_add_cos_sq t]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.cos t) ^ 2) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦ (Real.cos t) ^ 2).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral_cos_sq, smul_eq_mul]
  ring

private lemma intervalIntegral_sin_sq_mul_cos :
    ∫ t in (-Real.pi)..Real.pi, (Real.sin t) ^ 2 * Real.cos t = 0 := by
  let F : ℝ → ℝ := fun t ↦ (Real.sin t) ^ 3 / 3
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F ((Real.sin t) ^ 2 * Real.cos t) t := by
    intro t _
    have hp : HasDerivAt (fun s : ℝ ↦ (Real.sin s) ^ 3)
        ((3 : ℕ) * (Real.sin t) ^ (3 - 1) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).pow 3
    convert hp.div_const 3 using 1
    simp only [Nat.cast_ofNat]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.sin t) ^ 2 * Real.cos t) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦ (Real.sin t) ^ 2 * Real.cos t).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma intervalIntegral_cos_sq_mul_cos :
    ∫ t in (-Real.pi)..Real.pi, (Real.cos t) ^ 2 * Real.cos t = 0 := by
  have heq : (fun t : ℝ ↦ (Real.cos t) ^ 2 * Real.cos t) =
      fun t ↦ Real.cos t - (Real.sin t) ^ 2 * Real.cos t := by
    ext t
    linear_combination Real.cos t * Real.sin_sq_add_cos_sq t
  have hint1 : IntervalIntegrable Real.cos volume (-Real.pi) Real.pi :=
    Real.continuous_cos.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (Real.sin t) ^ 2 * Real.cos t) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦ (Real.sin t) ^ 2 * Real.cos t).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub hint1 hint2, integral_cos,
    intervalIntegral_sin_sq_mul_cos]
  simp

private lemma integral_sinTestFn_gradSq {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (if Even l then (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 else (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2)
      ∂torusProbMeasure d = 1 / 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases hl : Even l
  · simp only [hl, ↓reduceIte]
    rw [integral_coord_comp_torusProbMeasure i₀ (fun t : ℝ ↦ (Real.sin t) ^ 2),
      intervalIntegral_sin_sq]
    field_simp [Real.pi_ne_zero]
  · simp only [hl, ↓reduceIte]
    rw [integral_coord_comp_torusProbMeasure i₀ (fun t : ℝ ↦ (Real.cos t) ^ 2),
      intervalIntegral_cos_sq]
    field_simp [Real.pi_ne_zero]

private lemma integral_sinTestFn_gradSq_mul_cos {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (if Even l then (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 else (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2) *
          Real.cos (x.ofLp j)
      ∂torusProbMeasure d = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases hji : j = i₀
  · subst hji
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte]
      rw [integral_coord_comp_torusProbMeasure i₀ (fun t : ℝ ↦ (Real.sin t) ^ 2 * Real.cos t),
        intervalIntegral_sin_sq_mul_cos, mul_zero]
    · simp only [hl, ↓reduceIte]
      rw [integral_coord_comp_torusProbMeasure i₀ (fun t : ℝ ↦ (Real.cos t) ^ 2 * Real.cos t),
        intervalIntegral_cos_sq_mul_cos, mul_zero]
  · have h_indep :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ -Real.cos (x.ofLp i₀)) ⟂ᵢ[torusProbMeasure d]
          (fun x : EuclideanSpace ℝ (Fin d) ↦ -Real.cos (x.ofLp j)) :=
      (iIndepFun_neg_cos_torusProbMeasure d).indepFun (Ne.symm hji)
    have hcos_zero : ∫ x, Real.cos (x.ofLp j) ∂torusProbMeasure d = 0 := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j)) =
          fun x ↦ -(-Real.cos (x.ofLp j)) := by
        ext x; ring
      rw [heq, integral_neg, integral_neg_cos_coord_torusProbMeasure d j, neg_zero]
    have hcos_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j))
        (torusProbMeasure d) :=
      (Real.continuous_cos.comp (EuclideanSpace.proj j).continuous).aestronglyMeasurable
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte]
      have hind_sin :
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.sin (x.ofLp i₀)) ^ 2) ⟂ᵢ[torusProbMeasure d]
            (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j)) := by
        have hcomp1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.sin (x.ofLp i₀)) ^ 2) =
            (fun t : ℝ ↦ 1 - t ^ 2) ∘ (fun x ↦ -Real.cos (x.ofLp i₀)) := by
          ext x
          simp only [Function.comp_def, neg_sq]
          linarith [Real.sin_sq_add_cos_sq (x.ofLp i₀)]
        have hcomp2 : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j)) =
            (fun t : ℝ ↦ -t) ∘ (fun x ↦ -Real.cos (x.ofLp j)) := by
          ext x; simp
        rw [hcomp1, hcomp2]
        exact h_indep.comp (by fun_prop : Measurable fun t : ℝ ↦ 1 - t ^ 2)
          continuous_neg.measurable
      have hsin_meas :
          AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.sin (x.ofLp i₀)) ^ 2)
            (torusProbMeasure d) :=
        (continuous_sin_coord_sq i₀).aestronglyMeasurable
      rw [hind_sin.integral_fun_mul_eq_mul_integral hsin_meas hcos_meas, hcos_zero, mul_zero]
    · simp only [hl, ↓reduceIte]
      have hind_cos :
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (x.ofLp i₀)) ^ 2) ⟂ᵢ[torusProbMeasure d]
            (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j)) := by
        have hcomp1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (x.ofLp i₀)) ^ 2) =
            (fun t : ℝ ↦ t ^ 2) ∘ (fun x ↦ -Real.cos (x.ofLp i₀)) := by
          ext x; simp
        have hcomp2 : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (x.ofLp j)) =
            (fun t : ℝ ↦ -t) ∘ (fun x ↦ -Real.cos (x.ofLp j)) := by
          ext x; simp
        rw [hcomp1, hcomp2]
        exact h_indep.comp (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2) continuous_neg.measurable
      have hcos2_meas :
          AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (x.ofLp i₀)) ^ 2)
            (torusProbMeasure d) :=
        (continuous_cos_coord_sq i₀).aestronglyMeasurable
      rw [hind_cos.integral_fun_mul_eq_mul_integral hcos2_meas hcos_meas, hcos_zero, mul_zero]

private lemma integral_sinTestFn_gradSq_mul_one_sub {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        (if Even l then (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 else (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2) *
          (1 - normTorusWeight d x)
      ∂torusProbMeasure d = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    if Even l then (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 else (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2
  have hexp :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ g x * (1 - normTorusWeight d x)) =
      fun x ↦ (d : ℝ)⁻¹ * ∑ j : Fin d, g x * Real.cos (x.ofLp j) := by
    ext x
    have havg : 1 - normTorusWeight d x = (d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (x.ofLp j) := by
      have h := normTorusWeight_sub_one_eq_avg hd x
      simp only [Finset.sum_neg_distrib, mul_neg] at h
      linarith
    rw [havg, Finset.mul_sum]
    calc
      g x * ∑ j : Fin d, (d : ℝ)⁻¹ * Real.cos (x.ofLp j) =
          ∑ j : Fin d, (d : ℝ)⁻¹ * (g x * Real.cos (x.ofLp j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (d : ℝ)⁻¹ * ∑ j : Fin d, g x * Real.cos (x.ofLp j) := by
        rw [← Finset.mul_sum]
  have hg_cont : Continuous g := by
    by_cases hl : Even l
    · have hge : g = fun x ↦ (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 := by
        ext x; simp [g, hl]
      rw [hge]
      exact continuous_sin_coord_sq ⟨0, hd⟩
    · have hge : g = fun x ↦ (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2 := by
        ext x; simp [g, hl]
      rw [hge]
      exact continuous_cos_coord_sq ⟨0, hd⟩
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x ↦ g x * Real.cos (x.ofLp j)) (torusProbMeasure d) := fun j _ ↦
    integrable_torusProbMeasure_of_continuous
      (hg_cont.mul (Real.continuous_cos.comp (EuclideanSpace.proj j).continuous))
  change ∫ x, g x * (1 - normTorusWeight d x) ∂torusProbMeasure d = 0
  have hterm : ∀ j : Fin d, ∫ x, g x * Real.cos (x.ofLp j) ∂torusProbMeasure d = 0 :=
    integral_sinTestFn_gradSq_mul_cos hd l
  rw [hexp, integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ hint]
  simp [hterm]

private lemma integral_one_sub_normTorusWeight_sq_le_inv {d : ℕ} (hd : 1 ≤ d) :
    ∫ x, (1 - normTorusWeight d x) ^ 2 ∂torusProbMeasure d ≤ (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let Y : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ -Real.cos (x.ofLp j)
  have hindep := iIndepFun_neg_cos_torusProbMeasure d
  have hmeas : ∀ j, AEMeasurable (Y j) (torusProbMeasure d) := fun j ↦
    (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous).measurable.aemeasurable
  have hzero : ∀ j, ∫ x, Y j x ∂torusProbMeasure d = 0 :=
    integral_neg_cos_coord_torusProbMeasure d
  have hint_prod : ∀ i j : Fin d,
      Integrable (fun x ↦ Y i x * Y j x) (torusProbMeasure d) := fun i j ↦
    integrable_torusProbMeasure_of_continuous
      ((Real.continuous_cos.neg.comp (EuclideanSpace.proj i).continuous).mul
        (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous))
  have hdiag : ∀ i : Fin d, ∫ x, Y i x * Y i x ∂torusProbMeasure d ≤ 1 := by
    intro i
    calc
      ∫ x, Y i x * Y i x ∂torusProbMeasure d ≤
          ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂torusProbMeasure d := by
        refine integral_mono (hint_prod i i) (integrable_const 1) fun x ↦ ?_
        have hcos : Real.cos (x.ofLp i) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        dsimp only [Y]; nlinarith
      _ = 1 := by simp
  have hoff : ∀ i j : Fin d, i ≠ j → ∫ x, Y i x * Y j x ∂torusProbMeasure d = 0 := by
    intro i j hij
    have hij_ind : ProbabilityTheory.IndepFun (Y i) (Y j) (torusProbMeasure d) :=
      hindep.indepFun hij
    rw [hij_ind.integral_fun_mul_eq_mul_integral
      (hmeas i).aestronglyMeasurable (hmeas j).aestronglyMeasurable, hzero i, zero_mul]
  have hexp :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - normTorusWeight d x) ^ 2) =
        fun x ↦ ((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, Y i x * Y j x := by
    ext x
    have hsub : 1 - normTorusWeight d x = -((d : ℝ)⁻¹ * ∑ j : Fin d, Y j x) := by
      have havg := normTorusWeight_sub_one_eq_avg hd x
      dsimp only [Y]
      linarith
    rw [hsub, neg_sq, mul_pow, sq (∑ j : Fin d, Y j x), Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j)]
  simp_rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hint_prod _ j)]
  have hsum_le :
      (∑ i : Fin d, ∑ j : Fin d, ∫ x, Y i x * Y j x ∂torusProbMeasure d) ≤ (d : ℝ) := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, ∫ x, Y i x * Y j x ∂torusProbMeasure d)
        = ∑ i : Fin d, ∫ x, Y i x * Y i x ∂torusProbMeasure d := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji; exact hoff i j hji.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (d : ℝ) := by simp
  calc
    ((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ∫ x, Y i x * Y j x ∂torusProbMeasure d
      ≤ ((d : ℝ)⁻¹) ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (d : ℝ)⁻¹ := by field_simp [hd_ne]

/-- Quantitative weighted energy estimate for $\phi_1(x) = \sin(x_1)$ (`\eqref{phi1}`,
`Huang-Ye.tex` lines 675–706): for $d \ge 1$ and $\ell, \gamma \in \mathbb{N}$,
$\left|\frac{(2/d)^\gamma}{(2\pi)^d} \int_{\mathbb{T}^d} |D^\ell \phi_1|^2 \omega^\gamma\,dx
- \frac{1}{2}\right| \le \frac{2^\gamma}{d}$. -/
theorem torusSinTestFn_weighted_energy_bound {d : ℕ} (hd : 1 ≤ d) (l γ : ℕ) :
    |(2 / (d : ℝ)) ^ γ *
        (∫ x in torusCube d,
          torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
        (2 * Real.pi) ^ d - 1 / 2| ≤ (2 : ℝ) ^ γ / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    if Even l then (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 else (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - normTorusWeight d x
  have hg_eq : ∀ x, torusHighGradNormSq l (torusSinTestFn hd) x = g x :=
    torusHighGradNormSq_torusSinTestFn hd l
  simp_rw [hg_eq]
  have hg_cont : Continuous g := by
    by_cases hl : Even l
    · have hge : g = fun x ↦ (Real.sin (x.ofLp ⟨0, hd⟩)) ^ 2 := by
        ext x; simp [g, hl]
      rw [hge]
      exact continuous_sin_coord_sq ⟨0, hd⟩
    · have hge : g = fun x ↦ (Real.cos (x.ofLp ⟨0, hd⟩)) ^ 2 := by
        ext x; simp [g, hl]
      rw [hge]
      exact continuous_cos_coord_sq ⟨0, hd⟩
  have hS_cont : Continuous S := continuous_const.sub (contDiff_normTorusWeight d 0).continuous
  have hlhs_eq :
      (2 / (d : ℝ)) ^ γ *
          (∫ x in torusCube d, g x * (torusWeight d x) ^ γ) / (2 * Real.pi) ^ d =
        ∫ x, g x * (1 - S x) ^ γ ∂torusProbMeasure d := by
    have hcube :
        (∫ x in torusCube d, g x * (torusWeight d x) ^ γ) / (2 * Real.pi) ^ d =
          ∫ x, g x * (torusWeight d x) ^ γ ∂torusProbMeasure d := by
      rw [div_eq_inv_mul, ← inv_pow, integral_torusProbMeasure]
    have hmul :
        (2 / (d : ℝ)) ^ γ * ∫ x, g x * (torusWeight d x) ^ γ ∂torusProbMeasure d =
          ∫ x, (2 / (d : ℝ)) ^ γ * (g x * (torusWeight d x) ^ γ) ∂torusProbMeasure d :=
      (integral_const_mul ((2 / (d : ℝ)) ^ γ) (fun x ↦ g x * (torusWeight d x) ^ γ)).symm
    have hpow :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 / (d : ℝ)) ^ γ * (g x * (torusWeight d x) ^ γ)) =
          fun x ↦ g x * (1 - S x) ^ γ := by
      ext x
      have h1mS : 1 - S x = normTorusWeight d x := by dsimp only [S]; ring
      rw [h1mS, normTorusWeight_apply, mul_pow]
      ring
    rw [mul_div_assoc, hcube, hmul, hpow]
  rw [hlhs_eq]
  rcases γ with _ | γ'
  · simp only [pow_zero, mul_one]
    rw [integral_sinTestFn_gradSq hd l, sub_self, abs_zero]
    positivity
  · rcases γ' with _ | m
    · have hexp : (fun x ↦ g x * (1 - S x) ^ 1) = fun x ↦ g x - g x * S x := by
        ext x; ring
      have hint1 : Integrable g (torusProbMeasure d) :=
        integrable_torusProbMeasure_of_continuous hg_cont
      have hint2 : Integrable (fun x ↦ g x * S x) (torusProbMeasure d) :=
        integrable_torusProbMeasure_of_continuous (hg_cont.mul hS_cont)
      rw [hexp, integral_sub hint1 hint2, integral_sinTestFn_gradSq hd l,
        integral_sinTestFn_gradSq_mul_one_sub hd l, sub_zero, sub_self, abs_zero]
      positivity
    · have hbinom : ∀ x : EuclideanSpace ℝ (Fin d),
          g x * (1 - S x) ^ (m + 2) =
            g x - ((m + 2 : ℕ) : ℝ) * (g x * S x) +
              ∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) *
                (g x * (-S x) ^ (k + 2)) := by
        intro x
        have hadd := add_pow (-S x) (1 : ℝ) (m + 2)
        have h1m : 1 - S x = -S x + 1 := by ring
        rw [h1m, hadd]
        simp only [one_pow, mul_one]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
          Nat.choose_one_right]
        rw [mul_add, mul_add, Finset.mul_sum]
        have hsum_eq :
            (∑ k ∈ Finset.range (m + 1),
                g x * ((-S x) ^ (k + 1 + 1) * ((Nat.choose (m + 2) (k + 1 + 1) : ℕ) : ℝ))) =
              ∑ k ∈ Finset.range (m + 1),
                ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (g x * (-S x) ^ (k + 2)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq]
        ring
      have hint_g : Integrable g (torusProbMeasure d) :=
        integrable_torusProbMeasure_of_continuous hg_cont
      have hint_gS_base : Integrable (fun x ↦ g x * S x) (torusProbMeasure d) :=
        integrable_torusProbMeasure_of_continuous (hg_cont.mul hS_cont)
      have hint_gS : Integrable (fun x ↦ ((m + 2 : ℕ) : ℝ) * (g x * S x))
          (torusProbMeasure d) :=
        hint_gS_base.const_mul _
      have hint_sub : Integrable (fun x ↦ g x - ((m + 2 : ℕ) : ℝ) * (g x * S x))
          (torusProbMeasure d) :=
        hint_g.sub hint_gS
      have hint_k : ∀ k ∈ Finset.range (m + 1),
          Integrable (fun x ↦ ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (g x * (-S x) ^ (k + 2)))
            (torusProbMeasure d) := fun k _ ↦
        (integrable_torusProbMeasure_of_continuous
          (hg_cont.mul ((hS_cont.neg).pow (k + 2)))).const_mul _
      have hint_sum :
          Integrable (fun x ↦ ∑ k ∈ Finset.range (m + 1),
              ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (g x * (-S x) ^ (k + 2)))
            (torusProbMeasure d) :=
        integrable_finsetSum (Finset.range (m + 1)) hint_k
      have heq_fn : (fun x ↦ g x * (1 - S x) ^ (m + 2)) =
          fun x ↦ (g x - ((m + 2 : ℕ) : ℝ) * (g x * S x)) +
            ∑ k ∈ Finset.range (m + 1),
              ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (g x * (-S x) ^ (k + 2)) :=
        funext hbinom
      rw [heq_fn, integral_add hint_sub hint_sum, integral_sub hint_g hint_gS,
        integral_const_mul ((m + 2 : ℕ) : ℝ) (fun x ↦ g x * S x),
        integral_sinTestFn_gradSq hd l, integral_sinTestFn_gradSq_mul_one_sub hd l,
        mul_zero, sub_zero, add_sub_cancel_left,
        MeasureTheory.integral_finsetSum (Finset.range (m + 1)) hint_k]
      have hterm_bound : ∀ k : ℕ,
          |((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) *
            ∫ x, g x * (-S x) ^ (k + 2) ∂torusProbMeasure d| ≤
            ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (d : ℝ)⁻¹ := by
        intro k
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hpt : ∀ x : EuclideanSpace ℝ (Fin d), |g x * (-S x) ^ (k + 2)| ≤ (S x) ^ 2 := by
          intro x
          have hg_nn : 0 ≤ g x := by
            dsimp only [g]
            split_ifs <;> positivity
          have hg_le : g x ≤ 1 := by
            dsimp only [g]
            split_ifs
            · exact Real.sin_sq_le_one _
            · exact Real.cos_sq_le_one _
          have hS_abs : |S x| ≤ 1 := by
            have hmem := normTorusWeight_mem_Icc d x
            exact abs_le.mpr ⟨by dsimp only [S]; linarith [hmem.2],
              by dsimp only [S]; linarith [hmem.1]⟩
          have hpow_le : |S x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hS_abs
          rw [abs_mul, abs_of_nonneg hg_nn, abs_pow, abs_neg, pow_add, sq_abs]
          calc
            g x * (|S x| ^ k * (S x) ^ 2) ≤ 1 * (1 * (S x) ^ 2) :=
              mul_le_mul hg_le (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _))
                (by positivity) zero_le_one
            _ = (S x) ^ 2 := by ring
        have hint_lhs : Integrable (fun x ↦ g x * (-S x) ^ (k + 2)) (torusProbMeasure d) :=
          integrable_torusProbMeasure_of_continuous (hg_cont.mul ((hS_cont.neg).pow (k + 2)))
        have hint_rhs : Integrable (fun x ↦ (S x) ^ 2) (torusProbMeasure d) :=
          integrable_torusProbMeasure_of_continuous (hS_cont.pow 2)
        calc
          |∫ x, g x * (-S x) ^ (k + 2) ∂torusProbMeasure d|
            ≤ ∫ x, |g x * (-S x) ^ (k + 2)| ∂torusProbMeasure d :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ x, (S x) ^ 2 ∂torusProbMeasure d :=
              integral_mono hint_lhs.abs hint_rhs hpt
          _ ≤ (d : ℝ)⁻¹ := integral_one_sub_normTorusWeight_sq_le_inv hd
      have hchoose_le :
          ∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (m + 2) := by
        have hnat : ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 2) (k + 2) ≤ 2 ^ (m + 2) := by
          have hsum := Nat.sum_range_choose (m + 2)
          rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
          have hidx : (∑ k ∈ Finset.range (m + 1), Nat.choose (m + 2) (k + 1 + 1)) =
              ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 2) (k + 2) := rfl
          rw [hidx] at hsum
          omega
        exact_mod_cast hnat
      calc
        |∑ k ∈ Finset.range (m + 1),
            ∫ x, ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (g x * (-S x) ^ (k + 2))
              ∂torusProbMeasure d|
          ≤ ∑ k ∈ Finset.range (m + 1),
              |∫ x, ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (g x * (-S x) ^ (k + 2))
                ∂torusProbMeasure d| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ) * (d : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [integral_const_mul]
            exact hterm_bound k
        _ = (∑ k ∈ Finset.range (m + 1),
              ((Nat.choose (m + 2) (k + 2) : ℕ) : ℝ)) * (d : ℝ)⁻¹ := by
            rw [← Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ (m + 2) * (d : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ = (2 : ℝ) ^ (m + 2) / (d : ℝ) := by rw [div_eq_mul_inv]

/-- Asymptotic energy ratio for $\phi_1(x) = \sin(x_1)$ (`\eqref{phi1}`, `Huang-Ye.tex` line
676): for fixed $\ell, \gamma \in \mathbb{N}$,
$\frac{\int_{\mathbb{T}^d} |D^\ell\phi_1|^2 \omega^\gamma\,dx}{(d/2)^\gamma (2\pi)^d / 2} \to 1$
as $d \to \infty$. -/
theorem torusSinTestFn_weighted_energy_ratio (l γ : ℕ) :
    Tendsto (fun d : ℕ ↦
      if hd : 1 ≤ d then
        (∫ x in torusCube d,
          torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
          (((d : ℝ) / 2) ^ γ * ((2 * Real.pi) ^ d / 2))
      else 0) atTop (𝓝 1) := by
  let f : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then
      (∫ x in torusCube d,
        torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
        (((d : ℝ) / 2) ^ γ * ((2 * Real.pi) ^ d / 2))
    else 0
  have hbound : ∀ d : ℕ, 1 ≤ d → |f d - 1| ≤ (2 : ℝ) ^ (γ + 1) / (d : ℝ) := by
    intro d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    have hfd : f d =
        2 * ((2 / (d : ℝ)) ^ γ *
          (∫ x in torusCube d,
            torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
          (2 * Real.pi) ^ d) := by
      dsimp only [f]
      split_ifs
      have hdiv_eq : ((d : ℝ) / 2) ^ γ = ((2 / (d : ℝ)) ^ γ)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hdiv_eq]
      field_simp [hd_pos.ne', h2pi_pos.ne']
    rw [hfd]
    have h1 :
        2 * ((2 / (d : ℝ)) ^ γ *
            (∫ x in torusCube d,
              torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
            (2 * Real.pi) ^ d) - 1 =
          2 * ((2 / (d : ℝ)) ^ γ *
            (∫ x in torusCube d,
              torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
            (2 * Real.pi) ^ d - 1 / 2) := by
      ring
    rw [h1, abs_mul, abs_of_pos two_pos]
    have hle := torusSinTestFn_weighted_energy_bound hd l γ
    calc
      2 * |(2 / (d : ℝ)) ^ γ *
            (∫ x in torusCube d,
              torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
            (2 * Real.pi) ^ d - 1 / 2|
        ≤ 2 * ((2 : ℝ) ^ γ / (d : ℝ)) := mul_le_mul_of_nonneg_left hle two_pos.le
      _ = (2 : ℝ) ^ (γ + 1) / (d : ℝ) := by rw [pow_succ']; ring
  have hlim_err : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (γ + 1) / (d : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      ((2 : ℝ) ^ (γ + 1))
    simpa [div_eq_mul_inv] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_err)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim_err) ?_ ?_
  · rw [eventually_atTop]
    refine ⟨1, fun d hd ↦ ?_⟩
    linarith [(abs_le.mp (hbound d hd)).1]
  · rw [eventually_atTop]
    refine ⟨1, fun d hd ↦ ?_⟩
    linarith [(abs_le.mp (hbound d hd)).2]

private lemma setIntegral_torusHighGradNormSq_sinTestFn_pos {d : ℕ} (hd : 1 ≤ d)
    (l γ : ℕ) :
    0 < ∫ x in torusCube d,
      torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ := by
  let i₀ : Fin d := ⟨0, hd⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ γ
  have hg_cont : Continuous g := by
    have h1 : Continuous (torusHighGradNormSq l (torusSinTestFn hd)) := by
      have heq : torusHighGradNormSq l (torusSinTestFn hd) =
          fun x ↦ if Even l then (Real.sin (x.ofLp i₀)) ^ 2 else
            (Real.cos (x.ofLp i₀)) ^ 2 :=
        funext (torusHighGradNormSq_torusSinTestFn hd l)
      rw [heq]
      by_cases hl : Even l
      · have hge : (fun x : EuclideanSpace ℝ (Fin d) ↦
            if Even l then (Real.sin (x.ofLp i₀)) ^ 2 else (Real.cos (x.ofLp i₀)) ^ 2) =
            fun x ↦ (Real.sin (x.ofLp i₀)) ^ 2 := by
          ext x; simp [hl]
        rw [hge]
        exact continuous_sin_coord_sq i₀
      · have hge : (fun x : EuclideanSpace ℝ (Fin d) ↦
            if Even l then (Real.sin (x.ofLp i₀)) ^ 2 else (Real.cos (x.ofLp i₀)) ^ 2) =
            fun x ↦ (Real.cos (x.ofLp i₀)) ^ 2 := by
          ext x; simp [hl]
        rw [hge]
        exact continuous_cos_coord_sq i₀
    exact h1.mul ((contDiff_torusWeight d 0).continuous.pow γ)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (torusHighGradNormSq_nonneg l (torusSinTestFn hd) x)
      (pow_nonneg (torusWeight_nonneg d x) γ)
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ Real.pi / 4)
  have hx₀_pos : 0 < g x₀ := by
    have h1 : 0 < torusHighGradNormSq l (torusSinTestFn hd) x₀ := by
      rw [torusHighGradNormSq_torusSinTestFn]
      simp only [x₀]
      split_ifs
      · exact sq_pos_of_pos
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
      · exact sq_pos_of_pos
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    have h2 : 0 < torusWeight d x₀ := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun j _ ↦ sq_nonneg (Real.sin (x₀.ofLp j / 2))) (Finset.mem_univ i₀))
      have harg : x₀.ofLp i₀ / 2 = Real.pi / 8 := by
        simp [x₀]; ring
      rw [harg]
      exact sq_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    exact mul_pos h1 (pow_pos h2 γ)
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ j : Fin d, x.ofLp j ∈ Set.Ioo (-Real.pi) Real.pi} ∩ Function.support g
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_ne_fun hg_cont continuous_const)
    have heq :
        {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x.ofLp j ∈ Set.Ioo (-Real.pi) Real.pi} =
        ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹'
          Set.Ioo (-Real.pi) Real.pi := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous
  have hx₀_U : x₀ ∈ U := by
    refine ⟨fun j ↦ ?_, Function.mem_support.mpr (ne_of_gt hx₀_pos)⟩
    simp only [x₀, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hU_sub : U ⊆ Function.support g ∩ torusCube d := fun x ⟨hx_open, hx_supp⟩ ↦
    ⟨hx_supp, fun j ↦ Set.Ioo_subset_Icc_self (hx_open j)⟩
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall hg_nonneg)
    (hg_cont.continuousOn.integrableOn_compact (isCompact_torusCube d))]
  exact lt_of_lt_of_le (hU_open.measure_pos volume ⟨x₀, hx₀_U⟩)
    (MeasureTheory.measure_mono hU_sub)

/-- Asymptotic upper bound for the sharp torus Hardy–Rellich constant (`\eqref{upper}`,
`Huang-Ye.tex` lines 707–711): for $\ell, m, \gamma \in \mathbb{N}$ with $m \le \gamma$,
$\limsup_{d \to \infty} C_{d, \ell+m, \ell, \gamma} / d^m \le 2^{-m}$. -/
theorem torusHardyRellichConst_upper_bound (l m γ : ℕ) (hmγ : m ≤ γ) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) ∧
      ∀ d : ℕ, 1 ≤ d → torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m ≤ U d := by
  let R₁ : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then
      (∫ x in torusCube d,
        torusHighGradNormSq (l + m) (torusSinTestFn hd) x * (torusWeight d x) ^ γ) /
        (((d : ℝ) / 2) ^ γ * ((2 * Real.pi) ^ d / 2))
    else 0
  let R₂ : ℕ → ℝ := fun d ↦
    if hd : 1 ≤ d then
      (∫ x in torusCube d,
        torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ (γ - m)) /
        (((d : ℝ) / 2) ^ (γ - m) * ((2 * Real.pi) ^ d / 2))
    else 0
  let U : ℕ → ℝ := fun d ↦ (2 : ℝ)⁻¹ ^ m * (R₁ d / R₂ d)
  refine ⟨U, ?_, fun d hd ↦ ?_⟩
  · have hR₁ : Tendsto R₁ atTop (𝓝 1) := torusSinTestFn_weighted_energy_ratio (l + m) γ
    have hR₂ : Tendsto R₂ atTop (𝓝 1) := torusSinTestFn_weighted_energy_ratio l (γ - m)
    have hdiv : Tendsto (fun d ↦ R₁ d / R₂ d) atTop (𝓝 (1 / 1)) := hR₁.div hR₂ one_ne_zero
    simpa [U] using hdiv.const_mul ((2 : ℝ)⁻¹ ^ m)
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ d / 2 := by positivity
    have hpow_m_pos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos hd_pos m
    have hzm : IsZeroMeanTorusSmooth d (l + m) (torusSinTestFn hd) :=
      isZeroMeanTorusSmooth_torusSinTestFn hd (l + m)
    have hspec := torusHardyRellichConst_spec d (l + m) l γ (torusSinTestFn hd) hzm
    have hexp_eq : γ + l - (l + m) = γ - m := by omega
    rw [hexp_eq] at hspec
    set num := ∫ x in torusCube d,
      torusHighGradNormSq (l + m) (torusSinTestFn hd) x * (torusWeight d x) ^ γ
    set den := ∫ x in torusCube d,
      torusHighGradNormSq l (torusSinTestFn hd) x * (torusWeight d x) ^ (γ - m)
    have hden_pos : 0 < den := setIntegral_torusHighGradNormSq_sinTestFn_pos hd l (γ - m)
    have hU_eq : U d = num / ((d : ℝ) ^ m * den) := by
      have hR₁_eq : R₁ d = num / (((d : ℝ) / 2) ^ γ * ((2 * Real.pi) ^ d / 2)) := by
        dsimp only [R₁]
        split_ifs
        rfl
      have hR₂_eq : R₂ d = den / (((d : ℝ) / 2) ^ (γ - m) * ((2 * Real.pi) ^ d / 2)) := by
        dsimp only [R₂]
        split_ifs
        rfl
      have hsplit : ((d : ℝ) / 2) ^ γ = ((d : ℝ) / 2) ^ (γ - m) * ((d : ℝ) / 2) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmγ]
      have hhalf_pos : (0 : ℝ) < ((d : ℝ) / 2) ^ (γ - m) := by positivity
      dsimp only [U]
      rw [hR₁_eq, hR₂_eq, hsplit]
      simp_rw [div_pow, inv_pow]
      field_simp [hd_pos.ne', h2pi_pos.ne', hden_pos.ne', hhalf_pos.ne']
    rw [hU_eq, div_le_div_iff₀ hpow_m_pos (mul_pos hpow_m_pos hden_pos)]
    calc
      torusHardyRellichConst d (l + m) l γ * ((d : ℝ) ^ m * den)
        = (torusHardyRellichConst d (l + m) l γ * den) * (d : ℝ) ^ m := by ring
      _ ≤ num * (d : ℝ) ^ m := mul_le_mul_of_nonneg_right hspec hpow_m_pos.le

end EnergyAsymptotics

end Papers.arxiv_2607_23057
