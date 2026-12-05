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

public import Papers.arxiv_2607_23057.KeyEstimatesFirstOrder
public import Papers.arxiv_2607_23057.RellichIdentities

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Second-Order Key Estimates on the Flat Torus

Formalization of the second-order weighted spectral gap estimate (`\eqref{gap1}`) and the
second-order weighted Hardy–Rellich inequality (`\eqref{general2}`) of Proposition 1.4 from
Sections 3.3 and 3.4 of Huang and Ye (`arXiv:2607.23057v1`).

## Main declarations

* `Papers.arxiv_2607_23057.integral_torusGradSq_mul_torusWeight_pow`: weighted gradient
  integration-by-parts identity (`\eqref{new1}`).
* `Papers.arxiv_2607_23057.torusLaplacian_torusWeight_pow_le`: pointwise upper bound on
  $\Delta(\omega^\gamma)$ for $\gamma \ge 1$.
* `Papers.arxiv_2607_23057.abs_integral_torusWeight_pow_mul_laplacian_le` and
  `Papers.arxiv_2607_23057.torus_weight_laplacian_sq_bound`: weighted torus-Laplacian
  remainder estimate (`\eqref{new4}`).
* `Papers.arxiv_2607_23057.torus_secondOrder_weight_gap`: Proposition 1.4 (`\eqref{gap1}`),
  $\int_{\mathbb{T}^d} |\Delta \varphi|^2 \omega^\gamma\,dx \ge
  (1 - o_d(1)) \int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^\gamma\,dx$ for
  $\varphi \in \dot{C}^2(\mathbb{T}^d)$.
* `Papers.arxiv_2607_23057.torusHessian_rpow_add_const_torusWeight_bound`: pointwise Hessian
  quadratic-form bound for $(\omega + \varepsilon)^\gamma$.
* `Papers.arxiv_2607_23057.torus_secondOrder_rellich_weight`: Proposition 1.4
  (`\eqref{general2}`), $\int_{\mathbb{T}^d} |\Delta \varphi|^2 \omega^\gamma\,dx \ge
  \frac{d}{2}(1 - o_d(1)) \int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^{\gamma-1}\,dx$ for
  $\varphi \in \dot{C}^2(\mathbb{T}^d)$.

## Source correspondence

* Second-order weighted spectral gap `\eqref{gap1}`: `Huang-Ye.tex` Proposition 1.4
  (lines 249–252) and Section 3.3 (lines 535–580).
* Second-order weighted Hardy–Rellich estimate `\eqref{general2}`: `Huang-Ye.tex` Proposition 1.4
  (lines 253–255) and Section 3.4 (lines 584–645).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2607_23057

section Helpers

private lemma continuous_finsetSum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_torusCube_cont {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusCube d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_torusCube d)

private lemma integrableOn_torusCube_finsetSum' {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (torusCube d) volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (torusCube d) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_torusCube_finsetSum' {ι : Type*} {d : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (torusCube d) volume) :
    ∫ x in torusCube d, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in torusCube d, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsplit, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_torusCube_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_torusPartial_of_two {d : ℕ} (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTorusSmooth d 2 f) :
    Continuous (torusPartial i (torusPartial j f)) :=
  ((hf.torusPartial (k := 1) j).torusPartial (k := 0) i).continuous

private lemma continuous_torusGradSq_of_one {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 1 φ) :
    Continuous (torusGradSq φ) := by
  have hφ1 : IsTorusSmooth d ((0 : ℕ) + 1) φ := hφ
  rw [torusGradSq_def]
  exact continuous_finsetSum' Finset.univ fun j _ ↦
    ((hφ1.torusPartial (k := 0) j).continuous).pow 2

private lemma continuous_torusLaplacian_of_two {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 2 φ) :
    Continuous (torusLaplacian φ) := by
  rw [torusLaplacian_def]
  exact continuous_finsetSum' Finset.univ fun j _ ↦ continuous_torusPartial_of_two j j hφ

private lemma torusGradSq_torusWeight_le_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusGradSq (torusWeight d) x ≤ torusWeight d x := by
  rw [torusGradSq_torusWeight]
  have hsum_nn : 0 ≤ ∑ j : Fin d, (Real.sin (x.ofLp j / 2)) ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

private lemma integral_cauchySchwarz_torusCube {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |∫ x in torusCube d, f x * g x| ≤
      √(∫ x in torusCube d, (f x) ^ 2) * √(∫ x in torusCube d, (g x) ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict (torusCube d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_torusCube d).measure_lt_top⟩
  obtain ⟨Cf, hCf⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Cg, hCg⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  have hmf : MemLp f 2 (volume.restrict (torusCube d)) := by
    refine MemLp.of_bound hf.aestronglyMeasurable Cf ?_
    filter_upwards [ae_restrict_mem (measurableSet_torusCube d)] with x hx
    exact hCf x hx
  have hmg : MemLp g 2 (volume.restrict (torusCube d)) := by
    refine MemLp.of_bound hg.aestronglyMeasurable Cg ?_
    filter_upwards [ae_restrict_mem (measurableSet_torusCube d)] with x hx
    exact hCg x hx
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmf hmg
  have hf2_nn : 0 ≤ ∫ x in torusCube d, (f x) ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  calc
    |∫ x in torusCube d, f x * g x|
      = √((∫ x in torusCube d, f x * g x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((∫ x in torusCube d, (f x) ^ 2) * ∫ x in torusCube d, (g x) ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = √(∫ x in torusCube d, (f x) ^ 2) * √(∫ x in torusCube d, (g x) ^ 2) :=
        Real.sqrt_mul hf2_nn _

private lemma torus_hardy_pred_le_four_div {d : ℕ} (hd : 1 ≤ d)
    {η₁ : ℝ} (hη₁ : η₁ < 1 / 2) {A B : ℝ} (hA_nn : 0 ≤ A)
    (hhardy : ((d : ℝ) / 2) * (1 - η₁) * A ≤ B) :
    A ≤ (4 / (d : ℝ)) * B := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ((d : ℝ) / 2) * (1 / 2 : ℝ) ≤ ((d : ℝ) / 2) * (1 - η₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hhalf : ((d : ℝ) / 4) * A ≤ ((d : ℝ) / 2) * (1 - η₁) * A := by
    calc
      ((d : ℝ) / 4) * A = ((d : ℝ) / 2) * (1 / 2 : ℝ) * A := by ring
      _ ≤ ((d : ℝ) / 2) * (1 - η₁) * A := mul_le_mul_of_nonneg_right h1 hA_nn
  have hmul := mul_le_mul_of_nonneg_left (hhalf.trans hhardy)
    (show (0 : ℝ) ≤ 4 / (d : ℝ) by positivity)
  rwa [show (4 / (d : ℝ)) * (((d : ℝ) / 4) * A) = A by field_simp [hd_pos.ne']] at hmul

end Helpers

section SecondOrderWeightGap

/-- Weighted gradient integration-by-parts identity (`Huang-Ye.tex` line 540, `\eqref{new1}`):
for $\varphi \in C^2(\mathbb{T}^d)$ and $\gamma \in \mathbb{N}$,
$$\int_{\mathbb{T}^d} \omega^\gamma |\nabla\varphi|^2\,dx =
\frac{1}{2}\int_{\mathbb{T}^d} \Delta(\omega^\gamma)\varphi^2\,dx -
\int_{\mathbb{T}^d} \omega^\gamma \varphi \Delta\varphi\,dx.$$ -/
theorem integral_torusGradSq_mul_torusWeight_pow {d : ℕ} (γ : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 2 φ) :
    ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ =
      (1 / 2 : ℝ) *
          (∫ x in torusCube d,
            torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2) -
        ∫ x in torusCube d, (torusWeight d x) ^ γ * (φ x * torusLaplacian φ x) := by
  have hω_sm2 : IsTorusSmooth d 2 (fun y ↦ (torusWeight d y) ^ γ) :=
    (isTorusSmooth_torusWeight d 2).pow γ
  have hω_sm1 : IsTorusSmooth d 1 (fun y ↦ (torusWeight d y) ^ γ) := hω_sm2.of_le (by decide)
  have hφ1 : IsTorusSmooth d 1 φ := hφ.of_le (by decide)
  have hω_diff : Differentiable ℝ (fun y ↦ (torusWeight d y) ^ γ) := hω_sm1.differentiable le_rfl
  have hφ_diff : Differentiable ℝ φ := hφ1.differentiable le_rfl
  have hterm : ∀ j : Fin d,
      ∫ x in torusCube d, (torusPartial j φ x) ^ 2 * (torusWeight d x) ^ γ =
        (1 / 2 : ℝ) * (∫ x in torusCube d,
            torusPartial j (torusPartial j (fun y ↦ (torusWeight d y) ^ γ)) x * (φ x) ^ 2) -
          ∫ x in torusCube d,
            (torusWeight d x) ^ γ * (φ x * torusPartial j (torusPartial j φ) x) := by
    intro j
    have hφj_sm1 : IsTorusSmooth d 1 (torusPartial j φ) := hφ.torusPartial (k := 1) j
    have hibp1 := integral_mul_torusPartial j (hω_sm1.mul hφj_sm1) hφ1
    have hibp2 :
        ∫ x in torusCube d,
            torusPartial j (fun y ↦ (torusWeight d y) ^ γ) x *
              torusPartial j (fun y ↦ (φ y) ^ 2) x =
          - ∫ x in torusCube d,
              torusPartial j (torusPartial j (fun y ↦ (torusWeight d y) ^ γ)) x * (φ x) ^ 2 :=
      integral_mul_torusPartial j (hω_sm2.torusPartial (k := 1) j) (hφ1.pow 2)
    have hlhs_eq :
        ∫ x in torusCube d, ((torusWeight d x) ^ γ * torusPartial j φ x) * torusPartial j φ x =
          ∫ x in torusCube d, (torusPartial j φ x) ^ 2 * (torusWeight d x) ^ γ := by
      congr 1; ext x; ring
    have hprod_eq :
        (fun x ↦ torusPartial j (fun y ↦ (torusWeight d y) ^ γ * torusPartial j φ y) x * φ x) =
          fun x ↦ (1 / 2 : ℝ) *
              (torusPartial j (fun y ↦ (torusWeight d y) ^ γ) x *
                torusPartial j (fun y ↦ (φ y) ^ 2) x) +
            (torusWeight d x) ^ γ * (φ x * torusPartial j (torusPartial j φ) x) := by
      ext x
      rw [torusPartial_mul j hω_diff (hφj_sm1.differentiable le_rfl) x,
        torusPartial_pow j hφ_diff 2 x]
      simp only [Nat.cast_ofNat]
      ring
    have hintA := integrableOn_torusCube_cont
      ((((hω_sm2.torusPartial (k := 1) j).continuous).fun_mul
        (((hφ1.pow 2).torusPartial (k := 0) j).continuous)).const_mul (1 / 2 : ℝ))
    have hintB := integrableOn_torusCube_cont
      (hω_sm1.continuous.fun_mul (hφ.continuous.fun_mul (continuous_torusPartial_of_two j j hφ)))
    rw [hlhs_eq] at hibp1
    rw [hprod_eq, integral_add hintA hintB, integral_const_mul, hibp2, mul_neg] at hibp1
    linarith
  have hsum_lhs :
      ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ =
        ∑ j : Fin d, ∫ x in torusCube d, (torusPartial j φ x) ^ 2 * (torusWeight d x) ^ γ := by
    rw [show (fun x ↦ torusGradSq φ x * (torusWeight d x) ^ γ) =
        fun x ↦ ∑ j : Fin d, (torusPartial j φ x) ^ 2 * (torusWeight d x) ^ γ by
      ext x; rw [torusGradSq_apply, Finset.sum_mul]]
    exact setIntegral_torusCube_finsetSum' Finset.univ fun j _ ↦ integrableOn_torusCube_cont
      ((((hφ1.torusPartial (k := 0) j).continuous).fun_pow 2).fun_mul hω_sm1.continuous)
  have hsum_rhs1 :
      ∫ x in torusCube d, torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2 =
        ∑ j : Fin d, ∫ x in torusCube d,
          torusPartial j (torusPartial j (fun y ↦ (torusWeight d y) ^ γ)) x * (φ x) ^ 2 := by
    rw [show (fun x ↦ torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2) =
        fun x ↦ ∑ j : Fin d,
          torusPartial j (torusPartial j (fun y ↦ (torusWeight d y) ^ γ)) x * (φ x) ^ 2 by
      ext x; rw [torusLaplacian_apply, Finset.sum_mul]]
    exact setIntegral_torusCube_finsetSum' Finset.univ fun j _ ↦ integrableOn_torusCube_cont
      ((continuous_torusPartial_of_two j j hω_sm2).fun_mul (hφ.continuous.fun_pow 2))
  have hsum_rhs2 :
      ∫ x in torusCube d, (torusWeight d x) ^ γ * (φ x * torusLaplacian φ x) =
        ∑ j : Fin d, ∫ x in torusCube d,
          (torusWeight d x) ^ γ * (φ x * torusPartial j (torusPartial j φ) x) := by
    rw [show (fun x ↦ (torusWeight d x) ^ γ * (φ x * torusLaplacian φ x)) =
        fun x ↦ ∑ j : Fin d,
          (torusWeight d x) ^ γ * (φ x * torusPartial j (torusPartial j φ) x) by
      ext x; rw [torusLaplacian_apply, Finset.mul_sum, Finset.mul_sum]]
    exact setIntegral_torusCube_finsetSum' Finset.univ fun j _ ↦ integrableOn_torusCube_cont
      (hω_sm1.continuous.fun_mul (hφ.continuous.fun_mul (continuous_torusPartial_of_two j j hφ)))
  rw [hsum_lhs, hsum_rhs1, hsum_rhs2]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Pointwise upper bound on $\Delta(\omega^\gamma)$ (`Huang-Ye.tex` line 548):
for $\gamma \ge 1$,
$$\Delta(\omega^\gamma) \le \gamma \omega^{\gamma-1}\Delta\omega +
\gamma(\gamma - 1)\omega^{\gamma-1}.$$ -/
theorem torusLaplacian_torusWeight_pow_le {d γ : ℕ} (hγ : 1 ≤ γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x ≤
      (γ : ℝ) * (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x +
        (γ : ℝ) * ((γ : ℝ) - 1) * (torusWeight d x) ^ (γ - 1) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ2
  · simp only [pow_one, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, sub_self, mul_zero,
      zero_mul, add_zero, le_refl]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, γ = k + 2 := ⟨γ - 2, by omega⟩
    have hw_diff : Differentiable ℝ (torusWeight d) :=
      (contDiff_torusWeight d 1).differentiable (by decide)
    have hw_part_diff : ∀ j : Fin d, Differentiable ℝ (torusPartial j (torusWeight d)) :=
      fun j ↦ ((isTorusSmooth_torusWeight d 2).torusPartial (k := 1) j).differentiable le_rfl
    have hdiag : ∀ j : Fin d,
        torusPartial j (torusPartial j (fun y ↦ (torusWeight d y) ^ (k + 2))) x =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k *
              (torusPartial j (torusWeight d) x) ^ 2 +
            ((k + 2 : ℕ) : ℝ) * (torusWeight d x) ^ (k + 1) *
              torusPartial j (torusPartial j (torusWeight d)) x := by
      intro j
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
      rw [h1, torusPartial_const_mul j _ (hpow_diff.fun_mul (hw_part_diff j)) x,
        torusPartial_mul j hpow_diff (hw_part_diff j) x,
        torusPartial_pow j hw_diff (k + 1) x]
      change ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k *
        torusPartial j (torusWeight d) x * torusPartial j (torusWeight d) x +
        (torusWeight d x) ^ (k + 1) * torusPartial j (torusPartial j (torusWeight d)) x) = _
      ring
    have hlap_eq :
        torusLaplacian (fun y ↦ (torusWeight d y) ^ (k + 2)) x =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k *
              torusGradSq (torusWeight d) x +
            ((k + 2 : ℕ) : ℝ) * (torusWeight d x) ^ (k + 1) *
              torusLaplacian (torusWeight d) x := by
      rw [torusLaplacian_apply, torusGradSq_apply, torusLaplacian_apply, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hdiag j
    have hcoeff_nn : 0 ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k :=
      mul_nonneg (by positivity) (pow_nonneg (torusWeight_nonneg d x) k)
    have hpow_le :
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k *
            torusGradSq (torusWeight d) x ≤
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (torusWeight d x) ^ (k + 2 - 1) := by
      refine (mul_le_mul_of_nonneg_left (torusGradSq_torusWeight_le_self x) hcoeff_nn).trans_eq ?_
      change ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (torusWeight d x) ^ k * torusWeight d x =
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (torusWeight d x) ^ (k + 1)
      rw [pow_succ]; simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hlap_eq]
    change _ + ((k + 2 : ℕ) : ℝ) * (torusWeight d x) ^ (k + 2 - 1) *
        torusLaplacian (torusWeight d) x ≤ _
    linarith [hpow_le]

/-- Integral Cauchy–Schwarz bound for $\int_{\mathbb{T}^d} \omega^{\gamma-1}\Delta\omega\varphi^2$
(`Huang-Ye.tex` lines 552–560): for $\gamma \ge 1$ and $\varphi \in C^1(\mathbb{T}^d)$,
$$\left|\int_{\mathbb{T}^d} \omega^{\gamma-1}\Delta\omega \varphi^2\,dx\right| \le
(\gamma - 1)\int_{\mathbb{T}^d} \varphi^2 \omega^{\gamma-1}\,dx +
2\left(\int_{\mathbb{T}^d} \varphi^2 \omega^{\gamma-1}\,dx\right)^{1/2}
\left(\int_{\mathbb{T}^d} |\nabla\varphi|^2 \omega^\gamma\,dx\right)^{1/2}.$$ -/
theorem abs_integral_torusWeight_pow_mul_laplacian_le {d γ : ℕ} (hγ : 1 ≤ γ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsTorusSmooth d 1 φ) :
    |∫ x in torusCube d,
        (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2| ≤
      ((γ : ℝ) - 1) * (∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) +
        2 * √(∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) *
          √(∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) := by
  have hω_sm2 : IsTorusSmooth d 2 (torusWeight d) := isTorusSmooth_torusWeight d 2
  have hωm_sm1 : IsTorusSmooth d 1 (fun y ↦ (torusWeight d y) ^ (γ - 1)) :=
    (hω_sm2.pow (γ - 1)).of_le (by decide)
  have hprod_sm1 : IsTorusSmooth d 1 (fun y ↦ (torusWeight d y) ^ (γ - 1) * (φ y) ^ 2) :=
    hωm_sm1.mul (hφ.pow 2)
  have hw_diff : Differentiable ℝ (torusWeight d) :=
    (contDiff_torusWeight d 1).differentiable (by decide)
  have hωm_diff : Differentiable ℝ (fun y ↦ (torusWeight d y) ^ (γ - 1)) := hw_diff.pow (γ - 1)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable le_rfl
  have hφ2_diff : Differentiable ℝ (fun y ↦ (φ y) ^ 2) := fun y ↦ (hφ_diff y).pow 2
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ j : Fin d, torusPartial j (fun y ↦ (torusWeight d y) ^ (γ - 1) * (φ y) ^ 2) x *
      torusPartial j (torusWeight d) x
  have hibp_sum :
      ∫ x in torusCube d,
          (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2 =
        - ∫ x in torusCube d, S x := by
    have hlhs :
        (fun x ↦ (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2) =
          fun x ↦ ∑ j : Fin d,
            ((torusWeight d x) ^ (γ - 1) * (φ x) ^ 2) *
              torusPartial j (torusPartial j (torusWeight d)) x := by
      ext x; rw [torusLaplacian_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hibp_j : ∀ j : Fin d,
        ∫ x in torusCube d,
            ((torusWeight d x) ^ (γ - 1) * (φ x) ^ 2) *
              torusPartial j (torusPartial j (torusWeight d)) x =
          - ∫ x in torusCube d,
              torusPartial j (fun y ↦ (torusWeight d y) ^ (γ - 1) * (φ y) ^ 2) x *
                torusPartial j (torusWeight d) x :=
      fun j ↦ integral_mul_torusPartial j hprod_sm1 (hω_sm2.torusPartial (k := 1) j)
    have hlhs_int :
        ∫ x in torusCube d,
            (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2 =
          ∑ j : Fin d, ∫ x in torusCube d,
            ((torusWeight d x) ^ (γ - 1) * (φ x) ^ 2) *
              torusPartial j (torusPartial j (torusWeight d)) x := by
      rw [hlhs]
      exact setIntegral_torusCube_finsetSum' Finset.univ fun j _ ↦ integrableOn_torusCube_cont
        (hprod_sm1.continuous.fun_mul (continuous_torusPartial_of_two j j hω_sm2))
    have hrhs : (∑ j : Fin d, ∫ x in torusCube d,
        torusPartial j (fun y ↦ (torusWeight d y) ^ (γ - 1) * (φ y) ^ 2) x *
          torusPartial j (torusWeight d) x) = ∫ x in torusCube d, S x :=
      (setIntegral_torusCube_finsetSum' Finset.univ fun j _ ↦ integrableOn_torusCube_cont
        (((hprod_sm1.torusPartial (k := 0) j).continuous).fun_mul
          ((hω_sm2.torusPartial (k := 1) j).continuous))).symm
    calc
      ∫ x in torusCube d,
          (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2
        = ∑ j : Fin d, ∫ x in torusCube d,
            ((torusWeight d x) ^ (γ - 1) * (φ x) ^ 2) *
              torusPartial j (torusPartial j (torusWeight d)) x := hlhs_int
      _ = ∑ j : Fin d, - ∫ x in torusCube d,
            torusPartial j (fun y ↦ (torusWeight d y) ^ (γ - 1) * (φ y) ^ 2) x *
              torusPartial j (torusWeight d) x := Finset.sum_congr rfl fun j _ ↦ hibp_j j
      _ = - ∫ x in torusCube d, S x := by rw [Finset.sum_neg_distrib, hrhs]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |φ x| * √((torusWeight d x) ^ (γ - 1))
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ √(torusGradSq φ x * (torusWeight d x) ^ γ)
  have hf_cont : Continuous f :=
    hφ.continuous.abs.fun_mul (((contDiff_torusWeight d 0).continuous.fun_pow (γ - 1)).sqrt)
  have hg_cont : Continuous g :=
    ((continuous_torusGradSq_of_one hφ).fun_mul
      ((contDiff_torusWeight d 0).continuous.fun_pow γ)).sqrt
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |S x| ≤ ((γ : ℝ) - 1) * ((φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) + 2 * (f x * g x) := by
    intro x
    have hexp :
        S x = ((γ - 1 : ℕ) : ℝ) * (torusWeight d x) ^ (γ - 1 - 1) *
            torusGradSq (torusWeight d) x * (φ x) ^ 2 +
          2 * (torusWeight d x) ^ (γ - 1) * φ x *
            ∑ j : Fin d, torusPartial j φ x * torusPartial j (torusWeight d) x := by
      have hterm : ∀ j : Fin d,
          torusPartial j (fun y ↦ (torusWeight d y) ^ (γ - 1) * (φ y) ^ 2) x *
              torusPartial j (torusWeight d) x =
            ((γ - 1 : ℕ) : ℝ) * (torusWeight d x) ^ (γ - 1 - 1) *
                (torusPartial j (torusWeight d) x) ^ 2 * (φ x) ^ 2 +
              2 * (torusWeight d x) ^ (γ - 1) * φ x *
                (torusPartial j φ x * torusPartial j (torusWeight d) x) := by
        intro j
        rw [torusPartial_mul j hωm_diff hφ2_diff x,
          torusPartial_pow j hw_diff (γ - 1) x, torusPartial_pow j hφ_diff 2 x]
        simp only [Nat.cast_ofNat]; ring
      dsimp only [S]
      simp_rw [hterm, Finset.sum_add_distrib, torusGradSq_apply, Finset.mul_sum, Finset.sum_mul]
    have hgradω_le := torusGradSq_torusWeight_le_self x
    have hterm1 :
        |((γ - 1 : ℕ) : ℝ) * (torusWeight d x) ^ (γ - 1 - 1) *
            torusGradSq (torusWeight d) x * (φ x) ^ 2| ≤
          ((γ : ℝ) - 1) * ((φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) := by
      have hnn : 0 ≤ ((γ - 1 : ℕ) : ℝ) * (torusWeight d x) ^ (γ - 1 - 1) *
          torusGradSq (torusWeight d) x * (φ x) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (torusWeight_nonneg d x) _)) (torusGradSq_nonneg _ _)) (sq_nonneg _)
      rw [abs_of_nonneg hnn]
      rcases eq_or_lt_of_le hγ with rfl | hγ2
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, γ = k + 2 := ⟨γ - 2, by omega⟩
        have hmul_sq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgradω_le
          (mul_nonneg (Nat.cast_nonneg (k + 1)) (pow_nonneg (torusWeight_nonneg d x) k)))
          (sq_nonneg (φ x))
        refine hmul_sq.trans_eq ?_
        change ((k + 2 - 1 : ℕ) : ℝ) * (torusWeight d x) ^ k * torusWeight d x * (φ x) ^ 2 =
          (((k + 2 : ℕ) : ℝ) - 1) * ((φ x) ^ 2 * (torusWeight d x) ^ (k + 2 - 1))
        have hk1 : k + 2 - 1 = k + 1 := by omega
        rw [hk1, pow_succ]; simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
    have hcs_fin :
        |∑ j : Fin d, torusPartial j φ x * torusPartial j (torusWeight d) x| ≤
          √(torusGradSq φ x * torusWeight d x) := by
      have h1 :
          (∑ j : Fin d, torusPartial j φ x * torusPartial j (torusWeight d) x) ^ 2 ≤
            torusGradSq φ x * torusGradSq (torusWeight d) x := by
        simpa [torusGradSq_apply] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ torusPartial j φ x) (fun j ↦ torusPartial j (torusWeight d) x)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (h1.trans (mul_le_mul_of_nonneg_left hgradω_le (torusGradSq_nonneg φ x)))
    have hfg_eq :
        (torusWeight d x) ^ (γ - 1) * |φ x| * √(torusGradSq φ x * torusWeight d x) =
          f x * g x := by
      let a : ℝ := (torusWeight d x) ^ (γ - 1)
      have ha_nn : 0 ≤ a := pow_nonneg (torusWeight_nonneg d x) (γ - 1)
      have hpow_mul : a * torusWeight d x = (torusWeight d x) ^ γ := by
        dsimp only [a]; rw [← pow_succ, Nat.sub_add_cancel hγ]
      have hsqrt_pair : √a * √(torusGradSq φ x * (torusWeight d x) ^ γ) =
          a * √(torusGradSq φ x * torusWeight d x) := by
        rw [← hpow_mul, ← Real.sqrt_mul ha_nn,
          show a * (torusGradSq φ x * (a * torusWeight d x)) =
            a ^ 2 * (torusGradSq φ x * torusWeight d x) by ring,
          Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_nn]
      calc
        a * |φ x| * √(torusGradSq φ x * torusWeight d x)
          = |φ x| * (a * √(torusGradSq φ x * torusWeight d x)) := by ring
        _ = |φ x| * (√a * √(torusGradSq φ x * (torusWeight d x) ^ γ)) := by rw [hsqrt_pair]
        _ = f x * g x := by dsimp only [f, g, a]; ring
    have hterm2 :
        |2 * (torusWeight d x) ^ (γ - 1) * φ x *
            ∑ j : Fin d, torusPartial j φ x * torusPartial j (torusWeight d) x| ≤
          2 * (f x * g x) := by
      have hωm_nn : 0 ≤ (torusWeight d x) ^ (γ - 1) := pow_nonneg (torusWeight_nonneg d x) _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg hωm_nn]
      have hpre : 0 ≤ 2 * (torusWeight d x) ^ (γ - 1) * |φ x| := by positivity
      calc
        2 * (torusWeight d x) ^ (γ - 1) * |φ x| *
            |∑ j : Fin d, torusPartial j φ x * torusPartial j (torusWeight d) x|
          ≤ 2 * (torusWeight d x) ^ (γ - 1) * |φ x| * √(torusGradSq φ x * torusWeight d x) :=
            mul_le_mul_of_nonneg_left hcs_fin hpre
        _ = 2 * ((torusWeight d x) ^ (γ - 1) * |φ x| * √(torusGradSq φ x * torusWeight d x)) := by
            ring
        _ = 2 * (f x * g x) := by rw [hfg_eq]
    rw [hexp]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hsum_cont : Continuous S := continuous_finsetSum' Finset.univ fun j _ ↦
    ((hprod_sm1.torusPartial (k := 0) j).continuous).fun_mul
      ((hω_sm2.torusPartial (k := 1) j).continuous)
  have hc1_cont :
      Continuous (fun x ↦ ((γ : ℝ) - 1) * ((φ x) ^ 2 * (torusWeight d x) ^ (γ - 1))) :=
    ((hφ.continuous.fun_pow 2).fun_mul hωm_sm1.continuous).const_mul ((γ : ℝ) - 1)
  have hc2_cont : Continuous (fun x ↦ 2 * (f x * g x)) :=
    (hf_cont.fun_mul hg_cont).const_mul 2
  have hmono :
      ∫ x in torusCube d, |S x| ≤
        ((γ : ℝ) - 1) * (∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) +
          2 * (∫ x in torusCube d, f x * g x) := by
    have hle := MeasureTheory.setIntegral_mono_on
      (integrableOn_torusCube_cont hsum_cont.abs)
      (integrableOn_torusCube_cont (hc1_cont.fun_add hc2_cont))
      (measurableSet_torusCube d) fun x _ ↦ hpt x
    simpa only [integral_add (integrableOn_torusCube_cont hc1_cont)
      (integrableOn_torusCube_cont hc2_cont), integral_const_mul] using hle
  have hnorm_le : |∫ x in torusCube d, S x| ≤ ∫ x in torusCube d, |S x| := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (torusCube d)) S
  have hcs := integral_cauchySchwarz_torusCube hf_cont hg_cont
  have hf_sq : (fun x ↦ (f x) ^ 2) = fun x ↦ (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1) := by
    ext x; dsimp only [f]
    rw [mul_pow, sq_abs, Real.sq_sqrt (pow_nonneg (torusWeight_nonneg d x) _)]
  have hg_sq : (fun x ↦ (g x) ^ 2) = fun x ↦ torusGradSq φ x * (torusWeight d x) ^ γ := by
    ext x; dsimp only [g]
    rw [Real.sq_sqrt
      (mul_nonneg (torusGradSq_nonneg φ x) (pow_nonneg (torusWeight_nonneg d x) _))]
  rw [hf_sq, hg_sq] at hcs
  have hfg_le : 2 * ∫ x in torusCube d, f x * g x ≤
      2 * √(∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) *
        √(∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) zero_le_two
    linarith
  calc
    |∫ x in torusCube d,
        (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2|
      = |∫ x in torusCube d, S x| := by rw [hibp_sum, abs_neg]
    _ ≤ ∫ x in torusCube d, |S x| := hnorm_le
    _ ≤ ((γ : ℝ) - 1) * (∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) +
          2 * (∫ x in torusCube d, f x * g x) := hmono
    _ ≤ ((γ : ℝ) - 1) * (∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) +
          2 * √(∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)) *
            √(∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ) := by linarith [hfg_le]

/-- Weighted torus-Laplacian remainder bound (`Huang-Ye.tex` line 563, `\eqref{new4}`):
for $\gamma \ge 1$, there exists $N \ge 1$ such that for all $d \ge N$ and all
$\varphi \in \dot{C}^1(\mathbb{T}^d)$,
$$\left|\int_{\mathbb{T}^d} \omega^{\gamma-1}\Delta\omega\varphi^2\,dx\right| \le
\left((\gamma - 1)\frac{4}{d} + \frac{4}{\sqrt{d}}\right)
\int_{\mathbb{T}^d} \omega^\gamma |\nabla\varphi|^2\,dx.$$ -/
theorem torus_weight_laplacian_sq_bound (γ : ℕ) (hγ : 1 ≤ γ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (d : ℕ), N ≤ d → ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      IsZeroMeanTorusSmooth d 1 φ →
      |∫ x in torusCube d,
          (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2| ≤
        (((γ : ℝ) - 1) * (4 / (d : ℝ)) + 4 / √(d : ℝ)) *
          ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ := by
  obtain ⟨η₁, hη₁_lim, hη₁_hardy⟩ := torus_firstOrder_hardy_weight γ hγ
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hη₁_lim).2 (1 / 2) (by norm_num))
  refine ⟨max 1 N₁, le_max_left _ _, fun d hd φ hφ ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  let A : ℝ := ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)
  let B : ℝ := ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (pow_nonneg (torusWeight_nonneg d x) _)
  have hB_nn : 0 ≤ B := MeasureTheory.integral_nonneg fun x ↦
    mul_nonneg (torusGradSq_nonneg φ x) (pow_nonneg (torusWeight_nonneg d x) _)
  have hA_le : A ≤ (4 / (d : ℝ)) * B :=
    torus_hardy_pred_le_four_div hd1 (hN₁ d (le_trans (le_max_right _ _) hd)) hA_nn
      (hη₁_hardy d φ hφ)
  have hcs := abs_integral_torusWeight_pow_mul_laplacian_le hγ hφ.1
  have hγ_ge1 : (0 : ℝ) ≤ (γ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
    linarith
  have hfirst : ((γ : ℝ) - 1) * A ≤ ((γ : ℝ) - 1) * (4 / (d : ℝ)) * B :=
    (mul_le_mul_of_nonneg_left hA_le hγ_ge1).trans_eq (by ring)
  have hsqrtA : √A ≤ (2 / √(d : ℝ)) * √B := by
    calc
      √A ≤ √((4 / (d : ℝ)) * B) := Real.sqrt_le_sqrt hA_le
      _ = √(4 / (d : ℝ)) * √B := Real.sqrt_mul (by positivity) B
      _ = (2 / √(d : ℝ)) * √B := by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsecond : 2 * √A * √B ≤ (4 / √(d : ℝ)) * B := by
    calc
      2 * √A * √B ≤ 2 * ((2 / √(d : ℝ)) * √B) * √B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrtA zero_le_two) (Real.sqrt_nonneg _)
      _ = (4 / √(d : ℝ)) * (√B * √B) := by ring
      _ = (4 / √(d : ℝ)) * B := by rw [Real.mul_self_sqrt hB_nn]
  calc
    |∫ x in torusCube d,
        (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2|
      ≤ ((γ : ℝ) - 1) * A + 2 * √A * √B := by dsimp only [A, B]; exact hcs
    _ ≤ ((γ : ℝ) - 1) * (4 / (d : ℝ)) * B + (4 / √(d : ℝ)) * B := add_le_add hfirst hsecond
    _ = (((γ : ℝ) - 1) * (4 / (d : ℝ)) + 4 / √(d : ℝ)) * B := by ring

/-- **Second-order weighted spectral gap estimate** (`Huang-Ye.tex` Proposition 1.4,
`\eqref{gap1}`): for every fixed integer $\gamma \ge 1$, there exists a sequence
$\eta : \mathbb{N} \to \mathbb{R}$ with $\eta(d) \to 0$ as $d \to \infty$ such that for all
$d \in \mathbb{N}$ and all $\varphi \in \dot{C}^2(\mathbb{T}^d)$,
$$\int_{\mathbb{T}^d} |\Delta \varphi|^2 \omega^\gamma\,dx \ge
(1 - \eta(d)) \int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^\gamma\,dx.$$ -/
theorem torus_secondOrder_weight_gap (γ : ℕ) (hγ : 1 ≤ γ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsZeroMeanTorusSmooth d 2 φ →
        (1 - η d) * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ ≤
          ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ := by
  obtain ⟨η₀, hη₀_lim, hη₀_gap⟩ := torus_firstOrder_weight_gap γ hγ
  obtain ⟨η₁, hη₁_lim, hη₁_hardy⟩ := torus_firstOrder_hardy_weight γ hγ
  obtain ⟨N_lap, hN_lap_ge1, h_lap⟩ := torus_weight_laplacian_sq_bound γ hγ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hη₀_lim).2 (1 / 2) (by norm_num))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hη₁_lim).2 (1 / 2) (by norm_num))
  let d₀ : ℕ := max N_lap (max N₀ N₁)
  let θ : ℕ → ℝ := fun d ↦
    (γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) + 2 * (γ : ℝ) / √(d : ℝ) +
      (1 / 2 : ℝ) * ((1 - η₀ d)⁻¹ - 1)
  let η : ℕ → ℝ := fun d ↦ if d < d₀ then 1 else 2 * θ d
  refine ⟨η, ?_, fun d φ hφ ↦ ?_⟩
  · have hinv_d : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv_sqrt : Tendsto (fun d : ℕ ↦ (√(d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h1mη₀_lim : Tendsto (fun d : ℕ ↦ (1 - η₀ d)⁻¹ - 1) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ (1 - η₀ d)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη₀_lim).inv₀ (by norm_num)
      simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hθ_lim : Tendsto θ atTop (𝓝 0) := by
      have ht1 : Tendsto (fun d : ℕ ↦ (γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (hinv_d.const_mul 4).const_mul ((γ : ℝ) * ((γ : ℝ) - 1))
      have ht2 : Tendsto (fun d : ℕ ↦ 2 * (γ : ℝ) / √(d : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_sqrt.const_mul (2 * (γ : ℝ))
      have ht3 : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) * ((1 - η₀ d)⁻¹ - 1)) atTop (𝓝 0) := by
        simpa using h1mη₀_lim.const_mul (1 / 2 : ℝ)
      simpa [θ] using (ht1.add ht2).add ht3
    refine (by simpa using hθ_lim.const_mul 2 :
        Tendsto (fun d : ℕ ↦ 2 * θ d) atTop (𝓝 0)).congr' ?_
    rw [eventuallyEq_iff_exists_mem]
    exact ⟨Set.Ici d₀, mem_atTop d₀, fun d hd ↦ by simp [η, not_lt.mpr (Set.mem_Ici.mp hd)]⟩
  · by_cases hd_lt : d < d₀
    · simp only [η, hd_lt, ↓reduceIte, sub_self, zero_mul]
      exact MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg (torusWeight_nonneg d x) γ)
    · have hd_ge : d₀ ≤ d := not_lt.mp hd_lt
      have hd_lap : N_lap ≤ d := le_trans (le_max_left _ _) hd_ge
      have hd1 : 1 ≤ d := le_trans hN_lap_ge1 hd_lap
      have hdN₀ : N₀ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd_ge
      have hdN₁ : N₁ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd_ge
      have h1mη₀_pos : 0 < 1 - η₀ d := by linarith [hN₀ d hdN₀]
      have hφ1 : IsZeroMeanTorusSmooth d 1 φ := ⟨hφ.1.of_le (by decide), hφ.2⟩
      let A : ℝ := ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ (γ - 1)
      let B : ℝ := ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ
      let C : ℝ := ∫ x in torusCube d, (φ x) ^ 2 * (torusWeight d x) ^ γ
      let D : ℝ := ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ
      have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg (torusWeight_nonneg d x) _)
      have hA_le : A ≤ (4 / (d : ℝ)) * B :=
        torus_hardy_pred_le_four_div hd1 (hN₁ d hdN₁) hA_nn (hη₁_hardy d φ hφ1)
      have hC_le : C ≤ (1 - η₀ d)⁻¹ * B := by
        rw [← mul_le_mul_iff_right₀ h1mη₀_pos]
        calc
          (1 - η₀ d) * C ≤ B := hη₀_gap d φ hφ1
          _ = (1 - η₀ d) * ((1 - η₀ d)⁻¹ * B) := by
              rw [← mul_assoc, mul_inv_cancel₀ h1mη₀_pos.ne', one_mul]
      have hlap_rem :
          ∫ x in torusCube d,
              (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2 ≤
            (((γ : ℝ) - 1) * (4 / (d : ℝ)) + 4 / √(d : ℝ)) * B :=
        (le_abs_self _).trans (h_lap d hd_lap φ hφ1)
      have hω_sm2 : IsTorusSmooth d 2 (fun y ↦ (torusWeight d y) ^ γ) :=
        (isTorusSmooth_torusWeight d 2).pow γ
      have hω_sm0 : Continuous (fun y ↦ (torusWeight d y) ^ γ) :=
        (contDiff_torusWeight d 0).continuous.fun_pow γ
      have hωm_cont : Continuous (fun y ↦ (torusWeight d y) ^ (γ - 1)) :=
        (contDiff_torusWeight d 0).continuous.fun_pow (γ - 1)
      have hΔωγ_int :
          ∫ x in torusCube d, torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2 ≤
            (γ : ℝ) * (∫ x in torusCube d,
                (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2) +
              (γ : ℝ) * ((γ : ℝ) - 1) * A := by
        have hc1 : Continuous (fun x ↦
            (γ : ℝ) * ((torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x *
              (φ x) ^ 2)) :=
          ((hωm_cont.fun_mul (continuous_torusLaplacian_of_two
            (isTorusSmooth_torusWeight d 2))).fun_mul (hφ.1.continuous.fun_pow 2)).const_mul
            (γ : ℝ)
        have hc2 : Continuous (fun x ↦
            (γ : ℝ) * ((γ : ℝ) - 1) * ((φ x) ^ 2 * (torusWeight d x) ^ (γ - 1))) :=
          ((hφ.1.continuous.fun_pow 2).fun_mul hωm_cont).const_mul ((γ : ℝ) * ((γ : ℝ) - 1))
        have hmono := MeasureTheory.setIntegral_mono_on
          (integrableOn_torusCube_cont
            ((continuous_torusLaplacian_of_two hω_sm2).fun_mul (hφ.1.continuous.fun_pow 2)))
          (integrableOn_torusCube_cont (hc1.fun_add hc2))
          (measurableSet_torusCube d) fun x _ ↦ by
            linarith [mul_le_mul_of_nonneg_right
              (torusLaplacian_torusWeight_pow_le hγ x) (sq_nonneg (φ x))]
        simpa only [integral_add (integrableOn_torusCube_cont hc1)
          (integrableOn_torusCube_cont hc2), integral_const_mul, A] using hmono
      have hnew1 := integral_torusGradSq_mul_torusWeight_pow γ hφ.1
      have hamgm :
          - ∫ x in torusCube d, (torusWeight d x) ^ γ * (φ x * torusLaplacian φ x) ≤
            (1 / 2 : ℝ) * C + (1 / 2 : ℝ) * D := by
        have hcC : Continuous (fun x ↦ (1 / 2 : ℝ) * ((φ x) ^ 2 * (torusWeight d x) ^ γ)) :=
          ((hφ.1.continuous.fun_pow 2).fun_mul hω_sm0).const_mul (1 / 2 : ℝ)
        have hcD : Continuous
            (fun x ↦ (1 / 2 : ℝ) * ((torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ)) :=
          (((continuous_torusLaplacian_of_two hφ.1).fun_pow 2).fun_mul hω_sm0).const_mul
            (1 / 2 : ℝ)
        have hmono := MeasureTheory.setIntegral_mono_on
          (integrableOn_torusCube_cont
            ((hω_sm0.fun_mul (hφ.1.continuous.fun_mul
              (continuous_torusLaplacian_of_two hφ.1))).fun_neg))
          (integrableOn_torusCube_cont (hcC.fun_add hcD))
          (measurableSet_torusCube d) fun x _ ↦ by
            have hsq : 0 ≤ (1 / 2 : ℝ) * (torusWeight d x) ^ γ * (φ x + torusLaplacian φ x) ^ 2 :=
              mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (torusWeight_nonneg d x) γ))
                (sq_nonneg _)
            linarith
        simpa only [integral_neg, integral_add (integrableOn_torusCube_cont hcC)
          (integrableOn_torusCube_cont hcD), integral_const_mul, C, D] using hmono
      have hγ_ge1 : (0 : ℝ) ≤ (γ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
        linarith
      have hΔ_bound :
          (1 / 2 : ℝ) *
              ∫ x in torusCube d, torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2 ≤
            ((γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) + 2 * (γ : ℝ) / √(d : ℝ)) * B := by
        have h1 : (γ : ℝ) * ∫ x in torusCube d,
              (torusWeight d x) ^ (γ - 1) * torusLaplacian (torusWeight d) x * (φ x) ^ 2 ≤
            ((γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) + 4 * (γ : ℝ) / √(d : ℝ)) * B :=
          (mul_le_mul_of_nonneg_left hlap_rem (Nat.cast_nonneg γ)).trans_eq (by ring)
        have h2 : (γ : ℝ) * ((γ : ℝ) - 1) * A ≤ (γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) * B :=
          (mul_le_mul_of_nonneg_left hA_le (mul_nonneg (Nat.cast_nonneg γ) hγ_ge1)).trans_eq
            (by ring)
        calc
          (1 / 2 : ℝ) *
              ∫ x in torusCube d, torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2
            ≤ (1 / 2 : ℝ) *
                (((γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) + 4 * (γ : ℝ) / √(d : ℝ)) * B +
                  (γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) * B) := by
                linarith [hΔωγ_int, h1, h2]
          _ = ((γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) + 2 * (γ : ℝ) / √(d : ℝ)) * B := by ring
      have hη_eq : η d = 2 * θ d := by simp [η, hd_lt]
      have hC_half : (1 / 2 : ℝ) * C ≤ ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ((1 - η₀ d)⁻¹ - 1)) * B :=
        (mul_le_mul_of_nonneg_left hC_le (by positivity)).trans_eq (by ring)
      have hB_combined : B ≤ (1 / 2 + θ d) * B + (1 / 2) * D := by
        have hB_eq : B = (1 / 2 : ℝ) * (∫ x in torusCube d,
              torusLaplacian (fun y ↦ (torusWeight d y) ^ γ) x * (φ x) ^ 2) +
            (- ∫ x in torusCube d, (torusWeight d x) ^ γ * (φ x * torusLaplacian φ x)) := by
          dsimp only [B]; linarith [hnew1]
        have h1 : B ≤ ((γ : ℝ) * ((γ : ℝ) - 1) * (4 / (d : ℝ)) + 2 * (γ : ℝ) / √(d : ℝ)) * B +
            (((1 / 2 : ℝ) + (1 / 2 : ℝ) * ((1 - η₀ d)⁻¹ - 1)) * B + (1 / 2 : ℝ) * D) := by
          linarith [hB_eq, hΔ_bound, hamgm, hC_half]
        exact h1.trans_eq (by dsimp only [θ]; ring)
      rw [hη_eq]
      change (1 - 2 * θ d) * B ≤ D
      linarith

end SecondOrderWeightGap

section SecondOrderRellichWeight

/-- Pointwise quadratic-form bound for the Hessian of $(\omega + \varepsilon)^\gamma$
(`Huang-Ye.tex` lines 594–618): for $\gamma \ge 1$, $\varepsilon > 0$, and any
$\varphi : \mathbb{R}^d \to \mathbb{R}$,
$$\left|\sum_{i,j=1}^d \big((\omega + \varepsilon)^\gamma\big)_{x_i x_j}
\varphi_{x_i}\varphi_{x_j}\right| \le
\frac{2\gamma^2 - \gamma}{2}(\omega + \varepsilon)^{\gamma-1}|\nabla\varphi|^2.$$ -/
theorem torusHessian_rpow_add_const_torusWeight_bound {d γ : ℕ} (hγ : 1 ≤ γ)
    {ε : ℝ} (hε : 0 < ε) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |∑ i : Fin d, ∑ j : Fin d,
      torusPartial i (torusPartial j (fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ))) x *
        torusPartial i φ x * torusPartial j φ x| ≤
      ((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) * (torusWeight d x + ε) ^ ((γ : ℝ) - 1) *
        torusGradSq φ x := by
  let r : ℝ := torusWeight d x + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε
  have hγ_ge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hhess : ∀ i j : Fin d,
      torusPartial i (torusPartial j (fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ))) x =
        ((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) *
            Real.sin (x.ofLp i) * Real.sin (x.ofLp j) +
          ((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) *
            (if i = j then Real.cos (x.ofLp i) else 0) := by
    intro i j
    rw [torusPartial_second_rpow_add_const i j (contDiff_torusWeight d 2)
      (torusWeight_nonneg d) hε (γ : ℝ) x, torusPartial_torusWeight d i x,
      torusPartial_torusWeight d j x, torusPartial_second_torusWeight d i j x]
    change (γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) * (Real.sin (x.ofLp i) / 2) *
        (Real.sin (x.ofLp j) / 2) +
      (γ : ℝ) * r ^ ((γ : ℝ) - 1) * (if i = j then Real.cos (x.ofLp i) / 2 else 0) = _
    split_ifs <;> ring
  have hexp :
      (∑ i : Fin d, ∑ j : Fin d,
        torusPartial i (torusPartial j (fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ))) x *
          torusPartial i φ x * torusPartial j φ x) =
      ((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 +
        ((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) *
          ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2 := by
    simp_rw [hhess, add_mul, Finset.sum_add_distrib]
    congr 1
    · have hsq : (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d,
            (Real.sin (x.ofLp i) * torusPartial i φ x) *
              (Real.sin (x.ofLp j) * torusPartial j φ x) := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsin_sq :
      (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 ≤
        4 * r * torusGradSq φ x := by
    have hcs :
        (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 ≤
          (∑ i : Fin d, (Real.sin (x.ofLp i)) ^ 2) * torusGradSq φ x := by
      simpa [torusGradSq_apply] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin d ↦ Real.sin (x.ofLp i)) (fun i : Fin d ↦ torusPartial i φ x)
    have hsin_sum : ∑ i : Fin d, (Real.sin (x.ofLp i)) ^ 2 ≤ 4 * r := by
      have hω : ∑ i : Fin d, (Real.sin (x.ofLp i)) ^ 2 ≤ 4 * torusWeight d x := by
        rw [torusWeight_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htwo : x.ofLp i = 2 * (x.ofLp i / 2) := by ring
        conv_lhs => rw [htwo, Real.sin_two_mul]
        have hcos_sq : (Real.cos (x.ofLp i / 2)) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (x.ofLp i / 2), sq_nonneg (Real.sin (x.ofLp i / 2))]
        nlinarith [sq_nonneg (Real.sin (x.ofLp i / 2))]
      dsimp only [r]; linarith
    exact hcs.trans (mul_le_mul_of_nonneg_right hsin_sum (torusGradSq_nonneg φ x))
  have hc1 : 0 ≤ ((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg γ) (sub_nonneg.mpr hγ_ge1)) (by norm_num))
      (Real.rpow_nonneg hr_pos.le _)
  have hr_mul : r ^ ((γ : ℝ) - 2) * r = r ^ ((γ : ℝ) - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hterm1 :
      |((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2| ≤
        (γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 1) * torusGradSq φ x := by
    rw [abs_of_nonneg (mul_nonneg hc1 (sq_nonneg _))]
    calc
      ((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2
        ≤ ((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) * (4 * r * torusGradSq φ x) :=
          mul_le_mul_of_nonneg_left hsin_sq hc1
      _ = (γ : ℝ) * ((γ : ℝ) - 1) * (r ^ ((γ : ℝ) - 2) * r) * torusGradSq φ x := by ring
      _ = (γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 1) * torusGradSq φ x := by rw [hr_mul]
  have hc2 : 0 ≤ ((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg γ) zero_le_two) (Real.rpow_nonneg hr_pos.le _)
  have hterm2 :
      |((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) *
          ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| ≤
        ((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) * torusGradSq φ x := by
    rw [abs_mul, abs_of_nonneg hc2]
    refine mul_le_mul_of_nonneg_left ?_ hc2
    calc
      |∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2|
        ≤ ∑ i : Fin d, |Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |Real.cos (x.ofLp i)| * (torusPartial i φ x) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (torusPartial i φ x))]
      _ ≤ ∑ i : Fin d, 1 * (torusPartial i φ x) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)
      _ = torusGradSq φ x := by simp [torusGradSq_apply]
  rw [hexp]
  calc
    |((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) *
          (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2 +
        ((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) *
          ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2|
      ≤ |((γ : ℝ) * ((γ : ℝ) - 1) / 4) * r ^ ((γ : ℝ) - 2) *
            (∑ i : Fin d, Real.sin (x.ofLp i) * torusPartial i φ x) ^ 2| +
          |((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) *
            ∑ i : Fin d, Real.cos (x.ofLp i) * (torusPartial i φ x) ^ 2| := abs_add_le _ _
    _ ≤ (γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 1) * torusGradSq φ x +
          ((γ : ℝ) / 2) * r ^ ((γ : ℝ) - 1) * torusGradSq φ x := add_le_add hterm1 hterm2
    _ = ((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) * r ^ ((γ : ℝ) - 1) * torusGradSq φ x := by ring

private lemma neg_div_add_laplacian_rpow_torusWeight_add_const_ge
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd_sq : 4 * γ ^ 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := -√(d : ℝ)
    let Vε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ)
    let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ α
    (-(α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2))) *
          (torusWeight d x + ε) ^ (γ - 1) +
        (α + (γ : ℝ)) * (torusWeight d x + ε) ^ γ ≤
      -(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x + torusLaplacian Vε x) := by
  intro α Vε fε
  let r : ℝ := torusWeight d x + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε
  have h2γ_le_sqrt : 2 * (γ : ℝ) ≤ √(d : ℝ) := by
    have hsq : (2 * (γ : ℝ)) ^ 2 ≤ (d : ℝ) := by
      calc (2 * (γ : ℝ)) ^ 2 = ((4 * γ ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (d : ℝ) := by exact_mod_cast hd_sq
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (γ : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  have hγ_ge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hα_nonpos : α ≤ 0 := by dsimp only [α]; linarith [Real.sqrt_nonneg d]
  have hαγ_neg : α + (γ : ℝ) ≤ -(γ : ℝ) := by dsimp only [α]; linarith
  have hαγ_nonpos : α + (γ : ℝ) ≤ 0 := by linarith
  have hαγ1_nonpos : α + (γ : ℝ) - 1 ≤ 0 := by linarith
  have hquad_nn : 0 ≤ α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1) :=
    add_nonneg (mul_nonneg_of_nonpos_of_nonpos hα_nonpos hαγ1_nonpos)
      (mul_nonneg (Nat.cast_nonneg γ) (sub_nonneg.mpr hγ_ge1))
  have hgrad_le_r : torusGradSq (torusWeight d) x ≤ r := by
    dsimp only [r]; linarith [torusGradSq_torusWeight_le_self x]
  have hvf_eq : (fun j y ↦ Vε y * torusPartial j fε y) =
      fun j y ↦ α * ((torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) *
        torusPartial j (torusWeight d) y) := by
    funext j y
    have hy_pos : 0 < torusWeight d y + ε :=
      add_pos_of_nonneg_of_pos (torusWeight_nonneg d y) hε
    dsimp only [Vε, fε]
    rw [torusPartial_rpow_add_const j ((contDiff_torusWeight d 1).differentiable (by decide))
      (torusWeight_nonneg d) hε α y]
    have hpow : (torusWeight d y + ε) ^ (γ : ℝ) * (torusWeight d y + ε) ^ (α - 1) =
        (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    calc
      (torusWeight d y + ε) ^ (γ : ℝ) *
          (α * (torusWeight d y + ε) ^ (α - 1) * torusPartial j (torusWeight d) y)
        = α * (((torusWeight d y + ε) ^ (γ : ℝ) * (torusWeight d y + ε) ^ (α - 1)) *
            torusPartial j (torusWeight d) y) := by ring
      _ = α * ((torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) *
            torusPartial j (torusWeight d) y) := by rw [hpow]
  have hdiv_vf :
      torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x =
        α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
          r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) := by
    rw [hvf_eq, torusDiv_apply]
    have hdiff_mul : ∀ j : Fin d,
        Differentiable ℝ (fun y ↦
          (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) * torusPartial j (torusWeight d) y) := by
      intro j
      have h1 : Differentiable ℝ (fun y ↦ (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1)) :=
        (((contDiff_torusWeight d 1).differentiable (by decide)).add
          (differentiable_const ε)).rpow_const fun y ↦
            Or.inl (add_pos_of_nonneg_of_pos (torusWeight_nonneg d y) hε).ne'
      exact h1.mul
        (((isTorusSmooth_torusWeight d 2).torusPartial (k := 1) j).differentiable le_rfl)
    have hstep :
        ∑ j : Fin d,
            torusPartial j (fun y ↦ α * ((torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) *
              torusPartial j (torusWeight d) y)) x =
          α * torusDiv d (fun j y ↦
            (torusWeight d y + ε) ^ (α + (γ : ℝ) - 1) * torusPartial j (torusWeight d) y) x := by
      rw [torusDiv_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ torusPartial_const_mul j α (hdiff_mul j) x
    rw [hstep, torusDiv_rpow_add_const_mul_grad (contDiff_torusWeight d 2)
      (torusWeight_nonneg d) hε (α + (γ : ℝ) - 1) x]
    change α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 1 - 1) *
        torusGradSq (torusWeight d) x +
      r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) = _
    rw [show α + (γ : ℝ) - 1 - 1 = α + (γ : ℝ) - 2 by ring]
  have hdiv_r1 : r ^ (α + (γ : ℝ) - 1) / r ^ α = r ^ ((γ : ℝ) - 1) := by
    rw [← Real.rpow_sub hr_pos]; congr 1; ring
  have hdiv_r2 : r ^ (α + (γ : ℝ) - 2) / r ^ α = r ^ ((γ : ℝ) - 2) := by
    rw [← Real.rpow_sub hr_pos]; congr 1; ring
  have hlap_Vε :=
    torusLaplacian_rpow_add_const (contDiff_torusWeight d 2) (torusWeight_nonneg d) hε (γ : ℝ) x
  have hrhs_eq :
      -(torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x + torusLaplacian Vε x) =
        -(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)) * r ^ ((γ : ℝ) - 2) *
            torusGradSq (torusWeight d) x -
          (α + (γ : ℝ)) * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x := by
    rw [hdiv_vf, hlap_Vε]
    change -(α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
      r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) / r ^ α +
      ((γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
        (γ : ℝ) * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x)) = _
    have hsplit :
        -(α * ((α + (γ : ℝ) - 1) * r ^ (α + (γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
            r ^ (α + (γ : ℝ) - 1) * torusLaplacian (torusWeight d) x) / r ^ α +
          ((γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2) * torusGradSq (torusWeight d) x +
            (γ : ℝ) * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x)) =
          -(α * (α + (γ : ℝ) - 1) * (r ^ (α + (γ : ℝ) - 2) / r ^ α) +
              (γ : ℝ) * ((γ : ℝ) - 1) * r ^ ((γ : ℝ) - 2)) *
              torusGradSq (torusWeight d) x -
            (α * (r ^ (α + (γ : ℝ) - 1) / r ^ α) + (γ : ℝ) * r ^ ((γ : ℝ) - 1)) *
              torusLaplacian (torusWeight d) x := by ring
    rw [hsplit, hdiv_r2, hdiv_r1]; ring
  have hr_m1_pow : r ^ ((γ : ℝ) - 1) = r ^ (γ - 1) := by
    rw [← Real.rpow_natCast r (γ - 1), Nat.cast_sub hγ, Nat.cast_one]
  have hr_pow : r ^ (γ : ℝ) = r ^ γ := Real.rpow_natCast r γ
  have hr2_mul : r ^ ((γ : ℝ) - 2) * r = r ^ ((γ : ℝ) - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hr1_mul : r ^ ((γ : ℝ) - 1) * r = r ^ (γ : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hterm1 :
      -(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)) * r ^ ((γ : ℝ) - 1) ≤
        -(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)) * r ^ ((γ : ℝ) - 2) *
          torusGradSq (torusWeight d) x := by
    have hcoeff_nonpos :
        -(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)) * r ^ ((γ : ℝ) - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hr_pos.le _)
    have hmul := mul_le_mul_of_nonpos_left hgrad_le_r hcoeff_nonpos
    rwa [mul_assoc (-(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)))
      (r ^ ((γ : ℝ) - 2)) r, hr2_mul] at hmul
  have hterm2 :
      -(α + (γ : ℝ)) * ((d : ℝ) / 2) * r ^ ((γ : ℝ) - 1) + (α + (γ : ℝ)) * r ^ (γ : ℝ) ≤
        -(α + (γ : ℝ)) * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x := by
    rw [torusLaplacian_torusWeight d x, show torusWeight d x = r - ε by dsimp only [r]; ring]
    have hexpand :
        -(α + (γ : ℝ)) * r ^ ((γ : ℝ) - 1) * ((d : ℝ) / 2 - (r - ε)) =
          -(α + (γ : ℝ)) * ((d : ℝ) / 2) * r ^ ((γ : ℝ) - 1) +
            (α + (γ : ℝ)) * (r ^ ((γ : ℝ) - 1) * r) +
            (-(α + (γ : ℝ)) * ε) * r ^ ((γ : ℝ) - 1) := by ring
    rw [hexpand, hr1_mul]
    have hε_nonneg : 0 ≤ (-(α + (γ : ℝ)) * ε) * r ^ ((γ : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hε.le) (Real.rpow_nonneg hr_pos.le _)
    linarith
  rw [hrhs_eq]
  calc
    (-(α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2))) * (torusWeight d x + ε) ^ (γ - 1) +
        (α + (γ : ℝ)) * (torusWeight d x + ε) ^ γ
      = -(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)) * r ^ ((γ : ℝ) - 1) +
          (-(α + (γ : ℝ)) * ((d : ℝ) / 2) * r ^ ((γ : ℝ) - 1) + (α + (γ : ℝ)) * r ^ (γ : ℝ)) := by
          rw [← hr_m1_pow, ← hr_pow]; ring
    _ ≤ -(α * (α + (γ : ℝ) - 1) + (γ : ℝ) * ((γ : ℝ) - 1)) * r ^ ((γ : ℝ) - 2) *
            torusGradSq (torusWeight d) x -
          (α + (γ : ℝ)) * r ^ ((γ : ℝ) - 1) * torusLaplacian (torusWeight d) x := by
          linarith [hterm1, hterm2]

private lemma torus_secondOrder_rellich_weight_eps
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd_sq : 4 * γ ^ 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsZeroMeanTorusSmooth d 2 φ) :
    let α : ℝ := -√(d : ℝ)
    let Gα : ℝ :=
      α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2) + (2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2
    (-Gα) * (∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1)) +
        (α + (γ : ℝ)) * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ γ ≤
      ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x + ε) ^ γ := by
  intro α Gα
  let Vε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ (γ : ℝ)
  let fε : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (torusWeight d y + ε) ^ α
  have hV_sm2 : IsTorusSmooth d 2 Vε :=
    isTorusSmooth_rpow_add_const (isTorusSmooth_torusWeight d 2)
      (torusWeight_nonneg d) hε (γ : ℝ)
  have hV_sm1 : IsTorusSmooth d 1 Vε := hV_sm2.of_le (by decide)
  have hf_sm2 : IsTorusSmooth d 2 fε :=
    isTorusSmooth_rpow_add_const (isTorusSmooth_torusWeight d 2)
      (torusWeight_nonneg d) hε α
  have hf_ne : ∀ x, fε x ≠ 0 := fun x ↦
    (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε) α).ne'
  have hrellich := weighted_rellich_positive_weight hV_sm2 hf_sm2 (fun x _ ↦ hf_ne x) hφ.1
  have hrem_nn :
      0 ≤ ∫ x in torusCube d,
        Vε x * torusMatVecTensorNormSq d (fun j y ↦ -(torusPartial j fε y / fε y)) φ x :=
    MeasureTheory.integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (add_pos_of_nonneg_of_pos (torusWeight_nonneg d x) hε).le _)
        (torusMatVecTensorNormSq_nonneg d _ _ x)
  have hω_cont : Continuous (torusWeight d) := (contDiff_torusWeight d 0).continuous
  have hφ1 : IsTorusSmooth d 1 φ := hφ.1.of_le (by decide)
  have hgrad_cont : Continuous (torusGradSq φ) := continuous_torusGradSq_of_one hφ1
  let divTerm : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    torusDiv d (fun j y ↦ Vε y * torusPartial j fε y) x / fε x + torusLaplacian Vε x
  have hdiv_cont : Continuous divTerm := by
    have hd1 : Continuous (torusDiv d (fun j y ↦ Vε y * torusPartial j fε y)) := by
      rw [torusDiv_def]
      exact continuous_finsetSum' Finset.univ fun j _ ↦
        ((hV_sm1.mul (hf_sm2.torusPartial (k := 1) j)).torusPartial (k := 0) j).continuous
    exact (hd1.div hf_sm2.continuous hf_ne).add (continuous_torusLaplacian_of_two hV_sm2)
  have hdiv_term :
      -(α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2)) *
            (∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1)) +
          (α + (γ : ℝ)) * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ γ ≤
        - ∫ x in torusCube d, divTerm x * torusGradSq φ x := by
    have hc1 : Continuous (fun x ↦
        (-(α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2))) *
          (torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1))) :=
      (hgrad_cont.fun_mul ((hω_cont.fun_add continuous_const).fun_pow (γ - 1))).const_mul _
    have hc2 : Continuous
        (fun x ↦ (α + (γ : ℝ)) * (torusGradSq φ x * (torusWeight d x + ε) ^ γ)) :=
      (hgrad_cont.fun_mul ((hω_cont.fun_add continuous_const).fun_pow γ)).const_mul _
    have hmono := MeasureTheory.setIntegral_mono_on
      (integrableOn_torusCube_cont (hc1.fun_add hc2))
      (integrableOn_torusCube_cont (hdiv_cont.fun_neg.fun_mul hgrad_cont))
      (measurableSet_torusCube d) fun x _ ↦ by
        linarith [mul_le_mul_of_nonneg_right
          (neg_div_add_laplacian_rpow_torusWeight_add_const_ge hγ hd_sq hε x)
          (torusGradSq_nonneg φ x)]
    have hneg_eq : ∫ x in torusCube d, (-divTerm x) * torusGradSq φ x =
        - ∫ x in torusCube d, divTerm x * torusGradSq φ x := by
      rw [show (fun x ↦ (-divTerm x) * torusGradSq φ x) =
          fun x ↦ -(divTerm x * torusGradSq φ x) from funext fun x ↦ by ring, integral_neg]
    simpa only [integral_add (integrableOn_torusCube_cont hc1) (integrableOn_torusCube_cont hc2),
      integral_const_mul, hneg_eq] using hmono
  let H : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j x ↦
    torusPartial i (torusPartial j Vε) x * torusPartial i φ x * torusPartial j φ x
  have hH_cont : ∀ i j : Fin d, Continuous (H i j) := fun i j ↦
    ((continuous_torusPartial_of_two i j hV_sm2).fun_mul
      ((hφ1.torusPartial (k := 0) i).continuous)).fun_mul
      ((hφ1.torusPartial (k := 0) j).continuous)
  have hhess_term :
      -(((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) *
          ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1)) ≤
        ∑ i : Fin d, ∑ j : Fin d, ∫ x in torusCube d, H i j x := by
    have hsum_int :
        (∑ i : Fin d, ∑ j : Fin d, ∫ x in torusCube d, H i j x) =
          ∫ x in torusCube d, ∑ i : Fin d, ∑ j : Fin d, H i j x := by
      have hinner : ∀ i : Fin d,
          (∑ j : Fin d, ∫ x in torusCube d, H i j x) =
            ∫ x in torusCube d, ∑ j : Fin d, H i j x :=
        fun i ↦ (setIntegral_torusCube_finsetSum' Finset.univ fun j _ ↦
          integrableOn_torusCube_cont (hH_cont i j)).symm
      simp_rw [hinner]
      exact (setIntegral_torusCube_finsetSum' Finset.univ fun i _ ↦
        integrableOn_torusCube_cont
          (continuous_finsetSum' Finset.univ fun j _ ↦ hH_cont i j)).symm
    have hcL : Continuous (fun x ↦ -(((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) *
        (torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1)))) :=
      ((hgrad_cont.fun_mul ((hω_cont.fun_add
        (continuous_const : Continuous fun _ ↦ ε)).fun_pow (γ - 1))).const_mul
        ((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2)).fun_neg
    have hmono := MeasureTheory.setIntegral_mono_on
      (integrableOn_torusCube_cont hcL)
      (integrableOn_torusCube_cont (continuous_finsetSum' Finset.univ fun i _ ↦
        continuous_finsetSum' Finset.univ fun j _ ↦ hH_cont i j))
      (measurableSet_torusCube d) fun x _ ↦ by
        have hbd := torusHessian_rpow_add_const_torusWeight_bound hγ hε φ x
        have hr_pow :
            (torusWeight d x + ε) ^ ((γ : ℝ) - 1) = (torusWeight d x + ε) ^ (γ - 1) := by
          rw [← Real.rpow_natCast (torusWeight d x + ε) (γ - 1), Nat.cast_sub hγ, Nat.cast_one]
        change |∑ i : Fin d, ∑ j : Fin d, H i j x| ≤
          ((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) * (torusWeight d x + ε) ^ ((γ : ℝ) - 1) *
            torusGradSq φ x at hbd
        rw [hr_pow] at hbd
        linarith [neg_abs_le (∑ i : Fin d, ∑ j : Fin d, H i j x)]
    simpa only [integral_neg, integral_const_mul, ← hsum_int] using hmono
  have hV_eq :
      ∫ x in torusCube d, Vε x * (torusLaplacian φ x) ^ 2 =
        ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x + ε) ^ γ := by
    congr 1; ext x; dsimp only [Vε]; rw [Real.rpow_natCast, mul_comm]
  have hG_split :
      (-Gα) * (∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1)) =
        -(α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2)) *
            (∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1)) -
          ((2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2) *
            ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x + ε) ^ (γ - 1) := by
    dsimp only [Gα]; ring
  linarith

/-- **Second-order weighted Hardy–Rellich inequality** (`Huang-Ye.tex` Proposition 1.4,
`\eqref{general2}`): for every fixed integer $\gamma \ge 1$, there exists a sequence
$\eta : \mathbb{N} \to \mathbb{R}$ with $\eta(d) \to 0$ as $d \to \infty$ such that for all
$d \in \mathbb{N}$ and all $\varphi \in \dot{C}^2(\mathbb{T}^d)$,
$$\int_{\mathbb{T}^d} |\Delta \varphi|^2 \omega^\gamma\,dx \ge
\frac{d}{2}(1 - \eta(d)) \int_{\mathbb{T}^d} |\nabla \varphi|^2 \omega^{\gamma-1}\,dx.$$ -/
theorem torus_secondOrder_rellich_weight (γ : ℕ) (hγ : 1 ≤ γ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsZeroMeanTorusSmooth d 2 φ →
        ((d : ℝ) / 2) * (1 - η d) *
            ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ (γ - 1) ≤
          ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ := by
  obtain ⟨η₂, hη₂_lim, hη₂_gap⟩ := torus_secondOrder_weight_gap γ hγ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hη₂_lim).2 (1 / 2) (by norm_num))
  let d₀ : ℕ := max (max 4 (4 * γ ^ 2)) N₂
  let Gneg : ℕ → ℝ := fun d ↦
    -((-√(d : ℝ)) ^ 2 + (-√(d : ℝ) + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2) +
      (2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2)
  let ratio : ℕ → ℝ := fun d ↦
    Gneg d / (((d : ℝ) / 2) * (1 - (-√(d : ℝ) + (γ : ℝ)) * (1 - η₂ d)⁻¹))
  let η : ℕ → ℝ := fun d ↦ if d < d₀ then 1 else 1 - ratio d
  refine ⟨η, ?_, fun d φ hφ ↦ ?_⟩
  · have hinv_sqrt : Tendsto (fun d : ℕ ↦ (√(d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv_d : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum_lim :
        Tendsto (fun d : ℕ ↦
          1 - (2 + (γ : ℝ)) * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹ -
            (4 * (γ : ℝ) ^ 2 - 3 * (γ : ℝ)) * ((d : ℝ)⁻¹ * (√(d : ℝ))⁻¹)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun d : ℕ ↦ 1 - (2 + (γ : ℝ)) * (√(d : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_sqrt.const_mul (2 + (γ : ℝ)))
      have h2 : Tendsto (fun d : ℕ ↦ 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hinv_d.const_mul (2 * ((γ : ℝ) - 1))
      have h3 : Tendsto (fun d : ℕ ↦
          (4 * (γ : ℝ) ^ 2 - 3 * (γ : ℝ)) * ((d : ℝ)⁻¹ * (√(d : ℝ))⁻¹)) atTop (𝓝 0) := by
        simpa using (hinv_d.mul hinv_sqrt).const_mul (4 * (γ : ℝ) ^ 2 - 3 * (γ : ℝ))
      simpa using (h1.add h2).sub h3
    have hden_lim :
        Tendsto (fun d : ℕ ↦ (√(d : ℝ))⁻¹ + (1 - (γ : ℝ) * (√(d : ℝ))⁻¹) * (1 - η₂ d)⁻¹)
          atTop (𝓝 1) := by
      have h1mη : Tendsto (fun d : ℕ ↦ (1 - η₂ d)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη₂_lim).inv₀ (by norm_num)
      have h1 : Tendsto (fun d : ℕ ↦ 1 - (γ : ℝ) * (√(d : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_sqrt.const_mul (γ : ℝ))
      simpa using hinv_sqrt.add (h1.mul h1mη)
    have hratio_lim : Tendsto ratio atTop (𝓝 1) := by
      have hdiv :
          Tendsto (fun d : ℕ ↦
            (1 - (2 + (γ : ℝ)) * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹ -
              (4 * (γ : ℝ) ^ 2 - 3 * (γ : ℝ)) * ((d : ℝ)⁻¹ * (√(d : ℝ))⁻¹)) /
              ((√(d : ℝ))⁻¹ + (1 - (γ : ℝ) * (√(d : ℝ))⁻¹) * (1 - η₂ d)⁻¹)) atTop (𝓝 1) := by
        simpa [Pi.div_def] using hnum_lim.div hden_lim (by norm_num)
      refine hdiv.congr' ?_
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici (max 1 d₀), mem_atTop _, fun d hd ↦ ?_⟩
      have hd_pos : (0 : ℝ) < d :=
        Nat.cast_pos.mpr (le_trans (le_max_left _ _) (Set.mem_Ici.mp hd))
      have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hd_sq_sqrt : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hd_pos.le
      have h_s : (√(d : ℝ))⁻¹ * √(d : ℝ) = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
      have h_d : (d : ℝ)⁻¹ * (d : ℝ) = 1 := inv_mul_cancel₀ hd_pos.ne'
      have hd_mul : (d : ℝ) * (√(d : ℝ))⁻¹ * √(d : ℝ) = d := by
        calc
          (d : ℝ) * (√(d : ℝ))⁻¹ * √(d : ℝ) = (d : ℝ) * ((√(d : ℝ))⁻¹ * √(d : ℝ)) := by ring
          _ = d := by rw [h_s, mul_one]
      have hnum_eq :
          (1 - (2 + (γ : ℝ)) * (√(d : ℝ))⁻¹ + 2 * ((γ : ℝ) - 1) * (d : ℝ)⁻¹ -
              (4 * (γ : ℝ) ^ 2 - 3 * (γ : ℝ)) * ((d : ℝ)⁻¹ * (√(d : ℝ))⁻¹)) *
            ((d : ℝ) / 2 * √(d : ℝ)) = Gneg d := by
        calc
          _ = (d : ℝ) / 2 * √(d : ℝ) -
                (1 + (γ : ℝ) / 2) * ((d : ℝ) * (√(d : ℝ))⁻¹ * √(d : ℝ)) +
                ((γ : ℝ) - 1) * (((d : ℝ)⁻¹ * (d : ℝ)) * √(d : ℝ)) -
                (2 * (γ : ℝ) ^ 2 - 3 / 2 * (γ : ℝ)) *
                  (((d : ℝ)⁻¹ * (d : ℝ)) * ((√(d : ℝ))⁻¹ * √(d : ℝ))) := by ring
          _ = (d : ℝ) / 2 * √(d : ℝ) - (1 + (γ : ℝ) / 2) * d +
                ((γ : ℝ) - 1) * √(d : ℝ) - (2 * (γ : ℝ) ^ 2 - 3 / 2 * (γ : ℝ)) := by
                rw [hd_mul, h_d, h_s]; simp only [one_mul, mul_one]
          _ = Gneg d := by
                dsimp only [Gneg]; rw [neg_sq, Real.sq_sqrt hd_pos.le]; ring
      have hden_eq :
          ((√(d : ℝ))⁻¹ + (1 - (γ : ℝ) * (√(d : ℝ))⁻¹) * (1 - η₂ d)⁻¹) *
              ((d : ℝ) / 2 * √(d : ℝ)) =
            (d : ℝ) / 2 * (1 - (-√(d : ℝ) + (γ : ℝ)) * (1 - η₂ d)⁻¹) := by
        calc
          _ = (d : ℝ) / 2 * (((√(d : ℝ))⁻¹ * √(d : ℝ)) +
                (√(d : ℝ) - (γ : ℝ) * ((√(d : ℝ))⁻¹ * √(d : ℝ))) * (1 - η₂ d)⁻¹) := by ring
          _ = (d : ℝ) / 2 * (1 - (-√(d : ℝ) + (γ : ℝ)) * (1 - η₂ d)⁻¹) := by rw [h_s]; ring
      dsimp only [ratio]
      rw [← mul_div_mul_right _ _ (show (d : ℝ) / 2 * √(d : ℝ) ≠ 0 by positivity),
        hnum_eq, hden_eq]
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio_lim :
        Tendsto (fun d : ℕ ↦ 1 - ratio d) atTop (𝓝 0)).congr' ?_
    rw [eventuallyEq_iff_exists_mem]
    exact ⟨Set.Ici d₀, mem_atTop d₀, fun d hd ↦ by simp [η, not_lt.mpr (Set.mem_Ici.mp hd)]⟩
  · by_cases hd_lt : d < d₀
    · simp only [η, hd_lt, ↓reduceIte, sub_self, mul_zero, zero_mul]
      exact MeasureTheory.integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg (torusWeight_nonneg d x) γ)
    · have hd_ge : d₀ ≤ d := not_lt.mp hd_lt
      have hd4 : 4 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd_ge
      have hd_sq : 4 * γ ^ 2 ≤ d :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd_ge
      have hd_N2 : N₂ ≤ d := le_trans (le_max_right _ _) hd_ge
      have h1mη₂_pos : 0 < 1 - η₂ d := by linarith [hN₂ d hd_N2]
      have hd_pos : (0 : ℝ) < d := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        linarith
      have h2γ_le_sqrt : 2 * (γ : ℝ) ≤ √(d : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (γ : ℝ))]
        exact Real.sqrt_le_sqrt (by
          calc (2 * (γ : ℝ)) ^ 2 = ((4 * γ ^ 2 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (d : ℝ) := by exact_mod_cast hd_sq)
      let α : ℝ := -√(d : ℝ)
      let Gα : ℝ :=
        α ^ 2 + (α + (γ : ℝ)) * ((γ : ℝ) - 1 + (d : ℝ) / 2) + (2 * (γ : ℝ) ^ 2 - (γ : ℝ)) / 2
      have h_eps : ∀ n : ℕ,
          (-Gα) * (∫ x in torusCube d,
                torusGradSq φ x * (torusWeight d x + ((n : ℝ) + 1)⁻¹) ^ (γ - 1)) +
              (α + (γ : ℝ)) * ∫ x in torusCube d,
                torusGradSq φ x * (torusWeight d x + ((n : ℝ) + 1)⁻¹) ^ γ ≤
            ∫ x in torusCube d,
              (torusLaplacian φ x) ^ 2 * (torusWeight d x + ((n : ℝ) + 1)⁻¹) ^ γ :=
        fun n ↦ torus_secondOrder_rellich_weight_eps hγ hd_sq (by positivity) hφ
      have hω_cont := (contDiff_torusWeight d 0).continuous
      have hgrad_cont := continuous_torusGradSq_of_one (hφ.1.of_le (by decide))
      have hlap2_cont := (continuous_torusLaplacian_of_two hφ.1).fun_pow 2
      have h_pass := le_of_tendsto_of_tendsto
        (((tendsto_setIntegral_torusCube_mul_pow_add_inv hgrad_cont hω_cont (γ - 1)).const_mul
            (-Gα)).add
          ((tendsto_setIntegral_torusCube_mul_pow_add_inv hgrad_cont hω_cont γ).const_mul
            (α + (γ : ℝ))))
        (tendsto_setIntegral_torusCube_mul_pow_add_inv hlap2_cont hω_cont γ)
        (Eventually.of_forall h_eps)
      have hgap_upper :
          ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ ≤
            (1 - η₂ d)⁻¹ *
              ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ := by
        rw [← mul_le_mul_iff_right₀ h1mη₂_pos]
        calc
          (1 - η₂ d) * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ γ
            ≤ ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ :=
              hη₂_gap d φ hφ
          _ = (1 - η₂ d) * ((1 - η₂ d)⁻¹ *
                ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ) := by
              rw [← mul_assoc, mul_inv_cancel₀ h1mη₂_pos.ne', one_mul]
      have hαγ_le : α + (γ : ℝ) ≤ 0 := by dsimp only [α]; linarith
      have hαγ_gap := mul_le_mul_of_nonpos_left hgap_upper hαγ_le
      have hden_pos : 0 < 1 - (α + (γ : ℝ)) * (1 - η₂ d)⁻¹ := by
        have h1 : 0 ≤ -(α + (γ : ℝ)) * (1 - η₂ d)⁻¹ :=
          mul_nonneg (by linarith) (inv_pos.mpr h1mη₂_pos).le
        linarith
      have hrearr :
          (-Gα) * ∫ x in torusCube d, torusGradSq φ x * (torusWeight d x) ^ (γ - 1) ≤
            (1 - (α + (γ : ℝ)) * (1 - η₂ d)⁻¹) *
              ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ := by
        have hmul_rew :
            (α + (γ : ℝ)) * ((1 - η₂ d)⁻¹ *
                ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ) =
              ((α + (γ : ℝ)) * (1 - η₂ d)⁻¹) *
                ∫ x in torusCube d, (torusLaplacian φ x) ^ 2 * (torusWeight d x) ^ γ := by ring
        linarith
      have hdiv_final := (div_le_iff₀' hden_pos).mpr hrearr
      rw [← div_mul_eq_mul_div] at hdiv_final
      have hcoeff_eq :
          ((d : ℝ) / 2) * (1 - η d) = (-Gα) / (1 - (α + (γ : ℝ)) * (1 - η₂ d)⁻¹) := by
        simp only [η, hd_lt, ↓reduceIte, sub_sub_cancel]
        dsimp only [ratio, Gneg, Gα, α]
        field_simp [hd_pos.ne']
      rwa [hcoeff_eq]

end SecondOrderRellichWeight

end Papers.arxiv_2607_23057
