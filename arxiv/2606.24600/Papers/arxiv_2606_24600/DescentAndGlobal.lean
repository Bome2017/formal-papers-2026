module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24600.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Descent Properties, Line-Search Termination, and Global Convergence

This module establishes the restricted cubic upper bound, finite backtracking termination,
sufficient descent for SCN-PG and ASCN-PG, critical-point characterization of cluster points,
subgradient norm bounds, and global KL convergence for `arXiv:2606.24600v1`.

## Main declarations

* `Papers.arxiv_2606_24600.inexact_cubic_grad_bound`,
  `Papers.arxiv_2606_24600.inexact_cubic_upper`: restricted gradient variation bound and
  inexact cubic upper bound along a support subspace.
* `Papers.arxiv_2606_24600.newton_decrease_and_backtracking`: sufficient cubic decrease for
  small backtracking steps and finite termination of line search.
* `Papers.arxiv_2606_24600.scnPg_proxGrad_descent`,
  `Papers.arxiv_2606_24600.scnPg_sufficient_descent`,
  `Papers.arxiv_2606_24600.scnPg_tendsto_adjacent`,
  `Papers.arxiv_2606_24600.ascnPg_sufficient_descent`: proximal-gradient descent,
  nonincreasing sufficient descent, summability of squared steps, and adjacent iterate
  convergence for SCN-PG and ASCN-PG.
* `Papers.arxiv_2606_24600.scnPg_cluster_points_critical`: boundedness, compactness of the
  cluster set, constant objective value, and first-order criticality.
* `Papers.arxiv_2606_24600.scnPg_subgradient_bound`: upper bound on `dist(0, ∂F(x^k))`.
* `Papers.arxiv_2606_24600.scnPg_global_convergence`: finite trajectory length and global
  convergence to a critical point under the Kurdyka–Łojasiewicz property.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`,
Section 4, lines 551–1091, and Algorithm 2):

* `\label{lem:inexact_cubic_upper}`, `\label{ineq:cubic_upper}`:
  `inexact_cubic_grad_bound`, `inexact_cubic_upper`.
* `\label{Newton_decrease}`, `\label{key11}`:
  `newton_decrease_and_backtracking`.
* `\label{lem:descent}`,
  `\label{adjent}`: `scnPg_proxGrad_descent`, `scnPg_sufficient_descent`,
  `scnPg_tendsto_adjacent`, `ascnPg_sufficient_descent`.
* `\label{critical}`: `scnPg_cluster_points_critical`.
* `\label{thm:subgradient_bound}`, `\label{ineq:dist_upper}`: `scnPg_subgradient_bound`.
* `\label{thm:global_convegence}`: `scnPg_global_convergence`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_24600

/-! ### Calculus and Restricted Derivative Helpers -/

section CalculusHelpers

variable {n : ℕ}

private lemma hasFDerivAt_of_gradient {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient f x)) x := by
  have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (gradient f x) = fderiv ℝ f x := by
    rw [gradient]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).apply_symm_apply _
  rw [heq]; exact hf.hasFDerivAt

private lemma hasFDerivAt_gradient_of_contDiffAt {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradient f)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.hasFDerivAt).comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma continuous_gradient_of_contDiff {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num))

private lemma integral_poly2 (c₀ c₁ c₂ t : ℝ) :
    (∫ s in (0 : ℝ)..t, (c₀ + c₁ * s + c₂ * s ^ 2)) =
      c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3 := by
  let P : ℝ → ℝ := fun s ↦ c₀ * s + (c₁ / 2) * s ^ 2 + (c₂ / 3) * s ^ 3
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt P (c₀ + c₁ * s + c₂ * s ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ c₀ * r) c₀ s := by simpa using (hasDerivAt_id s).const_mul c₀
    have h2 : HasDerivAt (fun r : ℝ ↦ (c₁ / 2) * r ^ 2) ((c₁ / 2) * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (c₁ / 2)
    have h3 : HasDerivAt (fun r : ℝ ↦ (c₂ / 3) * r ^ 3) ((c₂ / 3) * (3 * s ^ 2)) s := by
      simpa using (hasDerivAt_pow 3 s).const_mul (c₂ / 3)
    convert (h1.add h2).add h3 using 1; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by continuity) 0 t)
  dsimp only [P] at h; rw [h]; ring

private lemma contDiffAt_restrictedSlice_shift
    {F : EuclideanSpace ℝ (Fin n) → EReal} {S : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ S}
    (hdiff : IsTwiceDiffAlongSupport F S (x + supportEmbed S u)) :
    ContDiffAt ℝ 2 (restrictedSlice F S x) u := by
  have hadd : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ S ↦ -u + w) u :=
    (contDiff_const.add contDiff_id).contDiffAt
  have hcomp : ContDiffAt ℝ 2
      ((restrictedSlice F S (x + supportEmbed S u)) ∘ fun w : EuclideanSpace ℝ S ↦ -u + w) u :=
    ContDiffWithinAt.comp_of_eq u hdiff.2.2 hadd (Set.mapsTo_univ _ _) (by simp)
  have heq : ((restrictedSlice F S (x + supportEmbed S u)) ∘
      fun w : EuclideanSpace ℝ S ↦ -u + w) = restrictedSlice F S x := by
    funext w; simp [restrictedSlice_add_supportEmbed]
  rwa [heq] at hcomp

private lemma restrictedHess_add_supportEmbed_eq
    {F : EuclideanSpace ℝ (Fin n) → EReal} {S : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ S}
    (hdiff : IsTwiceDiffAlongSupport F S (x + supportEmbed S u)) :
    restrictedHess F S (x + supportEmbed S u) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) u) := by
  have hfgrad := hasFDerivAt_gradient_of_contDiffAt (contDiffAt_restrictedSlice_shift hdiff)
  have hgrad2 : gradient (restrictedSlice F S (x + supportEmbed S u)) =
      fun v ↦ gradient (restrictedSlice F S x) (u + v) := by
    funext v
    rw [← restrictedGrad_add_supportEmbed, ← restrictedGrad_add_supportEmbed, map_add, add_assoc]
  rw [restrictedHess_def, hgrad2]
  have hshift0 : HasFDerivAt (fun v : EuclideanSpace ℝ S ↦ u + v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) 0 :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ S)).const_add u
  have hfgrad0 : HasFDerivAt (gradient (restrictedSlice F S x))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) u)) (u + 0) := by
    simpa using hfgrad
  exact (hfgrad0.comp (0 : EuclideanSpace ℝ S) hshift0).fderiv.trans
    (ContinuousLinearMap.comp_id _)

private lemma hasDerivAt_restrictedGrad_line
    {F : EuclideanSpace ℝ (Fin n) → EReal} {S : Finset (Fin n)}
    {x d : EuclideanSpace ℝ (Fin n)} (hdS : supportSet d ⊆ S) {s : ℝ}
    (hdiff : IsTwiceDiffAlongSupport F S (x + s • d)) :
    HasDerivAt (fun t : ℝ ↦ restrictedGrad F S (x + t • d))
      (restrictedHess F S (x + s • d) (supportProj S d)) s := by
  set dS : EuclideanSpace ℝ S := supportProj S d
  have hshift : ∀ t : ℝ, x + t • d = x + supportEmbed S (t • dS) :=
    fun t ↦ by rw [map_smul, supportEmbed_supportProj_eq_self hdS]
  have hfun : (fun t : ℝ ↦ restrictedGrad F S (x + t • d)) =
      fun t : ℝ ↦ gradient (restrictedSlice F S x) (t • dS) := by
    funext t; rw [hshift t, restrictedGrad_add_supportEmbed]
  have hdiff' : IsTwiceDiffAlongSupport F S (x + supportEmbed S (s • dS)) := by
    rwa [← hshift s]
  have hfgrad := hasFDerivAt_gradient_of_contDiffAt (contDiffAt_restrictedSlice_shift hdiff')
  have hline : HasDerivAt (fun t : ℝ ↦ t • dS) dS s := by
    simpa using (hasDerivAt_id s).smul_const dS
  rw [hfun, hshift s, restrictedHess_add_supportEmbed_eq hdiff']
  exact hfgrad.comp_hasDerivAt s hline

private lemma hasDerivAt_restrictedSlice_line
    {F : EuclideanSpace ℝ (Fin n) → EReal} {S : Finset (Fin n)}
    {x d : EuclideanSpace ℝ (Fin n)} (hdS : supportSet d ⊆ S) {s : ℝ}
    (hdiff : IsTwiceDiffAlongSupport F S (x + s • d)) :
    HasDerivAt (fun t : ℝ ↦ (F (x + t • d)).toReal)
      ⟪restrictedGrad F S (x + s • d), supportProj S d⟫_ℝ s := by
  set dS : EuclideanSpace ℝ S := supportProj S d
  have hshift : ∀ t : ℝ, x + t • d = x + supportEmbed S (t • dS) :=
    fun t ↦ by rw [map_smul, supportEmbed_supportProj_eq_self hdS]
  have hfun : (fun t : ℝ ↦ (F (x + t • d)).toReal) =
      fun t : ℝ ↦ restrictedSlice F S x (t • dS) := by
    funext t; rw [hshift t, restrictedSlice_def]
  have hdiff' : IsTwiceDiffAlongSupport F S (x + supportEmbed S (s • dS)) := by
    rwa [← hshift s]
  have hd1 : DifferentiableAt ℝ (restrictedSlice F S x) (s • dS) :=
    (contDiffAt_restrictedSlice_shift hdiff').differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ t • dS) dS s := by
    simpa using (hasDerivAt_id s).smul_const dS
  have hcomp := (hasFDerivAt_of_gradient hd1).comp_hasDerivAt s hline
  change HasDerivAt (fun t : ℝ ↦ restrictedSlice F S x (t • dS))
    ⟪gradient (restrictedSlice F S x) (s • dS), dS⟫_ℝ s at hcomp
  rw [← restrictedGrad_add_supportEmbed, ← hshift s] at hcomp
  rwa [hfun]

end CalculusHelpers

/-! ### Lemma 1: Restricted Gradient Bound and Cubic Upper Bound -/

section InexactCubicUpper

variable {n : ℕ}

/-- **Lemma 1, Gradient Variation Bound**: along `[0, 1]`,
`‖∇_S F(x + t d) - ∇_S F(x) - t ∇²_S F(x) d_S‖ ≤ a t ‖d‖ + (M / 2) t² ‖d‖²`. -/
theorem inexact_cubic_grad_bound
    {F : EuclideanSpace ℝ (Fin n) → EReal} {x d : EuclideanSpace ℝ (Fin n)}
    {S : Finset (Fin n)} {M a : ℝ}
    (hdS : supportSet d ⊆ S) (_hSx : S ⊆ supportSet x)
    (_hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, supportSet (x + t • d) = supportSet x)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsTwiceDiffAlongSupport F S (x + t • d))
    (_hM : 0 ≤ M) (_ha : 0 ≤ a)
    (hhess : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖restrictedHess F S (x + t • d) - restrictedHess F S x‖ ≤ M * t * ‖d‖ + a)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖restrictedGrad F S (x + t • d) - restrictedGrad F S x -
        t • restrictedHess F S x (supportProj S d)‖ ≤
      a * t * ‖d‖ + (M / 2) * t ^ 2 * ‖d‖ ^ 2 := by
  set dS : EuclideanSpace ℝ S := supportProj S d
  have hdS_norm : ‖dS‖ = ‖d‖ := by
    rw [← norm_supportEmbed S dS, supportEmbed_supportProj_eq_self hdS]
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ restrictedGrad F S (x + r • d))
        (restrictedHess F S (x + s • d) dS) s :=
    fun s hs ↦ hasDerivAt_restrictedGrad_line hdS (hdiff s (hsub_uIcc hs))
  have hint_fn : IntervalIntegrable
      (fun s : ℝ ↦ restrictedHess F S (x + s • d) dS) MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    have hshift : ∀ r : ℝ, x + r • d = x + supportEmbed S (r • dS) :=
      fun r ↦ by rw [map_smul, supportEmbed_supportProj_eq_self hdS]
    have hdiff_s : IsTwiceDiffAlongSupport F S (x + supportEmbed S (s • dS)) := by
      rw [← hshift s]; exact hdiff s (hsub_uIcc hs)
    have hcont_fd : ContinuousAt (fderiv ℝ (fderiv ℝ (restrictedSlice F S x))) (s • dS) :=
      (((contDiffAt_restrictedSlice_shift hdiff_s).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    have hcont_line : ContinuousAt (fun r : ℝ ↦ r • dS) s :=
      (continuous_id.smul continuous_const).continuousAt
    have hcont_fd_line :
        ContinuousAt (fun r : ℝ ↦ fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) (r • dS)) s :=
      hcont_fd.comp (f := fun r : ℝ ↦ r • dS) hcont_line
    have hcont_eval :
        ContinuousAt (fun r : ℝ ↦ (fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) (r • dS)) dS) s :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ S →L[ℝ] ℝ) dS).continuous.continuousAt.comp
        (f := fun r : ℝ ↦ fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) (r • dS)) hcont_fd_line
    have hcont_rhs : ContinuousAt (fun r : ℝ ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm
          ((fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) (r • dS)) dS)) s :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.continuous.continuousAt.comp
        (f := fun r : ℝ ↦ (fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) (r • dS)) dS) hcont_eval
    have heq_on : Set.EqOn (fun r : ℝ ↦ restrictedHess F S (x + r • d) dS)
        (fun r : ℝ ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm
            ((fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) (r • dS)) dS))
        (Set.uIcc 0 t) := by
      intro r hr
      dsimp only
      have hdiff_r : IsTwiceDiffAlongSupport F S (x + supportEmbed S (r • dS)) := by
        rw [← hshift r]; exact hdiff r (hsub_uIcc hr)
      rw [hshift r, restrictedHess_add_supportEmbed_eq hdiff_r]; rfl
    exact hcont_rhs.continuousWithinAt.congr heq_on (heq_on hs)
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_fn
  simp only [zero_smul, add_zero] at hftc1
  have hftc2 : (∫ _s in (0 : ℝ)..t, restrictedHess F S x dS) =
      t • restrictedHess F S x dS := by
    have hd_c : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ r • restrictedHess F S x dS) (restrictedHess F S x dS) s :=
      fun s _ ↦ by simpa using (hasDerivAt_id s).smul_const (restrictedHess F S x dS)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_c intervalIntegrable_const]; simp
  have hdiff_int : restrictedGrad F S (x + t • d) - restrictedGrad F S x -
      t • restrictedHess F S x dS =
      ∫ s in (0 : ℝ)..t, (restrictedHess F S (x + s • d) - restrictedHess F S x) dS := by
    rw [← hftc1, ← hftc2, ← intervalIntegral.integral_sub hint_fn intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [sub_apply]
  have hnorm_le :
      ‖∫ s in (0 : ℝ)..t, (restrictedHess F S (x + s • d) - restrictedHess F S x) dS‖ ≤
        ∫ s in (0 : ℝ)..t, (a * ‖d‖ + M * ‖d‖ ^ 2 * s + 0 * s ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (Continuous.intervalIntegrable (by continuity) 0 t)
    filter_upwards with s hs
    calc ‖(restrictedHess F S (x + s • d) - restrictedHess F S x) dS‖
        ≤ ‖restrictedHess F S (x + s • d) - restrictedHess F S x‖ * ‖dS‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * s * ‖d‖ + a) * ‖d‖ := by
          rw [hdS_norm]
          exact mul_le_mul_of_nonneg_right (hhess s ⟨hs.1.le, hs.2.trans ht.2⟩) (norm_nonneg d)
      _ = a * ‖d‖ + M * ‖d‖ ^ 2 * s + 0 * s ^ 2 := by ring
  rw [hdiff_int, integral_poly2] at *
  linarith

/-- **Lemma 1, Cubic Upper Bound**:
`(F (x + d)).toReal ≤ (F x).toReal + ⟪∇_S F(x), d_S⟫ + (1/2) ⟪∇²_S F(x) d_S, d_S⟫ +`
`(a/2) ‖d‖² + (M/6) ‖d‖³`. -/
theorem inexact_cubic_upper
    {F : EuclideanSpace ℝ (Fin n) → EReal} {x d : EuclideanSpace ℝ (Fin n)}
    {S : Finset (Fin n)} {M a : ℝ}
    (hdS : supportSet d ⊆ S) (hSx : S ⊆ supportSet x)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, supportSet (x + t • d) = supportSet x)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsTwiceDiffAlongSupport F S (x + t • d))
    (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hhess : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖restrictedHess F S (x + t • d) - restrictedHess F S x‖ ≤ M * t * ‖d‖ + a) :
    (F (x + d)).toReal ≤
      (F x).toReal + ⟪restrictedGrad F S x, supportProj S d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪restrictedHess F S x (supportProj S d), supportProj S d⟫_ℝ +
        (a / 2) * ‖d‖ ^ 2 + (M / 6) * ‖d‖ ^ 3 := by
  set dS : EuclideanSpace ℝ S := supportProj S d
  have hdS_norm : ‖dS‖ = ‖d‖ := by
    rw [← norm_supportEmbed S dS, supportEmbed_supportProj_eq_self hdS]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (F (x + s • d)).toReal)
        ⟪restrictedGrad F S (x + t • d), dS⟫_ℝ t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_restrictedSlice_line hdS (hdiff t ht)
  have hint_g : IntervalIntegrable
      (fun t : ℝ ↦ ⟪restrictedGrad F S (x + t • d), dS⟫_ℝ) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((hasDerivAt_restrictedGrad_line hdS (hdiff t ht)).continuousAt.inner
      continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
  simp only [one_smul, zero_smul, add_zero] at hftc
  have hmono : (∫ t in (0 : ℝ)..1, ⟪restrictedGrad F S (x + t • d), dS⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..1,
        (⟪restrictedGrad F S x, dS⟫_ℝ +
          (⟪restrictedHess F S x dS, dS⟫_ℝ + a * ‖d‖ ^ 2) * t +
          ((M / 2) * ‖d‖ ^ 3) * t ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_g
      (Continuous.intervalIntegrable (by continuity) 0 1) fun t ht ↦ ?_
    have hg_bound := inexact_cubic_grad_bound hdS hSx hsupp hdiff hM ha hhess ht
    have hcs : ⟪restrictedGrad F S (x + t • d) - restrictedGrad F S x -
        t • restrictedHess F S x dS, dS⟫_ℝ ≤
        (a * t * ‖d‖ + (M / 2) * t ^ 2 * ‖d‖ ^ 2) * ‖d‖ := by
      calc ⟪restrictedGrad F S (x + t • d) - restrictedGrad F S x -
              t • restrictedHess F S x dS, dS⟫_ℝ
          ≤ ‖restrictedGrad F S (x + t • d) - restrictedGrad F S x -
              t • restrictedHess F S x dS‖ * ‖dS‖ := real_inner_le_norm _ _
        _ ≤ (a * t * ‖d‖ + (M / 2) * t ^ 2 * ‖d‖ ^ 2) * ‖d‖ := by
            rw [hdS_norm]; exact mul_le_mul_of_nonneg_right hg_bound (norm_nonneg d)
    have hdecomp : ⟪restrictedGrad F S (x + t • d), dS⟫_ℝ =
        ⟪restrictedGrad F S x, dS⟫_ℝ + t * ⟪restrictedHess F S x dS, dS⟫_ℝ +
          ⟪restrictedGrad F S (x + t • d) - restrictedGrad F S x -
            t • restrictedHess F S x dS, dS⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
    linarith [show (a * t * ‖d‖ + (M / 2) * t ^ 2 * ‖d‖ ^ 2) * ‖d‖ =
      a * ‖d‖ ^ 2 * t + (M / 2) * ‖d‖ ^ 3 * t ^ 2 by ring]
  rw [integral_poly2] at hmono
  linarith

end InexactCubicUpper

/-! ### Theorem 1: Cubic Subproblem Decrease and Finite Backtracking -/

section Backtracking

variable {n : ℕ}

private lemma cubicSubproblemMin_inner_identities
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {gVec : V} {H : V →L[ℝ] V} {σ : ℝ} {d : V}
    (hd : IsCubicSubproblemMin gVec H σ d) :
    ⟪gVec, d⟫_ℝ + ⟪H d, d⟫_ℝ + (σ / 2) * ‖d‖ ^ 3 = 0 ∧
      -(σ / 2) * ‖d‖ ^ 3 ≤ ⟪H d, d⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦
    ⟪gVec, d⟫_ℝ * (1 + t) + ((1 / 2) * ⟪H d, d⟫_ℝ) * (1 + t) ^ 2 +
      ((σ / 6) * ‖d‖ ^ 3) * (1 + t) ^ 3
  have hmin : IsLocalMin φ 0 := by
    filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have hpos : 0 < 1 + t := by linarith
    have hnorm : ‖(1 + t) • d‖ ^ 3 = (1 + t) ^ 3 * ‖d‖ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_pow]
    have hm : cubicSubproblemObj gVec H σ d ≤ cubicSubproblemObj gVec H σ ((1 + t) • d) :=
      hd ((1 + t) • d)
    simp only [cubicSubproblemObj_def, inner_smul_right, map_smul, inner_smul_left,
      RCLike.conj_to_real, hnorm] at hm
    dsimp only [φ]
    linarith [show (1 / 2 : ℝ) * ((1 + t) * ((1 + t) * ⟪H d, d⟫_ℝ)) =
      ((1 / 2) * ⟪H d, d⟫_ℝ) * (1 + t) ^ 2 by ring]
  have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪gVec, d⟫_ℝ * (1 + t)) ⟪gVec, d⟫_ℝ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).const_mul ⟪gVec, d⟫_ℝ
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 / 2) * ⟪H d, d⟫_ℝ) * (1 + t) ^ 2) ⟪H d, d⟫_ℝ 0 :=
    (((hasDerivAt_pow 2 (1 + (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add 1)).const_mul ((1 / 2) * ⟪H d, d⟫_ℝ)).congr_deriv
      (by simp; ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ ((σ / 6) * ‖d‖ ^ 3) * (1 + t) ^ 3)
      ((σ / 2) * ‖d‖ ^ 3) 0 :=
    (((hasDerivAt_pow 3 (1 + (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add 1)).const_mul ((σ / 6) * ‖d‖ ^ 3)).congr_deriv
      (by simp; ring)
  have hfo := IsLocalMin.hasDerivAt_eq_zero hmin ((hd1.add hd2).add hd3)
  have hneg := hd (-d)
  simp only [cubicSubproblemObj_def, inner_neg_right, map_neg, inner_neg_left,
    neg_neg, norm_neg] at hneg
  exact ⟨hfo, by linarith⟩

private lemma exists_supportManifold_ball_radius
    {x : EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hSx : S ⊆ supportSet x)
    (d : EuclideanSpace ℝ S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ βHat ∈ Set.Ioc (0 : ℝ) 1, ∀ β ∈ Set.Ioc (0 : ℝ) βHat,
      subspaceTrialPoint S x d β ∈ Metric.closedBall x δ ∩ supportManifold x := by
  have hsupp_x_ne : (supportSet x).Nonempty := hS.mono hSx
  set m : ℝ := (supportSet x).inf' hsupp_x_ne fun i ↦ |x.ofLp i|
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hsupp_x_ne).2 fun i hi ↦ abs_pos.2 (mem_supportSet_iff.1 hi)
  set βHat : ℝ := min 1 (min (δ / (‖d‖ + 1)) (m / (2 * (‖d‖ + 1))))
  have hβHat_pos : 0 < βHat := lt_min zero_lt_one (lt_min
    (div_pos hδ (by linarith [norm_nonneg d]))
    (div_pos hm_pos (by linarith [norm_nonneg d])))
  refine ⟨βHat, ⟨hβHat_pos, min_le_left _ _⟩, fun β hβ ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, subspaceTrialPoint_def, add_sub_cancel_left,
      norm_supportEmbed, norm_smul, Real.norm_of_nonneg hβ.1.le]
    have hmul : β * (‖d‖ + 1) ≤ δ := (le_div_iff₀ (by linarith [norm_nonneg d])).1
      (hβ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [hβ.1, norm_nonneg d]
  · rw [mem_supportManifold_iff]
    ext i
    simp only [mem_supportSet_iff, subspaceTrialPoint_def, PiLp.add_apply]
    by_cases hi : i ∈ supportSet x
    · have hxi : x.ofLp i ≠ 0 := mem_supportSet_iff.1 hi
      have hm_le : m ≤ |x.ofLp i| := Finset.inf'_le (f := fun j ↦ |x.ofLp j|) hi
      have hpert : |(supportEmbed S (β • d)).ofLp i| < m := by
        by_cases hiS : i ∈ S
        · rw [supportEmbed_apply_mem _ hiS, PiLp.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos hβ.1]
          have hcoord_le : |d.ofLp ⟨i, hiS⟩| ≤ ‖d‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d ⟨i, hiS⟩
          have hmul : β * (2 * (‖d‖ + 1)) ≤ m := (le_div_iff₀ (by linarith [norm_nonneg d])).1
            (hβ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
          nlinarith [hβ.1, norm_nonneg d, abs_nonneg (d.ofLp ⟨i, hiS⟩)]
        · rw [supportEmbed_apply_notMem _ hiS, abs_zero]
          exact hm_pos
      refine ⟨fun _ ↦ hxi, fun _ hzero ↦ ?_⟩
      have hneg : x.ofLp i = -(supportEmbed S (β • d)).ofLp i := eq_neg_of_add_eq_zero_left hzero
      have habs : |x.ofLp i| = |(supportEmbed S (β • d)).ofLp i| := by rw [hneg, abs_neg]
      linarith
    · have hxi : x.ofLp i = 0 := by by_contra hne; exact hi (mem_supportSet_iff.2 hne)
      have hiS : i ∉ S := fun hiS ↦ hi (hSx hiS)
      simp [hxi, hiS]

/-- **Theorem 1**: under
Assumption 1 and local finiteness of `F` along `M(x)`, there exists `βHat ∈ (0, 1]` such that
every `β ∈ (0, βHat]` satisfies the stronger cubic decrease condition `\eqref{back}` (and hence
`AcceptsCubicBacktracking`), and backtracking line search terminates in finitely many steps. -/
theorem newton_decrease_and_backtracking
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_top : TauCeti.erealCompositeObj h g x ≠ ⊤)
    (hfin : ∃ r > 0, ∀ z ∈ Metric.closedBall x r ∩ supportManifold x,
      TauCeti.erealCompositeObj h g z ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    (hS : (activeSubspace x ε).Nonempty)
    {ω c η Mval σ : ℝ} (hω : 1 < ω) (hc : 0 < c) (hη : 0 < η)
    (hMval : ω * strictLipModRel
      (fun z ↦ restrictedHess (TauCeti.erealCompositeObj h g) (activeSubspace x ε) z)
      (supportManifold x) x ≤ Mval)
    (hσ : 2 * (Mval + c) / 3 ≤ σ)
    {d : EuclideanSpace ℝ (activeSubspace x ε)}
    (hd : IsCubicSubproblemMin
      (restrictedGrad (TauCeti.erealCompositeObj h g) (activeSubspace x ε) x)
      (restrictedHess (TauCeti.erealCompositeObj h g) (activeSubspace x ε) x +
        η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (activeSubspace x ε))) σ d) :
    (∃ βHat ∈ Set.Ioc (0 : ℝ) 1, ∀ β ∈ Set.Ioc (0 : ℝ) βHat,
      TauCeti.erealCompositeObj h g (subspaceTrialPoint (activeSubspace x ε) x d β) ≤
        TauCeti.erealCompositeObj h g x -
          (((η / 2) * ‖subspaceTrialPoint (activeSubspace x ε) x d β - x‖ ^ 2 +
            (c / 6) * ‖subspaceTrialPoint (activeSubspace x ε) x d β - x‖ ^ 3 : ℝ) : EReal) ∧
      AcceptsCubicBacktracking (TauCeti.erealCompositeObj h g) x
        (subspaceTrialPoint (activeSubspace x ε) x d β) η c) ∧
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ β y,
      IsBacktrackingResult (TauCeti.erealCompositeObj h g)
        (activeSubspace x ε) x d η c q β y) := by
  let F := TauCeti.erealCompositeObj h g
  let S := activeSubspace x ε
  have hSx : S ⊆ supportSet x := activeSubspace_subset_supportSet hε
  obtain ⟨_, hsc⟩ := hass1.2.2.2.1 x hx_top S hSx
  have hlip_nonneg : 0 ≤ strictLipModRel (fun z ↦ restrictedHess F S z) (supportManifold x) x :=
    strictLipModRel_nonneg _ _ _
  have hMval_nonneg : 0 ≤ Mval := le_trans (mul_nonneg (by linarith) hlip_nonneg) hMval
  have hlip_lt :
      strictLipModRel (fun z ↦ restrictedHess F S z) (supportManifold x) x < Mval + c := by
    have hle1 : strictLipModRel (fun z ↦ restrictedHess F S z) (supportManifold x) x ≤
        ω * strictLipModRel (fun z ↦ restrictedHess F S z) (supportManifold x) x :=
      le_mul_of_one_le_left hlip_nonneg hω.le
    linarith
  obtain ⟨δ, hδ, hlip⟩ := exists_ball_lipschitz_of_gt_strictLipModRel hsc hlip_lt
  obtain ⟨r, hr, hfin_r⟩ := hfin
  obtain ⟨βHat, hβHat, hball_man⟩ :=
    exists_supportManifold_ball_radius hS hSx d (min r δ) (lt_min hr hδ)
  obtain ⟨hfo, hso⟩ := cubicSubproblemMin_inner_identities hd
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hfo hso
  have hpart1 : ∃ βHat ∈ Set.Ioc (0 : ℝ) 1, ∀ β ∈ Set.Ioc (0 : ℝ) βHat,
      F (subspaceTrialPoint S x d β) ≤
        F x - (((η / 2) * ‖subspaceTrialPoint S x d β - x‖ ^ 2 +
          (c / 6) * ‖subspaceTrialPoint S x d β - x‖ ^ 3 : ℝ) : EReal) ∧
      AcceptsCubicBacktracking F x (subspaceTrialPoint S x d β) η c := by
    refine ⟨min βHat (1 / 2), ⟨lt_min hβHat.1 (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩, fun β hβ ↦ ?_⟩
    have hβ_le_hat : β ≤ βHat := hβ.2.trans (min_le_left _ _)
    have hβ_le_half : β ≤ 1 / 2 := hβ.2.trans (min_le_right _ _)
    set dβ : EuclideanSpace ℝ (Fin n) := supportEmbed S (β • d)
    have hdβS : supportSet dβ ⊆ S := supportSet_supportEmbed_subset S (β • d)
    have hproj_dβ : supportProj S dβ = β • d := supportProj_supportEmbed S (β • d)
    have hdβ_norm : ‖dβ‖ = β * ‖d‖ := by
      rw [norm_supportEmbed, norm_smul, Real.norm_of_nonneg hβ.1.le]
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x + t • dβ ∈ Metric.closedBall x (min r δ) ∩ supportManifold x := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [zero_smul, add_zero, Set.mem_inter_iff, Metric.mem_closedBall, dist_self]
        exact ⟨(lt_min hr hδ).le, self_mem_supportManifold x⟩
      · have htβ : t * β ∈ Set.Ioc (0 : ℝ) βHat :=
          ⟨mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hβ.1,
            (mul_le_of_le_one_left hβ.1.le ht.2).trans hβ_le_hat⟩
        have heq_pt : x + t • dβ = subspaceTrialPoint S x d (t * β) := by
          simp only [subspaceTrialPoint_def, dβ, mul_smul, map_smul]
        rw [heq_pt]; exact hball_man (t * β) htβ
    have hsupp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, supportSet (x + t • dβ) = supportSet x :=
      fun t ht ↦ mem_supportManifold_iff.1 (hseg t ht).2
    have hdiff_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsTwiceDiffAlongSupport F S (x + t • dβ) := by
      intro t ht
      have htop_t : F (x + t • dβ) ≠ ⊤ :=
        hfin_r (x + t • dβ) ⟨(hseg t ht).1.trans (min_le_left r δ), (hseg t ht).2⟩
      exact (hass1.2.2.2.1 (x + t • dβ) htop_t S (by rw [hsupp_seg t ht]; exact hSx)).1
    have hhess_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖restrictedHess F S (x + t • dβ) - restrictedHess F S x‖ ≤ (Mval + c) * t * ‖dβ‖ + 0 := by
      intro t ht
      have hle := hlip (x + t • dβ) ⟨(hseg t ht).1.trans (min_le_right r δ), (hseg t ht).2⟩
        x ⟨Metric.mem_closedBall_self hδ.le, self_mem_supportManifold x⟩
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1] at hle
      linarith [show (Mval + c) * (t * ‖dβ‖) = (Mval + c) * t * ‖dβ‖ + 0 by ring]
    have hcub := inexact_cubic_upper hdβS hSx hsupp_seg hdiff_seg (by linarith) le_rfl hhess_seg
    rw [hproj_dβ, inner_smul_right, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hdβ_norm] at hcub
    have hβ_sq_le : β ^ 2 ≤ β := by nlinarith [hβ.1]
    have hnonpos : β ^ 2 / 2 - β ≤ 0 := by linarith only [hβ_sq_le, hβ.1]
    have hquad_term : (β ^ 2 / 2 - β) * ⟪restrictedHess F S x d, d⟫_ℝ ≤
        (β - β ^ 2 / 2) * (η * ‖d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 3) := by
      have h1 : -(η * ‖d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 3) ≤ ⟪restrictedHess F S x d, d⟫_ℝ := by
        linarith only [hso]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hnonpos] : 0 ≤ β - β ^ 2 / 2)
      linarith only [h2]
    have hcub_coeff : (Mval + c) * β ^ 3 / 6 + (β - β ^ 2 / 2) * (σ / 2) - σ * β / 2 ≤
        -(c / 6) * β ^ 3 := by
      have hσ_pos : 0 < σ := by linarith
      have hβ_cu_sq : β ^ 3 ≤ (1 / 2) * β ^ 2 := by
        calc β ^ 3 = β * β ^ 2 := by ring
          _ ≤ (1 / 2) * β ^ 2 := mul_le_mul_of_nonneg_right hβ_le_half (sq_nonneg β)
      have hcoeff_le : (Mval + c) / 6 + c / 6 ≤ σ / 2 := by linarith only [hσ, hMval_nonneg]
      have hprod : ((Mval + c) / 6 + c / 6) * β ^ 3 ≤ (σ / 4) * β ^ 2 := by
        calc ((Mval + c) / 6 + c / 6) * β ^ 3
            ≤ (σ / 2) * β ^ 3 := mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hβ.1.le 3)
          _ ≤ (σ / 2) * ((1 / 2) * β ^ 2) := mul_le_mul_of_nonneg_left hβ_cu_sq (half_pos hσ_pos).le
          _ = (σ / 4) * β ^ 2 := by ring
      have hid : (Mval + c) * β ^ 3 / 6 + (β - β ^ 2 / 2) * (σ / 2) - σ * β / 2 -
          -(c / 6) * β ^ 3 = ((Mval + c) / 6 + c / 6) * β ^ 3 - (σ / 4) * β ^ 2 := by ring
      linarith only [hprod, hid]
    have h3_mul : ((Mval + c) * β ^ 3 / 6 + (β - β ^ 2 / 2) * (σ / 2) - σ * β / 2) *
        ‖d‖ ^ 3 ≤ -(c / 6) * (β * ‖d‖) ^ 3 :=
      (mul_le_mul_of_nonneg_right hcub_coeff (pow_nonneg (norm_nonneg d) 3)).trans_eq (by ring)
    have halg : ⟪restrictedGrad F S x, d⟫_ℝ * β +
        (1 / 2 : ℝ) * (β * (β * ⟪restrictedHess F S x d, d⟫_ℝ)) +
        (0 / 2) * (β * ‖d‖) ^ 2 + ((Mval + c) / 6) * (β * ‖d‖) ^ 3 =
        (β ^ 2 / 2 - β) * ⟪restrictedHess F S x d, d⟫_ℝ - η * β * ‖d‖ ^ 2 -
          (σ * β / 2) * ‖d‖ ^ 3 + ((Mval + c) * β ^ 3 / 6) * ‖d‖ ^ 3 := by
      have hg : ⟪restrictedGrad F S x, d⟫_ℝ =
          -⟪restrictedHess F S x d, d⟫_ℝ - η * ‖d‖ ^ 2 - (σ / 2) * ‖d‖ ^ 3 := by linarith only [hfo]
      rw [hg]; ring
    have hη_term : (β - β ^ 2 / 2) * (η * ‖d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 3) - η * β * ‖d‖ ^ 2 =
        -(η / 2) * (β * ‖d‖) ^ 2 + ((β - β ^ 2 / 2) * (σ / 2)) * ‖d‖ ^ 3 := by ring
    have hreal_dec : (F (x + dβ)).toReal ≤
        (F x).toReal - ((η / 2) * (β * ‖d‖) ^ 2 + (c / 6) * (β * ‖d‖) ^ 3) := by
      linarith only [hcub, halg, hquad_term, hη_term, h3_mul]
    have hy_mem := hball_man β ⟨hβ.1, hβ_le_hat⟩
    have hy_top : F (x + dβ) ≠ ⊤ :=
      hfin_r (x + dβ) ⟨hy_mem.1.trans (min_le_left r δ), hy_mem.2⟩
    have hy_bot : F (x + dβ) ≠ ⊥ := TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _
    have hx_bot : F x ≠ ⊥ := TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _
    have hx_top' : F x ≠ ⊤ := hx_top
    have hnorm_sub : ‖subspaceTrialPoint S x d β - x‖ = β * ‖d‖ := by
      rw [subspaceTrialPoint_def, add_sub_cancel_left, hdβ_norm]
    have hdec1 : F (subspaceTrialPoint S x d β) ≤
        F x - (((η / 2) * ‖subspaceTrialPoint S x d β - x‖ ^ 2 +
          (c / 6) * ‖subspaceTrialPoint S x d β - x‖ ^ 3 : ℝ) : EReal) := by
      change F (x + dβ) ≤ _
      rw [hnorm_sub, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hx_top' hx_bot,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hreal_dec
    refine ⟨hdec1, hdec1.trans ?_⟩
    rw [← EReal.coe_toReal hx_top' hx_bot, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖subspaceTrialPoint S x d β - x‖]
  refine ⟨hpart1, fun q hq ↦ ?_⟩
  obtain ⟨βHat, hβHat, hacc⟩ := hpart1
  obtain ⟨J, hJ⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).eventually
    (gt_mem_nhds hβHat.1)).exists
  have hex : ∃ j : ℕ, AcceptsCubicBacktracking F x (subspaceTrialPoint S x d (q ^ j)) η c :=
    ⟨J, (hacc (q ^ J) ⟨pow_pos hq.1 J, hJ.le⟩).2⟩
  classical
  exact ⟨q ^ Nat.find hex, subspaceTrialPoint S x d (q ^ Nat.find hex), Nat.find hex,
    rfl, rfl, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩

end Backtracking

/-! ### Theorem 2: Sufficient Descent for SCN-PG and ASCN-PG -/

section SufficientDescent

variable {n : ℕ}

private lemma smooth_upper_bound_of_grad_lip
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : IsSmoothGradLip h L) (y x : EuclideanSpace ℝ (Fin n)) :
    h x ≤ h y + ⟪gradient h y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 := by
  set d := x - y
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ h (y + s • d)) ⟪gradient h (y + t • d), d⟫_ℝ t := by
    intro t _
    have hd1 : DifferentiableAt ℝ h (y + t • d) :=
      hsmooth.2.1.contDiffAt.differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    exact (hasFDerivAt_of_gradient hd1).comp_hasDerivAt t hline
  have hint_g : IntervalIntegrable
      (fun t : ℝ ↦ ⟪gradient h (y + t • d), d⟫_ℝ) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((continuous_gradient_of_contDiff hsmooth.2.1).comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
  simp only [one_smul, zero_smul, add_zero, d, add_sub_cancel] at hftc
  have hmono : (∫ t in (0 : ℝ)..1, ⟪gradient h (y + t • d), d⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..1, (⟪gradient h y, d⟫_ℝ + (L * ‖d‖ ^ 2) * t + 0 * t ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_g
      (Continuous.intervalIntegrable (by continuity) 0 1) fun t ht ↦ ?_
    have hcs : ⟪gradient h (y + t • d) - gradient h y, d⟫_ℝ ≤ L * ‖d‖ ^ 2 * t := by
      calc ⟪gradient h (y + t • d) - gradient h y, d⟫_ℝ
          ≤ ‖gradient h (y + t • d) - gradient h y‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖(y + t • d) - y‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (hsmooth.2.2 _ _) (norm_nonneg d)
        _ = L * ‖d‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
            ring
    rw [inner_sub_left] at hcs
    linarith
  rw [integral_poly2] at hmono
  linarith

private lemma proxGradMin_three_point
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_prop : TauCeti.IsProper g) {α : ℝ} (hα : 0 < α)
    {y x z : EuclideanSpace ℝ (Fin n)} (hprox : IsProxGradMin g h α y x)
    (hz : g z ≠ ⊤) :
    (g x).toReal ≤
      (g z).toReal + ⟪(1 / α) • (x - y) + gradient h y, z - x⟫_ℝ +
        (1 / (2 * α)) * ‖z - x‖ ^ 2 := by
  have hmin := hprox.2.2 z
  rw [← EReal.coe_toReal hprox.2.1 hprox.1, ← EReal.coe_toReal hz (hg_prop.ne_bot z),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  set u := x - (y - α • gradient h y)
  have hu_eq : u = (x - y) + α • gradient h y := by simp only [u]; abel
  have hz_eq : z - (y - α • gradient h y) = u + (z - x) := by simp only [u]; abel
  rw [hz_eq, norm_add_sq_real] at hmin
  have hdiv : (‖u‖ ^ 2 + 2 * ⟪u, z - x⟫_ℝ + ‖z - x‖ ^ 2) / (2 * α) - ‖u‖ ^ 2 / (2 * α) =
      (1 / α) * ⟪u, z - x⟫_ℝ + (1 / (2 * α)) * ‖z - x‖ ^ 2 := by
    field_simp
    ring
  have hlin : (1 / α) * ⟪u, z - x⟫_ℝ = ⟪(1 / α) • (x - y) + gradient h y, z - x⟫_ℝ := by
    simp [hu_eq, inner_add_left, inner_smul_left, mul_add, hα.ne']
  linarith

private lemma proxGradMin_descent_step
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) {α : ℝ} (hα : 0 < α)
    {y x : EuclideanSpace ℝ (Fin n)} (hprox : IsProxGradMin g h α y x)
    (hy_top : TauCeti.erealCompositeObj h g y ≠ ⊤) :
    TauCeti.erealCompositeObj h g x ≠ ⊤ ∧
      (TauCeti.erealCompositeObj h g x).toReal ≤
        (TauCeti.erealCompositeObj h g y).toReal - ((1 / α - L) / 2) * ‖x - y‖ ^ 2 := by
  have hgy_top : g y ≠ ⊤ := (TauCeti.erealCompositeObj_eq_top_iff.not).1 hy_top
  have h3 := proxGradMin_three_point hass1.1 hα hprox hgy_top
  have hs := smooth_upper_bound_of_grad_lip hass1.2.2.1 y x
  have hfx_top : TauCeti.erealCompositeObj h g x ≠ ⊤ :=
    (TauCeti.erealCompositeObj_eq_top_iff.not).2 hprox.2.1
  have hfx_tr : (TauCeti.erealCompositeObj h g x).toReal = h x + (g x).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hprox.1 hprox.2.1, EReal.toReal_coe,
      TauCeti.compositeObj_def]
  have hfy_tr : (TauCeti.erealCompositeObj h g y).toReal = h y + (g y).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hass1.1.ne_bot y) hgy_top,
      EReal.toReal_coe, TauCeti.compositeObj_def]
  have hinner_rewrite : ⟪(1 / α) • (x - y) + gradient h y, y - x⟫_ℝ +
      (1 / (2 * α)) * ‖y - x‖ ^ 2 = -(1 / (2 * α)) * ‖x - y‖ ^ 2 - ⟪gradient h y, x - y⟫_ℝ := by
    have hyx : y - x = -(x - y) := (neg_sub x y).symm
    rw [hyx, norm_neg, inner_add_left, inner_smul_left, inner_neg_right, inner_neg_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]; field_simp; ring
  refine ⟨hfx_top, ?_⟩
  rw [hfx_tr, hfy_tr]
  linarith [show ((1 / α - L) / 2) * ‖x - y‖ ^ 2 =
    (1 / (2 * α)) * ‖x - y‖ ^ 2 - (L / 2) * ‖x - y‖ ^ 2 by ring]

private lemma acceptsCubicBacktracking_toReal
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_prop : TauCeti.IsProper g) {x y : EuclideanSpace ℝ (Fin n)} {η c : ℝ}
    (hc : 0 < c) (hx_top : TauCeti.erealCompositeObj h g x ≠ ⊤)
    (hacc : AcceptsCubicBacktracking (TauCeti.erealCompositeObj h g) x y η c) :
    TauCeti.erealCompositeObj h g y ≠ ⊤ ∧
      (TauCeti.erealCompositeObj h g y).toReal ≤
        (TauCeti.erealCompositeObj h g x).toReal - (η / 4) * ‖x - y‖ ^ 2 := by
  change TauCeti.erealCompositeObj h g y ≤ TauCeti.erealCompositeObj h g x -
    (((η / 4 : ℝ) * ‖y - x‖ ^ 2 + (c / 6 : ℝ) * ‖y - x‖ ^ 3 : ℝ) : EReal) at hacc
  have hx_bot := TauCeti.erealCompositeObj_ne_bot (f := h) hg_prop.ne_bot x
  have hy_bot := TauCeti.erealCompositeObj_ne_bot (f := h) hg_prop.ne_bot y
  have hy_lt_top : TauCeti.erealCompositeObj h g y < ⊤ := by
    refine hacc.trans_lt ?_
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub]; exact EReal.coe_lt_top _
  have hy_top : TauCeti.erealCompositeObj h g y ≠ ⊤ := hy_lt_top.ne
  rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, norm_sub_rev] at hacc
  have hc3 : 0 ≤ (c / 6) * ‖x - y‖ ^ 3 :=
    mul_nonneg (div_nonneg hc.le (by norm_num)) (pow_nonneg (norm_nonneg (x - y)) 3)
  exact ⟨hy_top, by linarith⟩

private lemma alternating_steps_descent
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) {α η : ℝ} (hα : 0 < α)
    {x y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : TauCeti.erealCompositeObj h g (x 0) ≠ ⊤)
    (hprox : ∀ k ≥ 1, IsProxGradMin g h α (y (k - 1)) (x k))
    (hsub_step : ∀ k : ℕ, TauCeti.erealCompositeObj h g (x k) ≠ ⊤ →
      TauCeti.erealCompositeObj h g (y k) ≠ ⊤ ∧
        (TauCeti.erealCompositeObj h g (y k)).toReal ≤
          (TauCeti.erealCompositeObj h g (x k)).toReal - (η / 4) * ‖x k - y k‖ ^ 2) :
    (∀ k : ℕ, TauCeti.erealCompositeObj h g (x k) ≠ ⊤ ∧
      TauCeti.erealCompositeObj h g (y k) ≠ ⊤ ∧
      (TauCeti.erealCompositeObj h g (y k)).toReal ≤
        (TauCeti.erealCompositeObj h g (x k)).toReal - (η / 4) * ‖x k - y k‖ ^ 2) ∧
    (∀ k ≥ 1, (TauCeti.erealCompositeObj h g (x k)).toReal ≤
      (TauCeti.erealCompositeObj h g (y (k - 1))).toReal -
        ((1 / α - L) / 2) * ‖x k - y (k - 1)‖ ^ 2) := by
  have hall : ∀ k : ℕ, TauCeti.erealCompositeObj h g (x k) ≠ ⊤ ∧
      TauCeti.erealCompositeObj h g (y k) ≠ ⊤ ∧
      (TauCeti.erealCompositeObj h g (y k)).toReal ≤
        (TauCeti.erealCompositeObj h g (x k)).toReal - (η / 4) * ‖x k - y k‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      obtain ⟨hy0, hdec0⟩ := hsub_step 0 hx0
      exact ⟨hx0, hy0, hdec0⟩
    | succ m ih =>
      obtain ⟨hx_succ, _⟩ := proxGradMin_descent_step hass1 hα
        (hprox (m + 1) (Nat.le_add_left 1 m)) ih.2.1
      obtain ⟨hy_succ, hdec_succ⟩ := hsub_step (m + 1) hx_succ
      exact ⟨hx_succ, hy_succ, hdec_succ⟩
  exact ⟨hall, fun k hk ↦
    (proxGradMin_descent_step hass1 hα (hprox k hk) (hall (k - 1)).2.1).2⟩

/-- **Theorem 2, Proximal-Gradient Descent and Subspace Step**:
for all `k : ℕ`, `F(y^k) ≤ F(x^k) - (η/4) ‖x^k - y^k‖²`, and for all `k ≥ 1`,
`F(x^k) ≤ F(y^{k-1}) - ((1/α - L)/2) ‖x^k - y^{k-1}‖²`. -/
theorem scnPg_proxGrad_descent
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (run : ScnPgRun g h)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) :
    (∀ k : ℕ, TauCeti.erealCompositeObj h g (run.x k) ≠ ⊤ ∧
      TauCeti.erealCompositeObj h g (run.y k) ≠ ⊤ ∧
      (TauCeti.erealCompositeObj h g (run.y k)).toReal ≤
        (TauCeti.erealCompositeObj h g (run.x k)).toReal -
          (run.η / 4) * ‖run.x k - run.y k‖ ^ 2) ∧
    (∀ k ≥ 1, (TauCeti.erealCompositeObj h g (run.x k)).toReal ≤
      (TauCeti.erealCompositeObj h g (run.y (k - 1))).toReal -
        ((1 / run.α - L) / 2) * ‖run.x k - run.y (k - 1)‖ ^ 2) := by
  refine alternating_steps_descent hass1 run.hα_pos hx0 run.hprox fun k hxk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [← run.hx₀]; simp [hxk]
  · have hs := run.hsub k (Nat.one_le_iff_ne_zero.2 hk0)
    dsimp only at hs
    by_cases hSne : (activeSubspace (run.x k) (run.ε k)).Nonempty
    · simp only [hSne, ↓reduceIte] at hs
      obtain ⟨_, _, _, hacc, _⟩ := hs.2.2.2
      exact acceptsCubicBacktracking_toReal hass1.1 run.hc_pos hxk hacc
    · simp only [hSne, ↓reduceIte] at hs
      rw [hs.1]; simp [hxk]

private lemma tendsto_shift_sub_one {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ f (k - 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hf ε hε
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hK m (by omega)

private lemma combine_alternating_descent
    {F : EuclideanSpace ℝ (Fin n) → EReal} {L α η : ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ k : ℕ, (F (y k)).toReal ≤ (F (x k)).toReal - (η / 4) * ‖x k - y k‖ ^ 2)
    (hpg : ∀ k ≥ 1, (F (x k)).toReal ≤
      (F (y (k - 1))).toReal - ((1 / α - L) / 2) * ‖x k - y (k - 1)‖ ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (F (x k)).toReal ≤
      (F (x (k - 1))).toReal -
        min ((1 / α - L) / 2) (η / 4) * ‖x k - y (k - 1)‖ ^ 2 -
        min ((1 / α - L) / 2) (η / 4) * ‖x (k - 1) - y (k - 1)‖ ^ 2 := by
  have hpg_k := hpg k hk
  have hsub_prev := hsub (k - 1)
  have hc1 : min ((1 / α - L) / 2) (η / 4) ≤ (1 / α - L) / 2 := min_le_left _ _
  have hc2 : min ((1 / α - L) / 2) (η / 4) ≤ η / 4 := min_le_right _ _
  nlinarith [sq_nonneg ‖x k - y (k - 1)‖, sq_nonneg ‖x (k - 1) - y (k - 1)‖]

/-- **Theorem 2, Sufficient Descent**:
with `CTilde := min ((1 / run.α - L) / 2) (run.η / 4) > 0`, for all `k ≥ 1`,
`F(x^k) ≤ F(x^{k-1}) - CTilde ‖x^k - y^{k-1}‖² - CTilde ‖x^{k-1} - y^{k-1}‖²`. -/
theorem scnPg_sufficient_descent
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (run : ScnPgRun g h)
    (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) :
    let CTilde := min ((1 / run.α - L) / 2) (run.η / 4)
    0 < CTilde ∧
      ∀ k ≥ 1, (TauCeti.erealCompositeObj h g (run.x k)).toReal ≤
        (TauCeti.erealCompositeObj h g (run.x (k - 1))).toReal -
          CTilde * ‖run.x k - run.y (k - 1)‖ ^ 2 -
          CTilde * ‖run.x (k - 1) - run.y (k - 1)‖ ^ 2 := by
  dsimp only
  have h1 : 0 < (1 / run.α - L) / 2 := by
    have hdiv : L < 1 / run.α := (lt_div_iff₀ run.hα_pos).2 (by linarith)
    linarith
  obtain ⟨hall, hpg⟩ := scnPg_proxGrad_descent hass1 run hx0
  exact ⟨lt_min h1 (div_pos run.hη_pos (by norm_num)),
    fun k hk ↦ combine_alternating_descent (fun m ↦ (hall m).2.2) hpg hk⟩

/-- **Theorem 2, Summability and Adjacent Convergence**:
the squared step norms are summable, adjacent differences converge to `0`, and `F(x^k)` converges
monotonically from above to a finite limit `FHat`. -/
theorem scnPg_tendsto_adjacent
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (run : ScnPgRun g h)
    (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) :
    Summable (fun k ↦ ‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖run.x k - run.x (k - 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖run.x k - run.y (k - 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖run.x (k - 1) - run.y (k - 1)‖) atTop (𝓝 0) ∧
      ∃ FHat : ℝ, Antitone (fun k ↦ (TauCeti.erealCompositeObj h g (run.x k)).toReal) ∧
        Tendsto (fun k ↦ (TauCeti.erealCompositeObj h g (run.x k)).toReal) atTop (𝓝 FHat) := by
  let F := TauCeti.erealCompositeObj h g
  let CTilde := min ((1 / run.α - L) / 2) (run.η / 4)
  obtain ⟨hCT_pos, hdesc⟩ := scnPg_sufficient_descent hass1 run hαL hx0
  obtain ⟨hall, _⟩ := scnPg_proxGrad_descent hass1 run hx0
  let u : ℕ → ℝ := fun k ↦ (F (run.x k)).toReal
  have hstep : ∀ k : ℕ,
      CTilde * (‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) ≤
        u k - u (k + 1) := by
    intro k
    have hk := hdesc (k + 1) (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hk
    dsimp only [CTilde, u]; linarith
  have hant : Antitone u := antitone_nat_of_succ_le fun k ↦ by
    have hnonneg : 0 ≤ CTilde * (‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) :=
      mul_nonneg hCT_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith [hstep k]
  obtain ⟨F_low, hF_low⟩ := hass1.2.2.2.2
  have hu_low : ∀ k : ℕ, F_low ≤ u k := by
    intro k
    have hbot : F (run.x k) ≠ ⊥ := TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _
    have htop : F (run.x k) ≠ ⊤ := (hall k).1
    have hle := hF_low (run.x k)
    change (F_low : EReal) ≤ F (run.x k) at hle
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
    exact hle
  have hsum_scaled : Summable
      (fun k ↦ CTilde * (‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2)) := by
    have htel_u : ∀ N : ℕ,
        (∑ i ∈ Finset.range N, CTilde * (‖run.x (i + 1) - run.y i‖ ^ 2 + ‖run.x i - run.y i‖ ^ 2)) ≤
          u 0 - u N := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ]; linarith [hstep m]
    exact summable_of_sum_range_le (c := u 0 - F_low)
      (fun k ↦ mul_nonneg hCT_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      fun N ↦ (htel_u N).trans (sub_le_sub_left (hu_low N) (u 0))
  have hsum : Summable (fun k ↦ ‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) := by
    refine (hsum_scaled.mul_left CTilde⁻¹).congr fun k ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hCT_pos.ne', one_mul]
  have htend_sum := hsum.tendsto_atTop_zero
  have htend_sq1 : Tendsto (fun k ↦ ‖run.x (k + 1) - run.y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sum
      (fun _ ↦ sq_nonneg _) (fun k ↦ le_add_of_nonneg_right (sq_nonneg _))
  have htend_sq2 : Tendsto (fun k ↦ ‖run.x k - run.y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sum
      (fun _ ↦ sq_nonneg _) (fun k ↦ le_add_of_nonneg_left (sq_nonneg _))
  have htend_adj1 : Tendsto (fun k ↦ ‖run.x k - run.y (k - 1)‖) atTop (𝓝 0) := by
    have h1 := tendsto_shift_sub_one (by
      simpa [Real.sqrt_sq (norm_nonneg _)] using htend_sq1.sqrt)
    rw [Metric.tendsto_atTop] at h1 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := h1 ε hε
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    simpa [hsub1] using hK k (by omega)
  have htend_adj2 : Tendsto (fun k ↦ ‖run.x (k - 1) - run.y (k - 1)‖) atTop (𝓝 0) :=
    tendsto_shift_sub_one (by simpa [Real.sqrt_sq (norm_nonneg _)] using htend_sq2.sqrt)
  have htend_xx : Tendsto (fun k ↦ ‖run.x k - run.x (k - 1)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_adj1.add htend_adj2) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have htri := norm_add_le (run.x k - run.y (k - 1)) (run.y (k - 1) - run.x (k - 1))
    rw [sub_add_sub_cancel, norm_sub_rev (run.y (k - 1))] at htri
    exact htri
  have hbdd : BddBelow (Set.range u) := ⟨F_low, by rintro _ ⟨k, rfl⟩; exact hu_low k⟩
  exact ⟨hsum, htend_xx, htend_adj1, htend_adj2, ⨅ k, u k, hant, tendsto_atTop_ciInf hant hbdd⟩

/-- **ASCN-PG Sufficient Descent**: Algorithm 2 satisfies the same one-step
monotone descent inequality as SCN-PG. -/
theorem ascnPg_sufficient_descent
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (run : AscnPgRun g h)
    (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) :
    let CTilde := min ((1 / run.α - L) / 2) (run.η / 4)
    0 < CTilde ∧
      ∀ k ≥ 1, (TauCeti.erealCompositeObj h g (run.x k)).toReal ≤
        (TauCeti.erealCompositeObj h g (run.x (k - 1))).toReal -
          CTilde * ‖run.x k - run.y (k - 1)‖ ^ 2 -
          CTilde * ‖run.x (k - 1) - run.y (k - 1)‖ ^ 2 := by
  dsimp only
  have h1 : 0 < (1 / run.α - L) / 2 := by
    have hdiv : L < 1 / run.α := (lt_div_iff₀ run.hα_pos).2 (by linarith)
    linarith
  obtain ⟨hall, hpg⟩ := alternating_steps_descent hass1 run.hα_pos hx0 run.hprox fun k hxk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [← run.hx₀]; simp [hxk]
    · have hs := run.hsub k (Nat.one_le_iff_ne_zero.2 hk0)
      dsimp only at hs
      by_cases hSne : (activeSubspace (run.x k) (run.ε k)).Nonempty
      · simp only [hSne, ↓reduceIte] at hs
        obtain ⟨_, _, _, hacc, _⟩ := hs.2.2.1
        exact acceptsCubicBacktracking_toReal hass1.1 run.hc_pos hxk hacc
      · simp only [hSne, ↓reduceIte] at hs
        rw [hs.1]; simp [hxk]
  exact ⟨lt_min h1 (div_pos run.hη_pos (by norm_num)),
    fun k hk ↦ combine_alternating_descent (fun m ↦ (hall m).2.2) hpg hk⟩

end SufficientDescent

/-! ### Lemmas 2 & 3 and Theorem 3: Subgradient Bound and Global KL Convergence -/

section GlobalConvergence

variable {n : ℕ}

private lemma mapClusterPt_atTop_iff_subseq {α : Type*} [PseudoMetricSpace α]
    {x : ℕ → α} {xBar : α} :
    MapClusterPt xBar atTop x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xBar) := by
  refine ⟨fun hcl ↦ ?_, fun ⟨φ, hφ, hlim⟩ ↦
    ClusterPt.mono hlim.mapClusterPt (Filter.map_mono hφ.tendsto_atTop)⟩
  have hex : ∀ m N : ℕ, ∃ k ≥ N, dist (x k) xBar < (1 : ℝ) / (m + 1) := by
    intro m N
    have hne : (Metric.ball xBar ((1 : ℝ) / (m + 1)) ∩ x '' Set.Ici N).Nonempty :=
      ((Metric.nhds_basis_ball (x := xBar)).inf (Filter.atTop_basis.map x)).neBot_iff.1 hcl
        (i := ((1 : ℝ) / (m + 1), N)) ⟨Nat.one_div_pos_of_nat, trivial⟩
    obtain ⟨_, hyB, k, hk, rfl⟩ := hne
    exact ⟨k, hk, hyB⟩
  choose φ₀ hφ₀_ge hφ₀_lt using hex
  let φ : ℕ → ℕ := Nat.rec (φ₀ 0 0) fun m prev ↦ φ₀ (m + 1) (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    have h1 : φ m + 1 ≤ φ₀ (m + 1) (φ m + 1) := hφ₀_ge (m + 1) (φ m + 1)
    change φ m < φ₀ (m + 1) (φ m + 1)
    omega
  refine ⟨φ, hφ_mono, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun m hm ↦ ?_⟩
  have hm_lt : dist (x (φ m)) xBar < (1 : ℝ) / (m + 1) := by
    cases m with
    | zero => exact hφ₀_lt 0 0
    | succ m => exact hφ₀_lt (m + 1) (φ m + 1)
  refine hm_lt.trans_le (le_trans ?_ hK.le)
  gcongr

private lemma tendsto_of_dist_zero {α : Type*} [PseudoMetricSpace α]
    {x y : ℕ → α} {z : α}
    (hxy : Tendsto (fun k ↦ dist (x k) (y k)) atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto x atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at hxy hy ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hxy (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 := hK₁ k ((le_max_left _ _).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
  linarith [dist_triangle (x k) (y k) z, hK₂ k ((le_max_right _ _).trans hk)]

/-- **Lemma 3**: for all `k ≥ 1`,
there exists `ξ ∈ ∂F(x^k)` with `‖ξ‖ ≤ (1/α + L) ‖x^k - y^{k-1}‖`, whence
`dist(0, ∂F(x^k)) ≤ (1/α + L) (‖x^k - y^{k-1}‖ + ‖x^{k-1} - y^{k-1}‖)`. -/
theorem scnPg_subgradient_bound
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (run : ScnPgRun g h)
    (_hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    (∃ ξ ∈ VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj h g) (run.x k),
      ‖ξ‖ ≤ (1 / run.α + L) * ‖run.x k - run.y (k - 1)‖) ∧
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj h g) (run.x k)) ≤
      (1 / run.α + L) * (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) := by
  let F := TauCeti.erealCompositeObj h g
  have hα := run.hα_pos
  have hprox := run.hprox k hk
  set v : EuclideanSpace ℝ (Fin n) :=
    -(1 / run.α) • (run.x k - run.y (k - 1)) - gradient h (run.y (k - 1))
  have hv_frechet : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v ∈
      VariationalAnalysis.frechetSubdiff g (run.x k) := by
    rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
    refine ⟨hprox.1, hprox.2.1, fun ε hε ↦ ⟨2 * run.α * ε, by positivity, fun z hz ↦ ?_⟩⟩
    by_cases hgz : g z = ⊤
    · rw [hgz]; exact le_top
    · have h3 := proxGradMin_three_point hass1.1 hα hprox hgz
      have hquad : (1 / (2 * run.α)) * ‖z - run.x k‖ ^ 2 ≤ ε * ‖z - run.x k‖ := by
        have h2 : ‖z - run.x k‖ ^ 2 ≤ (2 * run.α * ε) * ‖z - run.x k‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * run.α)]
        linarith
      have hlin : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) (z - run.x k) =
          -⟪(1 / run.α) • (run.x k - run.y (k - 1)) + gradient h (run.y (k - 1)),
            z - run.x k⟫_ℝ := by
        change ⟪v, z - run.x k⟫_ℝ = _
        simp only [v, sub_eq_add_neg, inner_add_left, inner_neg_left, neg_smul]
        ring
      rw [← EReal.coe_toReal hgz (hass1.1.ne_bot z), EReal.coe_le_coe_iff]
      linarith
  have hv_lim := VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff g (run.x k) hv_frechet
  set ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (v + gradient h (run.x k))
  have hfderiv_h : fderiv ℝ h (run.x k) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient h (run.x k)) := by
    rw [gradient]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply _).symm
  have hξ_sub : ξ - fderiv ℝ h (run.x k) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v := by
    rw [hfderiv_h, ← map_sub, add_sub_cancel_right]
  have hF_eq : F = fun z ↦ g z + (h z : EReal) := by
    ext z; exact add_comm (h z : EReal) (g z)
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff F (run.x k) := by
    rw [hF_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (hass1.2.2.1.2.1.contDiffAt.of_le (by norm_num)), hξ_sub]
    exact hv_lim
  have hξ_norm : ‖ξ‖ ≤ (1 / run.α + L) * ‖run.x k - run.y (k - 1)‖ := by
    rw [LinearIsometryEquiv.norm_map]
    have hv_add : v + gradient h (run.x k) =
        -(1 / run.α) • (run.x k - run.y (k - 1)) +
          (gradient h (run.x k) - gradient h (run.y (k - 1))) := by
      dsimp only [v]; abel
    rw [hv_add]
    calc ‖-(1 / run.α) • (run.x k - run.y (k - 1)) +
            (gradient h (run.x k) - gradient h (run.y (k - 1)))‖
        ≤ ‖-(1 / run.α) • (run.x k - run.y (k - 1))‖ +
            ‖gradient h (run.x k) - gradient h (run.y (k - 1))‖ := norm_add_le _ _
      _ ≤ (1 / run.α) * ‖run.x k - run.y (k - 1)‖ +
            L * ‖run.x k - run.y (k - 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.2 hα)]
          gcongr
          exact hass1.2.2.1.2.2 _ _
      _ = (1 / run.α + L) * ‖run.x k - run.y (k - 1)‖ := by ring
  refine ⟨⟨ξ, hξ_mem, hξ_norm⟩, ?_⟩
  have hdist_le : Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff F (run.x k)) ≤ ‖ξ‖ := by
    have h0 := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) hξ_mem
    rwa [dist_zero_left] at h0
  have hcoeff_nonneg : 0 ≤ 1 / run.α + L :=
    add_nonneg (one_div_nonneg.2 hα.le) hass1.2.2.1.1
  exact hdist_le.trans (hξ_norm.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (norm_nonneg _)) hcoeff_nonneg))

/-- **Lemma 2**: under Assumptions 1 and 2, the iterate sequences `{x^k}`
and `{y^k}` are bounded, share the same nonempty compact cluster set `Ω`, `F` takes the
constant finite value `FHat` on `Ω`, and every `xBar ∈ Ω` satisfies `0 ∈ ∂F(xBar)`. -/
theorem scnPg_cluster_points_critical
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) :
    Bornology.IsBounded (Set.range run.x) ∧
      Bornology.IsBounded (Set.range run.y) ∧
      {xBar | MapClusterPt xBar atTop run.y} = {xBar | MapClusterPt xBar atTop run.x} ∧
      IsCompact {xBar | MapClusterPt xBar atTop run.x} ∧
      {xBar | MapClusterPt xBar atTop run.x}.Nonempty ∧
      ∃ FHat : ℝ,
        Tendsto (fun k ↦ (TauCeti.erealCompositeObj h g (run.x k)).toReal) atTop (𝓝 FHat) ∧
        ∀ xBar ∈ {xBar | MapClusterPt xBar atTop run.x},
          TauCeti.erealCompositeObj h g xBar = (FHat : EReal) ∧
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj h g) xBar := by
  let F := TauCeti.erealCompositeObj h g
  obtain ⟨hall, _⟩ := scnPg_proxGrad_descent hass1 run hx0
  obtain ⟨_, _, htend_adj1, htend_adj2, FHat, hant, htend_F⟩ :=
    scnPg_tendsto_adjacent hass1 run hαL hx0
  have hx_le0 : ∀ k : ℕ, F (run.x k) ≤ ((F (run.x 0)).toReal : EReal) := by
    intro k
    have hbot : F (run.x k) ≠ ⊥ := TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _
    have htop : F (run.x k) ≠ ⊤ := (hall k).1
    change F (run.x k) ≤ _
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    exact hant (Nat.zero_le k)
  obtain ⟨R, hR_pos, hcoerc⟩ := hass2 ((F (run.x 0)).toReal + 1)
  have hx_ball : ∀ k : ℕ, run.x k ∈ Metric.closedBall 0 R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hcontr := (hcoerc (run.x k) hlt.le).trans (hx_le0 k)
    rw [EReal.coe_le_coe_iff] at hcontr
    linarith
  have hbdd_x : Bornology.IsBounded (Set.range run.x) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).subset
      (Set.range_subset_iff.2 hx_ball)
  have hxy_tend : Tendsto (fun k ↦ ‖run.y k - run.x k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at htend_adj2 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := htend_adj2 ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    simpa [norm_sub_rev] using hK (k + 1) (by omega)
  have hbdd_y : Bornology.IsBounded (Set.range run.y) := by
    obtain ⟨M, hM⟩ := hbdd_x.subset_closedBall 0
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hxy_tend 1 zero_lt_one
    have hneK : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩
    let Ry : ℝ := max (M + 1) ((Finset.range (K + 1)).sup' hneK fun k ↦ ‖run.y k‖)
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := Ry)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hk : K ≤ k
    · have h1 : ‖run.y k - run.x k‖ < 1 := by
        have h0 := hK k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
      have h2 : ‖run.x k‖ ≤ M := by
        simpa [dist_zero_right] using hM (Set.mem_range_self k)
      have htri := norm_add_le (run.y k - run.x k) (run.x k)
      rw [sub_add_cancel] at htri
      linarith [le_max_left (M + 1) ((Finset.range (K + 1)).sup' hneK fun j ↦ ‖run.y j‖)]
    · push Not at hk
      exact (Finset.le_sup' (f := fun j ↦ ‖run.y j‖)
        (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  have hclust_eq : {xBar | MapClusterPt xBar atTop run.y} =
      {xBar | MapClusterPt xBar atTop run.x} := by
    ext xBar
    dsimp only [Set.mem_ofPred_eq]
    rw [mapClusterPt_atTop_iff_subseq, mapClusterPt_atTop_iff_subseq]
    have hxy_dist : Tendsto (fun k ↦ dist (run.x k) (run.y k)) atTop (𝓝 0) :=
      hxy_tend.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]
    have hyx_dist : Tendsto (fun k ↦ dist (run.y k) (run.x k)) atTop (𝓝 0) :=
      hxy_tend.congr fun k ↦ (dist_eq_norm _ _).symm
    exact ⟨fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, tendsto_of_dist_zero (hxy_dist.comp hφ.tendsto_atTop) hlim⟩,
      fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, tendsto_of_dist_zero (hyx_dist.comp hφ.tendsto_atTop) hlim⟩⟩
  set Ω := {xBar | MapClusterPt xBar atTop run.x}
  have hΩ_sub : Ω ⊆ Metric.closedBall 0 R := by
    intro xBar hxBar
    obtain ⟨φ, _, hlim⟩ := mapClusterPt_atTop_iff_subseq.1 hxBar
    exact Metric.isClosed_closedBall.mem_of_tendsto hlim
      (Eventually.of_forall fun j ↦ hx_ball (φ j))
  have hΩ_closed : IsClosed Ω := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro xBar hxBar
    change ¬ ClusterPt xBar (Filter.map run.x atTop) at hxBar
    rw [clusterPt_iff_nonempty] at hxBar; push Not at hxBar
    obtain ⟨U, hU, V, hV, hdisj⟩ := hxBar
    obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨r / 2, half_pos hr, fun z hz ↦ ?_⟩
    change ¬ ClusterPt z (Filter.map run.x atTop)
    rw [clusterPt_iff_nonempty]; push Not
    refine ⟨Metric.ball z (r / 2), Metric.ball_mem_nhds z (half_pos hr), V, hV, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem] at hdisj ⊢
    intro y ⟨hyB, hyV⟩
    refine hdisj y ⟨hball_U ?_, hyV⟩
    rw [Metric.mem_ball] at hz hyB ⊢; linarith [dist_triangle y z xBar]
  have hΩ_comp : IsCompact Ω := (isCompact_closedBall 0 R).of_isClosed_subset hΩ_closed hΩ_sub
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨xBar, _, φ, hφ, hlim⟩ := (isCompact_closedBall 0 R).tendsto_subseq hx_ball
    exact ⟨xBar, mapClusterPt_atTop_iff_subseq.2 ⟨φ, hφ, hlim⟩⟩
  have hlsc_F : LowerSemicontinuous F := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    induction y using EReal.rec with
    | bot =>
      convert isOpen_univ using 1; ext z
      simp only [F, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true, bot_lt_iff_ne_bot]
      exact TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot z
    | coe r =>
      rw [isOpen_iff_mem_nhds]
      intro z₀ hz₀
      change ((r : EReal) < (h z₀ : EReal) + g z₀) at hz₀
      have ha_lt : ((r - h z₀ : ℝ) : EReal) < g z₀ := by
        by_cases hgz : g z₀ = ⊤
        · rw [hgz]; exact EReal.coe_lt_top _
        · rw [← EReal.coe_toReal hgz (hass1.1.ne_bot z₀), ← EReal.coe_add,
            EReal.coe_lt_coe_iff] at hz₀
          rw [← EReal.coe_toReal hgz (hass1.1.ne_bot z₀), EReal.coe_lt_coe_iff]; linarith
      obtain ⟨u, hau, hug⟩ := exists_between ha_lt
      have hu_bot : u ≠ ⊥ := ne_bot_of_gt hau
      have hu_top : u ≠ ⊤ := ne_top_of_lt hug
      rw [← EReal.coe_toReal hu_top hu_bot, EReal.coe_lt_coe_iff] at hau
      rw [← EReal.coe_toReal hu_top hu_bot] at hug
      have hopen : IsOpen ({z | r - u.toReal < h z} ∩ {z | (u.toReal : EReal) < g z}) :=
        (isOpen_lt continuous_const hass1.2.2.1.2.1.continuous).inter
          (hass1.2.1.isOpen_preimage u.toReal)
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨show r - u.toReal < h z₀ by linarith, hug⟩)
        fun z hz ↦ ?_
      change ((r : EReal) < (h z : EReal) + g z)
      have hz1 : r - u.toReal < h z := hz.1
      have hlt1 : (r : EReal) < (h z : EReal) + (u.toReal : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
      exact hlt1.trans_le (add_le_add_right hz.2.le _)
    | top => convert isOpen_empty using 1; ext z; simp
  have hcont_grad := continuous_gradient_of_contDiff hass1.2.2.1.2.1
  refine ⟨hbdd_x, hbdd_y, hclust_eq, hΩ_comp, hΩ_ne, FHat, htend_F, fun xBar hxBar ↦ ?_⟩
  obtain ⟨φ, hφ, hlim_x⟩ := mapClusterPt_atTop_iff_subseq.1 hxBar
  let k : ℕ → ℕ := fun j ↦ φ (j + 1)
  have hk_ge1 : ∀ j : ℕ, 1 ≤ k j := fun j ↦ le_trans (Nat.le_add_left 1 j) (hφ.id_le (j + 1))
  have hk_atTop : Tendsto k atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hk_tend : Tendsto (fun j ↦ run.x (k j)) atTop (𝓝 xBar) :=
    hlim_x.comp (tendsto_add_atTop_nat 1)
  have hky_tend : Tendsto (fun j ↦ run.y (k j - 1)) atTop (𝓝 xBar) := by
    have hadj_dist : Tendsto (fun m ↦ dist (run.y (m - 1)) (run.x m)) atTop (𝓝 0) :=
      htend_adj1.congr fun m ↦ by rw [dist_eq_norm, norm_sub_rev]
    exact tendsto_of_dist_zero (hadj_dist.comp hk_atTop) hk_tend
  have hFx_le_FHat : F xBar ≤ (FHat : EReal) := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    have hev := hk_tend.eventually ((hlsc_F.isOpen_preimage y).mem_nhds hy)
    have hFk_tend : Tendsto (fun j ↦ F (run.x (k j))) atTop (𝓝 (FHat : EReal)) :=
      ((EReal.continuous_coe_iff.2 continuous_id).tendsto FHat |>.comp
        (htend_F.comp hk_atTop)).congr fun j ↦
          EReal.coe_toReal (hall (k j)).1 (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _)
    exact ge_of_tendsto hFk_tend (hev.mono fun j (hj : y < F (run.x (k j))) ↦ hj.le)
  have hFx_bot : F xBar ≠ ⊥ := TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot xBar
  have hFx_top : F xBar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top FHat) hFx_le_FHat
  have hgx_top : g xBar ≠ ⊤ := (TauCeti.erealCompositeObj_eq_top_iff.not).1 hFx_top
  have hgx_bot : g xBar ≠ ⊥ := hass1.1.ne_bot xBar
  have hFHat_le_Fx : (FHat : EReal) ≤ F xBar := by
    rw [← EReal.coe_toReal hFx_top hFx_bot, EReal.coe_le_coe_iff]
    let lhs : ℕ → ℝ := fun j ↦ (F (run.x (k j))).toReal +
      ‖run.x (k j) - run.y (k j - 1) + run.α • gradient h (run.y (k j - 1))‖ ^ 2 / (2 * run.α)
    let rhs : ℕ → ℝ := fun j ↦ (F xBar).toReal + ⟪gradient h xBar, run.x (k j) - xBar⟫_ℝ +
      (L / 2) * ‖run.x (k j) - xBar‖ ^ 2 +
      ‖xBar - run.y (k j - 1) + run.α • gradient h (run.y (k j - 1))‖ ^ 2 / (2 * run.α)
    have hle_j : ∀ j : ℕ, lhs j ≤ rhs j := by
      intro j
      have hmin := (run.hprox (k j) (hk_ge1 j)).2.2 xBar
      have hgxk_top : g (run.x (k j)) ≠ ⊤ := (run.hprox (k j) (hk_ge1 j)).2.1
      have hgxk_bot : g (run.x (k j)) ≠ ⊥ := (run.hprox (k j) (hk_ge1 j)).1
      rw [← EReal.coe_toReal hgxk_top hgxk_bot, ← EReal.coe_toReal hgx_top hgx_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      have hFxk_tr : (F (run.x (k j))).toReal = h (run.x (k j)) + (g (run.x (k j))).toReal := by
        change (TauCeti.erealCompositeObj h g (run.x (k j))).toReal = _
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hgxk_bot hgxk_top,
          EReal.toReal_coe, TauCeti.compositeObj_def]
      have hFx_tr : (F xBar).toReal = h xBar + (g xBar).toReal := by
        change (TauCeti.erealCompositeObj h g xBar).toReal = _
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hgx_bot hgx_top,
          EReal.toReal_coe, TauCeti.compositeObj_def]
      have hh_le := smooth_upper_bound_of_grad_lip hass1.2.2.1 xBar (run.x (k j))
      have heq1 : run.x (k j) - (run.y (k j - 1) - run.α • gradient h (run.y (k j - 1))) =
          run.x (k j) - run.y (k j - 1) + run.α • gradient h (run.y (k j - 1)) := by abel
      have heq2 : xBar - (run.y (k j - 1) - run.α • gradient h (run.y (k j - 1))) =
          xBar - run.y (k j - 1) + run.α • gradient h (run.y (k j - 1)) := by abel
      rw [heq1, heq2] at hmin
      dsimp only [lhs, rhs]; rw [hFxk_tr, hFx_tr]; linarith only [hmin, hh_le]
    have hrhs_tend : Tendsto rhs atTop
        (𝓝 ((F xBar).toReal + ⟪gradient h xBar, xBar - xBar⟫_ℝ +
          (L / 2) * ‖xBar - xBar‖ ^ 2 +
          ‖xBar - xBar + run.α • gradient h xBar‖ ^ 2 / (2 * run.α))) :=
      ((tendsto_const_nhds.add
        (tendsto_const_nhds.inner (hk_tend.sub tendsto_const_nhds))).add
        (((hk_tend.sub tendsto_const_nhds).norm.pow 2).const_mul (L / 2))).add
        ((((tendsto_const_nhds.sub hky_tend).add
          ((hcont_grad.tendsto xBar |>.comp hky_tend).const_smul run.α)).norm.pow 2).div_const _)
    have hlhs_tend : Tendsto lhs atTop
        (𝓝 (FHat + ‖xBar - xBar + run.α • gradient h xBar‖ ^ 2 / (2 * run.α))) :=
      (htend_F.comp hk_atTop).add ((((hk_tend.sub hky_tend).add
        ((hcont_grad.tendsto xBar |>.comp hky_tend).const_smul run.α)).norm.pow 2).div_const _)
    have hlim_le := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hle_j)
    simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at hlim_le
    linarith only [hlim_le]
  have hFx_eq : F xBar = (FHat : EReal) := le_antisymm hFx_le_FHat hFHat_le_Fx
  choose ξ hξ_mem hξ_norm using fun j ↦ (scnPg_subgradient_bound hass1 run hx0 (hk_ge1 j)).1
  have hξ_tend : Tendsto ξ atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (htend_adj1.comp hk_atTop).const_mul (1 / run.α + L))
      (fun _ ↦ norm_nonneg _) hξ_norm
  have hval_tend : Tendsto (fun j ↦ (F (run.x (k j))).toReal) atTop (𝓝 (F xBar).toReal) := by
    rw [hFx_eq, EReal.toReal_coe]; exact htend_F.comp hk_atTop
  exact ⟨hFx_eq, VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    hFx_bot hFx_top hξ_mem hk_tend hval_tend hξ_tend⟩

private lemma tendsto_infDist_clusterSet_zero
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx_ball : ∀ k : ℕ, x k ∈ Metric.closedBall 0 R) :
    Tendsto (fun k ↦ Metric.infDist (x k) {xBar | MapClusterPt xBar atTop x}) atTop (𝓝 0) := by
  set Ω := {xBar | MapClusterPt xBar atTop x}
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ Metric.infDist (x k) Ω := by
    intro N; obtain ⟨k, hkN, hkε⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hkε; exact ⟨k, hkN, hkε⟩
  choose φ₀ hφ₀_ge hφ₀_ε using hex
  let ψ : ℕ → ℕ := Nat.rec (φ₀ 0) fun _ prev ↦ φ₀ (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
    have h1 : ψ m + 1 ≤ φ₀ (ψ m + 1) := hφ₀_ge (ψ m + 1); change ψ m < φ₀ (ψ m + 1); omega
  have hψ_ε : ∀ m : ℕ, ε ≤ Metric.infDist (x (ψ m)) Ω := fun m ↦
    match m with | 0 => hφ₀_ε 0 | m + 1 => hφ₀_ε (ψ m + 1)
  obtain ⟨xBar, _, θ, hθ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq fun m ↦ hx_ball (ψ m)
  have hxBar_mem : xBar ∈ Ω := mapClusterPt_atTop_iff_subseq.2 ⟨ψ ∘ θ, hψ_mono.comp hθ, hlim⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hM' : dist (x (ψ (θ M))) xBar < ε / 2 := hM M le_rfl
  linarith [hψ_ε (θ M), Metric.infDist_le_dist_of_mem (x := x (ψ (θ M))) hxBar_mem]

/-- **Theorem 3**: under Assumptions 1 and 2 and the KL
property on `dom(∂F)`, the sequence `{x^k}` has finite length, and `{x^k}` and `{y^k}` both
converge to the same critical point `xBar` satisfying `0 ∈ ∂F(xBar)`. -/
theorem scnPg_global_convergence
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (hkl : IsPaperKLFun (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) :
    Summable (fun k ↦ ‖run.x (k + 1) - run.y k‖ + ‖run.x k - run.y k‖) ∧
      Summable (fun k ↦ ‖run.x (k + 1) - run.x k‖) ∧
      ∃ xBar : EuclideanSpace ℝ (Fin n),
        Tendsto run.x atTop (𝓝 xBar) ∧ Tendsto run.y atTop (𝓝 xBar) ∧
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj h g) xBar := by
  let F := TauCeti.erealCompositeObj h g
  let CTilde := min ((1 / run.α - L) / 2) (run.η / 4)
  obtain ⟨hCT_pos, hdesc⟩ := scnPg_sufficient_descent hass1 run hαL hx0
  obtain ⟨hbdd_x, _, _, hΩ_comp, hΩ_ne, FHat, htend_F, hΩ_crit⟩ :=
    scnPg_cluster_points_critical hass1 hass2 run hαL hx0
  obtain ⟨_, _, _, _, FHat', hant, htend_F'⟩ := scnPg_tendsto_adjacent hass1 run hαL hx0
  have hFHat_eq : FHat' = FHat := tendsto_nhds_unique htend_F' htend_F
  subst hFHat_eq
  let u : ℕ → ℝ := fun k ↦ (F (run.x k)).toReal
  let r : ℕ → ℝ := fun k ↦ u k - FHat'
  have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := fun k ↦ sub_nonneg.2 (hant.le_of_tendsto htend_F k)
  have hr_ant : Antitone r := fun i j hij ↦ sub_le_sub_right (hant hij) FHat'
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    simpa [r, sub_self] using htend_F.sub (tendsto_const_nhds (x := FHat'))
  let a : ℕ → ℝ := fun k ↦ ‖run.x (k + 1) - run.y k‖ + ‖run.x k - run.y k‖
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum_a : Summable a := by
    by_cases hfin_term : ∃ k₀ : ℕ, r k₀ = 0
    · obtain ⟨k₀, hk₀⟩ := hfin_term
      refine summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      have hrk : r k = 0 := le_antisymm (hk₀ ▸ hr_ant hk) (hr_nonneg k)
      have hrk1 : r (k + 1) = 0 := le_antisymm (hk₀ ▸ hr_ant (by omega)) (hr_nonneg (k + 1))
      have hstep := hdesc (k + 1) (Nat.le_add_left 1 k)
      rw [Nat.add_sub_cancel] at hstep
      have hdiff0 : u k - u (k + 1) = 0 := by dsimp only [r] at hrk hrk1; linarith
      have hsq0 : ‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2 ≤ 0 := by nlinarith
      have h1 : ‖run.x (k + 1) - run.y k‖ = 0 := by
        nlinarith [sq_nonneg ‖run.x (k + 1) - run.y k‖, sq_nonneg ‖run.x k - run.y k‖,
          norm_nonneg (run.x (k + 1) - run.y k)]
      have h2 : ‖run.x k - run.y k‖ = 0 := by
        nlinarith [sq_nonneg ‖run.x (k + 1) - run.y k‖, sq_nonneg ‖run.x k - run.y k‖,
          norm_nonneg (run.x k - run.y k)]
      dsimp only [a]; linarith
    · push Not at hfin_term
      have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_of_le_of_ne (hr_nonneg k) (Ne.symm (hfin_term k))
      have hkl_Ω : ∀ xBar ∈ {xBar | MapClusterPt xBar atTop run.x},
          VariationalAnalysis.HasLocalSubdiffKLAt F xBar := fun xBar hxBar ↦
        (hasPaperKLAt_iff_hasLocalSubdiffKLAt ⟨0, (hΩ_crit xBar hxBar).2⟩).1
          (hkl xBar ⟨0, (hΩ_crit xBar hxBar).2⟩)
      obtain ⟨ε, hε, η, ψ, hsat⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
        hΩ_comp hΩ_ne (fun xBar hxBar ↦ (hΩ_crit xBar hxBar).1) hkl_Ω
      obtain ⟨R, hR⟩ := hbdd_x.subset_closedBall 0
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1
        (tendsto_infDist_clusterSet_zero fun k ↦ hR (Set.mem_range_self k)) ε hε
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hr_tend η hsat.1.eta_pos
      let K₀ : ℕ := max 1 (max K₁ K₂)
      let MHat : ℝ := (1 / run.α + L) / CTilde
      have hcoeff_nonneg : 0 ≤ 1 / run.α + L :=
        add_nonneg (one_div_nonneg.2 run.hα_pos.le) hass1.2.2.1.1
      have hMHat_nonneg : 0 ≤ MHat := div_nonneg hcoeff_nonneg hCT_pos.le
      have hrec : ∀ k ≥ K₀, 2 * a k ≤ 4 * MHat * (ψ (r k) - ψ (r (k + 1))) + a (k - 1) := by
        intro k hk
        have hinf_k : Metric.infDist (run.x k) {xBar | MapClusterPt xBar atTop run.x} < ε := by
          have h0 := hK₁ k ((le_max_left K₁ K₂).trans ((le_max_right 1 _).trans hk))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h0
        have hrk_lt : r k < η := by
          have h0 := hK₂ k ((le_max_right K₁ K₂).trans ((le_max_right 1 _).trans hk))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nonneg k)] at h0
        obtain ⟨⟨ξ, hξ_mem, hξ_norm⟩, _⟩ :=
          scnPg_subgradient_bound hass1 run hx0 ((le_max_left 1 _).trans hk)
        have hkl_ineq : 1 ≤ deriv ψ (r k) * ‖ξ‖ :=
          hsat.2 (run.x k) hinf_k (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _)
            ((scnPg_proxGrad_descent hass1 run hx0).1 k).1
            ⟨sub_pos.1 (hr_pos k), by dsimp only [r] at hrk_lt; linarith⟩ ξ hξ_mem
        have hdψ_pos : 0 < deriv ψ (r k) := hsat.1.deriv_pos ⟨hr_pos k, hrk_lt⟩
        have hnorm_le : ‖ξ‖ ≤ (1 / run.α + L) * a (k - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          exact hξ_norm.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (norm_nonneg _)) hcoeff_nonneg)
        have h1_le : 1 ≤ deriv ψ (r k) * ((1 / run.α + L) * a (k - 1)) :=
          hkl_ineq.trans (mul_le_mul_of_nonneg_left hnorm_le hdψ_pos.le)
        have hconc : deriv ψ (r k) * (r k - r (k + 1)) ≤ ψ (r k) - ψ (r (k + 1)) :=
          hsat.1.mul_sub_le_sub (hr_nonneg (k + 1)) (hr_ant (Nat.le_succ k)) hrk_lt (hr_pos k)
        have hdesc_k : CTilde * (‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) ≤
            r k - r (k + 1) := by
          have hk' := hdesc (k + 1) (Nat.le_add_left 1 k)
          rw [Nat.add_sub_cancel] at hk'; dsimp only [CTilde, r, u]; linarith
        have hamgm : a k ^ 2 ≤ 2 * (‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) := by
          dsimp only [a]; nlinarith [sq_nonneg (‖run.x (k + 1) - run.y k‖ - ‖run.x k - run.y k‖)]
        have hsq_bound : a k ^ 2 ≤ (2 * MHat * (ψ (r k) - ψ (r (k + 1)))) * a (k - 1) := by
          have hstep1 : CTilde * a k ^ 2 ≤ 2 * (r k - r (k + 1)) := by nlinarith
          have hr_diff_nonneg : 0 ≤ 2 * (r k - r (k + 1)) :=
            mul_nonneg (by norm_num) (sub_nonneg.2 (hr_ant (Nat.le_succ k)))
          have hstep2 : CTilde * a k ^ 2 ≤
              (2 * ((1 / run.α + L) * a (k - 1))) * (deriv ψ (r k) * (r k - r (k + 1))) := by
            have hmul := mul_le_mul_of_nonneg_right h1_le hr_diff_nonneg
            linarith [show deriv ψ (r k) * ((1 / run.α + L) * a (k - 1)) *
              (2 * (r k - r (k + 1))) =
              2 * ((1 / run.α + L) * a (k - 1)) * (deriv ψ (r k) * (r k - r (k + 1))) by ring]
          have hstep3 : CTilde * a k ^ 2 ≤
              2 * ((1 / run.α + L) * a (k - 1)) * (ψ (r k) - ψ (r (k + 1))) :=
            hstep2.trans (mul_le_mul_of_nonneg_left hconc
              (mul_nonneg (by norm_num) (mul_nonneg hcoeff_nonneg (ha_nonneg (k - 1)))))
          rw [← le_div_iff₀' hCT_pos] at hstep3
          convert hstep3 using 1; dsimp only [MHat]; ring
        set B := 2 * MHat * (ψ (r k) - ψ (r (k + 1)))
        have hB_nonneg : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hMHat_nonneg) (sub_nonneg.2
          (hsat.1.strictMonoOn.monotoneOn ⟨hr_nonneg (k + 1), (hr_ant (Nat.le_succ k)).trans_lt
            hrk_lt⟩ ⟨hr_nonneg k, hrk_lt⟩ (hr_ant (Nat.le_succ k))))
        nlinarith [sq_nonneg (2 * B - a (k - 1)), ha_nonneg k, ha_nonneg (k - 1)]
      have hψ_nonneg : ∀ m ≥ K₀, 0 ≤ ψ (r m) := fun m hm ↦ hsat.1.nonneg ⟨hr_nonneg m, by
        have h0 := hK₂ m ((le_max_right K₁ K₂).trans ((le_max_right 1 _).trans hm))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nonneg m)] at h0⟩
      have hsum_shifted : Summable (fun i : ℕ ↦ a (K₀ + i)) := by
        refine summable_of_sum_range_le (c := 4 * MHat * ψ (r K₀) + a (K₀ - 1))
          (fun i ↦ ha_nonneg (K₀ + i)) fun N ↦ ?_
        have htel : ∀ M : ℕ, (∑ i ∈ Finset.range M, a (K₀ + i)) + a (K₀ + M - 1) ≤
            4 * MHat * (ψ (r K₀) - ψ (r (K₀ + M))) + a (K₀ - 1) := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ (fun i ↦ a (K₀ + i)) m]
            have hstep := hrec (K₀ + m) (Nat.le_add_right K₀ m)
            rw [Nat.add_assoc] at hstep
            have hidx2 : K₀ + (m + 1) - 1 = K₀ + m := by omega
            rw [hidx2]
            linarith only [ih, hstep, show 4 * MHat * (ψ (r K₀) - ψ (r (K₀ + m))) +
              4 * MHat * (ψ (r (K₀ + m)) - ψ (r (K₀ + (m + 1)))) =
              4 * MHat * (ψ (r K₀) - ψ (r (K₀ + (m + 1)))) by ring]
        nlinarith [htel N, hψ_nonneg (K₀ + N) (Nat.le_add_right K₀ N), ha_nonneg (K₀ + N - 1)]
      exact (summable_nat_add_iff K₀).1 (by simpa [Nat.add_comm] using hsum_shifted)
  have hsum_xx : Summable (fun k ↦ ‖run.x (k + 1) - run.x k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa [sub_add_sub_cancel, norm_sub_rev (run.y k)] using
        norm_add_le (run.x (k + 1) - run.y k) (run.y k - run.x k)) hsum_a
  have hdist_sum : Summable (fun k ↦ dist (run.x k) (run.x (k + 1))) :=
    hsum_xx.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨xBar, hxBar_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_sum)
  have hxy_tend : Tendsto (fun k ↦ dist (run.y k) (run.x k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_a.tendsto_atTop_zero
      (fun _ ↦ dist_nonneg) fun k ↦ by
        rw [dist_eq_norm, norm_sub_rev]; exact le_add_of_nonneg_left (norm_nonneg _)
  exact ⟨hsum_a, hsum_xx, xBar, hxBar_lim, tendsto_of_dist_zero hxy_tend hxBar_lim,
    (hΩ_crit xBar hxBar_lim.mapClusterPt).2⟩

end GlobalConvergence

end Papers.arxiv_2606_24600
