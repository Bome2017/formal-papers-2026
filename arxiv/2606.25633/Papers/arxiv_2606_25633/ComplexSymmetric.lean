module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Complex symmetric
   generalized product type operators on weighted Bergman spaces", arXiv:2606.25633,
   https://arxiv.org/abs/2606.25633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25633.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex Symmetric Weighted Composition-Differentiation Operators (`arXiv:2606.25633`)

Formalization under standard Lean axioms of Section 2, Theorem 1 of Aakriti Sharma,
"Complex symmetric generalized product type operators on weighted Bergman spaces"
(`arXiv:2606.25633`), together with Erratum 2 counterexamples and a joint non-vacuity witness.

## Main declarations

* `theorem1_complexSymmetric_iff`: repaired Theorem 1 characterization of
  $J W_{u_\alpha, \vartheta_\alpha}$-complex symmetric operators $W_{u,\vartheta}^n$ on
  $A_\beta^2(\mathbb{D})$ ($u \not\equiv 0$, $\kappa \alpha = \overline{\alpha}$, and the
  $1 / n!$ Taylor factor).
* `erratum2_zeroWeight_counterexample`: Erratum 2a counterexample showing $u \not\equiv 0$ is
  necessary.
* `erratum2_missingFactorial_counterexample`: Erratum 2b counterexample showing $1 / n!$ is
  necessary for $n \ge 2$.
* `theorem1_nonvacuity_witness`: non-vacuity witness on $A_{1/2}^2(\mathbb{D})$ with $n = 1$.

## Source correspondence

* Section 2, Theorem 1: `theorem1_complexSymmetric_iff`,
  `theorem1_nonvacuity_witness`, `erratum2_zeroWeight_counterexample`,
  `erratum2_missingFactorial_counterexample`.

## Formalization Notes

* **Erratum 2 (Section 2, Theorem 1)**: omits $u \not\equiv 0$ on $\mathbb{D}$, omits $1 / n!$ in
  $g(\overline{\alpha}) = u^{(n)}(\overline{\alpha}) / n!$, and omits $\kappa \alpha =
  \overline{\alpha}$ from Section 1.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real

namespace Papers.arxiv_2606_25633

open Complex.DiskWeightedBergmanSpace

/-! ### Section 2, Theorem 1 and Erratum 2 -/

section Theorem1

private lemma cpow_neg_inv {w s : ℂ} : (w ^ (-s))⁻¹ = w ^ s := by
  rw [Complex.cpow_neg, inv_inv]

private lemma cpow_neg_eq_sub_one_mul {w s : ℂ} (hw : w ≠ 0) : w ^ (-s) = w ^ (-s - 1) * w := by
  conv_lhs => rw [show (-s : ℂ) = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hw, Complex.cpow_one]

private lemma analyticOnNhd_cpow_const {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hslit : ∀ w ∈ U, f w ∈ slitPlane) (s : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ (f w) ^ s) U :=
  DifferentiableOn.analyticOnNhd
    (fun w hw ↦ ((hf w hw).differentiableAt.cpow_const (hslit w hw)).differentiableWithinAt) hU

private lemma star_kappa_mul_star_alpha {α kappa : ℂ} (hka : kappa * α = star α) :
    star kappa * star α = α := by simpa [star_mul', mul_comm] using congrArg star hka

private lemma theorem1_kernel_eq_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) {α kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α) :
    ContinuousLinearMap.IsCSymmetric
        (moebiusConjugation β α 1 kappa hα (by simp) hkappa) (weightedCompDiffOp β n hW) ↔
      ∀ (ξ : ℂ) (_ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
        u z * (ξ - star α) ^ n *
            moebiusKernelDen α kappa (ϑ z) ξ ^ (-(β + n + 2 : ℂ)) =
          u ξ * (z - star α) ^ n *
            moebiusKernelDen α kappa (ϑ ξ) z ^ (-(β + n + 2 : ℂ)) := by
  have hC := (moebiusConjugation_isConjugation_iff β α kappa hα hkappa).mpr hka
  rw [isCSymmetric_iff_forall_reproducingKernel hC (weightedCompDiffOp β n hW)]
  have hβ : -1 < β := Fact.out
  let Kpre : ℂ := ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ)) *
    (((1 - ‖α‖ ^ 2) ^ ((β + 2) / 2) : ℝ) : ℂ)
  have hKpre_ne : Kpre ≠ 0 := mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by linarith))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by
      have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα; nlinarith [norm_nonneg α]) _).ne')
  have hsk := star_kappa_mul_star_alpha hka
  have hsk_pow_ne : (-(star kappa)) ^ n ≠ 0 := pow_ne_zero n
    (neg_ne_zero.mpr (star_ne_zero.mpr (norm_pos_iff.mp (by rw [hkappa]; exact zero_lt_one))))
  have hfac : ∀ w : ℂ, α - star kappa * w = -(star kappa) * (w - star α) := fun w ↦ by
    linear_combination -hsk
  refine forall₄_congr fun ξ hξ z hz ↦ ?_
  have hLHS :
      weightedCompDiffOp β n hW
          (moebiusConjugation β α 1 kappa hα (by simp) hkappa (reproducingKernel β ξ hξ)) z =
        (Kpre * (-(star kappa)) ^ n) *
          (u z * (ξ - star α) ^ n *
            moebiusKernelDen α kappa (ϑ z) ξ ^ (-(β + n + 2 : ℂ))) := by
    rw [weightedCompDiffOp_moebiusConjugation_reproducingKernel n hW hα hkappa hξ hz,
      moebiusKernelDen_symm hka (ϑ z) ξ, moebiusKernelDen_apply, hfac ξ, mul_pow]
    dsimp only [Kpre]; ring
  have hRHS :
      moebiusConjugation β α 1 kappa hα (by simp) hkappa
          ((weightedCompDiffOp β n hW).adjoint (reproducingKernel β ξ hξ)) z =
        (Kpre * (-(star kappa)) ^ n) *
          (u ξ * (z - star α) ^ n *
            moebiusKernelDen α kappa (ϑ ξ) z ^ (-(β + n + 2 : ℂ))) := by
    simp only [lemma1_adjoint_reproducingKernel hW hξ, map_smulₛₗ,
      Complex.DiskWeightedBergmanSpace.smul_apply,
      moebiusConjugation_derivReproducingKernel n hα hkappa (hW.mapsTo hξ) hz,
      starRingEnd_apply, star_star]
    rw [mul_assoc _ (star kappa ^ n) ((star α - z) ^ n), ← mul_pow,
      show star kappa * (star α - z) = α - star kappa * z by linear_combination hsk,
      moebiusKernelDen_apply, hfac z, mul_pow]
    dsimp only [Kpre]; ring
  rw [hLHS, hRHS, mul_right_inj' (mul_ne_zero hKpre_ne hsk_pow_ne)]

private lemma theorem1_forward {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0)
    {α kappa : ℂ} (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α)
    (hker : ∀ (ξ : ℂ) (_ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
      u z * (ξ - star α) ^ n * moebiusKernelDen α kappa (ϑ z) ξ ^ (-(β + n + 2 : ℂ)) =
        u ξ * (z - star α) ^ n * moebiusKernelDen α kappa (ϑ ξ) z ^ (-(β + n + 2 : ℂ))) :
    (∀ z ∈ ball (0 : ℂ) 1,
      u z = (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (β + n + 2 : ℂ)) *
        (iteratedDeriv n u (star α) / (n.factorial : ℂ)) * (z - star α) ^ n /
        (1 - α * ϑ (star α) + z * (star kappa * ϑ (star α) - α)) ^ (β + n + 2 : ℂ)) ∧
    (∀ z ∈ ball (0 : ℂ) 1,
      ϑ z = ϑ (star α) + (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (z - star α) * deriv ϑ (star α)) /
        (1 - ϑ (star α) * α + z * (star kappa * ϑ (star α) - α))) := by
  let a : ℂ := star α; let s : ℂ := (β : ℂ) + (n : ℂ) + 2
  have hs_cast : (β + n + 2 : ℂ) = s := rfl
  have ha : a ∈ ball (0 : ℂ) 1 := by simpa [a] using hα
  have hϑa : ϑ a ∈ ball (0 : ℂ) 1 := hW.mapsTo ha
  have hu_an : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1) :=
    hW.differentiableOn_weight.analyticOnNhd isOpen_ball
  have hϑ_an : AnalyticOnNhd ℂ ϑ (ball (0 : ℂ) 1) :=
    hW.differentiableOn_symbol.analyticOnNhd isOpen_ball
  obtain ⟨z₁, hz₁, hz₁a, huz₁⟩ := exists_ne_and_ne_zero_of_analyticOnNhd hu_an hu_nz ha
  let g : ℂ → ℂ := fun ξ ↦
    u z₁ * ((z₁ - a) ^ n)⁻¹ * moebiusKernelDen α kappa (ϑ z₁) ξ ^ (-s) *
      moebiusKernelDen α kappa (ϑ ξ) z₁ ^ s
  have hg_an : AnalyticAt ℂ g a :=
    (analyticAt_const.mul (analyticAt_cpow_const
      (f := fun ξ : ℂ ↦ moebiusKernelDen α kappa (ϑ z₁) ξ)
      (by simp only [moebiusKernelDen_apply]; fun_prop)
      (moebiusKernelDen_mem_slitPlane hα hkappa hka (hW.mapsTo hz₁) ha) (-s))).mul
      (analyticAt_cpow_const (f := fun ξ : ℂ ↦ moebiusKernelDen α kappa (ϑ ξ) z₁)
        (by have := hϑ_an a ha; simp only [moebiusKernelDen_apply]; fun_prop)
        (moebiusKernelDen_mem_slitPlane hα hkappa hka hϑa hz₁) s)
  have hg_ne : g a ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero huz₁
    (inv_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hz₁a))))
    (moebiusKernelDen_cpow_ne_zero hα hkappa hka (hW.mapsTo hz₁) ha))
    (moebiusKernelDen_cpow_ne_zero hα hkappa hka hϑa hz₁)
  have hug : ∀ᶠ ξ in 𝓝 a, u ξ = (ξ - a) ^ n * g ξ := by
    filter_upwards [isOpen_ball.mem_nhds ha] with ξ hξ
    have hkeq := hker ξ hξ z₁ hz₁; rw [hs_cast] at hkeq
    have hPz₁_ne := moebiusKernelDen_cpow_ne_zero hα hkappa hka (hW.mapsTo hξ) hz₁ (s := -s)
    have hz₁_pow_ne : (z₁ - a) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hz₁a)
    dsimp only [g, a] at hkeq hz₁_pow_ne ⊢
    calc u ξ = (u ξ * (z₁ - star α) ^ n * moebiusKernelDen α kappa (ϑ ξ) z₁ ^ (-s)) *
            ((z₁ - star α) ^ n)⁻¹ * (moebiusKernelDen α kappa (ϑ ξ) z₁ ^ (-s))⁻¹ := by
              field_simp [hz₁_pow_ne, hPz₁_ne]
      _ = (ξ - star α) ^ n * (u z₁ * ((z₁ - star α) ^ n)⁻¹ *
            moebiusKernelDen α kappa (ϑ z₁) ξ ^ (-s) *
            moebiusKernelDen α kappa (ϑ ξ) z₁ ^ s) := by
            rw [← hkeq, cpow_neg_inv]; ring
  have hga_eq : g a = iteratedDeriv n u a / (n.factorial : ℂ) := by
    have hd : iteratedDeriv n u a = (n.factorial : ℂ) * g a := by
      rw [Filter.EventuallyEq.iteratedDeriv_eq n hug, iteratedDeriv_sub_pow_mul n hg_an]
    rw [hd, mul_comm (n.factorial : ℂ),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  obtain ⟨U, hU_mem, hU_open, haU⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds ha) (Filter.inter_mem hug hg_an.eventually_analyticAt))
  have hg_ker : ∀ z ∈ U, ∀ ξ ∈ U,
      g z * moebiusKernelDen α kappa (ϑ z) ξ ^ (-s) =
        g ξ * moebiusKernelDen α kappa (ϑ ξ) z ^ (-s) :=
    eq_of_punctured_eq hU_open haU
      (fun z hz _ ↦ continuousAt_const.mul (analyticAt_cpow_const
        (f := fun x : ℂ ↦ moebiusKernelDen α kappa (ϑ z) x)
        (by simp only [moebiusKernelDen_apply]; fun_prop)
        (moebiusKernelDen_mem_slitPlane hα hkappa hka (hW.mapsTo (hU_mem hz).1) ha)
        (-s)).continuousAt)
      (fun z hz _ ↦ (hU_mem haU).2.2.continuousAt.mul (analyticAt_cpow_const
        (f := fun x : ℂ ↦ moebiusKernelDen α kappa (ϑ x) z)
        (by have := hϑ_an a ha; simp only [moebiusKernelDen_apply]; fun_prop)
        (moebiusKernelDen_mem_slitPlane hα hkappa hka hϑa (hU_mem hz).1) (-s)).continuousAt)
      (fun ξ hξ ↦ hg_an.continuousAt.mul (analyticAt_cpow_const
        (f := fun x : ℂ ↦ moebiusKernelDen α kappa (ϑ x) ξ)
        (by have := hϑ_an a ha; simp only [moebiusKernelDen_apply]; fun_prop)
        (moebiusKernelDen_mem_slitPlane hα hkappa hka hϑa (hU_mem hξ).1) (-s)).continuousAt)
      (fun ξ hξ ↦ continuousAt_const.mul (analyticAt_cpow_const
        (f := fun x : ℂ ↦ moebiusKernelDen α kappa (ϑ ξ) x)
        (by simp only [moebiusKernelDen_apply]; fun_prop)
        (moebiusKernelDen_mem_slitPlane hα hkappa hka (hW.mapsTo (hU_mem hξ).1) ha)
        (-s)).continuousAt)
      (fun z hz hza ξ hξ hξa ↦ by
        have hkeq := hker ξ (hU_mem hξ).1 z (hU_mem hz).1
        rw [hs_cast, (hU_mem hz).2.1, (hU_mem hξ).2.1] at hkeq
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hza))
          (pow_ne_zero n (sub_ne_zero.mpr hξa))) (by linear_combination hkeq))
  let r₀ : ℝ := 1 - ‖α‖ ^ 2
  have hr₀_pos : 0 < r₀ := by
    have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα; dsimp only [r₀]; nlinarith [norm_nonneg α]
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hr₀_cpow_ne : (r₀ : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hr₀_ne)
  have hr₀_cpow_pos_ne : (r₀ : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hr₀_ne)
  have hg_formula_U : ∀ z ∈ U,
      g z = (r₀ : ℂ) ^ s * g a * moebiusKernelDen α kappa (ϑ a) z ^ (-s) := fun z hz ↦ by
    have hga := hg_ker z hz a haU; rw [moebiusKernelDen_star_alpha_right hka (ϑ z)] at hga
    calc g z = (g z * (r₀ : ℂ) ^ (-s)) * ((r₀ : ℂ) ^ (-s))⁻¹ := by field_simp [hr₀_cpow_ne]
      _ = (r₀ : ℂ) ^ s * g a * moebiusKernelDen α kappa (ϑ a) z ^ (-s) := by
          rw [hga, cpow_neg_inv]; ring
  let u_rhs : ℂ → ℂ := fun z ↦
    (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (β + n + 2 : ℂ)) *
      (iteratedDeriv n u (star α) / (n.factorial : ℂ)) * (z - star α) ^ n /
      (1 - α * ϑ (star α) + z * (star kappa * ϑ (star α) - α)) ^ (β + n + 2 : ℂ)
  have hu_eq : ∀ z ∈ ball (0 : ℂ) 1, u z = u_rhs z := by
    have hden_eq : ∀ z : ℂ,
        1 - α * ϑ (star α) + z * (star kappa * ϑ (star α) - α) =
          moebiusKernelDen α kappa (ϑ a) z :=
      fun z ↦ by dsimp only [a]; rw [moebiusKernelDen_eq_one_sub_add hka]
    have hu_rhs_an : AnalyticOnNhd ℂ u_rhs (ball (0 : ℂ) 1) :=
      (by fun_prop : AnalyticOnNhd ℂ (fun z : ℂ ↦ (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (β + n + 2 : ℂ)) *
        (iteratedDeriv n u (star α) / (n.factorial : ℂ)) * (z - star α) ^ n) (ball (0 : ℂ) 1)).div
        (AnalyticOnNhd.congr isOpen_ball
          (analyticOnNhd_cpow_const isOpen_ball (by simp only [moebiusKernelDen_apply]; fun_prop)
            (fun z hz ↦ moebiusKernelDen_mem_slitPlane hα hkappa hka hϑa hz) (β + n + 2 : ℂ))
          fun z _ ↦ congrArg (· ^ (β + n + 2 : ℂ)) (hden_eq z).symm)
        fun z hz ↦ by rw [hden_eq z]; exact moebiusKernelDen_cpow_ne_zero hα hkappa hka hϑa hz
    refine hu_an.eqOn_of_preconnected_of_eventuallyEq hu_rhs_an
      (convex_ball (0 : ℂ) 1).isPreconnected ha ?_
    filter_upwards [hU_open.mem_nhds haU] with z hz
    rw [(hU_mem hz).2.1, hg_formula_U z hz, hga_eq]; dsimp only [u_rhs, a, r₀]
    rw [← moebiusKernelDen_eq_one_sub_add hka (ϑ (star α)) z, hs_cast, Complex.cpow_neg]; ring
  refine ⟨hu_eq, ?_⟩
  have hP_eq_U : ∀ ξ ∈ U, ∀ z ∈ U,
      moebiusKernelDen α kappa (ϑ a) z ^ (-s) * moebiusKernelDen α kappa (ϑ z) ξ ^ (-s) =
        moebiusKernelDen α kappa (ϑ a) ξ ^ (-s) * moebiusKernelDen α kappa (ϑ ξ) z ^ (-s) :=
    fun ξ hξ z hz ↦ by
      have hgk := hg_ker z hz ξ hξ; rw [hg_formula_U z hz, hg_formula_U ξ hξ] at hgk
      exact mul_left_cancel₀ (mul_ne_zero hr₀_cpow_pos_ne hg_ne) (by linear_combination hgk)
  have hsk_sa := star_kappa_mul_star_alpha hka
  have hsk_ne : star kappa ≠ 0 :=
    star_ne_zero.mpr (norm_pos_iff.mp (by rw [hkappa]; exact zero_lt_one))
  have hs_ne : -s ≠ 0 := by
    have hβ : -1 < β := Fact.out; intro hs0
    have hre : -(β + (n : ℝ) + 2) = 0 := by simpa [s] using congrArg Complex.re hs0
    linarith
  have hϑ_der_a : HasDerivAt ϑ (deriv ϑ a) a :=
    (hW.differentiableOn_symbol.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hϑ_U : ∀ ξ ∈ U,
      ϑ ξ = ϑ (star α) + (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (ξ - star α) * deriv ϑ (star α)) /
        (1 - ϑ (star α) * α + ξ * (star kappa * ϑ (star α) - α)) := by
    intro ξ hξ; have hξb : ξ ∈ ball (0 : ℂ) 1 := (hU_mem hξ).1
    have hlin_P : ∀ w ∈ ball (0 : ℂ) 1,
        HasDerivAt (fun z : ℂ ↦ moebiusKernelDen α kappa w z ^ (-s))
          ((-s) * (r₀ : ℂ) ^ (-s - 1) * (star kappa * w - α)) a := fun w hw ↦ by
      have hlin : HasDerivAt (fun z : ℂ ↦ moebiusKernelDen α kappa w z) (star kappa * w - α) a := by
        have h1 := ((hasDerivAt_id a).const_mul (α - star kappa * w)).const_sub
          (1 - w * star kappa * star α)
        have hfn : (fun z : ℂ ↦ (1 - w * star kappa * star α) - (α - star kappa * w) * id z) =
            fun z : ℂ ↦ moebiusKernelDen α kappa w z := by
          ext z; simp [moebiusKernelDen_apply]; ring
        rwa [hfn, show -((α - star kappa * w) * 1) = star kappa * w - α by ring] at h1
      have hd := hlin.cpow_const (moebiusKernelDen_mem_slitPlane hα hkappa hka hw ha) (c := -s)
      rwa [moebiusKernelDen_star_alpha_right hka w] at hd
    have hf₂_comp : HasDerivAt (fun z : ℂ ↦ moebiusKernelDen α kappa (ϑ z) ξ)
        (-(deriv ϑ a * (α - star kappa * ξ))) a := by
      have hfn : (fun z : ℂ ↦ moebiusKernelDen α kappa (ϑ z) ξ) =
          fun z : ℂ ↦ (1 - ξ * α) - ϑ z * (α - star kappa * ξ) := funext fun z ↦ by
        simp only [moebiusKernelDen_apply]; linear_combination -ϑ z * hsk_sa
      rw [hfn]; convert (hϑ_der_a.mul_const (α - star kappa * ξ)).const_sub (1 - ξ * α) using 1
    have hf₂ := hf₂_comp.cpow_const (moebiusKernelDen_mem_slitPlane hα hkappa hka hϑa hξb) (c := -s)
    have hder_eq := mul_deriv_eq_const_mul
      (A := (r₀ : ℂ) ^ (-s)) (B := moebiusKernelDen α kappa (ϑ a) ξ ^ (-s))
      (hlin_P (ϑ a) hϑa)
      (by dsimp only [a, r₀]; rw [moebiusKernelDen_star_alpha_right hka (ϑ (star α))]) hf₂ rfl
      (hlin_P (ϑ ξ) (hW.mapsTo hξb))
      (eventually_of_mem (hU_open.mem_nhds haU) fun z hz ↦ hP_eq_U ξ hξ z hz)
    have hP_ne : moebiusKernelDen α kappa (ϑ a) ξ ≠ 0 :=
      moebiusKernelDen_ne_zero hα hkappa hka hϑa hξb
    rw [cpow_neg_eq_sub_one_mul hP_ne, cpow_neg_eq_sub_one_mul hr₀_ne] at hder_eq
    have ha_eq : -(deriv ϑ a * (α - star kappa * ξ)) = deriv ϑ a * star kappa * (ξ - a) := by
      dsimp only [a]; linear_combination deriv ϑ a * hsk_sa
    have hpoly : (star kappa * ϑ a - α) * moebiusKernelDen α kappa (ϑ a) ξ +
          (r₀ : ℂ) * deriv ϑ a * star kappa * (ξ - a) =
        moebiusKernelDen α kappa (ϑ a) ξ * (star kappa * ϑ ξ - α) :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs_ne
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hr₀_ne)))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hP_ne)))
        (by rw [ha_eq] at hder_eq; linear_combination hder_eq)
    have hsub_eq : moebiusKernelDen α kappa (ϑ a) ξ * (ϑ ξ - ϑ a) =
        (r₀ : ℂ) * (ξ - a) * deriv ϑ a :=
      mul_left_cancel₀ hsk_ne (by linear_combination -hpoly)
    rw [show 1 - ϑ (star α) * α + ξ * (star kappa * ϑ (star α) - α) =
        moebiusKernelDen α kappa (ϑ a) ξ by
      dsimp only [a]; rw [moebiusKernelDen_eq_one_sub_add hka]; ring]
    dsimp only [a, r₀] at hsub_eq ⊢
    rw [add_comm (ϑ (star α)), ← sub_eq_iff_eq_add, eq_div_iff hP_ne]; linear_combination hsub_eq
  let ϑ_rhs : ℂ → ℂ := fun z ↦
    ϑ (star α) + (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (z - star α) * deriv ϑ (star α)) /
      (1 - ϑ (star α) * α + z * (star kappa * ϑ (star α) - α))
  have hϑ_rhs_an : AnalyticOnNhd ℂ ϑ_rhs (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.add ((by fun_prop : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (z - star α) * deriv ϑ (star α))
      (ball (0 : ℂ) 1)).div (by fun_prop) fun z hz ↦ by
        rw [show 1 - ϑ (star α) * α + z * (star kappa * ϑ (star α) - α) =
            moebiusKernelDen α kappa (ϑ a) z by
          dsimp only [a]; rw [moebiusKernelDen_eq_one_sub_add hka]; ring]
        exact moebiusKernelDen_ne_zero hα hkappa hka hϑa hz)
  exact hϑ_an.eqOn_of_preconnected_of_eventuallyEq hϑ_rhs_an
    (convex_ball (0 : ℂ) 1).isPreconnected ha (eventually_of_mem (hU_open.mem_nhds haU) hϑ_U)

private lemma theorem1_converse {β : ℝ} {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) {α kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α)
    (hu_eq : ∀ z ∈ ball (0 : ℂ) 1,
      u z = (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (β + n + 2 : ℂ)) *
        (iteratedDeriv n u (star α) / (n.factorial : ℂ)) * (z - star α) ^ n /
        (1 - α * ϑ (star α) + z * (star kappa * ϑ (star α) - α)) ^ (β + n + 2 : ℂ))
    (hϑ_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ϑ z = ϑ (star α) + (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (z - star α) * deriv ϑ (star α)) /
        (1 - ϑ (star α) * α + z * (star kappa * ϑ (star α) - α))) :
    ∀ (ξ : ℂ) (_ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
      u z * (ξ - star α) ^ n * moebiusKernelDen α kappa (ϑ z) ξ ^ (-(β + n + 2 : ℂ)) =
        u ξ * (z - star α) ^ n * moebiusKernelDen α kappa (ϑ ξ) z ^ (-(β + n + 2 : ℂ)) := by
  let a : ℂ := star α; let s : ℂ := (β : ℂ) + (n : ℂ) + 2
  have hs_cast : (β + n + 2 : ℂ) = s := rfl
  have ha : a ∈ ball (0 : ℂ) 1 := by simpa [a] using hα
  have hϑa : ϑ a ∈ ball (0 : ℂ) 1 := hW.mapsTo ha
  have hϑ_an : AnalyticOnNhd ℂ ϑ (ball (0 : ℂ) 1) :=
    hW.differentiableOn_symbol.analyticOnNhd isOpen_ball
  let r₀ : ℝ := 1 - ‖α‖ ^ 2
  have hr₀_pos : 0 < r₀ := by
    have ha1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα; dsimp only [r₀]; nlinarith [norm_nonneg α]
  have hA_eq : ∀ w : ℂ,
      1 - ϑ (star α) * α + w * (star kappa * ϑ (star α) - α) =
        moebiusKernelDen α kappa (ϑ a) w :=
    fun w ↦ by dsimp only [a]; rw [moebiusKernelDen_eq_one_sub_add hka]; ring
  have hsk_sa := star_kappa_mul_star_alpha hka
  have hP_alg : ∀ ξ ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      moebiusKernelDen α kappa (ϑ a) z * moebiusKernelDen α kappa (ϑ z) ξ =
        moebiusKernelDen α kappa (ϑ a) ξ * moebiusKernelDen α kappa (ϑ ξ) z := by
    intro ξ hξ z hz
    have hAz := moebiusKernelDen_ne_zero hα hkappa hka hϑa hz
    have hAξ := moebiusKernelDen_ne_zero hα hkappa hka hϑa hξ
    have hϑz := hϑ_eq z hz; have hϑξ := hϑ_eq ξ hξ
    rw [hA_eq z] at hϑz; rw [hA_eq ξ] at hϑξ; dsimp only [a, r₀] at hϑz hϑξ hAz hAξ ⊢
    have hPz : moebiusKernelDen α kappa (ϑ (star α)) z * ϑ z =
        ϑ (star α) * moebiusKernelDen α kappa (ϑ (star α)) z +
          ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (z - star α) * deriv ϑ (star α) := by
      rw [hϑz]; field_simp [hAz]
    have hPξ : moebiusKernelDen α kappa (ϑ (star α)) ξ * ϑ ξ =
        ϑ (star α) * moebiusKernelDen α kappa (ϑ (star α)) ξ +
          ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (ξ - star α) * deriv ϑ (star α) := by
      rw [hϑξ]; field_simp [hAξ]
    have hP_split : ∀ u v : ℂ,
        moebiusKernelDen α kappa u v = (1 - v * α) + u * (star kappa * v - α) :=
      fun u v ↦ by simp only [moebiusKernelDen_apply]; linear_combination -u * hsk_sa
    have hcross : (z - star α) * (star kappa * ξ - α) = (ξ - star α) * (star kappa * z - α) := by
      linear_combination (z - ξ) * hsk_sa
    have hL : moebiusKernelDen α kappa (ϑ (star α)) z * moebiusKernelDen α kappa (ϑ z) ξ =
        moebiusKernelDen α kappa (ϑ (star α)) z * moebiusKernelDen α kappa (ϑ (star α)) ξ +
          ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * deriv ϑ (star α) *
            ((z - star α) * (star kappa * ξ - α)) := by
      rw [hP_split (ϑ z) ξ, moebiusKernelDen_eq_one_sub_add hka (ϑ (star α)) ξ]
      linear_combination (star kappa * ξ - α) * hPz
    have hR : moebiusKernelDen α kappa (ϑ (star α)) ξ * moebiusKernelDen α kappa (ϑ ξ) z =
        moebiusKernelDen α kappa (ϑ (star α)) ξ * moebiusKernelDen α kappa (ϑ (star α)) z +
          ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * deriv ϑ (star α) *
            ((ξ - star α) * (star kappa * z - α)) := by
      rw [hP_split (ϑ ξ) z, moebiusKernelDen_eq_one_sub_add hka (ϑ (star α)) z]
      linear_combination (star kappa * z - α) * hPξ
    rw [hL, hR, hcross]; ring
  have hcont_re :
      ContinuousAt (fun p : ℂ × ℂ ↦ (moebiusKernelDen α kappa (ϑ p.1) p.2).re) (a, a) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ ϑ p.1) (a, a) :=
      ContinuousAt.comp (g := ϑ) (f := Prod.fst) (hϑ_an a ha).continuousAt continuousAt_fst
    exact Complex.continuous_re.continuousAt.comp (by
      simp only [moebiusKernelDen_apply]
      exact (continuousAt_const.sub ((h1.mul continuousAt_const).mul continuousAt_const)).sub
        (continuousAt_snd.mul (continuousAt_const.sub (continuousAt_const.mul h1))))
  have haa_re : 0 < (moebiusKernelDen α kappa (ϑ a) a).re := by
    rw [moebiusKernelDen_star_alpha_right hka (ϑ a), Complex.ofReal_re]; exact hr₀_pos
  have hprod_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 a ×ˢ 𝓝 a,
      0 < (moebiusKernelDen α kappa (ϑ p.1) p.2).re := by
    rw [← nhds_prod_eq]; exact hcont_re.eventually (isOpen_Ioi.mem_nhds haa_re)
  obtain ⟨P1, hP1, P2, hP2, hP_pos⟩ := Filter.eventually_prod_iff.mp hprod_ev
  obtain ⟨U, hU_mem, hU_open, haU⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds ha) (Filter.inter_mem hP1 hP2))
  have hcpow_U : ∀ ξ ∈ U, ∀ z ∈ U,
      moebiusKernelDen α kappa (ϑ a) z ^ (-s) * moebiusKernelDen α kappa (ϑ z) ξ ^ (-s) =
        moebiusKernelDen α kappa (ϑ a) ξ ^ (-s) * moebiusKernelDen α kappa (ϑ ξ) z ^ (-s) :=
    fun ξ hξ z hz ↦ by
      rw [← mul_cpow_of_re_pos (hP_pos (hU_mem haU).2.1 (hU_mem hz).2.2)
          (hP_pos (hU_mem hz).2.1 (hU_mem hξ).2.2) (-s),
        ← mul_cpow_of_re_pos (hP_pos (hU_mem haU).2.1 (hU_mem hξ).2.2)
          (hP_pos (hU_mem hξ).2.1 (hU_mem hz).2.2) (-s),
        hP_alg ξ (hU_mem hξ).1 z (hU_mem hz).1]
  have h_an : ∀ w ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun x : ℂ ↦
        moebiusKernelDen α kappa (ϑ a) w ^ (-s) * moebiusKernelDen α kappa (ϑ w) x ^ (-s))
        (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun x : ℂ ↦
        moebiusKernelDen α kappa (ϑ a) x ^ (-s) * moebiusKernelDen α kappa (ϑ x) w ^ (-s))
        (ball (0 : ℂ) 1) := fun w hw ↦
    ⟨analyticOnNhd_const.mul (analyticOnNhd_cpow_const isOpen_ball
        (by simp only [moebiusKernelDen_apply]; fun_prop)
        (fun x hx ↦ moebiusKernelDen_mem_slitPlane hα hkappa hka (hW.mapsTo hw) hx) (-s)),
      (analyticOnNhd_cpow_const isOpen_ball (by simp only [moebiusKernelDen_apply]; fun_prop)
        (fun x hx ↦ moebiusKernelDen_mem_slitPlane hα hkappa hka hϑa hx) (-s)).mul
        (analyticOnNhd_cpow_const isOpen_ball (by simp only [moebiusKernelDen_apply]; fun_prop)
          (fun x hx ↦ moebiusKernelDen_mem_slitPlane hα hkappa hka (hW.mapsTo hx) hw) (-s))⟩
  have hcpow_all : ∀ ξ ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      moebiusKernelDen α kappa (ϑ a) z ^ (-s) * moebiusKernelDen α kappa (ϑ z) ξ ^ (-s) =
        moebiusKernelDen α kappa (ϑ a) ξ ^ (-s) * moebiusKernelDen α kappa (ϑ ξ) z ^ (-s) :=
    fun ξ hξ z hz ↦
      (h_an z hz).1.eqOn_of_preconnected_of_eventuallyEq (h_an z hz).2
        (convex_ball (0 : ℂ) 1).isPreconnected ha
        (eventually_of_mem (hU_open.mem_nhds haU) fun x hx ↦
          ((h_an x (hU_mem hx).1).1.eqOn_of_preconnected_of_eventuallyEq
            (h_an x (hU_mem hx).1).2 (convex_ball (0 : ℂ) 1).isPreconnected ha
            (eventually_of_mem (hU_open.mem_nhds haU) fun w hw ↦
              (hcpow_U x hx w hw).symm) hz).symm) hξ
  intro ξ hξ z hz; rw [hu_eq z hz, hu_eq ξ hξ, hs_cast]
  have hden_eq : ∀ w : ℂ,
      (1 - α * ϑ (star α) + w * (star kappa * ϑ (star α) - α)) ^ s =
        (moebiusKernelDen α kappa (ϑ a) w ^ (-s))⁻¹ := fun w ↦ by
    dsimp only [a]; rw [moebiusKernelDen_eq_one_sub_add hka, Complex.cpow_neg, inv_inv]
  rw [hden_eq z, hden_eq ξ]
  have hca := hcpow_all ξ hξ z hz; dsimp only [a] at hca ⊢
  field_simp [moebiusKernelDen_cpow_ne_zero hα hkappa hka hϑa hz,
    moebiusKernelDen_cpow_ne_zero hα hkappa hka hϑa hξ]
  linear_combination
    (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ s) * (iteratedDeriv n u (star α) / (n.factorial : ℂ)) *
      ((z - star α) ^ n * (ξ - star α) ^ n) * hca

/-- For `-1 < β`, `n : ℕ`, a bounded weighted composition-differentiation operator `W_{u,ϑ}^n`
with `u` not identically zero on `Metric.ball (0 : ℂ) 1`, and a Möbius conjugation
`moebiusConjugation β α 1 kappa hα (by simp) hkappa` (`α ∈ Metric.ball (0 : ℂ) 1`, `‖kappa‖ = 1`,
`kappa * α = star α`), `W_{u,ϑ}^n` is `moebiusConjugation`-complex symmetric if and only if `u` and
`ϑ` satisfy the rational-power characterization on `Metric.ball (0 : ℂ) 1`. -/
theorem theorem1_complexSymmetric_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) {α kappa : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hkappa : ‖kappa‖ = 1) (hka : kappa * α = star α) :
    ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          β α 1 kappa hα (by simp) hkappa)
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) ↔
      (∀ z ∈ ball (0 : ℂ) 1,
        u z = (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ^ (β + n + 2 : ℂ)) *
          (iteratedDeriv n u (star α) / (n.factorial : ℂ)) * (z - star α) ^ n /
          (1 - α * ϑ (star α) + z * (star kappa * ϑ (star α) - α)) ^ (β + n + 2 : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ϑ z = ϑ (star α) + (((1 - ‖α‖ ^ 2 : ℝ) : ℂ) * (z - star α) * deriv ϑ (star α)) /
          (1 - ϑ (star α) * α + z * (star kappa * ϑ (star α) - α))) := by
  rw [theorem1_kernel_eq_iff hW hα hkappa hka]
  exact ⟨theorem1_forward hW hu_nz hα hkappa hka,
    fun ⟨hu_eq, hϑ_eq⟩ ↦ theorem1_converse hW hα hkappa hka hu_eq hϑ_eq⟩

/-- For `β = 0`, `n = 1`, `α = 0`, `kappa = 1`, `u = 0`, and `ϑ z = z ^ 2`, the operator
`W_{0, z^2}^1 = 0` is bounded and complex symmetric with respect to both
`moebiusConjugation 0 0 1 1` and `flipConjugation 0`, whereas `ϑ (1 / 2) = 1 / 4 ≠ 0` violates the
fractional-linear symbol formula when `u` is identically zero. -/
theorem erratum2_zeroWeight_counterexample :
    ∃ hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff 0 1 0 (fun z : ℂ ↦ z ^ 2),
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          0 0 1 1 (by simp) (by simp) (by simp))
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 1 hW) ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.flipConjugation 0)
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 1 hW) ∧
      (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (fun z : ℂ ↦ z ^ 2) (1 / 2) ≠
        (fun z : ℂ ↦ z ^ 2) (star 0) +
          (((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) - star 0) *
            deriv (fun z : ℂ ↦ z ^ 2) (star 0)) /
          (1 - (fun z : ℂ ↦ z ^ 2) (star 0) * 0 +
            (1 / 2 : ℂ) * (star 1 * (fun z : ℂ ↦ z ^ 2) (star 0) - 0)) := by
  have hW : IsBoundedWeightedCompDiff 0 1 0 (fun z : ℂ ↦ z ^ 2) :=
    isBoundedWeightedCompDiff_zero 0 1 (differentiableOn_pow 2) fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  refine ⟨hW, ?_, ?_, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  · rw [weightedCompDiffOp_zero_weight]; exact ContinuousLinearMap.isCSymmetric_zero _
  · rw [weightedCompDiffOp_zero_weight]; exact ContinuousLinearMap.isCSymmetric_zero _
  · simp [show deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 by simp]

/-- For `β = 0`, `n = 2`, `α = 0`, `kappa = 1`, `u z = z ^ 2`, and `ϑ z = z / 2`, `W_{u,ϑ}^2` is
bounded and complex symmetric with respect to both `moebiusConjugation 0 0 1 1` and
`flipConjugation 0`, whereas omitting the `1 / n!` Taylor factor yields `1 / 2 ≠ 1 / 4 = u (1 / 2)`
at `z = 1 / 2`. -/
theorem erratum2_missingFactorial_counterexample :
    ∃ hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff
        0 2 (fun z : ℂ ↦ z ^ 2) (fun z : ℂ ↦ z / 2),
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          0 0 1 1 (by simp) (by simp) (by simp))
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 2 hW) ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.flipConjugation 0)
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 2 hW) ∧
      (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (fun z : ℂ ↦ z ^ 2) (1 / 2) ≠
        (((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ((0 : ℝ) + 2 + 2 : ℂ)) *
          iteratedDeriv 2 (fun z : ℂ ↦ z ^ 2) (star 0) * ((1 / 2 : ℂ) - star 0) ^ 2 /
          (1 - 0 * ((1 / 2 : ℂ) / 2) +
            (1 / 2 : ℂ) * (star 1 * ((0 : ℂ) / 2) - 0)) ^ ((0 : ℝ) + 2 + 2 : ℂ) := by
  let u : ℂ → ℂ := fun z ↦ z ^ 2; let ϑ : ℂ → ℂ := fun z ↦ z / 2
  have hW : IsBoundedWeightedCompDiff 0 2 u ϑ :=
    isBoundedWeightedCompDiff_of_supNorm_lt_one 0 2 (differentiableOn_pow 2)
      (differentiable_id.div_const 2).differentiableOn (by norm_num : (1 / 2 : ℝ) < 1)
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [ϑ]; rw [norm_div, Complex.norm_ofNat]; linarith)
      (fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [u]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz1.le)
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 :=
    ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by dsimp only [u]; norm_num⟩
  have hu_iter2 : iteratedDeriv 2 u 0 = 2 := by
    have h := iteratedDeriv_sub_pow_mul (a := (0 : ℂ)) 2 (analyticAt_const (v := (1 : ℂ)))
    simp [u] at h ⊢
  have hϑ_der : deriv ϑ 0 = 1 / 2 := by
    have hd := ((hasDerivAt_id (0 : ℂ)).div_const 2).deriv; simp [ϑ] at hd ⊢
  have hcond : ∀ (kappa : ℂ) (hkap : ‖kappa‖ = 1), kappa * (0 : ℂ) = star (0 : ℂ) →
      ContinuousLinearMap.IsCSymmetric
        (moebiusConjugation 0 0 1 kappa (by simp) (by simp) hkap)
        (weightedCompDiffOp 0 2 hW) := fun kappa hkap hka ↦
    (theorem1_complexSymmetric_iff hW hu_nz (by simp) hkap hka).mpr
      ⟨fun z _ ↦ by
        simp [hu_iter2, show ϑ 0 = 0 by simp [ϑ]]; rfl,
       fun z _ ↦ by
        simp [hϑ_der, show ϑ 0 = 0 by simp [ϑ]]; dsimp only [ϑ]; norm_num; ring⟩
  have hflip : moebiusConjugation 0 0 1 (-1) (by simp) (by simp) (by simp) =
      flipConjugation 0 := by
    ext f z hz
    rw [moebiusConjugation_apply_of_mem 0 0 1 (-1) (by simp) (by simp) (by simp) f hz,
      flipConjugation_apply_of_mem 0 f hz]
    simp [moebiusWeight_def, moebiusSymbol_def]
  refine ⟨hW, hcond 1 (by simp) (by simp), ?_, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  · rw [← hflip]; exact hcond (-1) (by simp) (by simp)
  · simp

/-- Explicit bounded, `moebiusConjugation`-complex symmetric weighted composition-differentiation
operator of order `n = 1` on `DiskWeightedBergmanSpace 2 (1 / 2)` with `α = 1 / 2`, `kappa = 1`,
non-identically-zero weight `u`, and non-constant fractional-linear symbol `ϑ`. -/
theorem theorem1_nonvacuity_witness :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ)
      (hα : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1) (hkappa : ‖(1 : ℂ)‖ = 1),
      (∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) ∧
      (1 : ℂ) * (1 / 2 : ℂ) = star (1 / 2 : ℂ) ∧
      ContinuousLinearMap.IsCSymmetric
        (Complex.DiskWeightedBergmanSpace.moebiusConjugation
          (1 / 2) (1 / 2) 1 1 hα (by simp) hkappa)
        (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) := by
  let u : ℂ → ℂ := fun z ↦ (z - 1 / 2) / (1 - z / 4) ^ (7 / 2 : ℂ)
  let ϑ : ℂ → ℂ := fun z ↦ 2 / 7 + (3 / 16 : ℂ) * (z - 1 / 2) / (1 - z / 4)
  have hα : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hkappa : ‖(1 : ℂ)‖ = 1 := by simp
  have hka : (1 : ℂ) * (1 / 2 : ℂ) = star (1 / 2 : ℂ) := by norm_num
  have hϑ_lt : ‖(2 / 7 : ℂ)‖ + ‖(3 / 16 : ℂ)‖ * (1 + ‖(1 / 2 : ℂ)‖) / (3 / 4) < 1 := by
    rw [show ‖(2 / 7 : ℂ)‖ = 2 / 7 by norm_num, show ‖(3 / 16 : ℂ)‖ = 3 / 16 by norm_num,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    norm_num
  have hW_raw := isBoundedWeightedCompDiff_fracLinear (1 / 2) 1 (1 / 2) (2 / 7)
    (1 / 4) (3 / 16) (by norm_num : (0 : ℝ) ≤ 7 / 2) (by norm_num) hϑ_lt
  rw [show (fun z : ℂ ↦ (z - 1 / 2) ^ 1 / (1 - (1 / 4 : ℂ) * z) ^ ((7 / 2 : ℝ) : ℂ)) = u by
      ext z; dsimp only [u]; rw [pow_one, show (1 / 4 : ℂ) * z = z / 4 by ring,
        show ((7 / 2 : ℝ) : ℂ) = (7 / 2 : ℂ) by push_cast; norm_num],
    show (fun z : ℂ ↦ 2 / 7 + (3 / 16 : ℂ) * (z - 1 / 2) / (1 - (1 / 4 : ℂ) * z)) = ϑ by
      ext z; dsimp only [ϑ]; rw [show (1 / 4 : ℂ) * z = z / 4 by ring]] at hW_raw
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 :=
    ⟨0, mem_ball_self zero_lt_one, by dsimp only [u]; simp⟩
  have hlin_12 : HasDerivAt (fun w : ℂ ↦ w - 1 / 2) 1 (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℂ)).sub_const (1 / 2 : ℂ)
  have h78_slit : 1 - (1 / 2 : ℂ) / 4 ∈ slitPlane := by
    rw [show (1 : ℂ) - (1 / 2 : ℂ) / 4 = ((7 / 8 : ℝ) : ℂ) by push_cast; norm_num]
    exact Complex.ofReal_mem_slitPlane.mpr (by norm_num)
  have hu_der : iteratedDeriv 1 u (1 / 2) = (7 / 8 : ℂ) ^ (-(7 / 2 : ℂ)) := by
    rw [iteratedDeriv_one]
    have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / 4) ^ (-(7 / 2 : ℂ))) (1 / 2) :=
      ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const 4)).cpow_const h78_slit
    have hmul : HasDerivAt (fun w : ℂ ↦ (w - 1 / 2) * (1 - w / 4) ^ (-(7 / 2 : ℂ)))
        (1 * (1 - (1 / 2 : ℂ) / 4) ^ (-(7 / 2 : ℂ)) +
          ((1 / 2 : ℂ) - 1 / 2) * deriv (fun w : ℂ ↦ (1 - w / 4) ^ (-(7 / 2 : ℂ))) (1 / 2))
        (1 / 2) := by convert hlin_12.mul hg_diff.hasDerivAt using 1
    have hu_eq_prod : u = fun w : ℂ ↦ (w - 1 / 2) * (1 - w / 4) ^ (-(7 / 2 : ℂ)) := by
      ext w; dsimp only [u]; rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [hu_eq_prod, hmul.deriv]; simp only [one_mul, sub_self, zero_mul, add_zero]
    congr 1; norm_num
  have hϑ_der : deriv ϑ (1 / 2) = 3 / 14 := by
    have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (3 / 16 : ℂ) / (1 - w / 4)) (1 / 2) :=
      (differentiableAt_const (3 / 16 : ℂ)).div
        ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const 4)) (by norm_num)
    have hmul : HasDerivAt
        (fun w : ℂ ↦ 2 / 7 + (w - 1 / 2) * ((3 / 16 : ℂ) / (1 - w / 4)))
        (1 * ((3 / 16 : ℂ) / (1 - (1 / 2 : ℂ) / 4)) +
          ((1 / 2 : ℂ) - 1 / 2) * deriv (fun w : ℂ ↦ (3 / 16 : ℂ) / (1 - w / 4)) (1 / 2))
        (1 / 2) := by convert (hlin_12.mul hg_diff.hasDerivAt).const_add (2 / 7 : ℂ) using 1
    have hϑ_eq_prod : ϑ = fun w : ℂ ↦ 2 / 7 + (w - 1 / 2) * ((3 / 16 : ℂ) / (1 - w / 4)) := by
      ext w; dsimp only [ϑ]; ring
    rw [hϑ_eq_prod, hmul.deriv]; simp only [one_mul, sub_self, zero_mul, add_zero]; norm_num
  have hden_fac : ∀ z : ℂ, 1 - (1 / 2 : ℂ) * (2 / 7) + z * (1 * (2 / 7) - 1 / 2) =
      (6 / 7 : ℂ) * (1 - z / 4) := fun z ↦ by ring
  refine ⟨u, ϑ, hW_raw, hα, hkappa, hu_nz, hka,
    (theorem1_complexSymmetric_iff hW_raw hu_nz hα hkappa hka).mpr ⟨?_, ?_⟩⟩
  · intro z hz
    rw [show star (1 / 2 : ℂ) = 1 / 2 by norm_num, hu_der, show ϑ (1 / 2) = 2 / 7 by simp [ϑ],
      show (((1 - ‖(1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ)) = (3 / 4 : ℂ) by norm_num,
      show ((1 / 2 : ℝ) + (1 : ℕ) + 2 : ℂ) = (7 / 2 : ℂ) by norm_num,
      show star (1 : ℂ) = 1 by simp, Nat.factorial_one, Nat.cast_one, div_one, pow_one, hden_fac]
    have hden_re : 0 < (1 - z / 4).re := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hnorm : ‖z / 4‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
      have hre := Complex.re_le_norm (z / 4); simp only [sub_re, one_re]; linarith
    have hcp2 : (3 / 4 : ℂ) ^ (7 / 2 : ℂ) =
        (6 / 7 : ℂ) ^ (7 / 2 : ℂ) * (7 / 8 : ℂ) ^ (7 / 2 : ℂ) := by
      rw [← mul_cpow_of_re_pos (by norm_num) (by norm_num) (7 / 2 : ℂ)]; congr 1; norm_num
    rw [mul_cpow_of_re_pos (by norm_num) hden_re (7 / 2 : ℂ), hcp2, Complex.cpow_neg]
    dsimp only [u]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (6 / 7 : ℂ) ≠ 0)),
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (7 / 8 : ℂ) ≠ 0))]
  · intro z hz
    rw [show star (1 / 2 : ℂ) = 1 / 2 by norm_num, hϑ_der, show ϑ (1 / 2) = 2 / 7 by simp [ϑ],
      show (((1 - ‖(1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ)) = (3 / 4 : ℂ) by norm_num,
      show star (1 : ℂ) = 1 by simp,
      show (1 : ℂ) - (2 / 7 : ℂ) * (1 / 2) + z * (1 * (2 / 7) - 1 / 2) =
        (6 / 7 : ℂ) * (1 - z / 4) by ring]
    have hden1 : 1 - z / 4 ≠ 0 :=
      slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_norm_lt_one (by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [norm_mul, show ‖(4⁻¹ : ℂ)‖ = 1 / 4 by norm_num]; nlinarith [norm_nonneg z]))
    dsimp only [ϑ]; field_simp [hden1, mul_ne_zero (by norm_num : (6 / 7 : ℂ) ≠ 0) hden1]; ring

end Theorem1

end Papers.arxiv_2606_25633

end

end
