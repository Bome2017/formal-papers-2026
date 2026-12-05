/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Bayati, Fereshteh Sady,
   "Multiplicative spectral functions on some Banach function algebras", arXiv:2605.04575,
   https://arxiv.org/abs/2605.04575. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_04575/README.md.
-/

public import Papers.arxiv_2605_04575.UniformAndRealSpectral

import Mathlib.Topology.MetricSpace.Basic

/-!
# Normal Separation Property and Theorem 3.10

This module formalizes the normal separation hypothesis and Theorem 3.10 of
N. Bayati and F. Sady, *Multiplicative spectral functions on some Banach function algebras*
(`arXiv:2605.04575`):

* **Normal separation property** (`HasNormalSeparation`): for any pair of disjoint closed subsets
  `F` and `K` of `X`, there exists `h ∈ nonnegCone A` with `(A.toContinuousMap h x).re ≤ 1` for
  all `x : X`, `A.toContinuousMap h x = 0` on `F`, and `A.toContinuousMap h x = 1` on `K`.
* **Every point is a peak point** (`HasNormalSeparation.exists_nonneg_strict_peaking`,
  `HasNormalSeparation.isPeakPoint`, `HasNormalSeparation.choquetBoundary_eq_univ`): on a compact
  metric space `X`, `HasNormalSeparation A` implies every `x₀ : X` admits a nonnegative strict
  peaking function `h₀` with `h₀ x = 1 → x = x₀`, hence `A.choquetBoundary = Set.univ`.
* **Modulus-equality rigidity and Theorem 3.10**
  (`HasNormalSeparation.apply_eq_eval_of_norm_apply_eq_eval`, `theorem_main2`):
  when `A` is a natural Banach function algebra on a compact metric space `X` with
  `HasNormalSeparation A` and either `Continuous φ` or
  `(1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}`, we have
  `φ f = A.toContinuousMap f (associatedPoint A hA hφ)` for every `f : A` with
  `‖φ f‖ = ‖A.toContinuousMap f x₀‖`, and in particular for every `u : Aˣ` and every `f : A`
  whose pointwise complex conjugate lies in `A`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_04575

section NormalSeparation

universe u

/-- A Banach function algebra `A` on a compact Hausdorff space `X` satisfies the **normal
separation property** (Theorem 3.10) if for every pair of disjoint closed sets `F, K : Set X`,
there exists `h ∈ nonnegCone A` with `(A.toContinuousMap h x).re ≤ 1` everywhere,
`A.toContinuousMap h x = 0` on `F`, and `A.toContinuousMap h x = 1` on `K`. -/
def HasNormalSeparation {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) : Prop :=
  ∀ {F K : Set X}, IsClosed F → IsClosed K → Disjoint F K →
    ∃ h ∈ nonnegCone A,
      (∀ x : X, (A.toContinuousMap h x).re ≤ 1) ∧
      (∀ x ∈ F, A.toContinuousMap h x = 0) ∧
      (∀ x ∈ K, A.toContinuousMap h x = 1)

theorem hasNormalSeparation_def {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) :
    HasNormalSeparation A ↔
      ∀ {F K : Set X}, IsClosed F → IsClosed K → Disjoint F K →
        ∃ h ∈ nonnegCone A,
          (∀ x : X, (A.toContinuousMap h x).re ≤ 1) ∧
          (∀ x ∈ F, A.toContinuousMap h x = 0) ∧
          (∀ x ∈ K, A.toContinuousMap h x = 1) :=
  Iff.rfl

/-- On a compact metric space `X`, `HasNormalSeparation A` yields a nonnegative strict peaking
function `h₀` at every point `x₀ : X` (lines 321–322). -/
theorem HasNormalSeparation.exists_nonneg_strict_peaking {X : Type u} [MetricSpace X]
    [CompactSpace X] {A : BanachFunctionAlgebra X} (hSep : HasNormalSeparation A) (x₀ : X) :
    ∃ h₀ ∈ A.peakingFunctionsAt x₀ ∩ nonnegCone A,
      ∀ x : X, A.toContinuousMap h₀ x = 1 → x = x₀ := by
  let U : ℕ → Set X := fun n ↦ Metric.ball x₀ (1 / ((n : ℝ) + 1))
  have hfn_ex : ∀ n : ℕ, ∃ fn ∈ nonnegCone A,
      (∀ x : X, (A.toContinuousMap fn x).re ≤ 1) ∧
      (∀ x ∉ U n, A.toContinuousMap fn x = 0) ∧
      A.toContinuousMap fn x₀ = 1 := by
    intro n
    have hF : IsClosed (U n)ᶜ := (Metric.isOpen_ball).isClosed_compl
    have hK : IsClosed ({x₀} : Set X) := isClosed_singleton
    have hdisj : Disjoint (U n)ᶜ ({x₀} : Set X) := by
      rw [Set.disjoint_singleton_right, mem_compl_iff, not_not]
      exact Metric.mem_ball_self (by positivity)
    obtain ⟨fn, hfn_nonneg, hfn_le1, hfn_F, hfn_K⟩ := hSep hF hK hdisj
    exact ⟨fn, hfn_nonneg, hfn_le1, fun x hx ↦ hfn_F x hx, hfn_K x₀ (mem_singleton x₀)⟩
  choose fn hfn_nonneg hfn_le1 hfn_out hfn_x₀ using hfn_ex
  have hfn_norm_pos : ∀ n : ℕ, 0 < ‖fn n‖ := by
    intro n
    rw [norm_pos_iff]
    intro h0
    have h1 := hfn_x₀ n
    rw [h0, map_zero, ContinuousMap.zero_apply] at h1
    exact zero_ne_one h1
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * ‖fn n‖⁻¹
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    dsimp [c]
    have hpos := hfn_norm_pos n
    positivity
  have hsum_A : Summable fun n : ℕ ↦ ((c n : ℝ) : ℂ) • fn n := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left (1 / 2 : ℝ)) fun n ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
    dsimp [c]
    rw [mul_assoc, inv_mul_cancel₀ (hfn_norm_pos n).ne', mul_one, pow_succ']
  let g_ser : A := ∑' n : ℕ, ((c n : ℝ) : ℂ) • fn n
  have heval_cont : ∀ x : X, Continuous (A.evalAlgHom x) := fun x ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom x) 1 fun y ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm _ x).trans (A.supNorm_le_norm y)
  have hg_apply : ∀ x : X, A.toContinuousMap g_ser x =
      ∑' n : ℕ, ((c n : ℝ) : ℂ) * A.toContinuousMap (fn n) x := by
    intro x
    have h1 := (hsum_A.hasSum.map (A.evalAlgHom x) (heval_cont x)).tsum_eq
    change A.evalAlgHom x g_ser = _
    rw [← h1]
    simp [BanachFunctionAlgebra.evalAlgHom_apply]
  have hsum_re : ∀ x : X, Summable fun n : ℕ ↦ c n * (A.toContinuousMap (fn n) x).re := by
    intro x
    have hs : Summable fun n : ℕ ↦ ((c n : ℝ) : ℂ) * A.toContinuousMap (fn n) x := by
      convert (hsum_A.hasSum.map (A.evalAlgHom x) (heval_cont x)).summable using 1
      ext n
      simp [BanachFunctionAlgebra.evalAlgHom_apply]
    simpa using Complex.reCLM.summable hs
  have hg_re : ∀ x : X, (A.toContinuousMap g_ser x).re =
      ∑' n : ℕ, c n * (A.toContinuousMap (fn n) x).re := by
    intro x
    have hs : Summable fun n : ℕ ↦ ((c n : ℝ) : ℂ) * A.toContinuousMap (fn n) x := by
      convert (hsum_A.hasSum.map (A.evalAlgHom x) (heval_cont x)).summable using 1
      ext n
      simp [BanachFunctionAlgebra.evalAlgHom_apply]
    rw [hg_apply x, Complex.re_tsum hs]
    simp
  have hg_im : ∀ x : X, (A.toContinuousMap g_ser x).im = 0 := by
    intro x
    have hs : Summable fun n : ℕ ↦ ((c n : ℝ) : ℂ) * A.toContinuousMap (fn n) x := by
      convert (hsum_A.hasSum.map (A.evalAlgHom x) (heval_cont x)).summable using 1
      ext n
      simp [BanachFunctionAlgebra.evalAlgHom_apply]
    rw [hg_apply x, Complex.im_tsum hs]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      (hfn_nonneg _ x).1, mul_zero, tsum_zero]
  set α : ℝ := ∑' n : ℕ, c n
  have hα_eq : α = (A.toContinuousMap g_ser x₀).re := by
    rw [hg_re x₀]
    refine tsum_congr fun n ↦ ?_
    rw [hfn_x₀ n, Complex.one_re, mul_one]
  have hα_pos : 0 < α := by
    have hs := hsum_re x₀
    have h0_le := hs.le_tsum 0 fun n _ ↦ mul_nonneg (hc_pos n).le (hfn_nonneg n x₀).2
    rw [hfn_x₀ 0, Complex.one_re, mul_one] at h0_le
    rw [hα_eq, hg_re x₀]
    exact lt_of_lt_of_le (hc_pos 0) h0_le
  let h₀ : A := ((α⁻¹ : ℝ) : ℂ) • g_ser
  have hh₀_x₀ : A.toContinuousMap h₀ x₀ = 1 := by
    apply Complex.ext
    · simp only [h₀, map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re]
      rw [← hα_eq]
      exact inv_mul_cancel₀ hα_pos.ne'
    · simp only [h₀, map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, hg_im x₀, mul_zero, zero_mul, add_zero,
        Complex.one_im]
  have hh₀_nonneg : h₀ ∈ nonnegCone A := by
    intro x
    simp only [h₀, map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hg_im x, mul_zero, zero_mul,
      add_zero, sub_zero]
    refine ⟨trivial, mul_nonneg (inv_nonneg.mpr hα_pos.le) ?_⟩
    rw [hg_re x]
    exact tsum_nonneg fun n ↦ mul_nonneg (hc_pos n).le (hfn_nonneg n x).2
  have hh₀_le1 : ∀ x : X, (A.toContinuousMap h₀ x).re ≤ 1 := by
    intro x
    simp only [h₀, map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hle_α : (A.toContinuousMap g_ser x).re ≤ α := by
      rw [hα_eq, hg_re x, hg_re x₀]
      refine (hsum_re x).tsum_le_tsum (fun n ↦ ?_) (hsum_re x₀)
      rw [hfn_x₀ n, Complex.one_re, mul_one]
      exact mul_le_of_le_one_right (hc_pos n).le (hfn_le1 n x)
    calc α⁻¹ * (A.toContinuousMap g_ser x).re
        ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hle_α (inv_nonneg.mpr hα_pos.le)
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  refine ⟨h₀, ⟨⟨hh₀_x₀, fun x ↦ ?_⟩, hh₀_nonneg⟩, fun x hx1 ↦ ?_⟩
  · by_cases hx_eq : A.toContinuousMap h₀ x = 1
    · exact Or.inr hx_eq
    · left
      rw [Metric.mem_ball, dist_zero_right]
      have hre_lt : (A.toContinuousMap h₀ x).re < 1 := by
        rcases lt_or_eq_of_le (hh₀_le1 x) with hlt | heq
        · exact hlt
        · exfalso
          apply hx_eq
          exact Complex.ext heq ((hh₀_nonneg x).1.trans Complex.one_im.symm)
      have hnorm_eq : ‖A.toContinuousMap h₀ x‖ = (A.toContinuousMap h₀ x).re := by
        have hcomp : A.toContinuousMap h₀ x = ((A.toContinuousMap h₀ x).re : ℂ) :=
          Complex.ext (Complex.ofReal_re ((A.toContinuousMap h₀ x).re)).symm (hh₀_nonneg x).1
        conv_lhs => rw [hcomp]
        rw [Complex.norm_real, Real.norm_of_nonneg (hh₀_nonneg x).2]
      rw [hnorm_eq]
      exact hre_lt
  · have hre_eq : (A.toContinuousMap g_ser x).re = α := by
      have h1 := congrArg Complex.re hx1
      simp only [h₀, map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at h1
      have h2 := congrArg (fun t ↦ α * t) h1
      dsimp at h2
      rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, mul_one] at h2
      exact h2
    have hdiff_sum : Summable fun n : ℕ ↦ c n * (1 - (A.toContinuousMap (fn n) x).re) := by
      have hs0 : Summable c := by
        convert hsum_re x₀ using 1
        ext n
        rw [hfn_x₀ n, Complex.one_re, mul_one]
      have hrew : (fun n : ℕ ↦ c n * (1 - (A.toContinuousMap (fn n) x).re)) =
          fun n : ℕ ↦ c n - c n * (A.toContinuousMap (fn n) x).re := funext fun n ↦ by ring
      rw [hrew]
      exact hs0.sub (hsum_re x)
    have hdiff_tsum : (∑' n : ℕ, c n * (1 - (A.toContinuousMap (fn n) x).re)) = 0 := by
      have hs0 : Summable c := by
        convert hsum_re x₀ using 1
        ext n
        rw [hfn_x₀ n, Complex.one_re, mul_one]
      have hrew : (fun n : ℕ ↦ c n * (1 - (A.toContinuousMap (fn n) x).re)) =
          fun n : ℕ ↦ c n - c n * (A.toContinuousMap (fn n) x).re := funext fun n ↦ by ring
      rw [hrew, hs0.tsum_sub (hsum_re x), ← hg_re x, hre_eq, sub_self]
    have hmem_all : ∀ n : ℕ, x ∈ U n := by
      intro n
      by_contra hnotU
      have h0 : c n * (1 - (A.toContinuousMap (fn n) x).re) = 0 := by
        refine le_antisymm ?_ (mul_nonneg (hc_pos n).le (by linarith [hfn_le1 n x]))
        calc c n * (1 - (A.toContinuousMap (fn n) x).re)
            ≤ ∑' m : ℕ, c m * (1 - (A.toContinuousMap (fn m) x).re) :=
              hdiff_sum.le_tsum n fun m _ ↦ mul_nonneg (hc_pos m).le (by linarith [hfn_le1 m x])
          _ = 0 := hdiff_tsum
      have hfnx : A.toContinuousMap (fn n) x = 0 := hfn_out n x hnotU
      rw [hfnx, Complex.zero_re, sub_zero, mul_one] at h0
      exact (hc_pos n).ne' h0
    have hdist0 : dist x x₀ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hball : dist x x₀ < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hmem_all n)
      linarith
    exact dist_eq_zero.mp hdist0

/-- Every point of a compact metric space `X` is a peak point of `A` when
`HasNormalSeparation A` holds. -/
theorem HasNormalSeparation.isPeakPoint {X : Type u} [MetricSpace X] [CompactSpace X]
    {A : BanachFunctionAlgebra X} (hSep : HasNormalSeparation A) (x₀ : X) :
    A.isPeakPoint x₀ := by
  obtain ⟨h₀, ⟨hh₀_peak, _⟩, hh₀_uniq⟩ := hSep.exists_nonneg_strict_peaking x₀
  exact ⟨h₀, hh₀_peak, hh₀_uniq⟩

/-- `A.choquetBoundary = Set.univ` when `HasNormalSeparation A` holds on a compact metric space
`X` (line 322). -/
theorem HasNormalSeparation.choquetBoundary_eq_univ {X : Type u} [MetricSpace X] [CompactSpace X]
    {A : BanachFunctionAlgebra X} (hSep : HasNormalSeparation A) :
    A.choquetBoundary = Set.univ := by
  ext x₀
  simp only [mem_univ, iff_true]
  exact A.strongBoundary_subset_choquetBoundary
    (A.isPeakPoint_mem_strongBoundary (hSep.isPeakPoint x₀))

/-- Core modulus-equality step in the proof of Theorem 3.10 (lines 333–353): under
`HasNormalSeparation A` and `Continuous φ ∨ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}`,
every `f : A` with `‖φ f‖ = ‖A.toContinuousMap f (associatedPoint A hA hφ)‖` satisfies
`φ f = A.toContinuousMap f (associatedPoint A hA hφ)`. -/
theorem HasNormalSeparation.apply_eq_eval_of_norm_apply_eq_eval {X : Type u} [MetricSpace X]
    [CompactSpace X] (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hSep : HasNormalSeparation A) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ)
    (hcase : Continuous φ ∨ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0})
    (f : A) (hnorm : ‖φ f‖ = ‖A.toContinuousMap f (associatedPoint A hA hφ)‖) :
    φ f = A.toContinuousMap f (associatedPoint A hA hφ) := by
  set x₀ := associatedPoint A hA hφ
  have hch : A.choquetBoundary = Set.univ := hSep.choquetBoundary_eq_univ
  by_cases hfx₀ : A.toContinuousMap f x₀ = 0
  · rw [hfx₀, norm_zero, norm_eq_zero] at hnorm
    exact hnorm.trans hfx₀.symm
  · set c : ℂ := A.toContinuousMap f x₀
    let ftilde : A := c⁻¹ • f
    have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
      simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hfx₀
    have hφ_c : φ (algebraMap ℂ A c) = c := by
      have h1 : φ (algebraMap ℂ A c) ∈ spectrum ℂ (algebraMap ℂ A c) := hφ.1 _
      rw [spectrum.mem_iff] at h1
      by_contra hne
      have hunit : IsUnit (algebraMap ℂ A (φ (algebraMap ℂ A c) - c)) :=
        RingHom.isUnit_map (algebraMap ℂ A) (IsUnit.mk0 _ (sub_ne_zero.mpr hne))
      rw [map_sub] at hunit
      exact h1 hunit
    have hφ_f_eq : φ f = c * φ ftilde := by
      calc φ f = φ (algebraMap ℂ A c * ftilde) := by
            congr 1
            simp only [ftilde, Algebra.smul_def, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hfx₀, map_one, one_mul]
        _ = φ (algebraMap ℂ A c) * φ ftilde := hφ.2 _ _
        _ = c * φ ftilde := by rw [hφ_c]
    set ζ : ℂ := φ ftilde
    have hζ_norm : ‖ζ‖ = 1 := by
      have h1 : ‖c‖ * ‖ζ‖ = ‖c‖ := by
        calc ‖c‖ * ‖ζ‖ = ‖c * ζ‖ := (norm_mul c ζ).symm
          _ = ‖φ f‖ := by rw [← hφ_f_eq]
          _ = ‖c‖ := hnorm
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hfx₀) (h1.trans (mul_one ‖c‖).symm)
    obtain ⟨h₀, ⟨hh₀_peak, hh₀_nonneg⟩, hh₀_uniq⟩ := hSep.exists_nonneg_strict_peaking x₀
    have hφ_h₀ : φ h₀ = 1 :=
      (apply_eq_eval_of_mem_nonnegCone A hA hch hφ hcase hh₀_nonneg).trans hh₀_peak.1
    let K : Set X := {x : X | ‖A.toContinuousMap ftilde x‖ ≤ 1}
    have hK_closed : IsClosed K :=
      isClosed_le (A.toContinuousMap ftilde).continuous.norm continuous_const
    have hx₀_K : x₀ ∈ K := by
      change ‖A.toContinuousMap ftilde x₀‖ ≤ 1
      rw [hftilde_x₀, norm_one]
    have hhn_ex : ∀ n : ℕ, ∃ hn ∈ nonnegCone A,
        (∀ x : X, (A.toContinuousMap hn x).re ≤ 1) ∧
        (∀ x : X, 1 + 1 / ((n : ℝ) + 1) ≤ ‖A.toContinuousMap ftilde x‖ →
          A.toContinuousMap hn x = 0) ∧
        (∀ x ∈ K, A.toContinuousMap hn x = 1) := by
      intro n
      let Fn : Set X := {x : X | 1 + 1 / ((n : ℝ) + 1) ≤ ‖A.toContinuousMap ftilde x‖}
      have hFn_closed : IsClosed Fn :=
        isClosed_le continuous_const (A.toContinuousMap ftilde).continuous.norm
      have hdisj : Disjoint Fn K := by
        rw [Set.disjoint_left]
        intro x hxF hxK
        have h1 : 1 + 1 / ((n : ℝ) + 1) ≤ ‖A.toContinuousMap ftilde x‖ := hxF
        have h2 : ‖A.toContinuousMap ftilde x‖ ≤ 1 := hxK
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact hSep hFn_closed hK_closed hdisj
    choose hn hhn_nonneg hhn_le1 hhn_F hhn_K using hhn_ex
    let gn : ℕ → A := fun n ↦ h₀ * hn n
    have hgn_nonneg : ∀ n : ℕ, gn n ∈ nonnegCone A := fun n ↦
      mul_mem_nonnegCone hh₀_nonneg (hhn_nonneg n)
    have hgn_x₀ : ∀ n : ℕ, A.toContinuousMap (gn n) x₀ = 1 := fun n ↦ by
      change A.toContinuousMap (h₀ * hn n) x₀ = 1
      rw [map_mul, ContinuousMap.mul_apply, hh₀_peak.1, hhn_K n x₀ hx₀_K, mul_one]
    have hφ_gn : ∀ n : ℕ, φ (gn n) = 1 := fun n ↦
      (apply_eq_eval_of_mem_nonnegCone A hA hch hφ hcase (hgn_nonneg n)).trans (hgn_x₀ n)
    have hspec_n : ∀ n : ℕ, ∃ x : X,
        ζ = A.toContinuousMap (gn n) x * A.toContinuousMap ftilde x := by
      intro n
      have hmem : φ (gn n * ftilde) ∈ spectrum ℂ (gn n * ftilde) := hφ.1 _
      rw [spectrum_eq_range A hA] at hmem
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, ?_⟩
      calc ζ = 1 * ζ := (one_mul ζ).symm
        _ = φ (gn n) * φ ftilde := by rw [hφ_gn n]
        _ = φ (gn n * ftilde) := (hφ.2 _ _).symm
        _ = A.toContinuousMap (gn n * ftilde) x := hx.symm
        _ = A.toContinuousMap (gn n) x * A.toContinuousMap ftilde x := by
            rw [map_mul, ContinuousMap.mul_apply]
    choose xn hxn using hspec_n
    have hζ_eq_one : ζ = 1 := by
      by_cases hex_le1 : ∃ n₀ : ℕ, ‖A.toContinuousMap ftilde (xn n₀)‖ ≤ 1
      · obtain ⟨n₀, hn₀⟩ := hex_le1
        have hhn₀_val : A.toContinuousMap (hn n₀) (xn n₀) = 1 := hhn_K n₀ (xn n₀) hn₀
        have hgn₀_val : A.toContinuousMap (gn n₀) (xn n₀) = A.toContinuousMap h₀ (xn n₀) := by
          change A.toContinuousMap (h₀ * hn n₀) (xn n₀) = _
          rw [map_mul, ContinuousMap.mul_apply, hhn₀_val, mul_one]
        have hnorm1 : ‖A.toContinuousMap h₀ (xn n₀)‖ * ‖A.toContinuousMap ftilde (xn n₀)‖ = 1 := by
          have h := congrArg norm (hxn n₀)
          rw [hζ_norm, hgn₀_val, norm_mul] at h
          exact h.symm
        have hh₀_le : ‖A.toContinuousMap h₀ (xn n₀)‖ ≤ 1 := by
          rcases hh₀_peak.2 (xn n₀) with hball | hone
          · rw [Metric.mem_ball, dist_zero_right] at hball
            exact hball.le
          · rw [mem_singleton_iff] at hone
            rw [hone, norm_one]
        have hh₀_norm1 : ‖A.toContinuousMap h₀ (xn n₀)‖ = 1 := by
          nlinarith [norm_nonneg (A.toContinuousMap h₀ (xn n₀)),
            norm_nonneg (A.toContinuousMap ftilde (xn n₀))]
        have hh₀_val1 : A.toContinuousMap h₀ (xn n₀) = 1 := by
          rcases hh₀_peak.2 (xn n₀) with hball | hone
          · rw [Metric.mem_ball, dist_zero_right, hh₀_norm1] at hball
            linarith
          · exact mem_singleton_iff.mp hone
        have hxn₀_eq : xn n₀ = x₀ := hh₀_uniq (xn n₀) hh₀_val1
        rw [hxn n₀, hxn₀_eq, hgn_x₀ n₀, hftilde_x₀, mul_one]
      · push Not at hex_le1
        have h_lt_n : ∀ n : ℕ,
            ‖A.toContinuousMap ftilde (xn n)‖ < 1 + 1 / ((n : ℝ) + 1) := by
          intro n
          by_contra hge
          push Not at hge
          have h0 := hhn_F n (xn n) hge
          have hζ0 : ζ = 0 := by
            rw [hxn n]
            change A.toContinuousMap (h₀ * hn n) (xn n) * A.toContinuousMap ftilde (xn n) = 0
            rw [map_mul, ContinuousMap.mul_apply, h0, mul_zero, zero_mul]
          rw [hζ0, norm_zero] at hζ_norm
          exact zero_ne_one hζ_norm
        obtain ⟨x_lim, _, ψ, hψ_mono, hψ_lim⟩ :=
          isCompact_univ.tendsto_subseq (fun n : ℕ ↦ mem_univ (xn n))
        have hh₀_lim : Tendsto (fun k ↦ A.toContinuousMap h₀ (xn (ψ k))) atTop
            (𝓝 (A.toContinuousMap h₀ x_lim)) :=
          ((A.toContinuousMap h₀).continuous.tendsto x_lim).comp hψ_lim
        have h_one_le : 1 ≤ ‖A.toContinuousMap h₀ x_lim‖ := by
          have h_rhs : Tendsto (fun k : ℕ ↦ ‖A.toContinuousMap h₀ (xn (ψ k))‖ *
              (1 + 1 / (((ψ k : ℝ)) + 1))) atTop (𝓝 (‖A.toContinuousMap h₀ x_lim‖ * (1 + 0))) := by
            refine hh₀_lim.norm.mul (tendsto_const_nhds.add ?_)
            have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            exact h1.comp hψ_mono.tendsto_atTop
          rw [add_zero, mul_one] at h_rhs
          refine le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs ?_
          filter_upwards with k
          have hhn_norm : ‖A.toContinuousMap (hn (ψ k)) (xn (ψ k))‖ ≤ 1 := by
            have hcomp : A.toContinuousMap (hn (ψ k)) (xn (ψ k)) =
                ((A.toContinuousMap (hn (ψ k)) (xn (ψ k))).re : ℂ) :=
              Complex.ext rfl (hhn_nonneg (ψ k) (xn (ψ k))).1
            rw [hcomp, Complex.norm_real, Real.norm_of_nonneg (hhn_nonneg (ψ k) (xn (ψ k))).2]
            exact hhn_le1 (ψ k) (xn (ψ k))
          have h1 : 1 = ‖A.toContinuousMap h₀ (xn (ψ k))‖ *
              ‖A.toContinuousMap (hn (ψ k)) (xn (ψ k))‖ *
              ‖A.toContinuousMap ftilde (xn (ψ k))‖ := by
            have h := congrArg norm (hxn (ψ k))
            rw [hζ_norm] at h
            simpa [gn, norm_mul, mul_assoc] using h
          have hle1 : ‖A.toContinuousMap h₀ (xn (ψ k))‖ *
              ‖A.toContinuousMap (hn (ψ k)) (xn (ψ k))‖ ≤
              ‖A.toContinuousMap h₀ (xn (ψ k))‖ := by
            simpa using mul_le_mul_of_nonneg_left hhn_norm (norm_nonneg _)
          calc (1 : ℝ)
              = ‖A.toContinuousMap h₀ (xn (ψ k))‖ *
                  ‖A.toContinuousMap (hn (ψ k)) (xn (ψ k))‖ *
                  ‖A.toContinuousMap ftilde (xn (ψ k))‖ := h1
            _ ≤ ‖A.toContinuousMap h₀ (xn (ψ k))‖ * (1 + 1 / (((ψ k : ℝ)) + 1)) :=
                mul_le_mul hle1 (h_lt_n (ψ k)).le (norm_nonneg _) (norm_nonneg _)
        have hh₀_lim_val : A.toContinuousMap h₀ x_lim = 1 := by
          rcases hh₀_peak.2 x_lim with hball | hone
          · rw [Metric.mem_ball, dist_zero_right] at hball
            linarith
          · exact mem_singleton_iff.mp hone
        have hxlim_eq : x_lim = x₀ := hh₀_uniq x_lim hh₀_lim_val
        rw [hxlim_eq] at hψ_lim
        have hftilde_lim : Tendsto (fun k ↦ A.toContinuousMap ftilde (xn (ψ k))) atTop (𝓝 1) := by
          rw [← hftilde_x₀]
          exact ((A.toContinuousMap ftilde).continuous.tendsto x₀).comp hψ_lim
        have hgn_lim : Tendsto (fun k ↦ A.toContinuousMap (gn (ψ k)) (xn (ψ k))) atTop (𝓝 ζ) := by
          have heq : (fun k ↦ A.toContinuousMap (gn (ψ k)) (xn (ψ k))) =
              fun k ↦ ζ / A.toContinuousMap ftilde (xn (ψ k)) := by
            ext k
            have hne : A.toContinuousMap ftilde (xn (ψ k)) ≠ 0 := by
              rw [← norm_ne_zero_iff]
              linarith [hex_le1 (ψ k)]
            rw [hxn (ψ k), mul_div_cancel_right₀ _ hne]
          rw [heq]
          have hdiv : Tendsto (fun k ↦ ζ / A.toContinuousMap ftilde (xn (ψ k)))
              atTop (𝓝 (ζ / 1)) :=
            (tendsto_const_nhds (x := ζ)).div hftilde_lim one_ne_zero
          rwa [div_one] at hdiv
        have hζ_im : ζ.im = 0 := by
          have hlim_im : Tendsto (fun k ↦ (A.toContinuousMap (gn (ψ k)) (xn (ψ k))).im)
              atTop (𝓝 ζ.im) :=
            Complex.continuous_im.continuousAt.tendsto.comp hgn_lim
          have hzero : (fun k ↦ (A.toContinuousMap (gn (ψ k)) (xn (ψ k))).im) = fun _ ↦ 0 :=
            funext fun k ↦ (hgn_nonneg (ψ k) (xn (ψ k))).1
          rw [hzero] at hlim_im
          exact tendsto_nhds_unique hlim_im tendsto_const_nhds
        have hζ_re_nonneg : 0 ≤ ζ.re := by
          have hlim_re : Tendsto (fun k ↦ (A.toContinuousMap (gn (ψ k)) (xn (ψ k))).re)
              atTop (𝓝 ζ.re) :=
            Complex.continuous_re.continuousAt.tendsto.comp hgn_lim
          exact ge_of_tendsto' hlim_re fun k ↦ (hgn_nonneg (ψ k) (xn (ψ k))).2
        have hζ_eq_re : ζ = (ζ.re : ℂ) := Complex.ext rfl hζ_im
        have hre_abs : |ζ.re| = 1 := by
          rw [hζ_eq_re, Complex.norm_real, Real.norm_eq_abs] at hζ_norm
          exact hζ_norm
        rw [abs_of_nonneg hζ_re_nonneg] at hre_abs
        exact Complex.ext hre_abs hζ_im
    rw [hφ_f_eq, hζ_eq_one, mul_one]

/-- **Theorem 3.10**: let `A` be a natural Banach function algebra on a
compact metric space `X` satisfying `HasNormalSeparation A`, and let `φ : A → ℂ` be a
multiplicative spectral function. If either `Continuous φ` or
`(1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}`, then
`φ f = A.toContinuousMap f (associatedPoint A hA hφ)` for every unit `f = (u : A)` (`u : Aˣ`)
and for every `f : A` whose pointwise complex conjugate lies in `A`. -/
theorem theorem_main2 {X : Type u} [MetricSpace X] [CompactSpace X]
    (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (hSep : HasNormalSeparation A)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ)
    (hcase : Continuous φ ∨ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}) :
    (∀ u : Aˣ, φ u = A.toContinuousMap u (associatedPoint A hA hφ)) ∧
    (∀ f : A, (∃ f_conj : A,
      ∀ x : X, A.toContinuousMap f_conj x = star (A.toContinuousMap f x)) →
      φ f = A.toContinuousMap f (associatedPoint A hA hφ)) := by
  set x₀ := associatedPoint A hA hφ
  have hch : A.choquetBoundary = Set.univ := hSep.choquetBoundary_eq_univ
  refine ⟨fun u ↦ ?_, fun f hf_conj ↦ ?_⟩
  · exact hSep.apply_eq_eval_of_norm_apply_eq_eval A hA hφ hcase (u : A)
      (norm_apply_eq_eval_associatedPoint_of_isUnit A hA hch hφ u)
  · by_cases hfx₀ : A.toContinuousMap f x₀ = 0
    · have hle := norm_apply_le_eval_associatedPoint A hA hch hφ f
      rw [hfx₀, norm_zero] at hle
      exact (norm_le_zero_iff.mp hle).trans hfx₀.symm
    · obtain ⟨f_conj, hf_conj_spec⟩ := hf_conj
      set c : ℂ := A.toContinuousMap f x₀
      let ftilde : A := c⁻¹ • f
      let ftilde_conj : A := (star c)⁻¹ • f_conj
      have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
        simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hfx₀
      have hftilde_conj_apply : ∀ x : X,
          A.toContinuousMap ftilde_conj x = star (A.toContinuousMap ftilde x) := by
        intro x
        simp only [ftilde_conj, ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
          hf_conj_spec x, star_mul', star_inv₀]
      have hprod_nonneg : ftilde * ftilde_conj ∈ nonnegCone A := by
        intro x
        rw [map_mul, ContinuousMap.mul_apply, hftilde_conj_apply x, Complex.star_def,
          Complex.mul_conj]
        exact ⟨by simp, Complex.normSq_nonneg _⟩
      have hprod_x₀ : A.toContinuousMap (ftilde * ftilde_conj) x₀ = 1 := by
        rw [map_mul, ContinuousMap.mul_apply, hftilde_conj_apply x₀, hftilde_x₀, star_one, mul_one]
      have hφ_prod : φ (ftilde * ftilde_conj) = 1 :=
        (apply_eq_eval_of_mem_nonnegCone A hA hch hφ hcase hprod_nonneg).trans hprod_x₀
      have hnorm_ftilde : ‖φ ftilde‖ = 1 := by
        have hle1 : ‖φ ftilde‖ ≤ 1 := by
          have h := norm_apply_le_eval_associatedPoint A hA hch hφ ftilde
          change ‖φ ftilde‖ ≤ ‖A.toContinuousMap ftilde x₀‖ at h
          rw [hftilde_x₀, norm_one] at h
          exact h
        have hle2 : ‖φ ftilde_conj‖ ≤ 1 := by
          have h := norm_apply_le_eval_associatedPoint A hA hch hφ ftilde_conj
          change ‖φ ftilde_conj‖ ≤ ‖A.toContinuousMap ftilde_conj x₀‖ at h
          rw [hftilde_conj_apply x₀, hftilde_x₀, star_one, norm_one] at h
          exact h
        have hmul_norm : ‖φ ftilde‖ * ‖φ ftilde_conj‖ = 1 := by
          rw [← norm_mul, ← hφ.2 ftilde ftilde_conj, hφ_prod, norm_one]
        nlinarith [norm_nonneg (φ ftilde), norm_nonneg (φ ftilde_conj)]
      have hφ_ftilde : φ ftilde = 1 := by
        have h := hSep.apply_eq_eval_of_norm_apply_eq_eval A hA hφ hcase ftilde
          (by rw [hnorm_ftilde, hftilde_x₀, norm_one])
        exact h.trans hftilde_x₀
      have hφ_c : φ (algebraMap ℂ A c) = c := by
        have h1 : φ (algebraMap ℂ A c) ∈ spectrum ℂ (algebraMap ℂ A c) := hφ.1 _
        rw [spectrum.mem_iff] at h1
        by_contra hne
        have hunit : IsUnit (algebraMap ℂ A (φ (algebraMap ℂ A c) - c)) :=
          RingHom.isUnit_map (algebraMap ℂ A) (IsUnit.mk0 _ (sub_ne_zero.mpr hne))
        rw [map_sub] at hunit
        exact h1 hunit
      calc φ f = φ (algebraMap ℂ A c * ftilde) := by
            congr 1
            simp only [ftilde, Algebra.smul_def, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hfx₀, map_one, one_mul]
        _ = φ (algebraMap ℂ A c) * φ ftilde := hφ.2 _ _
        _ = c * 1 := by rw [hφ_c, hφ_ftilde]
        _ = A.toContinuousMap f x₀ := mul_one c

end NormalSeparation

end Papers.arxiv_2605_04575
