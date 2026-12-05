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

public import PaperLib.Analysis.BanachAlgebra.FunctionAlgebra
public import PaperLib.Analysis.BanachAlgebra.Maouche

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Spectrum, Peaking Functions, and Kernel Dichotomy on Natural Banach Function Algebras

This module formalizes the foundational results of Section 2 and Proposition 3.1 of
N. Bayati and F. Sady, *Multiplicative spectral functions on some Banach function algebras*
(`arXiv:2605.04575`):

* **Nonnegative cone and spectrum identification** (`nonnegCone`, `spectrum_eq_range`): for a
  natural Banach function algebra `A` on a compact Hausdorff space `X`, the spectrum of every
  `f : A` coincides with its range `Set.range (A.toContinuousMap f)`.
* **Associated point of a multiplicative spectral function** (`associatedPoint`,
  `associatedPoint_spec`, `associatedPoint_unique`): combining Maouche's theorem
  (`NormedAlgebra.maouche_theorem`) with naturality of `A` yields a unique `x₀ : X` such that
  `φ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f x₀)` for all `f : A`.
* **Strong boundary peaking approximation and infimum characterization**
  (`exists_peakingFunction_lt_of_mem_strongBoundary`,
  `norm_eval_eq_sInf_norm_mul_peaking_exp`, Lemma 2.1): for every `x₀ ∈ A.choquetBoundary` and
  `f : A`, `‖A.toContinuousMap f x₀‖` equals the infimum of
  `‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖` over
  `h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩ Set.range NormedSpace.exp`.
* **Bishop property** (`HasBishopProperty`, Definition 3.5) and proof that every uniform algebra
  satisfies the Bishop property (`IsUniformAlgebra.hasBishopProperty`).
* **Kernel dichotomy and unit rigidity** (`norm_apply_le_eval_associatedPoint`,
  `norm_apply_eq_eval_associatedPoint_of_isUnit`, `unique_point_norm_apply_le`,
  `ker_eq_ker_evalAlgHom_or_one_mem_span_ker`,
  `IsUniformAlgebra.apply_unit_eq_eval_associatedPoint`, Proposition 3.1).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_04575

section SpectrumAndCone

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The cone `A₊` of pointwise nonnegative real-valued functions in a Banach function algebra
`A` on `X`. -/
def nonnegCone (A : BanachFunctionAlgebra X) : Set A :=
  {f : A | ∀ x : X, (A.toContinuousMap f x).im = 0 ∧ 0 ≤ (A.toContinuousMap f x).re}

/-- Definitional unfolding of `nonnegCone`. -/
theorem nonnegCone_def (A : BanachFunctionAlgebra X) :
    nonnegCone A =
      {f : A | ∀ x : X, (A.toContinuousMap f x).im = 0 ∧ 0 ≤ (A.toContinuousMap f x).re} :=
  rfl

@[simp, grind =]
theorem mem_nonnegCone_iff (A : BanachFunctionAlgebra X) (f : A) :
    f ∈ nonnegCone A ↔
      ∀ x : X, (A.toContinuousMap f x).im = 0 ∧ 0 ≤ (A.toContinuousMap f x).re :=
  Iff.rfl

theorem one_mem_nonnegCone (A : BanachFunctionAlgebra X) : (1 : A) ∈ nonnegCone A := by
  intro x
  simp

theorem add_mem_nonnegCone {A : BanachFunctionAlgebra X} {f g : A}
    (hf : f ∈ nonnegCone A) (hg : g ∈ nonnegCone A) : f + g ∈ nonnegCone A := by
  intro x
  simp only [map_add, ContinuousMap.add_apply, Complex.add_im, Complex.add_re]
  exact ⟨by linarith [(hf x).1, (hg x).1], add_nonneg (hf x).2 (hg x).2⟩

theorem mul_mem_nonnegCone {A : BanachFunctionAlgebra X} {f g : A}
    (hf : f ∈ nonnegCone A) (hg : g ∈ nonnegCone A) : f * g ∈ nonnegCone A := by
  intro x
  simp only [map_mul, ContinuousMap.mul_apply, Complex.mul_im, Complex.mul_re,
    (hf x).1, (hg x).1, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg (hf x).2 (hg x).2⟩

theorem smul_nonneg_mem_nonnegCone {A : BanachFunctionAlgebra X} {c : ℝ} (hc : 0 ≤ c) {f : A}
    (hf : f ∈ nonnegCone A) : (c : ℂ) • f ∈ nonnegCone A := by
  intro x
  simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, (hf x).1, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg hc (hf x).2⟩

/-- Point evaluation of `NormedSpace.exp f` at `x : X` equals
`Complex.exp (A.toContinuousMap f x)`. -/
theorem evalAlgHom_exp (A : BanachFunctionAlgebra X) (x : X) (f : A) :
    A.evalAlgHom x (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f x) := by
  let L : A →L[ℂ] ℂ :=
    LinearMap.mkContinuous (A.evalAlgHom x).toLinearMap 1 fun y ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm _ x).trans (A.supNorm_le_norm y)
  have hL : ∀ y : A, L y = A.toContinuousMap y x := fun _ ↦ rfl
  rw [NormedSpace.exp_eq_tsum ℂ]
  change L (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • f ^ n) = _
  rw [L.map_tsum (NormedSpace.expSeries_summable' f), Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum ℂ]
  congr 1; ext n
  rw [map_smul, hL, map_pow, ContinuousMap.pow_apply]

/-- For a natural Banach function algebra `A` on a compact Hausdorff space `X`, the spectrum of
every element `f : A` equals its pointwise range `Set.range (A.toContinuousMap f)`. -/
theorem spectrum_eq_range (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (f : A) :
    spectrum ℂ f = Set.range (A.toContinuousMap f) := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rw [spectrum.mem_iff] at hz
    have hne_top : Ideal.span {algebraMap ℂ A z - f} ≠ ⊤ := by
      rwa [ne_eq, Ideal.span_singleton_eq_top]
    obtain ⟨M, _, hle⟩ := Ideal.exists_le_maximal _ hne_top
    have hmem : algebraMap ℂ A z - f ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
    let ψ : A →ₐ[ℂ] ℂ :=
      { toFun := M.toCharacterSpace
        map_one' := map_one M.toCharacterSpace
        map_mul' := map_mul M.toCharacterSpace
        map_zero' := map_zero M.toCharacterSpace
        map_add' := map_add M.toCharacterSpace
        commutes' := fun r ↦ AlgHomClass.commutes M.toCharacterSpace r }
    have hchar : ψ (algebraMap ℂ A z - f) = 0 :=
      Ideal.toCharacterSpace_apply_eq_zero_of_mem M hmem
    have hval : ψ f = z := by
      have hsub := map_sub ψ (algebraMap ℂ A z) f
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hchar] at hsub
      exact (sub_eq_zero.mp hsub.symm).symm
    obtain ⟨x, hx⟩ := hA ψ
    exact ⟨x, (hx f).symm.trans hval⟩
  · rintro ⟨x, rfl⟩
    have hsub : spectrum ℂ (A.evalAlgHom x f) ⊆ spectrum ℂ f :=
      AlgHom.spectrum_apply_subset (A.evalAlgHom x) f
    refine hsub ?_
    rw [BanachFunctionAlgebra.evalAlgHom_apply, spectrum.mem_iff]
    simp

/-- For a multiplicative spectral function `φ : A → ℂ` on a natural Banach function algebra `A`,
there exists a unique point `x₀ : X` such that `φ (exp f) = exp (f x₀)` for all `f : A`. -/
theorem existsUnique_associatedPoint (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ∃! x₀ : X, ∀ f : A,
      φ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f x₀) := by
  obtain ⟨ψ, ⟨hψ_eq, _⟩⟩ := NormedAlgebra.maouche_theorem hφ
  obtain ⟨x₀, hx₀⟩ := hA ψ
  refine ⟨x₀, fun f ↦ ?_, fun y hy ↦ ?_⟩
  · rw [NormedAlgebra.IsMultiplicativeSpectral.apply_exp_eq hφ f, ← Complex.exp_eq_exp_ℂ]
    congr 1
    have hchoose : (NormedAlgebra.maouche_theorem hφ).choose = ψ :=
      ((NormedAlgebra.maouche_theorem hφ).choose_spec.2 ψ hψ_eq).symm
    rw [hchoose, hx₀]
  · refine BanachFunctionAlgebra.IsNatural.unique_point A ψ (fun f ↦ ?_) hx₀
    by_contra hne
    have hne' : ψ f ≠ A.toContinuousMap f y := hne
    have hre_eq : ∀ u : A, (A.toContinuousMap u y).re = (A.toContinuousMap u x₀).re := by
      intro u
      have h1 := hy u
      rw [NormedAlgebra.IsMultiplicativeSpectral.apply_exp_eq hφ u, ← Complex.exp_eq_exp_ℂ] at h1
      have hchoose : (NormedAlgebra.maouche_theorem hφ).choose = ψ :=
        ((NormedAlgebra.maouche_theorem hφ).choose_spec.2 ψ hψ_eq).symm
      rw [hchoose, hx₀] at h1
      have hnorm := congrArg norm h1
      simp only [Complex.norm_exp] at hnorm
      exact (Real.exp_injective hnorm).symm
    have hre := hre_eq f
    have him := hre_eq ((-Complex.I) • f)
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.neg_re, Complex.I_re, zero_mul, Complex.I_im,
      neg_mul, one_mul, zero_sub, neg_inj] at him
    rw [hx₀ f] at hne'
    exact hne' (Complex.ext hre him).symm

/-- The unique point `x₀ : X` associated to a multiplicative spectral function `φ : A → ℂ` on
a natural Banach function algebra `A`, characterized by `φ (exp f) = exp (f x₀)`. -/
def associatedPoint (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) : X :=
  (existsUnique_associatedPoint A hA hφ).choose

/-- Fundamental exponential evaluation identity at `associatedPoint`:
`φ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f (associatedPoint A hA hφ))`. -/
theorem associatedPoint_spec (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (f : A) :
    φ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f (associatedPoint A hA hφ)) :=
  (existsUnique_associatedPoint A hA hφ).choose_spec.1 f

/-- Uniqueness of `associatedPoint`: any point `x : X` satisfying
`φ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f x)` for all `f : A` equals
`associatedPoint A hA hφ`. -/
theorem associatedPoint_unique (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) {x : X}
    (hx : ∀ f : A, φ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f x)) :
    x = associatedPoint A hA hφ :=
  (existsUnique_associatedPoint A hA hφ).choose_spec.2 x hx

end SpectrumAndCone

section PeakingAndLemma2_1

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private lemma half_one_add_mem_ball_or_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 / 2 : ℂ) * (1 + z) ∈ Metric.ball (0 : ℂ) 1 ∪ {1} := by
  by_cases hz1 : z = 1
  · subst hz1
    right
    simp only [mem_singleton_iff]
    ring
  · left
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_div, norm_one,
      Complex.norm_ofNat]
    have hre_lt : z.re < 1 := by
      rcases lt_or_eq_of_le ((Complex.re_le_norm z).trans hz) with hlt | heq
      · exact hlt
      · exfalso
        apply hz1
        have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        rw [Complex.sq_norm, Complex.normSq_apply, heq] at hsq
        have him0 : z.im = 0 := by nlinarith
        exact Complex.ext heq him0
    have hsq : ‖1 + z‖ ^ 2 < 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, zero_add]
      have hzsq : z.re * z.re + z.im * z.im ≤ 1 := by
        have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        rwa [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    have hnorm_lt : ‖1 + z‖ < 2 := by
      nlinarith [norm_nonneg (1 + z)]
    linarith

/-- Section 2 (line 130): for any strong boundary point `x₀ ∈ A.strongBoundary`, open neighborhood
`U ∈ 𝓝 x₀`, and `ε > 0`, there exists a peaking function `f ∈ A.peakingFunctionsAt x₀` with
`‖A.toContinuousMap f x‖ < ε` for all `x ∉ U`. -/
theorem exists_peakingFunction_lt_of_mem_strongBoundary (A : BanachFunctionAlgebra X)
    {x₀ : X} (hx₀ : x₀ ∈ A.strongBoundary) {U : Set X} (hU : U ∈ 𝓝 x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ A.peakingFunctionsAt x₀, ∀ x ∉ U, ‖A.toContinuousMap f x‖ < ε := by
  obtain ⟨g, hgx₀, hgnorm, hgout⟩ := hx₀ U hU (1 / 2) (by norm_num)
  let u : A := ((1 / 2 : ℂ)) • ((1 : A) + g)
  have hu_peak : u ∈ A.peakingFunctionsAt x₀ := by
    rw [BanachFunctionAlgebra.mem_peakingFunctionsAt_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [u, map_smul, map_add, map_one, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.one_apply, hgx₀, smul_eq_mul]
      ring
    · simp only [u, map_smul, map_add, map_one, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.one_apply, smul_eq_mul]
      exact half_one_add_mem_ball_or_one
        ((ContinuousMap.norm_coe_le_norm (A.toContinuousMap g) x).trans hgnorm.le)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨u ^ (k + 1), ?_, fun x hxU ↦ ?_⟩
  · rw [BanachFunctionAlgebra.mem_peakingFunctionsAt_iff] at hu_peak ⊢
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [map_pow, ContinuousMap.pow_apply, hu_peak.1, one_pow]
    · simp only [map_pow, ContinuousMap.pow_apply]
      rcases hu_peak.2 x with hball | hone
      · left
        rw [Metric.mem_ball, dist_zero_right] at hball ⊢
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hball (Nat.succ_ne_zero k)
      · right
        rw [mem_singleton_iff] at hone ⊢
        rw [hone, one_pow]
  · simp only [map_pow, ContinuousMap.pow_apply, norm_pow]
    have hux : ‖A.toContinuousMap u x‖ ≤ 3 / 4 := by
      simp only [u, map_smul, map_add, map_one, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.one_apply, smul_eq_mul, norm_mul,
        Complex.norm_div, norm_one, Complex.norm_ofNat]
      have h1 : ‖1 + A.toContinuousMap g x‖ ≤ 1 + ‖A.toContinuousMap g x‖ := by
        simpa using norm_add_le (1 : ℂ) (A.toContinuousMap g x)
      have h2 := hgout x hxU
      linarith
    have hpow_le : (3 / 4 : ℝ) ^ (k + 1) ≤ (3 / 4 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    exact (pow_le_pow_left₀ (norm_nonneg _) hux (k + 1)).trans_lt (hpow_le.trans_lt hk)

private lemma exp_neg_nat_mul_one_sub_mem_peakingFunctionsAt (A : BanachFunctionAlgebra X)
    {x₀ : X} {u : A} (hu : u ∈ A.peakingFunctionsAt x₀) (n : ℕ) :
    NormedSpace.exp (-((n : ℂ) • ((1 : A) - u))) ∈ A.peakingFunctionsAt x₀ := by
  rw [BanachFunctionAlgebra.mem_peakingFunctionsAt_iff] at hu ⊢
  have hexp_apply : ∀ x : X,
      A.toContinuousMap (NormedSpace.exp (-((n : ℂ) • ((1 : A) - u)))) x =
        Complex.exp (-((n : ℂ) * (1 - A.toContinuousMap u x))) := fun x ↦ by
    change A.evalAlgHom x (NormedSpace.exp (-((n : ℂ) • ((1 : A) - u)))) = _
    rw [evalAlgHom_exp]
    simp [smul_eq_mul]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hexp_apply x₀, hu.1]
    simp
  · rw [hexp_apply x]
    rcases hu.2 x with hball | hone
    · rcases eq_or_ne n 0 with rfl | hn0
      · right
        simp
      · left
        rw [Metric.mem_ball, dist_zero_right] at hball ⊢
        simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.natCast_re,
          Complex.natCast_im, Complex.sub_re, Complex.one_re, zero_mul, sub_zero,
          Real.exp_lt_one_iff]
        have hre_lt : (A.toContinuousMap u x).re < 1 :=
          (Complex.re_le_norm _).trans_lt hball
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        nlinarith
    · right
      rw [mem_singleton_iff] at hone ⊢
      rw [hone]
      simp

/-- **Lemma 2.1**: for a Banach function algebra `A` on `X`, every
`x₀ ∈ A.choquetBoundary`, and every `f : A`, `‖A.toContinuousMap f x₀‖` equals the infimum of
`‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖` over
`h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩ Set.range NormedSpace.exp`. -/
theorem norm_eval_eq_sInf_norm_mul_peaking_exp (A : BanachFunctionAlgebra X)
    {x₀ : X} (hx₀ : x₀ ∈ A.choquetBoundary) (f : A) :
    ‖A.toContinuousMap f x₀‖ =
      sInf {r : ℝ | ∃ h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩
        Set.range (NormedSpace.exp : A.uniformClosure → A.uniformClosure),
          r = ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖} := by
  let S : Set ℝ := {r : ℝ | ∃ h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩
    Set.range (NormedSpace.exp : A.uniformClosure → A.uniformClosure),
      r = ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖}
  have hS_nonempty : S.Nonempty := by
    refine ⟨‖A.toContinuousMap f * A.uniformClosure.toContinuousMap 1‖, 1, ⟨?_, ⟨0, ?_⟩⟩, rfl⟩
    · rw [BanachFunctionAlgebra.mem_peakingFunctionsAt_iff]
      exact ⟨by simp, fun _ ↦ Or.inr (by simp)⟩
    · simp
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨h, _, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_nonempty ?_
    rintro _ ⟨h, ⟨hh_peak, _⟩, rfl⟩
    have hhx₀ : A.uniformClosure.toContinuousMap h x₀ = 1 := hh_peak.1
    calc ‖A.toContinuousMap f x₀‖
        = ‖(A.toContinuousMap f * A.uniformClosure.toContinuousMap h) x₀‖ := by
            simp only [ContinuousMap.mul_apply, hhx₀, mul_one]
      _ ≤ ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖ :=
            ContinuousMap.norm_coe_le_norm _ x₀
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hf0 : A.toContinuousMap f = 0
    · have hmem : (0 : ℝ) ∈ S := by
        refine ⟨1, ⟨?_, ⟨0, by simp⟩⟩, ?_⟩
        · rw [BanachFunctionAlgebra.mem_peakingFunctionsAt_iff]
          exact ⟨by simp, fun _ ↦ Or.inr (by simp)⟩
        · simp [hf0]
      exact (csInf_le hS_bdd hmem).trans (by linarith [norm_nonneg (A.toContinuousMap f x₀)])
    · have hM_pos : 0 < ‖A.toContinuousMap f‖ := norm_pos_iff.mpr hf0
      let U : Set X := {x : X | ‖A.toContinuousMap f x‖ < ‖A.toContinuousMap f x₀‖ + ε}
      have hU_nhds : U ∈ 𝓝 x₀ :=
        (isOpen_lt (A.toContinuousMap f).continuous.norm continuous_const).mem_nhds
          (by simp [hε])
      have hx₀_sb : x₀ ∈ A.uniformClosure.strongBoundary := by
        rw [BanachFunctionAlgebra.IsUniformAlgebra.strongBoundary_eq_choquetBoundary
          A.uniformClosure (BanachFunctionAlgebra.isUniformAlgebra_uniformClosure A),
          BanachFunctionAlgebra.choquetBoundary_uniformClosure]
        exact hx₀
      obtain ⟨u, hu_peak, hu_lt⟩ :=
        exists_peakingFunction_lt_of_mem_strongBoundary A.uniformClosure hx₀_sb hU_nhds
          (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.log (‖A.toContinuousMap f‖ / ε))
      let h : A.uniformClosure := NormedSpace.exp (-((n : ℂ) • ((1 : A.uniformClosure) - u)))
      have hh_peak : h ∈ A.uniformClosure.peakingFunctionsAt x₀ :=
        exp_neg_nat_mul_one_sub_mem_peakingFunctionsAt A.uniformClosure hu_peak n
      have hh_apply : ∀ x : X,
          A.uniformClosure.toContinuousMap h x =
            Complex.exp (-((n : ℂ) * (1 - A.uniformClosure.toContinuousMap u x))) := fun x ↦ by
        change A.uniformClosure.evalAlgHom x h = _
        rw [evalAlgHom_exp]
        simp [map_neg, map_smul, map_sub, map_one, ContinuousMap.neg_apply,
          ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply, smul_eq_mul]
      have hbound : ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖ ≤
          ‖A.toContinuousMap f x₀‖ + ε := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
        rw [ContinuousMap.mul_apply, norm_mul]
        by_cases hxU : x ∈ U
        · have hh_le1 : ‖A.uniformClosure.toContinuousMap h x‖ ≤ 1 := by
            rcases hh_peak.2 x with hball | hone
            · rw [Metric.mem_ball, dist_zero_right] at hball
              exact hball.le
            · rw [mem_singleton_iff] at hone
              rw [hone, norm_one]
          exact (mul_le_mul_of_nonneg_right (le_of_lt hxU) (norm_nonneg _)).trans
            (mul_le_of_le_one_right (by positivity) hh_le1)
        · have hu_le : ‖A.uniformClosure.toContinuousMap u x‖ ≤ 1 / 2 := (hu_lt x hxU).le
          have hre_ge : 1 / 2 ≤ 1 - (A.uniformClosure.toContinuousMap u x).re := by
            have := (Complex.re_le_norm _).trans hu_le
            linarith
          have hexp_le : ‖A.uniformClosure.toContinuousMap h x‖ ≤ ε / ‖A.toContinuousMap f‖ := by
            rw [hh_apply x, Complex.norm_exp]
            simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
              Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
            have hle1 : -((n : ℝ) * (1 - (A.uniformClosure.toContinuousMap u x).re)) ≤
                -((n : ℝ) * (1 / 2)) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
            have hle2 : -((n : ℝ) * (1 / 2)) ≤ -(Real.log (‖A.toContinuousMap f‖ / ε)) := by
              linarith
            calc Real.exp (-((n : ℝ) * (1 - (A.uniformClosure.toContinuousMap u x).re)))
                ≤ Real.exp (-(Real.log (‖A.toContinuousMap f‖ / ε))) :=
                    Real.exp_le_exp.mpr (hle1.trans hle2)
              _ = (‖A.toContinuousMap f‖ / ε)⁻¹ := by
                    rw [Real.exp_neg, Real.exp_log (div_pos hM_pos hε)]
              _ = ε / ‖A.toContinuousMap f‖ := inv_div _ _
          calc ‖A.toContinuousMap f x‖ * ‖A.uniformClosure.toContinuousMap h x‖
              ≤ ‖A.toContinuousMap f‖ * (ε / ‖A.toContinuousMap f‖) :=
                  mul_le_mul (ContinuousMap.norm_coe_le_norm _ x) hexp_le (norm_nonneg _)
                    (norm_nonneg _)
            _ = ε := mul_div_cancel₀ ε hM_pos.ne'
            _ ≤ ‖A.toContinuousMap f x₀‖ + ε :=
                  le_add_of_nonneg_left (norm_nonneg _)
      exact (csInf_le hS_bdd ⟨h, ⟨hh_peak, ⟨_, rfl⟩⟩, rfl⟩).trans hbound

end PeakingAndLemma2_1

section BishopAndProp3_1

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Definition 3.5**: a Banach function algebra `B` on a compact Hausdorff space `X` has the
*Bishop property* if for every `x₀ ∈ B.choquetBoundary` and `f : B` with `f x₀ ≠ 0`, there exists
a peaking function `g ∈ B.peakingFunctionsAt x₀` with `g ∈ Set.range NormedSpace.exp ∪ nonnegCone B`
such that `(B.toContinuousMap f x₀)⁻¹ • f * g ∈ B.peakingFunctionsAt x₀`. -/
def HasBishopProperty (B : BanachFunctionAlgebra X) : Prop :=
  ∀ x₀ ∈ B.choquetBoundary, ∀ f : B, B.toContinuousMap f x₀ ≠ 0 →
    ∃ g ∈ B.peakingFunctionsAt x₀,
      (g ∈ Set.range (NormedSpace.exp : B → B) ∨ g ∈ nonnegCone B) ∧
        (B.toContinuousMap f x₀)⁻¹ • f * g ∈ B.peakingFunctionsAt x₀

theorem hasBishopProperty_def (B : BanachFunctionAlgebra X) :
    HasBishopProperty B ↔
      ∀ x₀ ∈ B.choquetBoundary, ∀ f : B, B.toContinuousMap f x₀ ≠ 0 →
        ∃ g ∈ B.peakingFunctionsAt x₀,
          (g ∈ Set.range (NormedSpace.exp : B → B) ∨ g ∈ nonnegCone B) ∧
            (B.toContinuousMap f x₀)⁻¹ • f * g ∈ B.peakingFunctionsAt x₀ :=
  Iff.rfl

/-- Every uniform algebra satisfies the Bishop property (Lemma 2.2 / Remark 2.3(i)). -/
theorem IsUniformAlgebra.hasBishopProperty (B : BanachFunctionAlgebra X)
    (hB : B.IsUniformAlgebra) : HasBishopProperty B := by
  intro x₀ hx₀ f hf
  obtain ⟨g, ⟨hg_peak, hg_exp⟩, hfg_peak⟩ :=
    BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking B hB hx₀ f hf
  exact ⟨g, hg_peak, Or.inl hg_exp, hfg_peak⟩

private lemma norm_complex_exp_sub_le {R : ℝ} {z₁ z₂ : ℂ}
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ Real.exp R * ‖z₁ - z₂‖ := by
  have h1 : z₁ ∈ Metric.closedBall (0 : ℂ) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have h2 : z₂ ∈ Metric.closedBall (0 : ℂ) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  refine (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Complex.hasDerivAt_exp z).hasDerivWithinAt) (fun z hz ↦ ?_) h2 h1
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)

/-- **Proposition 3.1(i), first part**: for a natural Banach function algebra
`A` on `X` with `A.choquetBoundary = Set.univ` and any multiplicative spectral function `φ : A → ℂ`,
`‖φ f‖ ≤ ‖A.toContinuousMap f (associatedPoint A hA hφ)‖` for all `f : A`. -/
theorem norm_apply_le_eval_associatedPoint (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (f : A) :
    ‖φ f‖ ≤ ‖A.toContinuousMap f (associatedPoint A hA hφ)‖ := by
  set x₀ := associatedPoint A hA hφ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
  have heq := norm_eval_eq_sInf_norm_mul_peaking_exp A hx₀_ch f
  have hlt : sInf {r : ℝ | ∃ h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩
      Set.range (NormedSpace.exp : A.uniformClosure → A.uniformClosure),
        r = ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖} <
      ‖A.toContinuousMap f x₀‖ + ε := by
    rw [← heq]
    linarith
  have hS_ne : {r : ℝ | ∃ h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩
      Set.range (NormedSpace.exp : A.uniformClosure → A.uniformClosure),
        r = ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap h‖}.Nonempty :=
    ⟨‖A.toContinuousMap f * A.uniformClosure.toContinuousMap 1‖, 1,
      ⟨⟨by simp, fun _ ↦ Or.inr (by simp)⟩, ⟨0, by simp⟩⟩, rfl⟩
  obtain ⟨r, ⟨h, ⟨hh_peak, ⟨w, rfl⟩⟩, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  have hw_mem : (w.val : C(X, ℂ)) ∈ closure (A.carrier : Set C(X, ℂ)) := w.val.2
  rw [mem_closure_iff_seq_limit] at hw_mem
  obtain ⟨u_seq, hu_mem, hu_tendsto⟩ := hw_mem
  let wn : ℕ → A := fun n ↦ ⟨⟨u_seq n, hu_mem n⟩⟩
  let hn : ℕ → A := fun n ↦ NormedSpace.exp (wn n)
  have hwn_x₀ : Tendsto (fun n ↦ A.toContinuousMap (wn n) x₀) atTop
      (𝓝 (A.uniformClosure.toContinuousMap w x₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto)
    exact ContinuousMap.norm_coe_le_norm (u_seq n - (w.val : C(X, ℂ))) x₀
  have hφ_hn : Tendsto (fun n ↦ φ (hn n)) atTop (𝓝 1) := by
    have h1 : (fun n ↦ φ (hn n)) =
        fun n ↦ Complex.exp (A.toContinuousMap (wn n) x₀) := by
      ext n
      exact associatedPoint_spec A hA hφ (wn n)
    rw [h1]
    have hwx₀ : Complex.exp (A.uniformClosure.toContinuousMap w x₀) = 1 := by
      have hhx₀ : A.uniformClosure.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hh_peak.1
      change A.uniformClosure.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hhx₀
      rw [evalAlgHom_exp] at hhx₀
      exact hhx₀
    rw [← hwx₀]
    exact Complex.continuous_exp.continuousAt.tendsto.comp hwn_x₀
  have hhn_tendsto : Tendsto (fun n ↦ A.toContinuousMap (hn n)) atTop
      (𝓝 (A.uniformClosure.toContinuousMap (NormedSpace.exp w))) := by
    rw [Metric.tendsto_nhds] at hu_tendsto ⊢
    intro δ hδ
    set R : ℝ := ‖(w.val : C(X, ℂ))‖ + 1
    have hR_pos : 0 < Real.exp R := Real.exp_pos R
    filter_upwards [hu_tendsto 1 zero_lt_one,
      hu_tendsto (δ / Real.exp R) (div_pos hδ hR_pos)] with n hn1 hnδ
    rw [dist_eq_norm] at hn1 hnδ
    have hun_le : ‖u_seq n‖ ≤ R := by
      have h1 := norm_sub_norm_le (u_seq n) (w.val : C(X, ℂ))
      linarith
    have hw_le : ‖(w.val : C(X, ℂ))‖ ≤ R := by linarith
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hδ]
    intro x
    rw [ContinuousMap.sub_apply]
    have hhn_x : A.toContinuousMap (hn n) x = Complex.exp (u_seq n x) := by
      change A.evalAlgHom x (NormedSpace.exp (wn n)) = _
      rw [evalAlgHom_exp]
      rfl
    have hh_x : A.uniformClosure.toContinuousMap (NormedSpace.exp w) x =
        Complex.exp ((w.val : C(X, ℂ)) x) := by
      change A.uniformClosure.evalAlgHom x (NormedSpace.exp w) = _
      rw [evalAlgHom_exp]
      rfl
    rw [hhn_x, hh_x]
    have hbound_x := norm_complex_exp_sub_le
      ((ContinuousMap.norm_coe_le_norm (u_seq n) x).trans hun_le)
      ((ContinuousMap.norm_coe_le_norm (w.val : C(X, ℂ)) x).trans hw_le)
    have hdiff_x : ‖u_seq n x - (w.val : C(X, ℂ)) x‖ ≤ ‖u_seq n - (w.val : C(X, ℂ))‖ :=
      ContinuousMap.norm_coe_le_norm (u_seq n - (w.val : C(X, ℂ))) x
    calc ‖Complex.exp (u_seq n x) - Complex.exp ((w.val : C(X, ℂ)) x)‖
        ≤ Real.exp R * ‖u_seq n x - (w.val : C(X, ℂ)) x‖ := hbound_x
      _ ≤ Real.exp R * ‖u_seq n - (w.val : C(X, ℂ))‖ :=
          mul_le_mul_of_nonneg_left hdiff_x hR_pos.le
      _ < Real.exp R * (δ / Real.exp R) :=
          mul_lt_mul_of_pos_left hnδ hR_pos
      _ = δ := mul_div_cancel₀ δ hR_pos.ne'
  have h_lhs : Tendsto (fun n ↦ ‖φ f‖ * ‖φ (hn n)‖) atTop (𝓝 ‖φ f‖) := by
    simpa using tendsto_const_nhds.mul hφ_hn.norm
  have h_rhs : Tendsto (fun n ↦ ‖A.toContinuousMap f * A.toContinuousMap (hn n)‖) atTop
      (𝓝 ‖A.toContinuousMap f * A.uniformClosure.toContinuousMap (NormedSpace.exp w)‖) :=
    (tendsto_const_nhds.mul hhn_tendsto).norm
  have h_le_seq : ∀ n : ℕ, ‖φ f‖ * ‖φ (hn n)‖ ≤
      ‖A.toContinuousMap f * A.toContinuousMap (hn n)‖ := fun n ↦ by
    rw [← norm_mul, ← hφ.2 f (hn n)]
    have hmem : φ (f * hn n) ∈ spectrum ℂ (f * hn n) := hφ.1 (f * hn n)
    rw [spectrum_eq_range A hA] at hmem
    obtain ⟨y, hy⟩ := hmem
    rw [← hy, map_mul]
    exact ContinuousMap.norm_coe_le_norm _ y
  exact (le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall h_le_seq)).trans hr_lt.le

/-- **Proposition 3.1(i), unit case**: for every unit `u : Aˣ`,
`‖φ u‖ = ‖A.toContinuousMap u (associatedPoint A hA hφ)‖`. -/
theorem norm_apply_eq_eval_associatedPoint_of_isUnit (A : BanachFunctionAlgebra X)
    (hA : A.IsNatural) (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (u : Aˣ) :
    ‖φ u‖ = ‖A.toContinuousMap u (associatedPoint A hA hφ)‖ := by
  set x₀ := associatedPoint A hA hφ
  have h1 : ‖φ u‖ ≤ ‖A.toContinuousMap u x₀‖ :=
    norm_apply_le_eval_associatedPoint A hA hch hφ u
  have h2 : ‖φ (u⁻¹ : Aˣ)‖ ≤ ‖A.toContinuousMap (u⁻¹ : Aˣ) x₀‖ :=
    norm_apply_le_eval_associatedPoint A hA hch hφ (u⁻¹ : Aˣ)
  have hmul_φ : φ u * φ (u⁻¹ : Aˣ) = 1 := by
    rw [← hφ.2 (u : A) (u⁻¹ : Aˣ), Units.mul_inv]
    exact hφ.isMultiplicativeSpectralOn_top.apply_one
  have hmul_x₀ : A.toContinuousMap u x₀ * A.toContinuousMap (u⁻¹ : Aˣ) x₀ = 1 := by
    rw [← ContinuousMap.mul_apply, ← map_mul, Units.mul_inv, map_one, ContinuousMap.one_apply]
  have hφu_ne : φ u ≠ 0 := left_ne_zero_of_mul_eq_one hmul_φ
  have hux₀_ne : A.toContinuousMap u x₀ ≠ 0 := left_ne_zero_of_mul_eq_one hmul_x₀
  have hinv_φ : ‖φ (u⁻¹ : Aˣ)‖ = (‖φ u‖)⁻¹ := by
    have h := congrArg norm hmul_φ
    rw [norm_mul, norm_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hinv_x₀ : ‖A.toContinuousMap (u⁻¹ : Aˣ) x₀‖ = (‖A.toContinuousMap u x₀‖)⁻¹ := by
    have h := congrArg norm hmul_x₀
    rw [norm_mul, norm_one] at h
    exact eq_inv_of_mul_eq_one_right h
  rw [hinv_φ, hinv_x₀] at h2
  have hge : ‖A.toContinuousMap u x₀‖ ≤ ‖φ u‖ := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖φ u‖ := norm_pos_iff.mpr hφu_ne
    have hinv_lt : (‖A.toContinuousMap u x₀‖)⁻¹ < (‖φ u‖)⁻¹ :=
      inv_strictAnti₀ hpos hlt
    linarith
  exact le_antisymm h1 hge

/-- **Proposition 3.1(i), uniqueness**: `associatedPoint A hA hφ` is the unique
point `x₀ : X` satisfying `‖φ f‖ ≤ ‖A.toContinuousMap f x₀‖` for all `f : A`. -/
theorem unique_point_norm_apply_le (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) {x : X}
    (hx : ∀ f : A, ‖φ f‖ ≤ ‖A.toContinuousMap f x‖) :
    x = associatedPoint A hA hφ := by
  refine BanachFunctionAlgebra.IsNatural.unique_point A (A.evalAlgHom x) (fun f ↦ rfl) (fun f ↦ ?_)
  by_contra hne
  have hne' : A.evalAlgHom x f ≠ A.toContinuousMap f (associatedPoint A hA hφ) := hne
  have hre_eq : ∀ u : A,
      (A.toContinuousMap u x).re = (A.toContinuousMap u (associatedPoint A hA hφ)).re := by
    intro u
    have h1 := hx (NormedSpace.exp u)
    have h2 := hx (NormedSpace.exp (-u))
    rw [associatedPoint_spec A hA hφ u, Complex.norm_exp] at h1
    rw [associatedPoint_spec A hA hφ (-u), map_neg, ContinuousMap.neg_apply,
      Complex.norm_exp, Complex.neg_re] at h2
    have hexp_x : ∀ v : A, ‖A.toContinuousMap (NormedSpace.exp v) x‖ =
        Real.exp (A.toContinuousMap v x).re := fun v ↦ by
      change ‖A.evalAlgHom x (NormedSpace.exp v)‖ = _
      rw [evalAlgHom_exp, Complex.norm_exp]
    rw [hexp_x u] at h1
    rw [hexp_x (-u), map_neg, ContinuousMap.neg_apply, Complex.neg_re] at h2
    have hle1 := Real.exp_le_exp.mp h1
    have hle2 := Real.exp_le_exp.mp h2
    linarith
  have hre := hre_eq f
  have him := hre_eq ((-Complex.I) • f)
  simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.neg_re, Complex.I_re, zero_mul, Complex.I_im,
    neg_mul, one_mul, zero_sub, neg_inj] at him
  rw [BanachFunctionAlgebra.evalAlgHom_apply] at hne'
  exact hne' (Complex.ext hre him)

/-- **Proposition 3.1(ii)**: for a natural Banach function algebra `A` on `X`
with `A.choquetBoundary = Set.univ` and a multiplicative spectral function `φ : A → ℂ`, either
`{f : A | φ f = 0}` is the maximal ideal `RingHom.ker (A.evalAlgHom (associatedPoint A hA hφ))`
or `(1 : A) ∈ Submodule.span ℂ {f : A | φ f = 0}` (equivalently `1 = ∑ i, g i` for finitely many
`g i` with `φ (g i) = 0`). -/
theorem ker_eq_ker_evalAlgHom_or_one_mem_span_ker (A : BanachFunctionAlgebra X)
    (hA : A.IsNatural) (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    {f : A | φ f = 0} = (RingHom.ker (A.evalAlgHom (associatedPoint A hA hφ)) : Set A) ∨
      ((1 : A) ∈ Submodule.span ℂ {f : A | φ f = 0} ∧
        ∃ (n : ℕ) (g : Fin n → A), (∀ i, φ (g i) = 0) ∧ ∑ i, g i = 1) := by
  set x₀ := associatedPoint A hA hφ
  let K : Set A := {f : A | φ f = 0}
  have hker_sub : (RingHom.ker (A.evalAlgHom x₀) : Set A) ⊆ K := by
    intro f hf
    rw [SetLike.mem_coe, RingHom.mem_ker, BanachFunctionAlgebra.evalAlgHom_apply] at hf
    have hle := norm_apply_le_eval_associatedPoint A hA hch hφ f
    rw [hf, norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  let I : Ideal A :=
    { carrier := (Submodule.span ℂ K : Set A)
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun a x hx ↦ by
        induction hx using Submodule.span_induction with
        | mem g hg =>
          refine Submodule.subset_span ?_
          change φ (a • g) = 0
          rw [smul_eq_mul, hφ.2, hg, mul_zero]
        | zero => simp
        | add u v _ _ ihu ihv =>
          rw [smul_add]
          exact Submodule.add_mem _ ihu ihv
        | smul c u _ ihu =>
          rw [smul_comm]
          exact Submodule.smul_mem _ c ihu }
  have hmax : (RingHom.ker (A.evalAlgHom x₀)).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ ?_, fun J f hle hfJ hf_not ↦ ?_⟩
    · rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    · have hfx₀_ne : A.toContinuousMap f x₀ ≠ 0 := by
        rwa [RingHom.mem_ker, BanachFunctionAlgebra.evalAlgHom_apply] at hfJ
      let c : ℂ := (A.toContinuousMap f x₀)⁻¹
      have hdiff : (1 : A) - c • f ∈ RingHom.ker (A.evalAlgHom x₀) := by
        rw [RingHom.mem_ker, map_sub, map_one, map_smul,
          BanachFunctionAlgebra.evalAlgHom_apply, smul_eq_mul]
        exact sub_eq_zero.mpr (inv_mul_cancel₀ hfx₀_ne).symm
      have hcf : c • f ∈ J := by
        rw [Algebra.smul_def]
        exact J.mul_mem_left (algebraMap ℂ A c) hf_not
      have h1_mem : (1 : A) ∈ J := by
        have := J.add_mem (hle hdiff) hcf
        simpa using this
      exact h1_mem
  have hle_I : RingHom.ker (A.evalAlgHom x₀) ≤ I := fun f hf ↦ Submodule.subset_span (hker_sub hf)
  by_cases hI : I = ⊤
  · right
    have h1_span : (1 : A) ∈ Submodule.span ℂ K := by
      change (1 : A) ∈ I
      rw [hI]
      exact Submodule.mem_top
    refine ⟨h1_span, ?_⟩
    rw [Submodule.mem_span_set] at h1_span
    obtain ⟨c, hc_supp, hsum⟩ := h1_span
    let s : Finset A := c.support
    let e : Fin s.card ≃ s := s.equivFin.symm
    refine ⟨s.card, fun i ↦ c (e i) • (e i : A), fun i ↦ ?_, ?_⟩
    · dsimp only
      rw [Algebra.smul_def, hφ.2]
      have hmem : (e i : A) ∈ K := hc_supp (Finset.mem_coe.mp (e i).2)
      change φ (e i) = 0 at hmem
      rw [hmem, mul_zero]
    · rw [Finsupp.sum] at hsum
      calc ∑ i : Fin s.card, c (e i) • (e i : A)
          = ∑ x : s, c x • (x : A) := Equiv.sum_comp e (fun x : s ↦ c x • (x : A))
        _ = ∑ x ∈ s, c x • x := Finset.sum_coe_sort s (fun x ↦ c x • x)
        _ = 1 := hsum
  · left
    have heq := hmax.eq_of_le hI hle_I
    refine Subset.antisymm (fun g hg ↦ ?_) hker_sub
    have hgI : g ∈ I := Submodule.subset_span hg
    rw [← heq] at hgI
    exact hgI

/-- **Proposition 3.1(iii)**: when `A` is a natural uniform algebra on `X`
with `A.choquetBoundary = Set.univ`, every multiplicative spectral function `φ : A → ℂ` satisfies
`φ u = A.toContinuousMap u (associatedPoint A hA hφ)` for all `u : Aˣ`. -/
theorem IsUniformAlgebra.apply_unit_eq_eval_associatedPoint (A : BanachFunctionAlgebra X)
    (hA : A.IsNatural) (hUnif : A.IsUniformAlgebra) (hch : A.choquetBoundary = Set.univ)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (u : Aˣ) :
    φ u = A.toContinuousMap u (associatedPoint A hA hφ) := by
  set x₀ := associatedPoint A hA hφ
  have hux₀_ne : A.toContinuousMap u x₀ ≠ 0 := by
    intro h0
    have hnorm := norm_apply_eq_eval_associatedPoint_of_isUnit A hA hch hφ u
    rw [h0, norm_zero, norm_eq_zero] at hnorm
    exact hφ.isMultiplicativeSpectralOn_top.apply_ne_zero (Subgroup.mem_top u) hnorm
  set c : ℂ := A.toContinuousMap u x₀
  let f : A := c⁻¹ • (u : A)
  have hfx₀ : A.toContinuousMap f x₀ = 1 := by
    simp only [f, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hux₀_ne
  have hfx₀_ne : A.toContinuousMap f x₀ ≠ 0 := by rw [hfx₀]; exact one_ne_zero
  have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
  obtain ⟨h, ⟨hh_peak, ⟨w, rfl⟩⟩, hfh_peak⟩ :=
    BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking A hUnif hx₀_ch f hfx₀_ne
  simp only [hfx₀, inv_one, one_smul] at hfh_peak
  have hφ_h : φ (NormedSpace.exp w) = 1 := by
    rw [associatedPoint_spec A hA hφ w]
    have hhx₀ : A.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hh_peak.1
    change A.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hhx₀
    rw [evalAlgHom_exp] at hhx₀
    exact hhx₀
  have hunit_fh : IsUnit (f * NormedSpace.exp w) := by
    have hunit_f : IsUnit f := by
      change IsUnit (c⁻¹ • (u : A))
      rw [Algebra.smul_def]
      exact (RingHom.isUnit_map (algebraMap ℂ A)
        (IsUnit.mk0 c⁻¹ (inv_ne_zero hux₀_ne))).mul u.isUnit
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact hunit_f.mul (NormedSpace.isUnit_exp w)
  obtain ⟨v, hv⟩ := hunit_fh
  have hnorm_fh : ‖φ (f * NormedSpace.exp w)‖ = 1 := by
    rw [← hv, norm_apply_eq_eval_associatedPoint_of_isUnit A hA hch hφ v, hv]
    have hfhx₀ : A.toContinuousMap (f * NormedSpace.exp w) x₀ = 1 := hfh_peak.1
    rw [hfhx₀, norm_one]
  have hmem_spec : φ (f * NormedSpace.exp w) ∈
      Metric.ball (0 : ℂ) 1 ∪ {1} := by
    have h1 : φ (f * NormedSpace.exp w) ∈ spectrum ℂ (f * NormedSpace.exp w) :=
      hφ.1 (f * NormedSpace.exp w)
    rw [spectrum_eq_range A hA] at h1
    obtain ⟨y, hy⟩ := h1
    rw [← hy]
    exact hfh_peak.2 y
  have hφ_fh : φ (f * NormedSpace.exp w) = 1 := by
    rcases hmem_spec with hball | hone
    · rw [Metric.mem_ball, dist_zero_right, hnorm_fh] at hball
      linarith
    · exact mem_singleton_iff.mp hone
  have hφ_f : φ f = 1 := by
    rw [hφ.2 f (NormedSpace.exp w), hφ_h, mul_one] at hφ_fh
    exact hφ_fh
  have hφ_c : φ (algebraMap ℂ A c) = c := by
    have h1 : φ (algebraMap ℂ A c) ∈ spectrum ℂ (algebraMap ℂ A c) :=
      hφ.1 (algebraMap ℂ A c)
    rw [spectrum.mem_iff] at h1
    by_contra hne
    have hunit : IsUnit (algebraMap ℂ A (φ (algebraMap ℂ A c) - c)) :=
      RingHom.isUnit_map (algebraMap ℂ A) (IsUnit.mk0 _ (sub_ne_zero.mpr hne))
    rw [map_sub] at hunit
    exact h1 hunit
  calc φ u
      = φ (algebraMap ℂ A c * f) := by
          congr 1
          simp only [f, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hux₀_ne,
            map_one, one_mul]
    _ = φ (algebraMap ℂ A c) * φ f := hφ.2 _ _
    _ = c * 1 := by rw [hφ_c, hφ_f]
    _ = A.toContinuousMap u x₀ := mul_one c

end BishopAndProp3_1

end Papers.arxiv_2605_04575
