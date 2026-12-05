/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_02601.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2609_02601.AnnulusGreen
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Local.Locality

/-!
# Calderón–Zygmund counterexample at the `p = ∞` endpoint

Formalization of Section 4 of `arXiv:2609.02601`: Theorem 1.6 (`\label{Linfty}`,
`endpointLinftyCounterexample` and `endpointLinfty_not_memWkpLoc`) and the critical-exponent remark
(`q ≥ 3`, `endpointUPow_memWkpLoc`).

## Formalization Notes

None.
-/

public noncomputable section

open Complex Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2609_02601

section Setup

/-- Any function analytic on `closure U` for connected `U ⊆ ℂ` extends to an analytic function
on a connected open neighborhood `W ⊇ closure U`. -/
theorem exists_open_isPreconnected_closure_subset_analyticOnNhd {U : Set ℂ} {f : ℂ → ℂ}
    (hUc : IsConnected U) (hf : AnalyticOnNhd ℂ f (closure U)) :
    ∃ W : Set ℂ, IsOpen W ∧ IsPreconnected W ∧ closure U ⊆ W ∧
      AnalyticOnNhd ℂ f W ∧ DifferentiableOn ℂ f W := by
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  let W : Set ℂ := connectedComponentIn {z : ℂ | AnalyticAt ℂ f z} z₀
  have hWA : AnalyticOnNhd ℂ f W := fun _ hz ↦ connectedComponentIn_subset _ z₀ hz
  exact ⟨W, (isOpen_analyticAt ℂ f).connectedComponentIn, isPreconnected_connectedComponentIn,
    hUc.closure.isPreconnected.subset_connectedComponentIn (subset_closure hz₀) fun z hz ↦ hf z hz,
    hWA, hWA.differentiableOn⟩

/-- Nonconstant holomorphic `f` on `closure U` has finitely many zeros in `U`, each of finite
positive order. -/
theorem finite_zeros_inter_of_analyticOnNhd_closure {U : Set ℂ} {f : ℂ → ℂ}
    (hUc : IsConnected U) (hUb : Bornology.IsBounded U) (hf : AnalyticOnNhd ℂ f (closure U))
    (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    {z ∈ U | f z = 0}.Finite ∧
      ∀ a ∈ U, f a = 0 → 0 < analyticOrderNatAt f a ∧ analyticOrderAt f a ≠ ⊤ := by
  obtain ⟨W, hWo, hWpre, hUW, _, hWd⟩ :=
    exists_open_isPreconnected_closure_subset_analyticOnNhd hUc hf
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hf_nc
  have hnz : ∃ z ∈ W, f z ≠ 0 := by
    by_cases h1 : f z₁ = 0
    · exact ⟨z₂, hUW (subset_closure hz₂), fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨z₁, hUW (subset_closure hz₁), h1⟩
  obtain ⟨hfin_cl, hord⟩ := finite_zeros_of_isCompact hWo hWpre hWd hnz hUb.isCompact_closure hUW
  exact ⟨hfin_cl.subset fun _ hz ↦ ⟨subset_closure hz.1, hz.2⟩,
    fun a ha hfa ↦ hord a (hUW (subset_closure ha)) hfa⟩

/-- Finite set of zeros of `f` in `U`, defaulting to `∅` when `{z ∈ U | f z = 0}` is infinite. -/
def zeroSetFinset (U : Set ℂ) (f : ℂ → ℂ) : Finset ℂ := by
  classical exact if h : {z ∈ U | f z = 0}.Finite then h.toFinset else ∅

theorem mem_zeroSetFinset {U : Set ℂ} {f : ℂ → ℂ} (hfin : {z ∈ U | f z = 0}.Finite) {a : ℂ} :
    a ∈ zeroSetFinset U f ↔ a ∈ U ∧ f a = 0 := by classical simp [zeroSetFinset, hfin]

/-- Monic polynomial `P(z) = ∏ a ∈ zeroSetFinset U f, (z - a)` with simple zeros at `Z(f) ∩ U`. -/
def endpointPoly (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := ∏ a ∈ zeroSetFinset U f, (z - a)

theorem endpointPoly_apply (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    endpointPoly U f z = ∏ a ∈ zeroSetFinset U f, (z - a) := by rw [endpointPoly]

theorem analyticOnNhd_endpointPoly (U : Set ℂ) (f : ℂ → ℂ) :
    AnalyticOnNhd ℂ (endpointPoly U f) univ := by
  rw [show endpointPoly U f = fun z ↦ ∏ a ∈ zeroSetFinset U f, (z - a) from
    funext (endpointPoly_apply U f)]
  exact Finset.analyticOnNhd_fun_prod _ fun _ _ _ _ ↦ analyticAt_id.sub analyticAt_const

theorem contDiff_endpointPoly (U : Set ℂ) (f : ℂ → ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (endpointPoly U f) :=
  (contDiffOn_univ.mp ((analyticOnNhd_endpointPoly U f).contDiffOn_of_completeSpace
    (n := n))).restrict_scalars ℝ

/-- Factorization `endpointPoly U f z = (z - a) * Q z` at any `a ∈ zeroSetFinset U f`. -/
theorem exists_endpointPoly_eq_mul_of_mem {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ zeroSetFinset U f) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q univ ∧ Q a ≠ 0 ∧ ∀ z, endpointPoly U f z = (z - a) * Q z :=
  ⟨fun z ↦ ∏ b ∈ (zeroSetFinset U f).erase a, (z - b),
    Finset.analyticOnNhd_fun_prod _ fun _ _ _ _ ↦ analyticAt_id.sub analyticAt_const,
    Finset.prod_ne_zero_iff.mpr fun _ hb ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm,
    fun z ↦ by
      rw [endpointPoly_apply, ← Finset.mul_prod_erase (zeroSetFinset U f) (fun b ↦ z - b) ha]⟩

/-- Power-weighted logarithmic counterexample family `u_q(z) = P(z)^q log |f(z)|^2` (`0` on
`Z(f)`). -/
def endpointUPow (q : ℕ) (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if f z = 0 then 0 else endpointPoly U f z ^ q * (Real.log (‖f z‖ ^ 2) : ℂ)

theorem endpointUPow_of_ne_zero {q : ℕ} {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    endpointUPow q U f z = endpointPoly U f z ^ q * (Real.log (‖f z‖ ^ 2) : ℂ) := by
  simp [endpointUPow, hz]

/-- Quadratic counterexample function `u(z) = P(z)^2 log |f(z)|^2` (`0` on `Z(f)`). -/
def endpointU (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := endpointUPow 2 U f z

theorem endpointU_eq_endpointUPow (U : Set ℂ) (f : ℂ → ℂ) :
    endpointU U f = endpointUPow 2 U f := funext fun z ↦ by rw [endpointU]

/-- Classical Laplacian `g(z) = Δ u(z)` away from `Z(f)` and `0` on `Z(f)`. -/
def endpointG (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := if f z = 0 then 0 else Δ (endpointU U f) z

theorem endpointG_of_ne_zero {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    endpointG U f z = Δ (endpointU U f) z := by simp [endpointG, hz]

end Setup

section SmoothLocus

theorem endpointUPow_contDiffAt_of_ne_zero {q : ℕ} {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (endpointUPow q U f) z :=
  (((contDiff_endpointPoly U f).pow q).contDiffAt.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((((hf.contDiffAt (n := n)).restrict_scalars ℝ).norm_sq ℝ).log
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz))))).congr_of_eventuallyEq
    ((hf.continuousAt.eventually_ne hfz).mono fun _ hw ↦ endpointUPow_of_ne_zero hw)

private lemma endpointU_contDiffOn_of_ne_zero {U V : Set ℂ} {f : ℂ → ℂ} (hVo : IsOpen V)
    (hf : AnalyticOnNhd ℂ f (closure U)) (hVU : V ⊆ closure U) (hnz : ∀ z ∈ V, f z ≠ 0) :
    ContDiffOn ℝ 2 (endpointU U f) V := by
  rw [hVo.contDiffOn_iff, endpointU_eq_endpointUPow]
  exact fun z hz ↦ endpointUPow_contDiffAt_of_ne_zero (hf z (hVU hz)) (hnz z hz)

private lemma conjWirtingerDeriv_ofReal_log_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfz : f z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) z 1 =
      star (deriv f z) / star (f z) := by
  have hfR : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  rw [Complex.conjWirtingerDeriv_ofReal_comp_real
      (Real.differentiableAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz))) (hfR.norm_sq ℝ),
    Real.deriv_log]
  have hnorm_eq : (fun w ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ f w * (Complex.conjCLE ∘ f) w := by
    ext w; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbar : TauCeti.conjWirtingerDeriv (Complex.conjCLE ∘ f) z 1 = starRingEnd ℂ (deriv f z) :=
    Complex.conjWirtingerDeriv_conj_holomorphic hf
  rw [hnorm_eq,
    TauCeti.conjWirtingerDeriv_fun_mul hfR (Complex.conjCLE.differentiableAt.comp z hfR),
    hf.conjWirtingerDeriv_eq_zero]
  simp only [smul_apply, smul_zero, add_zero, smul_eq_mul, Function.comp_apply,
    Complex.conjCLE_apply, hbar, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.ofReal_inv,
    ← Complex.mul_conj (f z)]
  field_simp [hfz, (map_ne_zero _).mpr hfz]

private lemma wirtingerDeriv_ofReal_log_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfz : f z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) z 1 = deriv f z / f z := by
  have hbar := conjWirtingerDeriv_ofReal_log_norm_sq hf hfz
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply] at hbar
  simpa only [Complex.star_def, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply] using
    congrArg (starRingEnd ℂ) hbar

private lemma differentiableAt_ofReal_log_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z
    (((((hf.contDiffAt (n := 1)).restrict_scalars ℝ).norm_sq ℝ).log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz))).differentiableAt one_ne_zero)

theorem conjWirtingerDeriv_endpointU_of_ne_zero {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    TauCeti.conjWirtingerDeriv (endpointU U f) z 1 =
      endpointPoly U f z ^ 2 * (star (deriv f z) / star (f z)) := by
  have hev : endpointU U f =ᶠ[𝓝 z] fun w ↦ endpointPoly U f w ^ 2 * (Real.log (‖f w‖ ^ 2) : ℂ) :=
    (hf.continuousAt.eventually_ne hfz).mono fun _ hw ↦ by
      rw [endpointU, endpointUPow_of_ne_zero hw]
  have hP2_c : DifferentiableAt ℂ (fun w ↦ endpointPoly U f w ^ 2) z :=
    ((analyticOnNhd_endpointPoly U f z (mem_univ z)).differentiableAt).pow 2
  rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_fun_mul (hP2_c.restrictScalars ℝ)
      (differentiableAt_ofReal_log_norm_sq hf hfz), hP2_c.conjWirtingerDeriv_eq_zero]
  simp only [smul_apply, smul_zero, add_zero, smul_eq_mul,
    conjWirtingerDeriv_ofReal_log_norm_sq hf.differentiableAt hfz]

/-- Explicit Laplacian formula `g(z) = 8 P(z) P'(z) \overline{f'(z)} / \overline{f(z)}` away from
`Z(f)`. -/
theorem endpointG_eq_of_ne_zero {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    endpointG U f z =
      8 * endpointPoly U f z * deriv (endpointPoly U f) z * (star (deriv f z) / star (f z)) := by
  rw [endpointG_of_ne_zero hfz, ← Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian
    (by rw [endpointU_eq_endpointUPow]; exact endpointUPow_contDiffAt_of_ne_zero hf hfz)]
  let qf : ℂ → ℂ := fun w ↦ deriv f w / f w
  have hev : (fun w ↦ TauCeti.conjWirtingerDeriv (endpointU U f) w 1) =ᶠ[𝓝 z]
      fun w ↦ endpointPoly U f w ^ 2 • (Complex.conjCLE ∘ qf) w :=
    (hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne hfz)).mono fun w ⟨hfw, hwnz⟩ ↦ by
      simpa [qf, Complex.star_def, smul_eq_mul] using
        conjWirtingerDeriv_endpointU_of_ne_zero hfw hwnz
  have hP_c : DifferentiableAt ℂ (endpointPoly U f) z :=
    (analyticOnNhd_endpointPoly U f z (mem_univ z)).differentiableAt
  have hP2_c : DifferentiableAt ℂ (fun w ↦ endpointPoly U f w ^ 2) z := hP_c.pow 2
  have hq_c : DifferentiableAt ℂ qf z := hf.deriv.differentiableAt.div hf.differentiableAt hfz
  have hqbar : TauCeti.wirtingerDeriv (Complex.conjCLE ∘ qf) z 1 = 0 :=
    Complex.wirtingerDeriv_conj_holomorphic hq_c
  have hP2_w : TauCeti.wirtingerDeriv (fun w ↦ endpointPoly U f w ^ 2) z 1 =
      2 * endpointPoly U f z * deriv (endpointPoly U f) z := by
    rw [hP2_c.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv, one_smul]
    have hd := (hP_c.hasDerivAt.pow 2).deriv
    change deriv (endpointPoly U f ^ 2) z = _ at hd
    rw [show (fun w ↦ endpointPoly U f w ^ 2) = endpointPoly U f ^ 2 from rfl, hd]; ring
  rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply (hP2_c.restrictScalars ℝ)
      (Complex.conjCLE.differentiableAt.comp z (hq_c.restrictScalars ℝ)) 1,
    hqbar, smul_zero, zero_add, hP2_w]
  simp only [qf, smul_eq_mul, Function.comp_apply, Complex.conjCLE_apply, Complex.star_def,
    map_div₀]; ring

/-- Second pure Wirtinger derivative `∂_z^2 u` on the smooth locus (`(eq:second-derivative-u)`). -/
theorem second_wirtingerDeriv_endpointU_of_ne_zero {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) z 1 =
      deriv (deriv (fun w ↦ endpointPoly U f w ^ 2)) z * (Real.log (‖f z‖ ^ 2) : ℂ) +
        2 * deriv (fun w ↦ endpointPoly U f w ^ 2) z * (deriv f z / f z) +
        endpointPoly U f z ^ 2 * (deriv (deriv f) z / f z - (deriv f z / f z) ^ 2) := by
  let P := endpointPoly U f
  let T₁ : ℂ → ℂ := fun w ↦ deriv (fun y ↦ P y ^ 2) w * (Real.log (‖f w‖ ^ 2) : ℂ)
  let T₂ : ℂ → ℂ := fun w ↦ P w ^ 2 * (deriv f w / f w)
  have hfirst : (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) =ᶠ[𝓝 z] T₁ + T₂ :=
    (hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne hfz)).mono fun w ⟨hfw, hwnz⟩ ↦ by
      have hev_w : endpointU U f =ᶠ[𝓝 w] fun y ↦ P y ^ 2 • (Real.log (‖f y‖ ^ 2) : ℂ) :=
        (hfw.continuousAt.eventually_ne hwnz).mono fun y hy ↦ by
          dsimp only; rw [endpointU, endpointUPow_of_ne_zero hy, smul_eq_mul]
      have hP2_w : DifferentiableAt ℂ (fun y ↦ P y ^ 2) w :=
        ((analyticOnNhd_endpointPoly U f w (mem_univ w)).differentiableAt).pow 2
      dsimp only [Pi.add_apply, T₁, T₂]
      rw [hev_w.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply (hP2_w.restrictScalars ℝ)
          (differentiableAt_ofReal_log_norm_sq hfw hwnz) 1,
        hP2_w.wirtingerDeriv_eq_fderiv, wirtingerDeriv_ofReal_log_norm_sq hfw.differentiableAt hwnz]
      simp only [fderiv_eq_smul_deriv, smul_eq_mul]; ring
  rw [hfirst.wirtingerDeriv_eq]
  have hP2_an : AnalyticAt ℂ (fun y ↦ P y ^ 2) z :=
    (analyticOnNhd_endpointPoly U f z (mem_univ z)).pow 2
  have hdP2_c : DifferentiableAt ℂ (deriv (fun y ↦ P y ^ 2)) z := hP2_an.deriv.differentiableAt
  have hlog_d := differentiableAt_ofReal_log_norm_sq hf hfz
  have hT₁_d : DifferentiableAt ℝ T₁ z := (hdP2_c.restrictScalars ℝ).mul hlog_d
  have hT₂_c : DifferentiableAt ℂ T₂ z :=
    hP2_an.differentiableAt.mul (hf.deriv.differentiableAt.div hf.differentiableAt hfz)
  have hT₁_w : TauCeti.wirtingerDeriv T₁ z 1 =
      deriv (fun y ↦ P y ^ 2) z * (deriv f z / f z) +
        deriv (deriv (fun y ↦ P y ^ 2)) z * (Real.log (‖f z‖ ^ 2) : ℂ) := by
    rw [show T₁ = fun w ↦ deriv (fun y ↦ P y ^ 2) w • (Real.log (‖f w‖ ^ 2) : ℂ) from
          funext fun _ ↦ smul_eq_mul _ _,
      TauCeti.wirtingerDeriv_smul_apply (hdP2_c.restrictScalars ℝ) hlog_d 1,
      wirtingerDeriv_ofReal_log_norm_sq hf.differentiableAt hfz,
      hdP2_c.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv]
    simp only [smul_eq_mul, one_mul]
  rw [TauCeti.wirtingerDeriv_add hT₁_d (hT₂_c.restrictScalars ℝ), add_apply, hT₁_w,
    hT₂_c.wirtingerDeriv_eq_fderiv]
  have hq_d : HasDerivAt (fun y ↦ deriv f y / f y)
      (deriv (deriv f) z / f z - (deriv f z / f z) ^ 2) z :=
    (hf.deriv.differentiableAt.hasDerivAt.div hf.differentiableAt.hasDerivAt hfz).congr_deriv
      (by field_simp [hfz])
  have h2 := (hP2_an.differentiableAt.hasDerivAt.mul hq_d).deriv
  simp only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul] at h2 ⊢
  change _ + deriv ((fun y ↦ P y ^ 2) * fun y ↦ deriv f y / f y) z = _; rw [h2]; ring

end SmoothLocus

section ModelRegularity

/-- Model singular building block `w ↦ w^q log(|w|^2)` (`0` at `w = 0`). -/
def modelPowLog (q : ℕ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else w ^ q * (Real.log (‖w‖ ^ 2) : ℂ)

theorem modelPowLog_zero (q : ℕ) : modelPowLog q 0 = 0 := by simp [modelPowLog]

theorem modelPowLog_of_ne_zero {q : ℕ} {w : ℂ} (hw : w ≠ 0) :
    modelPowLog q w = w ^ q * (Real.log (‖w‖ ^ 2) : ℂ) := by simp [modelPowLog, hw]

private lemma norm_modelPowLog_of_ne_zero {q : ℕ} {w : ℂ} (hw : w ≠ 0) :
    ‖modelPowLog q w‖ = 2 * ‖w‖ ^ q * |Real.log ‖w‖| := by
  rw [modelPowLog_of_ne_zero hw, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]; ring

private lemma mul_abs_log_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : r * |Real.log r| ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1), ← Real.log_inv]
  calc r * Real.log r⁻¹ ≤ r * (r⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)) hr0.le
    _ = 1 - r := by field_simp [hr0.ne']
    _ ≤ 1 := sub_le_self 1 hr0.le

private lemma tendsto_norm_pow_nhdsNE_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℂ ↦ ‖x‖ ^ k) (𝓝[≠] 0) (𝓝 0) := by
  simpa [Nat.ne_of_gt hk] using
    ((continuous_norm.tendsto (0 : ℂ)).pow k).mono_left nhdsWithin_le_nhds

private lemma tendsto_norm_pow_mul_abs_log_nhdsNE_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun w : ℂ ↦ ‖w‖ ^ k * |Real.log ‖w‖|) (𝓝[≠] 0) (𝓝 0) := by
  have hnorm : Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hw ↦ norm_pos_iff.mpr hw)
  have h1d : Tendsto (fun r : ℝ ↦ r ^ k * |Real.log r|) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun r : ℝ ↦ -(Real.log r * r ^ (k : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero (Nat.cast_pos.mpr hk)).neg
    refine hlog.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [abs_of_neg (Real.log_neg hr.1 hr.2), Real.rpow_natCast]; ring
  exact h1d.comp hnorm

private lemma continuous_of_zero_tendsto {F : ℂ → ℂ} (hF0 : F 0 = 0)
    (h0 : Tendsto (fun w ↦ ‖F w‖) (𝓝[≠] 0) (𝓝 0)) (hne : ∀ w ≠ 0, ContinuousAt F w) :
    Continuous F := by
  rw [continuous_iff_continuousAt]; intro w
  by_cases hw : w = 0
  · subst hw; rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hF0,
      tendsto_iff_norm_sub_tendsto_zero]; simpa only [sub_zero] using h0
  · exact hne w hw

private lemma hasFDerivAt_zero_of_bound {F : ℂ → ℂ} (hF0 : F 0 = 0)
    (h0 : Tendsto (fun w ↦ ‖w‖⁻¹ * ‖F w‖) (𝓝[≠] 0) (𝓝 0)) :
    HasFDerivAt F (0 : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hc : ContinuousAt
      (fun x' : ℂ ↦ ‖x' - 0‖⁻¹ * ‖F x' - F 0 - (0 : ℂ →L[ℝ] ℂ) (x' - 0)‖) 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]; simpa [hF0] using h0
  simpa [hF0] using hc.tendsto

private lemma continuous_modelPowLog {k : ℕ} (hk : 1 ≤ k) : Continuous (modelPowLog k) := by
  refine continuous_of_zero_tendsto (modelPowLog_zero k) ?_ fun w hw ↦
    ((continuousAt_id.pow k).mul (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))).comp
        (f := fun x : ℂ ↦ ‖x‖ ^ 2) (continuous_norm.pow 2).continuousAt))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun _ hx ↦ modelPowLog_of_ne_zero hx)
  have h0 : Tendsto (fun x : ℂ ↦ 2 * (‖x‖ ^ k * |Real.log ‖x‖|)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_norm_pow_mul_abs_log_nhdsNE_zero hk)
  refine h0.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
  dsimp only; rw [norm_modelPowLog_of_ne_zero hx]; ring

private lemma hasFDerivAt_pow_real (q : ℕ) (w : ℂ) :
    HasFDerivAt (fun x : ℂ ↦ x ^ q) (ContinuousLinearMap.mul ℝ ℂ ((q : ℂ) * w ^ (q - 1))) w := by
  convert ((hasDerivAt_pow q w).hasFDerivAt).restrictScalars ℝ using 1
  ext v; simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_ofReal_log_norm_sq {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun x : ℂ ↦ (Real.log (‖x‖ ^ 2) : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ w⁻¹ +
        (ContinuousLinearMap.mul ℝ ℂ (star w)⁻¹).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
  refine (Complex.ofRealCLM.hasFDerivAt.comp w
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply, smul_apply,
    innerSL_apply_apply ℝ, smul_eq_mul, Complex.star_def]
  have hinner_c : ((2 * ⟪w, v⟫_ℝ : ℝ) : ℂ) = w * starRingEnd ℂ v + starRingEnd ℂ w * v := by
    apply Complex.ext <;> simp [Complex.inner] <;> ring
  rw [Complex.ofReal_mul, Complex.ofReal_inv, nsmul_eq_mul, Nat.cast_ofNat,
    show ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq], hinner_c]
  field_simp [hw, (map_ne_zero _).mpr hw]; ring

private lemma hasFDerivAt_modelPowLog_of_ne_zero {q : ℕ} (hq : 1 ≤ q) {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (modelPowLog q)
      (ContinuousLinearMap.mul ℝ ℂ ((q : ℂ) * modelPowLog (q - 1) w + w ^ (q - 1)) +
        (ContinuousLinearMap.mul ℝ ℂ (w ^ q / star w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
  refine (((hasFDerivAt_pow_real q w).mul (hasFDerivAt_ofReal_log_norm_sq hw)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw)
      fun _ hx ↦ modelPowLog_of_ne_zero hx)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul, modelPowLog_of_ne_zero hw]
  have hq_pow : w ^ q = w ^ (q - 1) * w := by nth_rw 1 [← Nat.sub_add_cancel hq]; rw [pow_succ]
  rw [hq_pow]; field_simp [hw, star_ne_zero.mpr hw]; ring

private lemma hasFDerivAt_modelPowLog_zero {q : ℕ} (hq : 2 ≤ q) :
    HasFDerivAt (modelPowLog q) (0 : ℂ →L[ℝ] ℂ) 0 := by
  refine hasFDerivAt_zero_of_bound (modelPowLog_zero q) ?_
  have h0 : Tendsto (fun x : ℂ ↦ 2 * (‖x‖ ^ (q - 1) * |Real.log ‖x‖|)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_norm_pow_mul_abs_log_nhdsNE_zero (Nat.le_sub_of_add_le hq))
  refine h0.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
  have hq1 : q = (q - 1) + 1 := by omega
  dsimp only; rw [norm_modelPowLog_of_ne_zero hx]; nth_rw 2 [hq1]; rw [pow_succ']
  field_simp [norm_ne_zero_iff.mpr hx]

private def psiPowConj (q : ℕ) (w : ℂ) : ℂ := if w = 0 then 0 else w ^ q / star w

private lemma psiPowConj_zero (q : ℕ) : psiPowConj q 0 = 0 := by simp [psiPowConj]

private lemma psiPowConj_of_ne_zero {q : ℕ} {w : ℂ} (hw : w ≠ 0) :
    psiPowConj q w = w ^ q / star w := by simp [psiPowConj, hw]

private lemma continuous_psiPowConj {q : ℕ} (hq : 2 ≤ q) : Continuous (psiPowConj q) := by
  refine continuous_of_zero_tendsto (psiPowConj_zero q) ?_ fun w hw ↦
    ((continuousAt_id.pow q).div Complex.conjCLE.continuousAt
      (star_ne_zero.mpr hw)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun _ hx ↦ psiPowConj_of_ne_zero hx)
  refine (tendsto_norm_pow_nhdsNE_zero (by omega : 1 ≤ q - 1)).congr'
    (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
  have hq1 : q = (q - 1) + 1 := by omega
  dsimp only; rw [psiPowConj_of_ne_zero hx, norm_div, norm_pow, norm_star]
  nth_rw 2 [hq1]; rw [pow_succ']; field_simp [norm_ne_zero_iff.mpr hx]

private lemma fderiv_modelPowLog {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    fderiv ℝ (modelPowLog q) w =
      ContinuousLinearMap.mul ℝ ℂ ((q : ℂ) * modelPowLog (q - 1) w + w ^ (q - 1)) +
        (ContinuousLinearMap.mul ℝ ℂ (psiPowConj q w)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  by_cases hw : w = 0
  · subst hw; rw [(hasFDerivAt_modelPowLog_zero hq).fderiv, modelPowLog_zero,
      zero_pow (by omega : q - 1 ≠ 0), psiPowConj_zero]; simp
  · simpa only [psiPowConj_of_ne_zero hw] using
      (hasFDerivAt_modelPowLog_of_ne_zero (by omega : 1 ≤ q) hw).fderiv

/-- `modelPowLog q` is `C¹` everywhere on `ℂ` for `q ≥ 2`. -/
theorem contDiff_one_modelPowLog {q : ℕ} (hq : 2 ≤ q) : ContDiff ℝ 1 (modelPowLog q) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ if hw : w = 0 then hw ▸ (hasFDerivAt_modelPowLog_zero hq).differentiableAt
    else (hasFDerivAt_modelPowLog_of_ne_zero (by omega) hw).differentiableAt, ?_⟩
  rw [show fderiv ℝ (modelPowLog q) = _ from funext (fderiv_modelPowLog hq)]
  exact ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
    (((continuous_const (y := (q : ℂ))).mul
      (continuous_modelPowLog (by omega : 1 ≤ q - 1))).add
      (continuous_id.pow (q - 1)))).add
    (((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous.comp
      ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp (continuous_psiPowConj hq)))

private lemma norm_fderiv_modelPowLog_le {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-1)) :
    ‖fderiv ℝ (modelPowLog q) w‖ ≤ (2 * q + 2 : ℝ) * ‖w‖ ^ (q - 1) * |Real.log ‖w‖| := by
  rw [fderiv_modelPowLog hq w]
  by_cases hw0 : w = 0
  · subst hw0; simp [modelPowLog_zero, zero_pow (by omega : q - 1 ≠ 0), psiPowConj_zero]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h1_le : 1 ≤ |Real.log ‖w‖| := by
      have := (Real.log_le_iff_le_exp hpos).mpr hw; rw [abs_of_neg (by linarith)]; linarith
    have hpsi : ‖psiPowConj q w‖ = ‖w‖ ^ (q - 1) := by
      have hq1 : q = (q - 1) + 1 := by omega
      rw [psiPowConj_of_ne_zero hw0, norm_div, norm_pow, norm_star]
      nth_rw 1 [hq1]; rw [pow_succ']; field_simp [hpos.ne']
    have hcomp : ‖(ContinuousLinearMap.mul ℝ ℂ (psiPowConj q w)).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ ‖w‖ ^ (q - 1) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by rw [hpsi, mul_one]))
    have hadd : ‖(q : ℂ) * modelPowLog (q - 1) w + w ^ (q - 1)‖ ≤
        (q : ℝ) * (2 * ‖w‖ ^ (q - 1) * |Real.log ‖w‖|) + ‖w‖ ^ (q - 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, norm_modelPowLog_of_ne_zero hw0, norm_pow]
    have hpow_abs : ‖w‖ ^ (q - 1) ≤ ‖w‖ ^ (q - 1) * |Real.log ‖w‖| :=
      le_mul_of_one_le_right (pow_nonneg (norm_nonneg w) _) h1_le
    exact (norm_add_le _ _).trans ((add_le_add
      (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _) hcomp).trans (by linarith))

private lemma contDiff_one_of_zero_bound {F : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} (hF0 : F 0 = 0)
    (hF : ∀ w ≠ 0, HasFDerivAt F (D w) w) (hcont : ∀ w ≠ 0, ContinuousAt D w)
    (h0 : Tendsto (fun w ↦ ‖w‖⁻¹ * ‖F w‖) (𝓝[≠] 0) (𝓝 0))
    (hD0 : Tendsto (fun w ↦ ‖D w‖) (𝓝[≠] 0) (𝓝 0)) : ContDiff ℝ 1 F := by
  have hfd0 := hasFDerivAt_zero_of_bound hF0 h0
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ if hw : w = 0 then hw ▸ hfd0.differentiableAt else (hF w hw).differentiableAt,
    continuous_iff_continuousAt.mpr fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hfd0.fderiv,
      tendsto_iff_norm_sub_tendsto_zero]
    refine hD0.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
    dsimp only; rw [sub_zero, (hF x hx).fderiv]
  · exact (hcont w hw).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun x hx ↦ (hF x hx).fderiv)

private lemma contDiff_one_psiPowConj {q : ℕ} (hq : 3 ≤ q) : ContDiff ℝ 1 (psiPowConj q) := by
  let g : ℂ → ℂ := fun x ↦ x ^ q * (star x)⁻¹
  have hg_cd : ∀ w ≠ 0, ContDiffAt ℝ 2 g w := fun w hw ↦
    ((contDiffAt_id (𝕜 := ℝ)).pow q).mul
      ((Complex.conjCLE.contDiff.contDiffAt (x := w)).inv (star_ne_zero.mpr hw))
  refine contDiff_one_of_zero_bound (psiPowConj_zero q)
    (fun w hw ↦ (((hg_cd w hw).differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw)
        fun _ hx ↦ by rw [psiPowConj_of_ne_zero hx, div_eq_mul_inv]))
    (fun w hw ↦ ((hg_cd w hw).fderiv_right (m := 1) (by norm_num)).continuousAt) ?_ ?_
  · refine (tendsto_norm_pow_nhdsNE_zero (by omega : 1 ≤ q - 2)).congr'
      (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
    have hq2 : q = (q - 2) + 2 := by omega
    dsimp only; rw [psiPowConj_of_ne_zero hx, norm_div, norm_pow, norm_star]
    nth_rw 2 [hq2]; rw [pow_add, pow_two]; field_simp [norm_ne_zero_iff.mpr hx]
  · have hlim : Tendsto (fun x : ℂ ↦ ((q : ℝ) + 1) * ‖x‖ ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_norm_pow_nhdsNE_zero (by omega : 1 ≤ q - 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_mem_nhdsWithin.mono fun _ _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hmul := ((hasFDerivAt_pow_real q x).mul
      ((((hasDerivAt_inv (star_ne_zero.mpr hx)).hasFDerivAt).restrictScalars ℝ).comp x
        Complex.conjCLE.hasFDerivAt)).fderiv
    change fderiv ℝ (fun y ↦ y ^ q * (star y)⁻¹) x = _ at hmul
    dsimp only [g]; rw [hmul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, smul_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, Complex.star_def]
    have ht1 : ‖(starRingEnd ℂ x)⁻¹ * ((q : ℂ) * x ^ (q - 1) * v)‖ =
        (q : ℝ) * ‖x‖ ^ (q - 2) * ‖v‖ := by
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [norm_mul, norm_inv, RingHomIsometric.norm_map, norm_mul, norm_mul,
        Complex.norm_natCast, norm_pow]; nth_rw 1 [hq1]; rw [pow_add, pow_one]; field_simp [hxn]
    have ht2 : ‖x ^ q * (starRingEnd ℂ v * -(starRingEnd ℂ x ^ 2)⁻¹)‖ =
        ‖x‖ ^ (q - 2) * ‖v‖ := by
      have hq2 : q = (q - 2) + 2 := by omega
      rw [norm_mul, norm_pow, norm_mul, norm_neg, norm_inv, norm_pow,
        RingHomIsometric.norm_map, RingHomIsometric.norm_map]; nth_rw 1 [hq2]
      rw [pow_add, pow_two]; field_simp [hxn]
    exact (norm_add_le _ _).trans (by rw [ht1, ht2]; ring_nf; exact le_rfl)

/-- `modelPowLog q` is `C²` everywhere on `ℂ` for `q ≥ 3`. -/
theorem contDiff_two_modelPowLog {q : ℕ} (hq : 3 ≤ q) : ContDiff ℝ 2 (modelPowLog q) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv_apply]
  refine ⟨(contDiff_one_modelPowLog (by omega)).differentiable one_ne_zero, by simp, fun v ↦ ?_⟩
  have heq : (fun w ↦ fderiv ℝ (modelPowLog q) w v) = fun w ↦
      ((q : ℂ) * modelPowLog (q - 1) w + w ^ (q - 1)) * v + psiPowConj q w * star v := by
    ext w; rw [fderiv_modelPowLog (by omega) w]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def]
  rw [heq]
  exact (((contDiff_const.mul (contDiff_one_modelPowLog (by omega))).add
    (contDiff_id.pow (q - 1))).mul contDiff_const).add
    ((contDiff_one_psiPowConj hq).mul contDiff_const)

end ModelRegularity

section LocalFactorization

private lemma norm_sub_le_of_mem_ball {z a : ℂ} {r : ℝ} (hz : z ∈ Metric.ball a r) :
    ‖z - a‖ ≤ r := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz).le

private lemma exists_norm_bound_on_closedBall {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (Metric.closedBall a r)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall a r, ‖f z‖ ≤ M := by
  obtain ⟨z₀, -, hz₀⟩ :=
    (isCompact_closedBall a r).exists_isMaxOn ⟨a, Metric.mem_closedBall_self hr.le⟩ hf.norm
  exact ⟨max 0 ‖f z₀‖, le_max_left _ _, fun z hz ↦ (hz₀ hz).trans (le_max_right _ _)⟩

private lemma exists_bound_half_ball {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    {a : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hf : ContinuousOn f (Metric.ball a r₀)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball a (r₀ / 2), ‖f z‖ ≤ M := by
  have hsub : Metric.closedBall a (r₀ / 2) ⊆ Metric.ball a r₀ := fun z hz ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr₀))
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_on_closedBall (half_pos hr₀) (hf.mono hsub)
  exact ⟨M, hM0, fun z hz ↦ hM z (Metric.ball_subset_closedBall hz)⟩

private lemma deriv_div_self_of_factor {f h : ℂ → ℂ} {a z : ℂ} {m : ℕ} {U₀ : Set ℂ}
    (hUo : IsOpen U₀) (hz : z ∈ U₀) (hza : z ≠ a) (hm : 0 < m)
    (hh_d : DifferentiableAt ℂ h z) (hh_ne : h z ≠ 0)
    (hfz_eq : ∀ w ∈ U₀, f w = (w - a) ^ m * h w) :
    deriv f z / f z = (m : ℂ) / (z - a) + deriv h z / h z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ (w - a) ^ m * h w :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) hfz_eq
  have hd : deriv (fun w ↦ (w - a) ^ m * h w) z =
      (m : ℂ) * (z - a) ^ (m - 1) * h z + (z - a) ^ m * deriv h z := by
    have hd0 : deriv ((fun x ↦ x - a) ^ m * h) z =
        (m : ℂ) * (z - a) ^ (m - 1) * h z + (z - a) ^ m * deriv h z := by
      simpa using ((((hasDerivAt_id z).sub_const a).pow m).mul hh_d.hasDerivAt).deriv
    exact hd0
  have hm1 : (z - a) ^ m = (z - a) ^ (m - 1) * (z - a) := by
    nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_succ]
  rw [hev.deriv_eq, hfz_eq z hz, hd, hm1]; field_simp [sub_ne_zero.mpr hza, hh_ne]

private lemma log_norm_sq_factor {f h : ℂ → ℂ} {z a : ℂ} {m : ℕ} (hza : z ≠ a) (hhz : h z ≠ 0)
    (hfz : f z = (z - a) ^ m * h z) :
    Real.log (‖f z‖ ^ 2) = (m : ℝ) * Real.log (‖z - a‖ ^ 2) + Real.log (‖h z‖ ^ 2) := by
  have hn1 : 0 < ‖z - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
  have hn2 : 0 < ‖h z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhz)
  rw [hfz, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
    Real.log_mul (pow_pos hn1 _).ne' hn2.ne', Real.log_pow]

private lemma exists_local_factorization_near_zero {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (hUo : IsOpen U) (hfin : {z ∈ U | f z = 0}.Finite)
    (hf_an : AnalyticAt ℂ f a) (ha : a ∈ U) (hfa : f a = 0)
    (hm_pos : 0 < analyticOrderNatAt f a) (hntop : analyticOrderAt f a ≠ ⊤) :
    ∃ (r : ℝ) (Q h : ℂ → ℂ),
      0 < r ∧ Metric.ball a r ⊆ U ∧ AnalyticOnNhd ℂ Q univ ∧ Q a ≠ 0 ∧
      AnalyticOnNhd ℂ h (Metric.ball a r) ∧ (∀ z ∈ Metric.ball a r, h z ≠ 0) ∧
      (∀ z, endpointPoly U f z = (z - a) * Q z) ∧
      (∀ z ∈ Metric.ball a r, f z = (z - a) ^ analyticOrderNatAt f a * h z) ∧
      (∀ z ∈ Metric.ball a r, z ≠ a → f z ≠ 0) ∧
      ∀ q ≥ 1, ∀ z ∈ Metric.ball a r, endpointUPow q U f z =
        (analyticOrderNatAt f a : ℂ) * Q z ^ q * modelPowLog q (z - a) +
          endpointPoly U f z ^ q * (Real.log (‖h z‖ ^ 2) : ℂ) := by
  obtain ⟨Q, hQ_an, hQa, hPQ⟩ :=
    exists_endpointPoly_eq_mul_of_mem ((mem_zeroSetFinset hfin).mpr ⟨ha, hfa⟩)
  obtain ⟨h, hh_an, hha, hev⟩ :=
    (hf_an.analyticOrderNatAt_eq_iff hntop).mp (rfl : analyticOrderNatAt f a = _)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem (hUo.mem_nhds ha) hh_an.eventually_analyticAt)
      (hh_an.continuousAt.eventually_ne hha)) hev)
  have hfz : ∀ z ∈ Metric.ball a r, f z = (z - a) ^ analyticOrderNatAt f a * h z :=
    fun z hz ↦ by simpa [smul_eq_mul] using (hball hz).2
  have hnz : ∀ z ∈ Metric.ball a r, z ≠ a → f z ≠ 0 := fun z hz hza ↦ by
    rw [hfz z hz]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hza)) (hball hz).1.2
  refine ⟨r, Q, h, hr, fun z hz ↦ (hball hz).1.1.1, hQ_an, hQa, fun z hz ↦ (hball hz).1.1.2,
    fun z hz ↦ (hball hz).1.2, hPQ, hfz, hnz, fun q hq z hz ↦ ?_⟩
  by_cases hza : z = a
  · subst hza; simp [endpointUPow, hfa, modelPowLog_zero, hPQ z, zero_pow (by omega : q ≠ 0)]
  · rw [endpointUPow_of_ne_zero (hnz z hz hza),
      log_norm_sq_factor hza (hball hz).1.2 (hfz z hz), Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, modelPowLog_of_ne_zero (sub_ne_zero.mpr hza), hPQ z, mul_pow]; ring

private lemma endpointUPow_contDiffOn_of_model {q : ℕ} {n : WithTop ℕ∞} (hq : 1 ≤ q)
    (hmod : ContDiff ℝ n (modelPowLog q)) {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U)
    (hUc : IsConnected U) (hUb : Bornology.IsBounded U) (hf : AnalyticOnNhd ℂ f (closure U))
    (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    ContDiffOn ℝ n (endpointUPow q U f) U := by
  obtain ⟨hfin, hord⟩ := finite_zeros_inter_of_analyticOnNhd_closure hUc hUb hf hf_nc
  rw [hUo.contDiffOn_iff]; intro a ha
  have hfa_an : AnalyticAt ℂ f a := hf a (subset_closure ha)
  by_cases hfa : f a = 0
  · obtain ⟨hm_pos, hntop⟩ := hord a ha hfa
    obtain ⟨r, Q, h, hr, _, hQ_an, _, hh_an, hh_ne, _, _, _, hdec⟩ :=
      exists_local_factorization_near_zero hUo hfin hfa_an ha hfa hm_pos hntop
    refine ContDiffAt.congr_of_eventuallyEq
      ((contDiffAt_const.mul ((((hQ_an a (mem_univ a)).pow q).contDiffAt).restrict_scalars ℝ)
        |>.mul (hmod.contDiffAt.comp a (contDiff_id.sub contDiff_const).contDiffAt)).add
        (((contDiff_endpointPoly U f).pow q).contDiffAt.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp a
            (((((hh_an a (Metric.mem_ball_self hr)).contDiffAt).restrict_scalars ℝ).norm_sq ℝ).log
              (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hh_ne a (Metric.mem_ball_self hr))))))))
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
        fun z hz ↦ hdec q hq z hz)
  · exact endpointUPow_contDiffAt_of_ne_zero hfa_an hfa

/-- `u_q ∈ C¹(U)` for every `q ≥ 2`. -/
theorem endpointUPow_contDiffOn_one {q : ℕ} (hq : 2 ≤ q) {U : Set ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hf : AnalyticOnNhd ℂ f (closure U)) (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    ContDiffOn ℝ 1 (endpointUPow q U f) U :=
  endpointUPow_contDiffOn_of_model (by omega) (contDiff_one_modelPowLog hq) hUo hUc hUb hf hf_nc

/-- `u_q ∈ C²(U)` for every `q ≥ 3` (critical-exponent remark). -/
theorem endpointUPow_contDiffOn_two {q : ℕ} (hq : 3 ≤ q) {U : Set ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hf : AnalyticOnNhd ℂ f (closure U)) (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    ContDiffOn ℝ 2 (endpointUPow q U f) U :=
  endpointUPow_contDiffOn_of_model (by omega) (contDiff_two_modelPowLog hq) hUo hUc hUb hf hf_nc

private lemma norm_fderiv_mul_le {A B : ℂ → ℂ} {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    ‖fderiv ℝ (fun w ↦ A w * B w) z‖ ≤ ‖A z‖ * ‖fderiv ℝ B z‖ + ‖B z‖ * ‖fderiv ℝ A z‖ := by
  rw [fderiv_fun_mul hA hB]
  exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))

private lemma endpointU_asymptotics_near_zero {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (hUo : IsOpen U) (hfin : {z ∈ U | f z = 0}.Finite) (hf_an : AnalyticAt ℂ f a) (ha : a ∈ U)
    (hfa : f a = 0) (hm_pos : 0 < analyticOrderNatAt f a) (hntop : analyticOrderAt f a ≠ ⊤) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ Real.exp (-1) ∧ 0 ≤ C ∧ Metric.ball a r ⊆ U ∧
      (∀ z ∈ Metric.ball a r, z ≠ a → f z ≠ 0) ∧
      ∀ z ∈ Metric.ball a r \ {a},
        ‖endpointU U f z‖ ≤ C * (‖z - a‖ ^ 2 * |Real.log ‖z - a‖|) ∧
        ‖fderiv ℝ (endpointU U f) z‖ ≤ C * (‖z - a‖ * |Real.log ‖z - a‖|) := by
  obtain ⟨r₀, Q, h, hr₀, hballU, hQ_an, _, hh_an, hh_ne, hPQ, _, hnz, hdec⟩ :=
    exists_local_factorization_near_zero hUo hfin hf_an ha hfa hm_pos hntop
  let r := min (r₀ / 2) (Real.exp (-1))
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (Real.exp_pos _)
  have hsub_half : Metric.ball a r ⊆ Metric.ball a (r₀ / 2) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub_r0 : Metric.ball a (r₀ / 2) ⊆ Metric.ball a r₀ :=
    Metric.ball_subset_ball (half_le_self hr₀.le)
  let F₁ : ℂ → ℂ := fun z ↦ (analyticOrderNatAt f a : ℂ) * Q z ^ 2
  let F₂ : ℂ → ℂ := fun z ↦ Q z ^ 2 * (Real.log (‖h z‖ ^ 2) : ℂ)
  have hF₁_cd : ContDiffOn ℝ 1 F₁ (Metric.ball a r₀) := fun z _ ↦
    (contDiffAt_const.mul
      (((hQ_an z (mem_univ z)).pow 2).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  have hF₂_cd : ContDiffOn ℝ 1 F₂ (Metric.ball a r₀) := fun z hz ↦
    ((((hQ_an z (mem_univ z)).pow 2).contDiffAt.restrict_scalars ℝ).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((((hh_an z hz).contDiffAt.restrict_scalars ℝ).norm_sq ℝ).log
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hh_ne z hz)))))).contDiffWithinAt
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_half_ball hr₀ hF₁_cd.continuousOn
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_half_ball hr₀
    (hF₁_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  obtain ⟨M₃, _, hM₃⟩ := exists_bound_half_ball hr₀ hF₂_cd.continuousOn
  obtain ⟨M₄, _, hM₄⟩ := exists_bound_half_ball hr₀
    (hF₂_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  let M := max (max M₁ M₂) (max M₃ M₄)
  have hM_nn : 0 ≤ M := (norm_nonneg (F₁ a)).trans
    ((hM₁ a (Metric.mem_ball_self (half_pos hr₀))).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨r, 11 * M, hr_pos, min_le_right _ _, by positivity,
    fun z hz ↦ hballU (hsub_r0 (hsub_half hz)), fun z hz ↦ hnz z (hsub_r0 (hsub_half hz)),
    fun z ⟨hz, hza⟩ ↦ ?_⟩
  have hzh := hsub_half hz; have hzb0 := hsub_r0 hzh
  have hF₁_le : ‖F₁ z‖ ≤ M := (hM₁ z hzh).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hdF₁_le : ‖fderiv ℝ F₁ z‖ ≤ M :=
    (hM₂ z hzh).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hF₂_le : ‖F₂ z‖ ≤ M := (hM₃ z hzh).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdF₂_le : ‖fderiv ℝ F₂ z‖ ≤ M :=
    (hM₄ z hzh).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hw_le : ‖z - a‖ ≤ Real.exp (-1) :=
    (norm_sub_le_of_mem_ball hz).trans (min_le_right _ _)
  have h1_le : 1 ≤ |Real.log ‖z - a‖| := by
    have := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (sub_ne_zero.mpr hza))).mpr hw_le
    rw [abs_of_neg (by linarith)]; linarith
  have hmod_norm : ‖modelPowLog 2 (z - a)‖ = 2 * ‖z - a‖ ^ 2 * |Real.log ‖z - a‖| :=
    norm_modelPowLog_of_ne_zero (sub_ne_zero.mpr hza)
  have hmod_fd : ‖fderiv ℝ (fun w ↦ modelPowLog 2 (w - a)) z‖ ≤
      6 * ‖z - a‖ * |Real.log ‖z - a‖| := by
    have h1 : HasFDerivAt (modelPowLog 2) (fderiv ℝ (modelPowLog 2) (z - a)) (z - a) :=
      ((contDiff_one_modelPowLog (q := 2) (by norm_num)).differentiable
        one_ne_zero (z - a)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ ↦ w - a) (ContinuousLinearMap.id ℝ ℂ) z := by
      simpa using (hasFDerivAt_id z).sub_const a
    have hcomp := (h1.comp z h2).fderiv
    change fderiv ℝ (fun w ↦ modelPowLog 2 (w - a)) z = _ at hcomp
    rw [hcomp, ContinuousLinearMap.comp_id]
    have hle := norm_fderiv_modelPowLog_le (q := 2) (by norm_num) hw_le
    norm_num at hle; exact hle
  have hsq_fd : ‖fderiv ℝ (fun w ↦ (w - a) ^ 2) z‖ ≤ 2 * ‖z - a‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h0 := ((((hasDerivAt_id z).sub_const a).pow 2).hasFDerivAt.restrictScalars ℝ).fderiv
    change fderiv ℝ (fun w ↦ (id w - a) ^ 2) z = _ at h0
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h0
    rw [DFunLike.congr_fun h0 v, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_ofNat]; ring_nf; exact le_rfl
  have hev_u : endpointU U f =ᶠ[𝓝 z] fun w ↦ F₁ w * modelPowLog 2 (w - a) + (w - a) ^ 2 * F₂ w :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzb0) fun w hw ↦ by
      rw [endpointU, hdec 2 (by norm_num) w hw, hPQ w, mul_pow]; dsimp only [F₁, F₂]; ring
  have hF₁_d : DifferentiableAt ℝ F₁ z :=
    (hF₁_cd.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hzb0)
  have hF₂_d : DifferentiableAt ℝ F₂ z :=
    (hF₂_cd.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hzb0)
  have hmod_d : DifferentiableAt ℝ (fun w ↦ modelPowLog 2 (w - a)) z :=
    ((contDiff_one_modelPowLog (q := 2) (by norm_num)).differentiable one_ne_zero _).comp z
      (differentiableAt_id.sub (differentiableAt_const a))
  have hsq_d : DifferentiableAt ℝ (fun w ↦ (w - a) ^ 2) z :=
    (differentiableAt_id.sub (differentiableAt_const a)).pow 2
  have hexp_le : ‖z - a‖ ^ 2 ≤ ‖z - a‖ := by
    nlinarith [norm_nonneg (z - a), hw_le.trans (Real.exp_le_one_iff.mpr (by norm_num))]
  constructor
  · rw [hev_u.eq_of_nhds]
    have h1 : ‖F₁ z * modelPowLog 2 (z - a)‖ ≤ M * (2 * ‖z - a‖ ^ 2 * |Real.log ‖z - a‖|) := by
      rw [norm_mul, hmod_norm]; exact mul_le_mul_of_nonneg_right hF₁_le (by positivity)
    have h2 : ‖(z - a) ^ 2 * F₂ z‖ ≤ (‖z - a‖ ^ 2 * |Real.log ‖z - a‖|) * M := by
      rw [norm_mul, norm_pow]; exact mul_le_mul (le_mul_of_one_le_right (sq_nonneg _) h1_le)
        hF₂_le (norm_nonneg _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    have hnn : 0 ≤ M * (‖z - a‖ ^ 2 * |Real.log ‖z - a‖|) := by positivity
    exact (norm_add_le _ _).trans (by linarith)
  · rw [hev_u.fderiv_eq, fderiv_fun_add (hF₁_d.fun_mul hmod_d) (hsq_d.fun_mul hF₂_d)]
    have hnb1 : ‖fderiv ℝ (fun w ↦ F₁ w * modelPowLog 2 (w - a)) z‖ ≤
        M * (6 * ‖z - a‖ * |Real.log ‖z - a‖|) + (2 * ‖z - a‖ ^ 2 * |Real.log ‖z - a‖|) * M :=
      (norm_fderiv_mul_le hF₁_d hmod_d).trans (add_le_add
        (mul_le_mul hF₁_le hmod_fd (norm_nonneg _) hM_nn)
        (by rw [hmod_norm]; exact mul_le_mul_of_nonneg_left hdF₁_le (by positivity)))
    have hnb2 : ‖fderiv ℝ (fun w ↦ (w - a) ^ 2 * F₂ w) z‖ ≤
        ‖z - a‖ ^ 2 * M + M * (2 * ‖z - a‖) :=
      (norm_fderiv_mul_le hsq_d hF₂_d).trans (add_le_add
        (by rw [norm_pow]; exact mul_le_mul_of_nonneg_left hdF₂_le (sq_nonneg _))
        (mul_le_mul hF₂_le hsq_fd (norm_nonneg _) hM_nn))
    have hr1 : ‖z - a‖ ≤ ‖z - a‖ * |Real.log ‖z - a‖| :=
      le_mul_of_one_le_right (norm_nonneg _) h1_le
    have hM2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg (Real.log ‖z - a‖))) hM_nn
    have hM3 := mul_le_mul_of_nonneg_left (hexp_le.trans hr1) hM_nn
    have hM4 := mul_le_mul_of_nonneg_left hr1 hM_nn
    exact (norm_add_le _ _).trans (by linarith)

end LocalFactorization

section MainTheorem

/-- `g ∈ L^∞_{loc}(U)` for Theorem 1.6(2). -/
theorem endpointG_memLpLoc {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hf : AnalyticOnNhd ℂ f (closure U))
    (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    TauCeti.MemLpLoc ⊤ U (endpointG U f) := by
  obtain ⟨hfin, hord⟩ := finite_zeros_inter_of_analyticOnNhd_closure hUc hUb hf hf_nc
  rw [TauCeti.memLpLoc_iff_locally]; intro a ha
  have hfa_an : AnalyticAt ℂ f a := hf a (subset_closure ha)
  by_cases hfa : f a = 0
  · obtain ⟨hm_pos, hntop⟩ := hord a ha hfa
    obtain ⟨r₀, Q, h, hr₀, hballU, hQ_an, _, hh_an, hh_ne, hPQ, hfz_eq, hnz, _⟩ :=
      exists_local_factorization_near_zero hUo hfin hfa_an ha hfa hm_pos hntop
    let r := r₀ / 2
    have hsub_r0 : Metric.ball a r ⊆ Metric.ball a r₀ :=
      Metric.ball_subset_ball (half_le_self hr₀.le)
    have hQ_d : ∀ z, DifferentiableAt ℂ Q z := fun z ↦ (hQ_an z (mem_univ z)).differentiableAt
    let Φ : ℂ → ℝ := fun z ↦ ‖Q z‖ * ‖Q z + (z - a) * deriv Q z‖
    have hΦ_c : Continuous Φ := continuous_iff_continuousAt.mpr fun z ↦
      ((hQ_d z).continuousAt.norm).mul (((hQ_d z).continuousAt.add
        ((continuousAt_id.sub continuousAt_const).mul
          (hQ_an.deriv z (mem_univ z)).continuousAt)).norm)
    let Ψ : ℂ → ℝ := fun z ↦ ‖deriv h z / h z‖
    have hΨ_c : ContinuousOn Ψ (Metric.ball a r₀) := fun z hz ↦
      (((hh_an.deriv z hz).continuousAt.div (hh_an z hz).continuousAt
        (hh_ne z hz)).norm).continuousWithinAt
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_half_ball hr₀ hΦ_c.continuousOn
    obtain ⟨M₂, _, hM₂⟩ := exists_bound_half_ball hr₀ hΨ_c
    let C : ℝ := 8 * M₁ * ((analyticOrderNatAt f a : ℝ) + r * M₂)
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨Metric.ball a r, mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr₀))), ?_⟩
    rw [TauCeti.memLpLoc_iff]; intro K hKV hKc
    have haes : AEStronglyMeasurable (endpointG U f) (volume.restrict K) := by
      have hK_eq : volume.restrict (K \ {a}) = volume.restrict K :=
        Measure.restrict_congr_set
          (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton a)) fun z hz ↦ by
            by_cases hzK : z ∈ K <;> simp [hzK, show z ≠ a from hz])
      rw [← hK_eq]
      have ho : IsOpen (Metric.ball a r \ {a}) := Metric.isOpen_ball.sdiff isClosed_singleton
      exact (((endpointU_contDiffOn_of_ne_zero ho hf
        (fun z hz ↦ subset_closure (hballU (hsub_r0 hz.1)))
        fun z hz ↦ hnz z (hsub_r0 hz.1) hz.2).continuousOn_laplacian ho).congr
        fun z hz ↦ endpointG_of_ne_zero (hnz z (hsub_r0 hz.1) hz.2)).mono
        (fun z (hz : z ∈ K \ {a}) ↦ ⟨hKV hz.1, hz.2⟩) |>.aestronglyMeasurable
        (hKc.measurableSet.diff isClosed_singleton.measurableSet)
    refine MeasureTheory.memLp_top_of_bound haes C
      (ae_restrict_of_forall_mem hKc.measurableSet fun z hzK ↦ ?_)
    by_cases hza : z = a
    · subst hza; simp [endpointG, hfa, hC_nn]
    · have hzb0 := hsub_r0 (hKV hzK)
      rw [endpointG_eq_of_ne_zero (hf z (subset_closure (hballU hzb0))) (hnz z hzb0 hza)]
      have hdP : deriv (endpointPoly U f) z = Q z + (z - a) * deriv Q z := by
        rw [show endpointPoly U f = fun w ↦ (w - a) * Q w from funext hPQ]
        have hd := (((hasDerivAt_id z).sub_const a).mul (hQ_d z).hasDerivAt).deriv
        change deriv (fun w ↦ (id w - a) * Q w) z = _ at hd
        simp only [id] at hd; rw [hd]; ring
      have hdf := deriv_div_self_of_factor Metric.isOpen_ball hzb0 hza hm_pos
        (hh_an z hzb0).differentiableAt (hh_ne z hzb0) hfz_eq
      have hnorm_div : ‖star (deriv f z) / star (f z)‖ ≤
          (analyticOrderNatAt f a : ℝ) / ‖z - a‖ + Ψ z := by
        rw [norm_div, norm_star, norm_star, ← norm_div, hdf]
        exact (norm_add_le _ _).trans (add_le_add (by rw [norm_div, Complex.norm_natCast]) le_rfl)
      have hΦ_le : Φ z ≤ M₁ := by
        simpa [Φ, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
          hM₁ z (hKV hzK)
      have hΨ_le : Ψ z ≤ M₂ := by
        simpa [Ψ, Real.norm_of_nonneg (norm_nonneg _)] using hM₂ z (hKV hzK)
      have hzr : ‖z - a‖ ≤ r := norm_sub_le_of_mem_ball (hKV hzK)
      have hΦ_nn : 0 ≤ Φ z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hzn : ‖z - a‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hza)).ne'
      calc ‖8 * endpointPoly U f z * deriv (endpointPoly U f) z * (star (deriv f z) / star (f z))‖
          = 8 * (‖z - a‖ * Φ z) * ‖star (deriv f z) / star (f z)‖ := by
            rw [mul_assoc (8 : ℂ) (endpointPoly U f z), norm_mul, norm_mul, Complex.norm_ofNat,
              hPQ z, hdP, norm_mul, norm_mul]; dsimp only [Φ]; ring
        _ ≤ 8 * (‖z - a‖ * Φ z) * ((analyticOrderNatAt f a : ℝ) / ‖z - a‖ + Ψ z) := by gcongr
        _ = 8 * Φ z * ((analyticOrderNatAt f a : ℝ) + ‖z - a‖ * Ψ z) := by field_simp [hzn]
        _ ≤ C := by dsimp only [C]; gcongr
  · let V : Set ℂ := {z ∈ U | f z ≠ 0}
    have hVo : IsOpen V :=
      (hf.differentiableOn.mono subset_closure).continuousOn.isOpen_inter_preimage
        hUo isClosed_singleton.isOpen_compl
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds ⟨ha, hfa⟩),
      (((endpointU_contDiffOn_of_ne_zero hVo hf (fun _ hz ↦ subset_closure hz.1)
        fun _ hz ↦ hz.2).continuousOn_laplacian hVo).memLpLoc (p := ⊤)).congr_ae
        (Filter.Eventually.mono (ae_restrict_mem (s := V) hVo.measurableSet) fun _ hz ↦
          (endpointG_of_ne_zero hz.2).symm)⟩

/-- Distributional Poisson equation `Δ u = g` on `U` for Theorem 1.6(2). -/
theorem endpointU_hasWeakLaplacianOn {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hf : AnalyticOnNhd ℂ f (closure U))
    (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    HasWeakLaplacianOn ⟨U, hUo⟩ (endpointU U f) (endpointG U f) := by
  obtain ⟨hfin, hord⟩ := finite_zeros_inter_of_analyticOnNhd_closure hUc hUb hf hf_nc
  have hu_c1 := endpointUPow_contDiffOn_one (q := 2) (by norm_num) hUo hUc hUb hf hf_nc
  have hg_lp := endpointG_memLpLoc hUo hUc hUb hf hf_nc
  rw [hasWeakLaplacianOn_iff_locally]; intro a ha
  have hfa_an : AnalyticAt ℂ f a := hf a (subset_closure ha)
  by_cases hfa : f a = 0
  · obtain ⟨hm_pos, hntop⟩ := hord a ha hfa
    obtain ⟨R, C, hR, hR_exp, hC_nn, hBU, hnz, hbound⟩ :=
      endpointU_asymptotics_near_zero hUo hfin hfa_an ha hfa hm_pos hntop
    let V : Opens ℂ := ⟨Metric.ball a R, Metric.isOpen_ball⟩
    have hu_loc : LocallyIntegrableOn (endpointU U f) V volume :=
      (hu_c1.continuousOn.mono hBU).locallyIntegrableOn V.isOpen.measurableSet
    have hg_loc : LocallyIntegrableOn (endpointG U f) V volume :=
      (hg_lp.mono_set hBU).locallyIntegrableOn le_top V.isOpen.isLocallyClosed
    refine ⟨V, Metric.mem_ball_self hR, hasWeakLaplacianOn_iff.mpr ⟨hu_loc, hg_loc, fun φ ↦ ?_⟩⟩
    have hu_c2 := endpointU_contDiffOn_of_ne_zero (Metric.isOpen_ball.sdiff isClosed_singleton) hf
      (fun _ hz ↦ subset_closure (hBU hz.1)) fun z hz ↦ hnz z hz.1 hz.2
    obtain ⟨M₁, hM₁⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hfφ : Continuous (fderiv ℝ (φ : ℂ → ℝ)) := φ.contDiff.continuous_fderiv (by simp)
    obtain ⟨M₂, hM₂⟩ := hfφ.bounded_above_of_compact_support (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
    let M := max 0 (max M₁ M₂)
    have hM_nn : 0 ≤ M := le_max_left _ _
    let ε_seq : ℕ → ℝ := fun n ↦ R / (n + 2 : ℝ)
    have hε_pos : ∀ n, 0 < ε_seq n := fun n ↦ div_pos hR (by positivity)
    have hε_lt : ∀ n, ε_seq n < R := fun n ↦
      div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hε_0 : Tendsto ε_seq atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let H : ℂ → ℂ := fun z ↦ Δ (φ : ℂ → ℝ) z • endpointU U f z - (φ : ℂ → ℝ) z • endpointG U f z
    let A : ℕ → Set ℂ := fun n ↦ {z : ℂ | ε_seq n ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ R}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      (measurableSet_le measurable_const
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).inter
        (measurableSet_le
          (continuous_norm.comp (continuous_id.sub continuous_const)).measurable measurable_const)
    have hH_out : ∀ z, z ∉ Metric.ball a R → H z = 0 := fun z hzb ↦ by
      have hnot : z ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hzb (φ.tsupport_subset h)
      simp [H, image_eq_zero_of_notMem_tsupport hnot,
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (TauCeti.tsupport_laplacian_subset _ h)]
    have hi1 : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z • endpointU U f z) := by
      simpa only [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (laplacianCLM ℝ ℂ 𝓓(V, ℝ) φ) hu_loc
    have hi2 := TestFunction.integrable_smul φ hg_loc
    have hLHS_eq : ∀ n, (∫ z, (A n).indicator H z) =
        ∫ z in A n, Δ (φ : ℂ → ℝ) z • endpointU U f z -
          (φ : ℂ → ℝ) z • Δ (endpointU U f) z := fun n ↦ by
      rw [integral_indicator (hA_meas n)]
      refine setIntegral_congr_fun (hA_meas n) fun z hz ↦ ?_
      by_cases hzb : z ∈ Metric.ball a R
      · have hza : z ≠ a := fun h ↦ by
          subst h; have := hz.1; rw [sub_self, norm_zero] at this; linarith [hε_pos n]
        simp only [H, endpointG_of_ne_zero (hnz z hzb hza)]
      · have hnot : z ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hzb (φ.tsupport_subset h)
        simp [H, image_eq_zero_of_notMem_tsupport hnot,
          image_eq_zero_of_notMem_tsupport fun h ↦ hnot (TauCeti.tsupport_laplacian_subset _ h)]
    have hLHS_tend : Tendsto (fun n ↦ ∫ z, (A n).indicator H z) atTop (𝓝 (∫ z, H z)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖H z‖)
        (Eventually.of_forall fun n ↦ (hi1.sub hi2).aestronglyMeasurable.indicator (hA_meas n))
        (Eventually.of_forall fun n ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _)
        (hi1.sub hi2).norm ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with z hz
      by_cases hzb : z ∈ Metric.ball a R
      · have hzn : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
        exact tendsto_const_nhds.congr' ((hε_0.eventually (gt_mem_nhds hzn)).mono fun n hn ↦
          (indicator_of_mem (⟨hn.le, norm_sub_le_of_mem_ball hzb⟩ : z ∈ A n) H).symm)
      · simp [indicator, hH_out z hzb]
    have hRHS_bound : ∀ n,
        ‖∫ z, (A n).indicator H z‖ ≤ ε_seq n * (4 * Real.pi * M * C) := fun n ↦ by
      rw [hLHS_eq n, integral_annulus_laplacian_sub_eq_circleIntegral (hε_pos n) (hε_lt n) hu_c2 φ,
        norm_smul, Real.norm_of_nonneg (hε_pos n).le]
      gcongr
      have hε_1 : ε_seq n ≤ 1 :=
        (hε_lt n).le.trans (hR_exp.trans (Real.exp_le_one_iff.mpr (by norm_num)))
      have hεlog : ε_seq n * |Real.log (ε_seq n)| ≤ 1 := mul_abs_log_le_one (hε_pos n) hε_1
      have hε2log : ε_seq n ^ 2 * |Real.log (ε_seq n)| ≤ 1 := by
        nlinarith [hε_pos n, abs_nonneg (Real.log (ε_seq n))]
      have hbd : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
          ‖(φ : ℂ → ℝ) (circleMap a (ε_seq n) θ) •
              fderiv ℝ (endpointU U f) (circleMap a (ε_seq n) θ) (Complex.exp (θ * I)) -
            fderiv ℝ (φ : ℂ → ℝ) (circleMap a (ε_seq n) θ) (Complex.exp (θ * I)) •
              endpointU U f (circleMap a (ε_seq n) θ)‖ ≤ 2 * M * C := fun θ _ ↦ by
        have hcn : ‖circleMap a (ε_seq n) θ - a‖ = ε_seq n := by
          rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (hε_pos n)]
        have hcm : circleMap a (ε_seq n) θ ∈ Metric.ball a R \ {a} :=
          ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm, hcn]; exact hε_lt n),
            fun h0 ↦ by rw [h0, sub_self, norm_zero] at hcn; linarith [hε_pos n]⟩
        have hexp1 : ‖Complex.exp (θ * I)‖ = 1 := by simp [mul_comm]
        obtain ⟨hu_b, hdf_b⟩ := hbound (circleMap a (ε_seq n) θ) hcm
        rw [hcn] at hu_b hdf_b
        have h1 : ‖(φ : ℂ → ℝ) (circleMap a (ε_seq n) θ) •
            fderiv ℝ (endpointU U f) (circleMap a (ε_seq n) θ) (Complex.exp (θ * I))‖ ≤ M * C := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hM₁ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
            (((fderiv ℝ (endpointU U f) _).le_opNorm _).trans (by
              rw [hexp1, mul_one]; exact hdf_b.trans
                ((mul_le_mul_of_nonneg_left hεlog hC_nn).trans_eq (mul_one C))))
            (norm_nonneg _) hM_nn
        have h2 : ‖fderiv ℝ (φ : ℂ → ℝ) (circleMap a (ε_seq n) θ) (Complex.exp (θ * I)) •
            endpointU U f (circleMap a (ε_seq n) θ)‖ ≤ M * C := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (((fderiv ℝ (φ : ℂ → ℝ) _).le_opNorm _).trans (by
            rw [hexp1, mul_one]; exact (hM₂ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
            (hu_b.trans ((mul_le_mul_of_nonneg_left hε2log hC_nn).trans_eq (mul_one C)))
            (norm_nonneg _) hM_nn
        exact (norm_sub_le _ _).trans (by linarith)
      calc ‖∫ θ in -Real.pi..Real.pi, _‖
          ≤ (2 * M * C) * |Real.pi - (-Real.pi)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = 4 * Real.pi * M * C := by
            rw [sub_neg_eq_add, two_mul, abs_of_pos (by positivity)]; ring
    have hH_zero : ‖∫ z, H z‖ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' hLHS_tend.norm
        (by simpa using hε_0.mul tendsto_const_nhds) hRHS_bound) (norm_nonneg _)
    rw [norm_eq_zero, show (∫ z, H z) = (∫ z, Δ (φ : ℂ → ℝ) z • endpointU U f z) -
      ∫ z, (φ : ℂ → ℝ) z • endpointG U f z from integral_sub hi1 hi2, sub_eq_zero] at hH_zero
    exact hH_zero
  · let V_set : Set ℂ := {z ∈ U | f z ≠ 0}
    have hVo : IsOpen V_set :=
      (hf.differentiableOn.mono subset_closure).continuousOn.isOpen_inter_preimage
        hUo isClosed_singleton.isOpen_compl
    have hae_v : ∀ᵐ z ∂(volume.restrict V_set), z ∈ V_set := ae_restrict_mem hVo.measurableSet
    exact ⟨⟨V_set, hVo⟩, ⟨ha, hfa⟩,
      (hasWeakLaplacianOn_of_contDiffOn (Ω := ⟨V_set, hVo⟩)
        (endpointU_contDiffOn_of_ne_zero hVo hf (fun _ hz ↦ subset_closure hz.1)
          fun _ hz ↦ hz.2)).congr_ae EventuallyEq.rfl
        (hae_v.mono fun _ hz ↦ (endpointG_of_ne_zero hz.2).symm)⟩

/-- Singular asymptotic `(eq:singular-second-derivative-u)`:
`∂_z^2 u(z) = 2 m R(a) log |z - a|^2 + O(1)` as `z → a`, with `m ≥ 1` and `R(a) ≠ 0`. -/
private lemma second_wirtingerDeriv_endpointU_asymptotic {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (hUo : IsOpen U) (hfin : {z ∈ U | f z = 0}.Finite) (hf : AnalyticOnNhd ℂ f (closure U))
    (ha : a ∈ U) (hfa : f a = 0)
    (hm_pos : 0 < analyticOrderNatAt f a) (hntop : analyticOrderAt f a ≠ ⊤) :
    ∃ (r B : ℝ) (c₀ : ℂ), 0 < r ∧ c₀ ≠ 0 ∧ Metric.ball a r ⊆ U ∧
      (∀ z ∈ Metric.ball a r, z ≠ a → f z ≠ 0) ∧
      ∀ z ∈ Metric.ball a r \ {a},
        ‖TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) z 1 -
          c₀ * (Real.log (‖z - a‖ ^ 2) : ℂ)‖ ≤ B := by
  obtain ⟨r₀, Q, h, hr₀, hballU, hQ_an, hQa, hh_an, hh_ne, hPQ, hfz_eq, hnz, _⟩ :=
    exists_local_factorization_near_zero hUo hfin (hf a (subset_closure ha)) ha hfa hm_pos hntop
  let R : ℂ → ℂ := fun z ↦ Q z ^ 2
  have hR_an : AnalyticOnNhd ℂ R univ := fun z _ ↦ (hQ_an z (mem_univ z)).pow 2
  let P := endpointPoly U f
  have hP2_an : AnalyticOnNhd ℂ (fun w ↦ P w ^ 2) univ := fun z _ ↦
    (analyticOnNhd_endpointPoly U f z (mem_univ z)).pow 2
  have hd1 : deriv (fun w ↦ P w ^ 2) = fun w ↦ 2 * (w - a) * R w + (w - a) ^ 2 * deriv R w := by
    ext w
    rw [show (fun y ↦ P y ^ 2) = fun y ↦ (y - a) ^ 2 * R y from
      funext fun y ↦ by dsimp only [P, R]; rw [hPQ y, mul_pow]]
    have hd := ((((hasDerivAt_id w).sub_const a).pow 2).mul
      (hR_an w (mem_univ w)).differentiableAt.hasDerivAt).deriv
    change deriv (fun y ↦ (id y - a) ^ 2 * R y) w = _ at hd
    simp only [id, Pi.pow_apply] at hd; rw [hd]; ring
  have hdP2_a : deriv (deriv (fun w ↦ P w ^ 2)) a = 2 * R a := by
    rw [hd1]
    have hd := (((((hasDerivAt_id a).sub_const a).const_mul (2 : ℂ)).mul
      (hR_an a (mem_univ a)).differentiableAt.hasDerivAt).add
      ((((hasDerivAt_id a).sub_const a).pow 2).mul
        (hR_an.deriv a (mem_univ a)).differentiableAt.hasDerivAt)).deriv
    change deriv (fun y ↦ 2 * (id y - a) * R y + (id y - a) ^ 2 * deriv R y) a = _ at hd
    simpa [id, mul_assoc] using hd
  let r := min (r₀ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hr₀) zero_lt_one
  have hsub_half : Metric.ball a r ⊆ Metric.ball a (r₀ / 2) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub_r0 : Metric.ball a (r₀ / 2) ⊆ Metric.ball a r₀ :=
    Metric.ball_subset_ball (half_le_self hr₀.le)
  obtain ⟨C_P2, hCP2_nn, hM₀⟩ := exists_norm_bound_on_closedBall hr_pos
    (hP2_an.deriv.deriv.deriv.continuousOn.mono (subset_univ _))
  have hP2_lip : ∀ z ∈ Metric.ball a r,
      ‖deriv (deriv (fun w ↦ P w ^ 2)) z - 2 * R a‖ ≤ C_P2 * ‖z - a‖ := fun z hz ↦ by
    rw [← hdP2_a]
    exact (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ (hP2_an.deriv.deriv w (mem_univ w)).differentiableAt)
      hM₀ (Metric.mem_closedBall_self hr_pos.le) (Metric.ball_subset_closedBall hz)
  let S₁ : ℂ → ℂ := fun z ↦ (Real.log (‖h z‖ ^ 2) : ℂ)
  let S₂ : ℂ → ℂ := fun z ↦ (2 * R z + (z - a) * deriv R z) *
    ((analyticOrderNatAt f a : ℂ) + (z - a) * (deriv h z / h z))
  let S₃ : ℂ → ℂ := fun z ↦ (analyticOrderNatAt f a : ℂ) * R z
  let S₄ : ℂ → ℂ := fun z ↦ (z - a) ^ 2 * R z * deriv (fun w ↦ deriv h w / h w) z
  have hq_an : AnalyticOnNhd ℂ (fun w ↦ deriv h w / h w) (Metric.ball a r₀) := fun z hz ↦
    (hh_an.deriv z hz).div (hh_an z hz) (hh_ne z hz)
  have hS₁_c : ContinuousOn S₁ (Metric.ball a r₀) := fun z hz ↦
    (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hh_ne z hz)))).comp
        (f := fun w : ℂ ↦ ‖h w‖ ^ 2) ((hh_an z hz).continuousAt.norm.pow 2))).continuousWithinAt
  have hRc : ContinuousOn R (Metric.ball a r₀) := hR_an.continuousOn.mono (subset_univ _)
  have hE_c : ContinuousOn (fun z ↦ 2 * R a * S₁ z + 2 * S₂ z - S₃ z + S₄ z) (Metric.ball a r₀) :=
    (((continuousOn_const.mul hS₁_c).add (continuousOn_const.mul
      (((continuousOn_const.mul hRc).add ((continuousOn_id.sub continuousOn_const).mul
        (hR_an.deriv.continuousOn.mono (subset_univ _)))).mul
        (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul
          hq_an.continuousOn))))).sub (continuousOn_const.mul hRc)).add
      ((((continuousOn_id.sub continuousOn_const).pow 2).mul hRc).mul hq_an.deriv.continuousOn)
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_half_ball hr₀ hS₁_c
  obtain ⟨ME, _, hME⟩ := exists_bound_half_ball hr₀ hE_c
  refine ⟨r, ME + C_P2 * (2 * (analyticOrderNatAt f a : ℝ) + r * M₁),
    2 * (analyticOrderNatAt f a : ℂ) * R a, hr_pos,
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')) (pow_ne_zero 2 hQa),
    fun z hz ↦ hballU (hsub_r0 (hsub_half hz)), fun z hz ↦ hnz z (hsub_r0 (hsub_half hz)),
    fun z hz ↦ ?_⟩
  have hzh := hsub_half hz.1; have hzb0 := hsub_r0 hzh
  have hfz_ne := hnz z hzb0 hz.2
  rw [second_wirtingerDeriv_endpointU_of_ne_zero (hf z (subset_closure (hballU hzb0))) hfz_ne]
  have hdf_div := deriv_div_self_of_factor Metric.isOpen_ball hzb0 hz.2 hm_pos
    (hh_an z hzb0).differentiableAt (hh_ne z hzb0) hfz_eq
  have hzn : z - a ≠ 0 := sub_ne_zero.mpr hz.2
  have hterm2_eq : 2 * deriv (fun w ↦ P w ^ 2) z * (deriv f z / f z) = 2 * S₂ z := by
    rw [hd1, hdf_div]; dsimp only [S₂]; field_simp [hzn]
  have hterm3_eq : P z ^ 2 * (deriv (deriv f) z / f z - (deriv f z / f z) ^ 2) = -S₃ z + S₄ z := by
    have hev_div : (fun w ↦ deriv f w / f w) =ᶠ[𝓝 z]
        fun w ↦ (analyticOrderNatAt f a : ℂ) / (w - a) + deriv h w / h w :=
      Filter.eventuallyEq_of_mem
        ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hzb0, hz.2⟩)
        fun w hw ↦ deriv_div_self_of_factor Metric.isOpen_ball hw.1 hw.2 hm_pos
          (hh_an w hw.1).differentiableAt (hh_ne w hw.1) hfz_eq
    have hfz_an := hf z (subset_closure (hballU hzb0))
    have hd_lhs : deriv (fun w ↦ deriv f w / f w) z =
        deriv (deriv f) z / f z - (deriv f z / f z) ^ 2 := by
      have hd := (hfz_an.deriv.differentiableAt.hasDerivAt.div
        hfz_an.differentiableAt.hasDerivAt hfz_ne).deriv
      change deriv (fun w ↦ deriv f w / f w) z = _ at hd
      rw [hd]; field_simp [hfz_ne]
    have hd_rhs : deriv (fun w ↦ (analyticOrderNatAt f a : ℂ) / (w - a) + deriv h w / h w) z =
        -(analyticOrderNatAt f a : ℂ) / (z - a) ^ 2 + deriv (fun w ↦ deriv h w / h w) z := by
      have hd1' : HasDerivAt (fun w ↦ (analyticOrderNatAt f a : ℂ) * (w - a)⁻¹)
          (-(analyticOrderNatAt f a : ℂ) / (z - a) ^ 2) z := by
        simpa [div_eq_mul_inv] using
          ((((hasDerivAt_id z).sub_const a).inv hzn).const_mul (analyticOrderNatAt f a : ℂ))
      exact ((hd1'.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)).add
        (hq_an z hzb0).differentiableAt.hasDerivAt).deriv
    rw [← hd_lhs, hev_div.deriv_eq, hd_rhs, show P z = (z - a) * Q z from hPQ z, mul_pow]
    dsimp only [R, S₃, S₄]; field_simp [hzn]
  have hlog_eq : (Real.log (‖f z‖ ^ 2) : ℂ) =
      (analyticOrderNatAt f a : ℂ) * (Real.log (‖z - a‖ ^ 2) : ℂ) + S₁ z := by
    rw [log_norm_sq_factor hz.2 (hh_ne z hzb0) (hfz_eq z hzb0), Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [show deriv (deriv (fun w ↦ P w ^ 2)) z * (Real.log (‖f z‖ ^ 2) : ℂ) +
        2 * deriv (fun w ↦ P w ^ 2) z * (deriv f z / f z) +
        P z ^ 2 * (deriv (deriv f) z / f z - (deriv f z / f z) ^ 2) -
        2 * (analyticOrderNatAt f a : ℂ) * R a * (Real.log (‖z - a‖ ^ 2) : ℂ) =
      (2 * R a * S₁ z + 2 * S₂ z - S₃ z + S₄ z) +
        (deriv (deriv (fun w ↦ P w ^ 2)) z - 2 * R a) * (Real.log (‖f z‖ ^ 2) : ℂ) by
      rw [hterm2_eq, hterm3_eq, hlog_eq]; ring]
  have hza_r : ‖z - a‖ ≤ r := norm_sub_le_of_mem_ball hz.1
  have hm_log : ‖z - a‖ * |Real.log ‖z - a‖| ≤ 1 :=
    mul_abs_log_le_one (norm_pos_iff.mpr hzn) (hza_r.trans (min_le_right _ _))
  have hlog_bd : ‖z - a‖ * ‖(Real.log (‖f z‖ ^ 2) : ℂ)‖ ≤
      2 * (analyticOrderNatAt f a : ℝ) + r * M₁ := by
    rw [hlog_eq]
    calc ‖z - a‖ * ‖(analyticOrderNatAt f a : ℂ) * (Real.log (‖z - a‖ ^ 2) : ℂ) + S₁ z‖
        ≤ ‖z - a‖ * (‖(analyticOrderNatAt f a : ℂ) * (Real.log (‖z - a‖ ^ 2) : ℂ)‖ + ‖S₁ z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = 2 * (analyticOrderNatAt f a : ℝ) * (‖z - a‖ * |Real.log ‖z - a‖|) + ‖z - a‖ * ‖S₁ z‖ := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]; ring
      _ ≤ 2 * (analyticOrderNatAt f a : ℝ) * 1 + r * M₁ := by
          have := hM₁ z hzh; gcongr
      _ = 2 * (analyticOrderNatAt f a : ℝ) + r * M₁ := by ring
  exact (norm_add_le _ _).trans (add_le_add (hME z hzh) ((norm_mul _ _).le.trans
    ((mul_le_mul_of_nonneg_right (hP2_lip z hz.1) (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_bd hCP2_nn))))

/-- Failure of `W^{2,∞}_{loc}(V)` on every open subset `V ⊆ U` meeting `Z(f)` (Theorem 1.6(3)). -/
theorem endpointLinfty_not_memWkpLoc {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hf : AnalyticOnNhd ℂ f (closure U))
    (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    ∀ V : Opens ℂ, (V : Set ℂ) ⊆ U → (∃ a ∈ (V : Set ℂ), f a = 0) →
      ¬ TauCeti.MemWkpLoc ⊤ V 2 (endpointU U f) := by
  obtain ⟨hfin, hord⟩ := finite_zeros_inter_of_analyticOnNhd_closure hUc hUb hf hf_nc
  intro V hVU ⟨a, haV, hfa⟩ hu2
  have haU : a ∈ U := hVU haV
  obtain ⟨hm_pos, hntop⟩ := hord a haU hfa
  let s : Set ℂ := (zeroSetFinset U f : Set ℂ)
  have hs_cl : IsClosed s := (zeroSetFinset U f).finite_toSet.isClosed
  have h2_lp := memLpLoc_second_fderiv_of_memWkpLoc
    ((zeroSetFinset U f).finite_toSet.measure_zero volume) hu2
    (endpointU_contDiffOn_of_ne_zero (V.isOpen.sdiff hs_cl) hf
      (fun _ hz ↦ subset_closure (hVU hz.1))
      fun z hz h0 ↦ hz.2 ((mem_zeroSetFinset hfin).mpr ⟨hVU hz.1, h0⟩)) hs_cl
  obtain ⟨r₀, B, c₀, hr₀, hc₀, hBU, hnz, hasymp⟩ :=
    second_wirtingerDeriv_endpointU_asymptotic hUo hfin hf haU hfa hm_pos hntop
  obtain ⟨r₁, hr₁, hball_V⟩ := Metric.mem_nhds_iff.mp (V.isOpen.mem_nhds haV)
  let r := min (r₀ / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁)
  have hcb_V : Metric.closedBall a r ⊆ V := fun z hz ↦ hball_V (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁))))
  have hcb_r0 : Metric.closedBall a r ⊆ Metric.ball a r₀ := fun z hz ↦ Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀)))
  have hmem_lp :=
    (TauCeti.memLpLoc_iff.mp h2_lp) (Metric.closedBall a r) hcb_V (isCompact_closedBall a r)
  have htop : eLpNormEssSup (fderiv ℝ (fderiv ℝ (endpointU U f)))
      (volume.restrict (Metric.closedBall a r)) < ⊤ := by
    rw [← MeasureTheory.eLpNorm_exponent_top hmem_lp.aestronglyMeasurable]
    exact hmem_lp.eLpNorm_lt_top
  let C : ℝ := (eLpNormEssSup (fderiv ℝ (fderiv ℝ (endpointU U f)))
    (volume.restrict (Metric.closedBall a r))).toReal
  have hae_le : ∀ᵐ z ∂(volume.restrict (Metric.closedBall a r)),
      ‖fderiv ℝ (fderiv ℝ (endpointU U f)) z‖ ≤ C := by
    filter_upwards
      [MeasureTheory.ae_le_eLpNormEssSup (f := fderiv ℝ (fderiv ℝ (endpointU U f)))] with z hz
    have h_en : ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (endpointU U f)) z‖ =
        ‖fderiv ℝ (fderiv ℝ (endpointU U f)) z‖ₑ :=
      @ofReal_norm (ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) _ _
    exact (ENNReal.ofReal_le_iff_le_toReal htop.ne).mp (h_en.trans_le hz)
  have hc0_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  let δ := min r (Real.exp (-((C + |B| + 1) / (2 * ‖c₀‖))))
  have hδ_pos : 0 < δ := lt_min hr_pos (Real.exp_pos _)
  have hball_cb : Metric.ball a δ \ {a} ⊆ Metric.closedBall a r := fun z hz ↦
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hz.1)
  have hex : ∃ z ∈ Metric.ball a δ \ {a}, ‖fderiv ℝ (fderiv ℝ (endpointU U f)) z‖ ≤ C := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ᵐ z ∂volume, z ∉ Metric.ball a δ \ {a} :=
      (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hball_cb hae_le)).mono
        fun z hz hmem ↦ absurd (hz hmem) (not_le.mpr (hnone z hmem))
    refine ((Metric.isOpen_ball.sdiff isClosed_singleton).measure_pos volume
      ⟨a + (δ / 2 : ℝ), Metric.mem_ball.mpr ?_, fun h ↦ ?_⟩).ne'
      (MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr h0)
    · rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    · have h0' : (δ / 2 : ℂ) = 0 := by simpa using sub_eq_zero.mpr h
      linarith [show δ / 2 = 0 from by exact_mod_cast h0']
  obtain ⟨z, hz_punc, hz_le⟩ := hex
  have hz_r0 : z ∈ Metric.ball a r₀ \ {a} := ⟨hcb_r0 (hball_cb hz_punc), hz_punc.2⟩
  have hlog2_abs : 2 * ((C + |B| + 1) / (2 * ‖c₀‖)) < |Real.log (‖z - a‖ ^ 2)| := by
    have hza_lt : ‖z - a‖ < Real.exp (-((C + |B| + 1) / (2 * ‖c₀‖))) := by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz_punc.1).trans_le (min_le_right _ _)
    have hlog_lt :=
      (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (sub_ne_zero.mpr hz_punc.2))).mpr hza_lt
    simp only [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [neg_le_abs (Real.log ‖z - a‖)]
  have hle_w := norm_wirtingerDeriv_wirtingerDeriv_le
    (endpointUPow_contDiffAt_of_ne_zero (U := U) (q := 2) (hf z (subset_closure (hBU hz_r0.1)))
      (hnz z hz_r0.1 hz_punc.2))
  rw [← endpointU_eq_endpointUPow] at hle_w
  have htri : ‖c₀ * (Real.log (‖z - a‖ ^ 2) : ℂ)‖ ≤
      ‖TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) z 1‖ + B := by
    calc ‖c₀ * (Real.log (‖z - a‖ ^ 2) : ℂ)‖
        = ‖TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) z 1 -
            (TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) z 1 -
              c₀ * (Real.log (‖z - a‖ ^ 2) : ℂ))‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (hasymp z hz_r0)
            ‖TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (endpointU U f) w 1) z 1‖)
  have hprod : C + |B| + 1 < ‖c₀ * (Real.log (‖z - a‖ ^ 2) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc C + |B| + 1 = ‖c₀‖ * (2 * ((C + |B| + 1) / (2 * ‖c₀‖))) := by field_simp [hc0_pos.ne']
      _ < ‖c₀‖ * |Real.log (‖z - a‖ ^ 2)| := mul_lt_mul_of_pos_left hlog2_abs hc0_pos
  linarith [le_abs_self B, hle_w.trans hz_le]

/-- **Theorem 1.6**: Counterexample to Calderón–Zygmund regularity at `p = ∞`.
For any bounded domain `U ⊂ ℂ` and nonconstant `f ∈ 𝒪(\overline{U})` with at least one zero in `U`,
`u = P^2 log |f|^2` and `g = Δ u` (`0` on `Z(f)`) satisfy:
(1) `u ∈ C¹(U)`, (2) `g ∈ L^∞_{loc}(U)` and `Δ u = g` distributionally on `U`, and
(3) `u ∉ W^{2,∞}_{loc}(U)`. -/
theorem endpointLinftyCounterexample {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hf : AnalyticOnNhd ℂ f (closure U))
    (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) (hf_zero : ∃ a ∈ U, f a = 0) :
    ContDiffOn ℝ 1 (endpointU U f) U ∧
      TauCeti.MemLpLoc ⊤ U (endpointG U f) ∧
      HasWeakLaplacianOn ⟨U, hUo⟩ (endpointU U f) (endpointG U f) ∧
      ¬ TauCeti.MemWkpLoc ⊤ U 2 (endpointU U f) :=
  ⟨endpointUPow_contDiffOn_one (q := 2) (by norm_num) hUo hUc hUb hf hf_nc,
    endpointG_memLpLoc hUo hUc hUb hf hf_nc,
    endpointU_hasWeakLaplacianOn hUo hUc hUb hf hf_nc,
    endpointLinfty_not_memWkpLoc hUo hUc hUb hf hf_nc ⟨U, hUo⟩ Subset.rfl hf_zero⟩

/-- **Critical exponent remark** (`q ≥ 3`): replacing `P^2` with `P^q` (`q ≥ 3`) restores
`u_q ∈ C²(U)` and `u_q ∈ W^{2,∞}_{loc}(U)`. -/
theorem endpointUPow_memWkpLoc {q : ℕ} (hq : 3 ≤ q) {U : Set ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hf : AnalyticOnNhd ℂ f (closure U)) (hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂) :
    ContDiffOn ℝ 2 (endpointUPow q U f) U ∧ TauCeti.MemWkpLoc ⊤ U 2 (endpointUPow q U f) :=
  have hu2 := endpointUPow_contDiffOn_two hq hUo hUc hUb hf hf_nc
  ⟨hu2, hu2.memWkpLoc (Ω := ⟨U, hUo⟩) Subset.rfl⟩

example : ContDiffOn ℝ 1 (endpointU (Metric.ball 0 1) id) (Metric.ball 0 1) ∧
    TauCeti.MemLpLoc ⊤ (Metric.ball 0 1) (endpointG (Metric.ball 0 1) id) ∧
    HasWeakLaplacianOn ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      (endpointU (Metric.ball 0 1) id) (endpointG (Metric.ball 0 1) id) ∧
    ¬ TauCeti.MemWkpLoc ⊤ (Metric.ball 0 1) 2 (endpointU (Metric.ball 0 1) id) :=
  endpointLinftyCounterexample Metric.isOpen_ball
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
    Metric.isBounded_ball (fun _ _ ↦ analyticAt_id)
    ⟨0, Metric.mem_ball_self zero_lt_one, 1 / 2,
      Metric.mem_ball.mpr (by norm_num), by norm_num⟩
    ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩

end MainTheorem

end Papers.arxiv_2609_02601
