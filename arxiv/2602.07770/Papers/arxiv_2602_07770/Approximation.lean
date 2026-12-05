module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.BVInterpolation
public import Papers.arxiv_2602_07770.ProbabilisticActive
public import Papers.arxiv_2602_07770.SemiconcaveBVBound
public import Papers.arxiv_2602_07770.SemiconcaveRep

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Sequences
import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Approximation Setting and Error Bounds (`Theorem 4.1`)

Formalization of Hypothesis 4.1 (`hypo:approx`) and Theorem 4.1 (`Theo:errorbounds`,
`(4.16)`–`(4.18)`) in Section 4 of *Structure Preserving Approximation of Semiconcave Functions*
(`arXiv:2602.07770v2`) in Lean with standard Lean axioms, building on `BVInterpolation`
(Proposition 4.1) and `SemiconcaveBVBound` (Lemma 4.1):

1. Universal `C²` parameterized settings (`IsUniversalSettingSeq`, `paramMinSeq`, `paramApproxSeq`).
2. Refutations of the literal `(4.17)`–`(4.18)` wording: `∇ v_2` lacks a weak derivative on `Ω`,
   and the literal `L^p(Ω)` bound with `L^((p-2)/p)` and `(C + L + err)` fails both at finite
   `m` under `limsup` and for all `m` as `p → ∞` even when `L_m ≤ L` and `C_m ≤ C`.
3. Repaired quantitative `L^p(Ω)` gradient error bounds (`errorbounds_lp_le`,
   `errorbounds_exact_lp_le`, `errorbounds_lp_eventually_le`), `C(closure Ω)` error bound
   (`abs_smoothMinEnvelope_sub_minEnvelope_error_le`), limit regularity, and joint convergence in
   `C(closure Ω)`, a.e. gradient, `L^p(Ω)`, and `W^{1,p}(Ω)` along `(m, ε) → (∞, 0⁺)`.

## Main declarations

* `Papers.«arxiv-2602.07770».IsUniversalSettingSeq`,
  `Papers.«arxiv-2602.07770».paramMinSeq`,
  `Papers.«arxiv-2602.07770».paramApproxSeq`,
  `Papers.«arxiv-2602.07770».IsUniversalSettingSeq.exists_tendstoUniformlyOn_c2`
* `Papers.«arxiv-2602.07770».minEnvelope_isSemiConcaveOn_and_lipschitzOnWith`,
  `Papers.«arxiv-2602.07770».abs_smoothMinEnvelope_sub_minEnvelope_error_le`,
  `Papers.«arxiv-2602.07770».not_hasWeakFDerivOn_grad_min_abs`,
  `Papers.«arxiv-2602.07770».not_errorbounds_literal_lp_bound`,
  `Papers.«arxiv-2602.07770».errorbounds_lp_le`,
  `Papers.«arxiv-2602.07770».errorbounds_exact_lp_le`,
  `Papers.«arxiv-2602.07770».errorbounds_lp_eventually_le`,
  `Papers.«arxiv-2602.07770».tendsto_smoothMinEnvelope_joint`,
  `Papers.«arxiv-2602.07770».ae_tendsto_gradient_smoothMinEnvelope_joint`,
  `Papers.«arxiv-2602.07770».tendsto_eLpNorm_gradient_smoothMinEnvelope_joint`,
  `Papers.«arxiv-2602.07770».tendsto_w1p_smoothMinEnvelope_joint`

## Source correspondence

* Hypothesis 4.1 (`hypo:approx`, lines 927–933 of `main.tex`, v2):
  `IsUniversalSettingSeq`, `paramMinSeq`, `paramApproxSeq`.
* Theorem 4.1 (`Theo:errorbounds`, lines 1066–1106, `(4.16)`–`(4.18)`):
  `minEnvelope_isSemiConcaveOn_and_lipschitzOnWith`,
  `abs_smoothMinEnvelope_sub_minEnvelope_error_le`, `not_hasWeakFDerivOn_grad_min_abs`,
  `not_errorbounds_literal_lp_bound`, `errorbounds_lp_le`, `errorbounds_exact_lp_le`,
  `errorbounds_lp_eventually_le`, `tendsto_smoothMinEnvelope_joint`,
  `ae_tendsto_gradient_smoothMinEnvelope_joint`, `tendsto_eLpNorm_gradient_smoothMinEnvelope_joint`,
  `tendsto_w1p_smoothMinEnvelope_joint`.

## Formalization notes

* Theorem 4.1 `(4.17)`–`(4.18)` (`Theo:errorbounds:eq2:2:1`–`eq2:2:2`, lines 1088–1103 of
  `main.tex`, `arXiv:2602.07770v2`) write
  `‖∇ v_{n,m,ε} - ∇ v_n‖_{W^{1,p}(Ω)}`, whereas `∇ v_n` need not possess a weak derivative on
  `Ω` (`not_hasWeakFDerivOn_grad_min_abs` for `v_2(x) = -|x₀|`), so the `L^p(Ω; ℝ^d)` norm is
  meant.
* Even with `L^p(Ω; ℝ^d)` replacing `W^{1,p}(Ω)`, the literal `(4.17)` bound with `L^((p-2)/p)`
  and `(C + L + err)` fails both at finite `m` under `limsup` (`not_errorbounds_literal_lp_bound`,
  Part a) and for all `m` as `p → ∞` even when `L_m ≤ L` and `C_m ≤ C` everywhere
  (`not_errorbounds_literal_lp_bound`, Part b). Repaired `L^p(Ω)` bounds replacing `L` by
  `L_m + L` (eventually `3 * L`) and `C + L + err` by `C_m + C + L_m + L` (eventually `C + L`)
  follow from `BVInterpolation.exists_bv_interpolation_diff_ineq` and
  `SemiconcaveBVBound.memBV_grad_and_bound_shift_of_isSemiConcaveOn` (`errorbounds_lp_le`,
  `errorbounds_exact_lp_le`, `errorbounds_lp_eventually_le`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Universal `C²` parameterized settings -/

section UniversalSettings

/-- A sequence of `C²(closure Ω)` parameterized settings `(S m)` is universal if every
`C²(closure Ω)` function is approximated on `closure Ω` in value, first derivative, and second
derivative by `(S m).ξ (θ m)` for some parameter sequence `θ`. -/
def IsUniversalSettingSeq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 2 φ (closure Ω) →
    ∃ θ : ∀ m : ℕ, (S m).Θ, ∀ k ≤ 2,
      TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ k ((S m).ξ (θ m)) (closure Ω) x)
        (iteratedFDerivWithin ℝ k φ (closure Ω)) atTop (closure Ω)

theorem isUniversalSettingSeq_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) :
    IsUniversalSettingSeq S ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 2 φ (closure Ω) →
        ∃ θ : ∀ m : ℕ, (S m).Θ, ∀ k ≤ 2,
          TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ k ((S m).ξ (θ m)) (closure Ω) x)
            (iteratedFDerivWithin ℝ k φ (closure Ω)) atTop (closure Ω) := Iff.rfl

@[simp, grind =]
theorem isUniversalSettingSeq_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) :
    IsUniversalSettingSeq S ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 2 φ (closure Ω) →
        ∃ θ : ∀ m : ℕ, (S m).Θ, ∀ k ≤ 2,
          TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ k ((S m).ξ (θ m)) (closure Ω) x)
            (iteratedFDerivWithin ℝ k φ (closure Ω)) atTop (closure Ω) := Iff.rfl

/-- Sequence-indexed exact parameterized minimum envelope `v_{m,n}(θ)`. -/
def paramMinSeq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) (m n : ℕ) (θ : Fin n → (S m).Θ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  paramMin (S m) n θ

theorem paramMinSeq_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) (m n : ℕ) (θ : Fin n → (S m).Θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    paramMinSeq S m n θ x = minEnvelope (fun i ↦ (S m).ξ (θ i)) x := rfl

/-- Sequence-indexed smooth parameterized minimum envelope `v_{m,n,ε}(θ)`. -/
def paramApproxSeq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) (g : ℝ → ℝ) (m n : ℕ) (θ : Fin n → (S m).Θ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  paramApprox (S m) g n θ

theorem paramApproxSeq_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (S : ℕ → ParamSetting d Ω) (g : ℝ → ℝ) (m n : ℕ) (θ : Fin n → (S m).Θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    paramApproxSeq S g m n θ x = smoothMinEnvelope g (fun i ↦ (S m).ξ (θ i)) x := rfl

private lemma gradientWithin_closure_eq_gradient {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    gradientWithin f (closure Ω) x = ∇ f x := by
  rw [gradientWithin, gradient,
    fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]

private lemma continuousOn_fderivWithin_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) :
    ContinuousOn (fderivWithin ℝ f (closure Ω)) (closure Ω) :=
  hf.continuousOn_fderivWithin hΩ.uniqueDiffOn_closure le_rfl

private lemma continuousOn_gradientWithin_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) :
    ContinuousOn (gradientWithin f (closure Ω)) (closure Ω) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
    (continuousOn_fderivWithin_closure hΩ hf)

private lemma gradientWithin_smoothMinEnvelope_eq_of_contDiffOn_one {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω)) {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    gradientWithin (smoothMinEnvelope g φ) (closure Ω) x =
      ∑ i : Fin n,
        probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) • gradientWithin (φ i) (closure Ω) x := by
  let toLpE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hΦ_c1 : ContDiffOn ℝ 1 (fun z ↦ WithLp.toLp 2 fun k ↦ φ k z) (closure Ω) :=
    toLpE.contDiff.comp_contDiffOn (contDiffOn_pi' hφ)
  have hsm_c1 : ContDiffOn ℝ 1 (smoothMinEnvelope g φ) (closure Ω) :=
    (contDiff_smoothMin hg.contDiff n).comp_contDiffOn hΦ_c1
  have hL : ContinuousOn (gradientWithin (smoothMinEnvelope g φ) (closure Ω)) (closure Ω) :=
    continuousOn_gradientWithin_closure hΩ hsm_c1
  have hprob_cont : ∀ i : Fin n,
      ContinuousOn (fun z ↦ probWeight g n i (WithLp.toLp 2 fun k ↦ φ k z)) (closure Ω) := by
    intro i
    have hfd : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (smoothMin g n) a (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        ((contDiff_smoothMin hg.contDiff n).continuous_fderiv one_ne_zero)
    exact hfd.comp_continuousOn hΦ_c1.continuousOn
  have hR : ContinuousOn (fun z ↦ ∑ i : Fin n,
      probWeight g n i (WithLp.toLp 2 fun k ↦ φ k z) • gradientWithin (φ i) (closure Ω) z)
      (closure Ω) := by
    classical
    suffices ∀ s : Finset (Fin n), ContinuousOn (fun z ↦ ∑ i ∈ s,
        probWeight g n i (WithLp.toLp 2 fun k ↦ φ k z) • gradientWithin (φ i) (closure Ω) z)
        (closure Ω) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hprob_cont i).smul (continuousOn_gradientWithin_closure hΩ (hφ i))).add ih
  have heq : EqOn (gradientWithin (smoothMinEnvelope g φ) (closure Ω)) (fun z ↦ ∑ i : Fin n,
      probWeight g n i (WithLp.toLp 2 fun k ↦ φ k z) • gradientWithin (φ i) (closure Ω) z) Ω := by
    intro z hz
    rw [gradientWithin_closure_eq_gradient hΩ.isOpen _ hz]
    simp_rw [gradientWithin_closure_eq_gradient hΩ.isOpen _ hz]
    let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ WithLp.toLp 2 fun k ↦ φ k w
    have hΦ_eq : Φ = fun w ↦ ∑ k : Fin n, φ k w • EuclideanSpace.single k (1 : ℝ) := by
      ext w i; simp [Φ, Finset.sum_apply, Pi.single_apply]
    have hφ_diff : ∀ i : Fin n, DifferentiableAt ℝ (φ i) z := fun i ↦
      ((hφ i).mono subset_closure).differentiableOn one_ne_zero z hz |>.differentiableAt
        (hΩ.isOpen.mem_nhds hz)
    have hΦ_deriv : HasFDerivAt Φ
        (∑ k : Fin n, (fderiv ℝ (φ k) z).smulRight (EuclideanSpace.single k (1 : ℝ))) z := by
      rw [hΦ_eq]
      exact HasFDerivAt.fun_sum fun k _ ↦ (hφ_diff k).hasFDerivAt.smul_const _
    have hcomp := (differentiable_smoothMin hg.contDiff n (Φ z)).hasFDerivAt.comp z hΦ_deriv
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (hcomp.congr_fderiv ?_))
    ext v
    have hdual_sm : ∀ a b, ⟪∇ (smoothMin g n) a, b⟫_ℝ = fderiv ℝ (smoothMin g n) a b :=
      fun a b ↦ by simp [gradient, InnerProductSpace.toDual_symm_apply]
    have hdual_φ : ∀ i, ⟪∇ (φ i) z, v⟫_ℝ = fderiv ℝ (φ i) z v :=
      fun i ↦ by simp [gradient, InnerProductSpace.toDual_symm_apply]
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [← hdual_sm, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_left, ← hdual_φ i,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, gradient_smoothMin_ofLp]
    ring
  have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact tendsto_nhds_unique
    ((hL.continuousWithinAt hx).mono_left (nhdsWithin_mono _ subset_closure))
    (((hR.continuousWithinAt hx).mono_left (nhdsWithin_mono _ subset_closure)).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ (heq hz).symm))

/-- Consequences of `IsUniversalSettingSeq`: uniform convergence of values, within-domain first
derivatives, within-domain gradients, and within-domain second derivatives on `closure Ω`. -/
theorem IsUniversalSettingSeq.exists_tendstoUniformlyOn_c2 {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {S : ℕ → ParamSetting d Ω} (hS : IsUniversalSettingSeq S)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ 2 φ (closure Ω)) :
    ∃ θ : ∀ m : ℕ, (S m).Θ,
      TendstoUniformlyOn (fun m x ↦ (S m).ξ (θ m) x) φ atTop (closure Ω) ∧
      TendstoUniformlyOn (fun m x ↦ fderivWithin ℝ ((S m).ξ (θ m)) (closure Ω) x)
        (fderivWithin ℝ φ (closure Ω)) atTop (closure Ω) ∧
      TendstoUniformlyOn (fun m x ↦ gradientWithin ((S m).ξ (θ m)) (closure Ω) x)
        (gradientWithin φ (closure Ω)) atTop (closure Ω) ∧
      TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ 2 ((S m).ξ (θ m)) (closure Ω) x)
        (iteratedFDerivWithin ℝ 2 φ (closure Ω)) atTop (closure Ω) := by
  obtain ⟨θ, hθ⟩ := hS φ hφ
  refine ⟨θ, ?_, ?_, ?_, hθ 2 le_rfl⟩
  · have h0 := Metric.tendstoUniformlyOn_iff.1 (hθ 0 (by omega))
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (h0 ε hε).mono fun m hm x hx ↦ ?_
    let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
    have hdist : dist (φ x) ((S m).ξ (θ m) x) =
        dist (iteratedFDerivWithin ℝ 0 φ (closure Ω) x)
          (iteratedFDerivWithin ℝ 0 ((S m).ξ (θ m)) (closure Ω) x) := by
      rw [dist_eq_norm, dist_eq_norm, ← LinearIsometryEquiv.norm_map e0, map_sub]
      simp [e0, iteratedFDerivWithin_zero_apply]
    rw [hdist]
    exact hm x hx
  · have h1 := Metric.tendstoUniformlyOn_iff.1 (hθ 1 (by omega))
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (h1 ε hε).mono fun m hm x hx ↦ ?_
    have hu := hΩ.uniqueDiffOn_closure x hx
    rw [← dist_iteratedFDerivWithin_one φ ((S m).ξ (θ m)) hu hu]
    exact hm x hx
  · have h1 := Metric.tendstoUniformlyOn_iff.1 (hθ 1 (by omega))
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (h1 ε hε).mono fun m hm x hx ↦ ?_
    have hu := hΩ.uniqueDiffOn_closure x hx
    rw [dist_eq_norm, gradientWithin, gradientWithin, ← map_sub, LinearIsometryEquiv.norm_map,
      ← dist_eq_norm, ← dist_iteratedFDerivWithin_one φ ((S m).ξ (θ m)) hu hu]
    exact hm x hx

end UniversalSettings

/-! ### Theorem 4.1: Limit regularity, `(4.14)`–`(4.18)` bounds/counterexamples, and convergence -/

section Theorem41

private lemma eventually_le_add_of_limsup_le {u : ℕ → ℝ} {L : ℝ}
    (hnn : ∀ m, 0 ≤ u m) (hbdd : IsBoundedUnder (· ≤ ·) atTop u)
    (hlim : Filter.limsup u atTop ≤ L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, u m ≤ L + η :=
  ((Filter.limsup_le_iff' (isCoboundedUnder_le_of_le atTop hnn) hbdd).1 hlim)
    (L + η) (lt_add_of_pos_right L hη)

private lemma fderivWithin_and_hessian_le_iSup {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) (closure Ω)) :
    (∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (ψ i) (closure Ω) x‖ ≤
      ⨆ j : Fin n, ⨆ y : ↥(closure Ω), ‖fderivWithin ℝ (ψ j) (closure Ω) y.1‖) ∧
    (∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (ψ i) (closure Ω) x‖ ≤
      ⨆ j : Fin n, ⨆ y : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (ψ j) (closure Ω) y.1‖) := by
  have hL_bd : ∀ i : Fin n, BddAbove (Set.range fun y : ↥(closure Ω) ↦
      ‖fderivWithin ℝ (ψ i) (closure Ω) y.1‖) := fun i ↦
    Set.image_eq_range (fun y ↦ ‖fderivWithin ℝ (ψ i) (closure Ω) y‖) (closure Ω) ▸
      hΩ.isCompact_closure.bddAbove_image
        ((continuousOn_fderivWithin_closure hΩ ((hψ i).of_le (by norm_num))).norm)
  have hC_bd : ∀ i : Fin n, BddAbove (Set.range fun y : ↥(closure Ω) ↦
      ‖iteratedFDerivWithin ℝ 2 (ψ i) (closure Ω) y.1‖) := fun i ↦
    Set.image_eq_range (fun y ↦ ‖iteratedFDerivWithin ℝ 2 (ψ i) (closure Ω) y‖) (closure Ω) ▸
      hΩ.isCompact_closure.bddAbove_image
        ((hψ i).continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn_closure).norm
  have hbdL : BddAbove (Set.range fun j : Fin n ↦
      ⨆ y : ↥(closure Ω), ‖fderivWithin ℝ (ψ j) (closure Ω) y.1‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hbdC : BddAbove (Set.range fun j : Fin n ↦
      ⨆ y : ↥(closure Ω), ‖iteratedFDerivWithin ℝ 2 (ψ j) (closure Ω) y.1‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  exact ⟨fun i x hx ↦ (le_ciSup (hL_bd i) ⟨x, hx⟩).trans (le_ciSup hbdL i),
    fun i x hx ↦ (le_ciSup (hC_bd i) ⟨x, hx⟩).trans (le_ciSup hbdC i)⟩

private lemma minEnvelope_lipschitz_and_isSemiConcaveOn {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L C : ℝ} (hL : 0 ≤ L)
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) (closure Ω))
    (hL_pt : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (ψ i) (closure Ω) x‖ ≤ L)
    (hC_pt : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (ψ i) (closure Ω) x‖ ≤ C) :
    LipschitzOnWith L.toNNReal (minEnvelope ψ) (closure Ω) ∧
    TauCeti.IsSemiConcaveOn C Ω (minEnvelope ψ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hres := isSemiConcaveOn_of_c2_family (I := Fin n) (C := C) (L := L.toNNReal)
    (v := minEnvelope ψ) hΩ hψ
    (fun i x hx ↦ by rw [Real.coe_toNNReal _ hL]; exact hL_pt i x hx)
    (fun i x hx ↦ by
      have h2 := iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
        ((hψ i x (subset_closure hx)).contDiffAt
          (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)) (subset_closure hx)
      rw [← h2]; exact hC_pt i x (subset_closure hx))
    (fun _ _ ↦ Set.Finite.bddBelow (Set.finite_range _))
    (fun x _ ↦ by
      rw [minEnvelope_eq_inf' hn]
      exact le_antisymm (le_ciInf fun i ↦ Finset.inf'_le _ (Finset.mem_univ i))
        (Finset.le_inf' _ _ fun i _ ↦ ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i))
  exact ⟨hres.2.1, hres.2.2⟩

/-- Under uniform convergence on `closure Ω` of `C²` families `φ_m m` to `φ` with `limsup` of the
first- and second-derivative sup norms bounded by `L` and `C`, the limit envelope `minEnvelope φ`
is `C`-semiconcave on `Ω` and `L`-Lipschitz on `closure Ω`. -/
theorem minEnvelope_isSemiConcaveOn_and_lipschitzOnWith {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω))
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω))
    {L C : ℝ}
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ C) :
    0 ≤ L ∧ 0 ≤ C ∧
      LipschitzOnWith L.toNNReal (minEnvelope φ) (closure Ω) ∧
      TauCeti.IsSemiConcaveOn C Ω (minEnvelope φ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  let Lseq : ℕ → ℝ := fun m ↦
    ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖
  let Cseq : ℕ → ℝ := fun m ↦
    ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖
  have hLseq_nn : ∀ m, 0 ≤ Lseq m := fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    norm_nonneg _
  have hCseq_nn : ∀ m, 0 ≤ Cseq m := fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    norm_nonneg _
  have hL_nn : 0 ≤ L := le_of_forall_pos_le_add fun η hη ↦ by
    obtain ⟨m, hm⟩ := (eventually_le_add_of_limsup_le hLseq_nn hL_bdd hL_lim hη).exists
    linarith [hLseq_nn m]
  have hC_nn : 0 ≤ C := le_of_forall_pos_le_add fun η hη ↦ by
    obtain ⟨m, hm⟩ := (eventually_le_add_of_limsup_le hCseq_nn hC_bdd hC_lim hη).exists
    linarith [hCseq_nn m]
  have hunif_env : TendstoUniformlyOn (fun m x ↦ minEnvelope (φ_m m) x)
      (minEnvelope φ) atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp := eventually_all.2 fun i ↦ Metric.tendstoUniformlyOn_iff.1 (hunif i) (ε / 2)
      (half_pos hε)
    refine hcomp.mono fun m hm x hx ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_exactMin_sub_le_of_forall (half_pos hε).le fun i ↦ by
      have hi := hm i x hx; rw [Real.dist_eq, abs_sub_comm] at hi; exact hi.le).trans_lt
      (half_lt_self hε)
  have henv_props : ∀ m, LipschitzOnWith (Lseq m).toNNReal (minEnvelope (φ_m m)) (closure Ω) ∧
      TauCeti.IsSemiConcaveOn (Cseq m) Ω (minEnvelope (φ_m m)) := fun m ↦
    let h := fderivWithin_and_hessian_le_iSup hΩ (hφ_m m)
    minEnvelope_lipschitz_and_isSemiConcaveOn hΩ hn (hLseq_nn m) (hφ_m m) h.1 h.2
  have hlip : LipschitzOnWith L.toNNReal (minEnvelope φ) (closure Ω) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, dist_eq_norm]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set ηL : ℝ := η / (2 * (‖x - y‖ + 1))
    have hηL : 0 < ηL := by positivity
    obtain ⟨m, hmL, ⟨hmx, hmy⟩⟩ :=
      ((eventually_le_add_of_limsup_le hLseq_nn hL_bdd hL_lim hηL).and
        (((hunif_env.tendsto_at hx).eventually
          (Metric.ball_mem_nhds (minEnvelope φ x) (by positivity : 0 < η / 4))).and
        ((hunif_env.tendsto_at hy).eventually
          (Metric.ball_mem_nhds (minEnvelope φ y) (by positivity : 0 < η / 4))))).exists
    have hdist := (henv_props m).1.dist_le_mul x hx y hy
    rw [Real.coe_toNNReal _ (hLseq_nn m), Real.dist_eq, dist_eq_norm] at hdist
    rw [Real.dist_eq, abs_sub_comm] at hmx
    rw [Real.dist_eq] at hmy
    have htri := abs_sub_le (minEnvelope φ x) (minEnvelope (φ_m m) x) (minEnvelope φ y)
    have htri2 := abs_sub_le (minEnvelope (φ_m m) x) (minEnvelope (φ_m m) y) (minEnvelope φ y)
    have hmul : Lseq m * ‖x - y‖ ≤ (L + ηL) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hmL (norm_nonneg _)
    have hη_mul : ηL * ‖x - y‖ ≤ η / 2 := by
      have hpos : 0 < ‖x - y‖ + 1 := by positivity
      have hle : ‖x - y‖ ≤ ‖x - y‖ + 1 := le_add_of_nonneg_right zero_le_one
      calc (η / (2 * (‖x - y‖ + 1))) * ‖x - y‖
          ≤ (η / (2 * (‖x - y‖ + 1))) * (‖x - y‖ + 1) := by gcongr
        _ = η / 2 := by field_simp [hpos.ne']
    linarith
  have hsc : TauCeti.IsSemiConcaveOn C Ω (minEnvelope φ) := by
    rw [TauCeti.isSemiConcaveOn_iff_convexOn hΩ.isOpen hΩ.convex]
    refine ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set R : ℝ := a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 + 1
    have hR : 0 < R := by positivity
    set η' : ℝ := η / (R + 4)
    have hη' : 0 < η' := by positivity
    obtain ⟨m, hmC, ⟨hm1, ⟨hm2, hm3⟩⟩⟩ :=
      ((eventually_le_add_of_limsup_le hCseq_nn hC_bdd hC_lim hη').and
        (((hunif_env.tendsto_at (subset_closure hx)).eventually
          (Metric.ball_mem_nhds _ hη')).and
        (((hunif_env.tendsto_at (subset_closure hy)).eventually
          (Metric.ball_mem_nhds _ hη')).and
        ((hunif_env.tendsto_at (subset_closure (hΩ.convex hx hy ha hb hab))).eventually
          (Metric.ball_mem_nhds _ hη'))))).exists
    have hconv_m := ((TauCeti.isSemiConcaveOn_iff_convexOn hΩ.isOpen hΩ.convex).1
      ((henv_props m).2.mono hmC)).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hconv_m ⊢
    rw [Real.dist_eq] at hm1 hm2 hm3
    have hq : (C / 2) * ‖a • x + b • y‖ ^ 2 ≤ ((C + η') / 2) * ‖a • x + b • y‖ ^ 2 := by
      nlinarith [sq_nonneg ‖a • x + b • y‖]
    have hx1 : ((C + η') / 2) * ‖x‖ ^ 2 - minEnvelope (φ_m m) x ≤
        (C / 2) * ‖x‖ ^ 2 - minEnvelope φ x + (η' / 2) * ‖x‖ ^ 2 + η' := by
      linarith [(abs_le.1 hm1.le).1]
    have hy1 : ((C + η') / 2) * ‖y‖ ^ 2 - minEnvelope (φ_m m) y ≤
        (C / 2) * ‖y‖ ^ 2 - minEnvelope φ y + (η' / 2) * ‖y‖ ^ 2 + η' := by
      linarith [(abs_le.1 hm2.le).1]
    have ha1 := mul_le_mul_of_nonneg_left hx1 ha
    have hb1 := mul_le_mul_of_nonneg_left hy1 hb
    have htot : (η' / 2) * R + 2 * η' ≤ η := by
      have h2 : η' * (R + 4) = η := by simp only [η']; field_simp [hR.ne']
      nlinarith
    have hR_bd : a * ((η' / 2) * ‖x‖ ^ 2 + η') + b * ((η' / 2) * ‖y‖ ^ 2 + η') ≤
        (η' / 2) * R + η' := by
      nlinarith [mul_nonneg ha (sq_nonneg ‖x‖), mul_nonneg hb (sq_nonneg ‖y‖)]
    linarith [(abs_le.1 hm3.le).2]
  exact ⟨hL_nn, hC_nn, hlip, hsc⟩

/-- Uniform `C(closure Ω)` error bound between `smoothMinEnvelope g (φ_m m)` and
`minEnvelope φ`. -/
theorem abs_smoothMinEnvelope_sub_minEnvelope_error_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hn : 1 ≤ n)
    (φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) (m : ℕ)
    {δ_m : ℝ} (hδ_nn : 0 ≤ δ_m)
    (hδ : ∀ i : Fin n, ∀ x ∈ closure Ω, |φ_m m i x - φ i x| ≤ δ_m) :
    ∀ x ∈ closure Ω,
      |smoothMinEnvelope g (φ_m m) x - minEnvelope φ x| ≤ δ_m + ((n : ℝ) - 1) * ε := by
  intro x hx
  have h1 := abs_smoothMinEnvelope_sub_minEnvelope_le hn (φ_m m) hg x hx
  have h2 := abs_exactMin_sub_le_of_forall (a := WithLp.toLp 2 fun i ↦ φ_m m i x)
    (b := WithLp.toLp 2 fun i ↦ φ i x) hδ_nn fun i ↦ hδ i x hx
  rw [← minEnvelope_def, ← minEnvelope_def] at h2
  exact (abs_sub_le _ (minEnvelope (φ_m m) x) _).trans (by linarith)

private noncomputable def e1LinearEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).1 (by
    change |x.ofLp 0| ^ 2 = ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs])

private lemma affine_fin1_props {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsPaperDomain Ω) (a b : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * x 0 + b) ∧
    (∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ a * y 0 + b) (closure Ω) x‖ ≤ |a|) ∧
    (∀ x ∈ closure Ω,
      iteratedFDerivWithin ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ a * y 0 + b)
        (closure Ω) x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ a * y 0 + b) x =
        a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ a * y 0 + b) :=
    ((p0.contDiff).const_smul a).add contDiff_const
  have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [p0] using PiLp.norm_apply_le v 0
  have hhas : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ a * y 0 + b) (a • p0) x :=
    fun x ↦ by simpa [p0, smul_eq_mul] using ((p0.hasFDerivAt (x := x)).const_smul a).add_const b
  have h1 : iteratedFDeriv ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 + b) = fun _ ↦
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).symm (a • p0) := by
    ext y v; rw [iteratedFDeriv_one_apply, (hhas y).fderiv]; simp
  refine ⟨hcd, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [(hhas x).hasFDerivWithinAt.fderivWithin (hΩ.uniqueDiffOn_closure x hx), norm_smul,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hp0_norm
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure hcd.contDiffAt hx,
      iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1]
    simp
  · refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ((hhas x).congr_fderiv ?_))
    ext v; simp [p0, EuclideanSpace.inner_single_left]

/-- Refutation of the `W^{1,p}` Sobolev norm in literal `(4.17)`–`(4.18)`: on `Ω = (-1, 1) ⊆ ℝ¹`
with `n = 2` and `φ = ![x ↦ x₀, x ↦ -x₀]`, the limiting envelope `v₂(x) = -|x₀|` has gradient
`∇ v₂` admitting no weak Fréchet derivative on `Ω`, and neither does
`∇ (smoothMinEnvelope (moreauPosPart ε) φ) - ∇ v₂` for any `ε > 0`. -/
theorem not_hasWeakFDerivOn_grad_min_abs :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0, fun x ↦ -x 0]
    let v2 : EuclideanSpace ℝ (Fin 1) → ℝ := minEnvelope φ
    ∃ hΩ : IsPaperDomain Ω,
      (∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) ∧
      (∀ x, v2 x = -|x 0|) ∧
      (¬ ∃ U, TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ (∇ v2) U) ∧
      (∀ ε > 0, ¬ ∃ U, TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩
        (fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x - ∇ v2 x) U) := by
  intro Ω φ v2
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hφ0 : φ 0 = fun x ↦ 1 * x 0 + 0 := by ext x; simp [φ]
  have hφ1 : φ 1 = fun x ↦ (-1 : ℝ) * x 0 + 0 := by ext x; simp [φ]
  have hφ_c2 : ∀ i : Fin 2, ContDiffOn ℝ 2 (φ i) (closure Ω) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [hφ0]; exact (affine_fin1_props hΩ 1 0).1.contDiffOn
    · rw [hφ1]; exact (affine_fin1_props hΩ (-1) 0).1.contDiffOn
  have hv2_eq : ∀ x, v2 x = -|x 0| := fun x ↦ by
    rw [show v2 = minEnvelope φ from rfl, minEnvelope_eq_inf' (by norm_num)]
    have hmin : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ φ i x) =
        min (x 0) (-x 0) := by
      refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
        (Finset.inf'_le _ (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun i _ ↦ ?_)
      fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
    rw [hmin]
    rcases le_total (x 0) 0 with hx | hx
    · rw [abs_of_nonpos hx, min_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hx, min_eq_right (by linarith)]
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let Ωneg : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 0}
  let Ωpos : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  have hΩneg_o : IsOpen Ωneg := (isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 0)).isOpen
  have hΩpos_o : IsOpen Ωpos := (isPaperDomain_Ioo (by norm_num : (0 : ℝ) < 1)).isOpen
  have hgrad_neg : ∀ x ∈ Ωneg, ∇ v2 x = e := fun x hx ↦ by
    have hev : v2 =ᶠ[𝓝 x] fun y ↦ 1 * y 0 + 0 :=
      eventually_of_mem (hΩneg_o.mem_nhds hx) fun y hy ↦ by rw [hv2_eq y, abs_of_neg hy.2]; ring
    rw [hev.gradient_eq, (affine_fin1_props hΩ 1 0).2.2.2]; simp [e]
  have hgrad_pos : ∀ x ∈ Ωpos, ∇ v2 x = -e := fun x hx ↦ by
    have hev : v2 =ᶠ[𝓝 x] fun y ↦ (-1 : ℝ) * y 0 + 0 :=
      eventually_of_mem (hΩpos_o.mem_nhds hx) fun y hy ↦ by rw [hv2_eq y, abs_of_pos hy.1]; ring
    rw [hev.gradient_eq, (affine_fin1_props hΩ (-1) 0).2.2.2]; simp [e]
  have hno : ¬ ∃ U, TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ (∇ v2) U := by
    rintro ⟨U, hU⟩
    have hUe := hU.hasWeakLineDerivOn e
    have hU_part : ∀ {S : Set (EuclideanSpace ℝ (Fin 1))} (hSo : IsOpen S), S ⊆ Ω →
        ∀ {c : EuclideanSpace ℝ (Fin 1)}, (∀ x ∈ S, ∇ v2 x = c) →
        volume ({x | ¬U x e = 0} ∩ S) = 0 := fun {S} hSo hsub {c} hc ↦ by
      have hS := ((hUe.mono (show (⟨S, hSo⟩ : TopologicalSpace.Opens _) ≤ ⟨Ω, hΩ.isOpen⟩ from
        hsub)).congr_ae (eventuallyEq_of_mem (ae_restrict_mem hSo.measurableSet) hc)).ae_eq
        (TauCeti.hasWeakLineDerivOn_const _)
      change (fun x ↦ U x e) =ᵐ[volume.restrict S] 0 at hS
      rwa [Filter.EventuallyEq, ae_iff,
        Measure.restrict_apply₀' hSo.measurableSet.nullMeasurableSet] at hS
    have hzero_pt : volume {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0} = 0 := by
      have hpre : e1LinearEquiv ⁻¹' ({0} : Set ℝ) = {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0} := rfl
      rw [← hpre, e1LinearEquiv.measurePreserving.measure_preimage
        (measurableSet_singleton (0 : ℝ)).nullMeasurableSet, Real.volume_singleton]
    have hU0 : volume ({x | ¬U x e = 0} ∩ Ω) = 0 := by
      refine measure_mono_null (fun x ⟨hxU, hxΩ⟩ ↦ ?_) (measure_union_null (measure_union_null
        (hU_part hΩneg_o (fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩) hgrad_neg)
        (hU_part hΩpos_o (fun _ hx ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.1, hx.2⟩) hgrad_pos))
        hzero_pt)
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hxU, ⟨hxΩ.1, hlt⟩⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr ⟨hxU, ⟨hgt, hxΩ.2⟩⟩)
    obtain ⟨f, hf_ts, hf_cs, hf_cd, _, hf0⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (x := (0 : EuclideanSpace ℝ (Fin 1)))
        (hΩ.isOpen.mem_nhds ⟨by norm_num, by norm_num⟩)
    let ψ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ) := ⟨f, hf_cd, hf_cs, hf_ts⟩
    have hibp := hUe.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hrhs_zero : -∫ x, (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x • U x e ∂volume = 0 := by
      have hae : (fun x ↦ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x • U x e) =ᵐ[volume] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hU0
        by_cases hxΩ : x ∈ Ω
        · exact ⟨fun h0 ↦ hx (by simp [h0]), hxΩ⟩
        · exact absurd (by simp [ψ.zero_on_compl hxΩ]) hx
      rw [integral_congr_ae hae]; simp
    rw [hrhs_zero] at hibp
    have hinner_int : ∫ x, lineDeriv ℝ f x e * ⟪∇ v2 x, e⟫_ℝ ∂volume = 0 := by
      have hcomm := ((innerSL ℝ e).integral_comp_comm
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          hUe.locallyIntegrableOn ψ e)).symm
      rw [show (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) = f from rfl] at hibp hcomm
      rw [hibp, map_zero] at hcomm
      exact Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [innerSL_apply_apply])) hcomm.symm
    let g : ℝ → ℝ := fun t ↦ f (e1LinearEquiv.symm t)
    have hg_cd : ContDiff ℝ ∞ g := hf_cd.comp e1LinearEquiv.symm.toContinuousLinearEquiv.contDiff
    have hg_supp : ∀ t, t ∉ Ioo (-1 : ℝ) 1 → g t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport (f := f) fun hts ↦ ht (hf_ts hts)
    have hg_deriv : ∀ t : ℝ, lineDeriv ℝ f (e1LinearEquiv.symm t) e = deriv g t := fun t ↦ by
      have hsymm1 : e1LinearEquiv.symm 1 = e := by
        ext i; rw [Fin.eq_zero i]; change (1 : ℝ) = e.ofLp 0; simp [e, EuclideanSpace.single]
      have hg_d : HasDerivAt g (fderiv ℝ f (e1LinearEquiv.symm t) e) t := by
        rw [← hsymm1]
        exact (hf_cd.differentiable (by decide) (e1LinearEquiv.symm t)).hasFDerivAt.comp_hasDerivAt
          t (e1LinearEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_id t))
      rw [(hf_cd.differentiable (by decide) _).lineDeriv_eq_fderiv, hg_d.deriv]
    have hcomp_int : ∫ t : ℝ, deriv g t * ⟪∇ v2 (e1LinearEquiv.symm t), e⟫_ℝ ∂volume = 0 := by
      rw [← e1LinearEquiv.symm.measurePreserving.integral_comp
        e1LinearEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ lineDeriv ℝ f x e * ⟪∇ v2 x, e⟫_ℝ)] at hinner_int
      simpa [hg_deriv] using hinner_int
    have hpart : (fun t : ℝ ↦ deriv g t * ⟪∇ v2 (e1LinearEquiv.symm t), e⟫_ℝ) =ᵐ[volume]
        fun t ↦ (Ioo (-1 : ℝ) 0).indicator (deriv g) t -
          (Ioo (0 : ℝ) 1).indicator (deriv g) t := by
      filter_upwards [compl_mem_ae_iff.2 Real.volume_singleton] with t ht0
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
      have he_norm : ⟪e, e⟫_ℝ = 1 := by simp [e]
      by_cases htΩ : t ∈ Ioo (-1 : ℝ) 1
      · rcases lt_or_gt_of_ne ht0 with hlt | hgt
        · rw [hgrad_neg _ (show e1LinearEquiv.symm t ∈ Ωneg from ⟨htΩ.1, hlt⟩), he_norm,
            mul_one, Set.indicator_of_mem (show t ∈ Ioo (-1 : ℝ) 0 from ⟨htΩ.1, hlt⟩),
            Set.indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h ↦ absurd h.1 hlt.not_gt),
            sub_zero]
        · rw [hgrad_pos _ (show e1LinearEquiv.symm t ∈ Ωpos from ⟨hgt, htΩ.2⟩), inner_neg_left,
            he_norm, mul_neg_one, Set.indicator_of_notMem
              (show t ∉ Ioo (-1 : ℝ) 0 from fun h ↦ not_lt_of_gt hgt h.2),
            Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨hgt, htΩ.2⟩), zero_sub]
      · have hnot1 : t ∉ Ioo (-1 : ℝ) 0 := fun h ↦ htΩ ⟨h.1, h.2.trans (by norm_num)⟩
        have hnot2 : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ htΩ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩
        have hgd0 : deriv g t = 0 := by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport f).isOpen_compl
            (e1LinearEquiv.symm t) fun hmem ↦ htΩ (hf_ts hmem)
          rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Metric.ball_mem_nhds t hr) fun s hs ↦
            image_eq_zero_of_notMem_tsupport (f := f) (hball (by
              simpa [dist_eq_norm, ← map_sub, e1LinearEquiv.symm.norm_map] using hs))), deriv_const]
        simp [hgd0, hnot1, hnot2]
    have hi : ∀ a b : ℝ, IntegrableOn (deriv g) (Ioo a b) volume := fun a b ↦
      (hg_cd.continuous_deriv (by simp)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_ab : ∀ a b : ℝ, ∫ t in a..b, deriv g t = g b - g a := fun a b ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        (hg_cd.differentiable (by decide) t).hasDerivAt)
        (hg_cd.continuous_deriv (by simp)).continuousOn.intervalIntegrable
    have hcalc : ∫ t : ℝ, ((Ioo (-1 : ℝ) 0).indicator (deriv g) t -
        (Ioo (0 : ℝ) 1).indicator (deriv g) t) ∂volume = 2 := by
      rw [integral_sub ((hi (-1) 0).integrable_indicator measurableSet_Ioo)
          ((hi 0 1).integrable_indicator measurableSet_Ioo),
        integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hint_ab, hint_ab,
        show g 0 = 1 by simpa [g, e1LinearEquiv] using hf0, hg_supp (-1) (by simp),
        hg_supp 1 (by simp)]
      norm_num
    rw [integral_congr_ae hpart, hcalc] at hcomp_int
    norm_num at hcomp_int
  refine ⟨hΩ, hφ_c2, hv2_eq, hno, fun ε hε ⟨U, hU⟩ ↦ ?_⟩
  have hgrad_lip := lipschitzOnWith_gradient_smoothMinEnvelope hΩ (by norm_num) hφ_c2 (L := 1)
    (fun i x hx ↦ by
      fin_cases i <;> dsimp
      · rw [hφ0]; simpa using (affine_fin1_props hΩ 1 0).2.1 x hx
      · rw [hφ1]; simpa using (affine_fin1_props hΩ (-1) 0).2.1 x hx)
    (C := 0) (fun i x hx ↦ by
      have h0 : iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x = 0 := by
        fin_cases i <;> dsimp <;>
          [rw [hφ0, (affine_fin1_props hΩ 1 0).2.2.1 x hx];
           rw [hφ1, (affine_fin1_props hΩ (-1) 0).2.2.1 x hx]]
      simp [h0])
    (isPositivePartReg_moreauPosPart hε)
  have hU1 := LocallyLipschitzOn.hasWeakFDerivOn_fderiv (μ := volume)
    (show LocallyLipschitzOn (⟨Ω, hΩ.isOpen⟩ : TopologicalSpace.Opens _)
      (∇ (smoothMinEnvelope (moreauPosPart ε) φ)) from fun _ _ ↦ ⟨_, Ω, self_mem_nhdsWithin,
        hgrad_lip⟩)
  have hsub := hU1.sub hU
  have heq : ∇ (smoothMinEnvelope (moreauPosPart ε) φ) -
      (fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart ε) φ) x - ∇ v2 x) = ∇ v2 := by ext x; simp
  rw [heq] at hsub
  exact hno ⟨_, hsub⟩

private lemma eLpNorm_const_restrict_Ioo_fin1 {a b : ℝ} (hab : a < b)
    (v : EuclideanSpace ℝ (Fin 1)) {p : ℝ} (hp : 0 < p) :
    (eLpNorm (fun _ : EuclideanSpace ℝ (Fin 1) ↦ v) (ENNReal.ofReal p)
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a b})).toReal =
      ‖v‖ * (b - a) ^ (1 / p) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo a b}
  change (eLpNorm (fun _ ↦ v) (ENNReal.ofReal p) (volume.restrict S)).toReal = _
  have hvol : volume S = ENNReal.ofReal (b - a) := by
    have hpre : e1LinearEquiv ⁻¹' Ioo a b = S := rfl
    rw [← hpre, e1LinearEquiv.measurePreserving.measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  have hμ_ne : volume.restrict S ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun m : Measure _ ↦ m Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply, hvol,
      ENNReal.ofReal_eq_zero] at h
    linarith
  rw [eLpNorm_const v (by simp [hp]) hμ_ne, Measure.restrict_apply_univ, hvol,
    ENNReal.toReal_ofReal hp.le, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab.le) (div_nonneg zero_le_one hp.le),
    ← ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.2 hab.le) _))]

/-- Refutation of the literal RHS of Theorem 4.1 `(4.17)` (`Theo:errorbounds:eq2:2:1`) even with
`L^p(Ω; ℝ^d)` replacing `W^{1,p}(Ω)`:
(a) At finite `m = 0` under `limsup`, with `Ω = (-1, 1) ⊆ ℝ¹`, `n = 1`, `p = 3`, `L = 1`, `C = 1`,
`φ = ![x ↦ x₀]`, `ε = 1`, for every `K > 0`, choosing `M = 2 + 10 * K` satisfies all
`Theo:errorbounds` hypotheses while violating `(4.17)`.
(b) Even with `L_m ≤ L` and `C_m ≤ C` for all `m` and uniform `C²` convergence, on `Ω = (-1, 1)`
with `n = 2`, `L = 1`, `C = 1`, `φ = ![x ↦ x₀, x ↦ -x₀]`,
`φ_m m = ![x ↦ x₀ - 1 / (m + 2), x ↦ -x₀]`, for every `K > 0` there exists `p ≥ 2` violating
`(4.17)` at `ε_m = 1 / (8 * (m + 2))` for every `m : ℕ`. -/
theorem not_errorbounds_literal_lp_bound :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let L : ℝ := 1
    let C : ℝ := 1
    IsPaperDomain Ω ∧
      (∀ K : ℝ, 0 < K →
        let M : ℝ := 2 + 10 * K
        let φ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0]
        let φ_m : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
          fun m ↦ if m = 0 then ![fun x ↦ M * x 0] else φ
        let Lseq : ℕ → ℝ := fun m ↦
          ⨆ i : Fin 1, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖
        let Cseq : ℕ → ℝ := fun m ↦
          ⨆ i : Fin 1, ⨆ x : ↥(closure Ω),
            ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖
        let err0 : ℝ := ⨆ x : ↥(closure Ω), |φ_m 0 0 x.1 - φ 0 x.1|
        (∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω)) ∧
        (∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω)) ∧
        IsBoundedUnder (· ≤ ·) atTop Lseq ∧ Filter.limsup Lseq atTop ≤ L ∧
        IsBoundedUnder (· ≤ ·) atTop Cseq ∧ Filter.limsup Cseq atTop ≤ C ∧
        err0 = M - 1 ∧
        L ^ ((3 - 2 : ℝ) / 3) * (K * err0 * (C + L + err0)) ^ (1 / 3 : ℝ) <
          (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart 1) (φ_m 0)) x -
            ∇ (minEnvelope φ) x) (ENNReal.ofReal 3) (volume.restrict Ω)).toReal) ∧
      (let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0, fun x ↦ -x 0]
       let φ_m : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
         fun m ↦ ![fun x ↦ x 0 - 1 / ((m : ℝ) + 2), fun x ↦ -x 0]
       let Lseq : ℕ → ℝ := fun m ↦
         ⨆ i : Fin 2, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖
       let Cseq : ℕ → ℝ := fun m ↦
         ⨆ i : Fin 2, ⨆ x : ↥(closure Ω),
           ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖
       (∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω)) ∧
       (∀ i k, k ≤ 2 →
         TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ k (φ_m m i) (closure Ω) x)
           (iteratedFDerivWithin ℝ k (φ i) (closure Ω)) atTop (closure Ω)) ∧
       (∀ m, Lseq m ≤ L) ∧ (∀ m, Cseq m ≤ C) ∧
       ∀ K : ℝ, 0 < K → ∃ p : ℝ, 2 ≤ p ∧ ∀ m : ℕ,
         let ε_m : ℝ := 1 / (8 * ((m : ℝ) + 2))
         let err_m : ℝ := 1 / ((m : ℝ) + 2) + ε_m
         (∀ i : Fin 2, ∀ x ∈ closure Ω, |φ_m m i x - φ i x| ≤ 1 / ((m : ℝ) + 2)) ∧
         L ^ ((p - 2) / p) * (K * err_m * (C + L + err_m)) ^ (1 / p) <
           (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart ε_m) (φ_m m)) x -
             ∇ (minEnvelope φ) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) := by
  intro Ω L C
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hcl : closure Ω = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-1 : ℝ) 1} := by
    have hpre : Ω = e1LinearEquiv.toHomeomorph ⁻¹' Ioo (-1 : ℝ) 1 := rfl
    rw [hpre, ← e1LinearEquiv.toHomeomorph.preimage_closure,
      closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; rfl
  have hcl_mem : ∀ x ∈ closure Ω, |x 0| ≤ 1 := fun x hx ↦
    abs_le.2 (show x 0 ∈ Icc (-1 : ℝ) 1 by simpa [hcl] using hx)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_cl : e ∈ closure Ω := by rw [hcl]; simp [e, EuclideanSpace.single]
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  refine ⟨hΩ, fun K hK ↦ ?_, ?_⟩
  · intro M φ φ_m Lseq Cseq err0
    have hφ_c2 : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω) := fun m i ↦ by
      rw [Fin.eq_zero i]; by_cases hm : m = 0
      · simpa [φ_m, hm] using (affine_fin1_props hΩ M 0).1.contDiffOn
      · simpa [φ_m, hm, φ] using (affine_fin1_props hΩ 1 0).1.contDiffOn
    have hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω) :=
      fun i ↦ Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ eventually_atTop.2
        ⟨1, fun m hm x _ ↦ by rw [Fin.eq_zero i]; simpa [φ_m, φ, show m ≠ 0 by omega] using hη⟩
    have hL_ev : ∀ᶠ m in atTop, Lseq m ≤ L := eventually_atTop.2 ⟨1, fun m hm ↦
      ciSup_le fun i ↦ ciSup_le fun x ↦ by
        rw [Fin.eq_zero i]
        simpa [φ_m, φ, show m ≠ 0 by omega, L] using (affine_fin1_props hΩ 1 0).2.1 x.1 x.2⟩
    have hC_ev : ∀ᶠ m in atTop, Cseq m ≤ C := eventually_atTop.2 ⟨1, fun m hm ↦
      ciSup_le fun i ↦ ciSup_le fun x ↦ by
        rw [Fin.eq_zero i]
        have h0 : iteratedFDerivWithin ℝ 2 (φ_m m 0) (closure Ω) x.1 = 0 := by
          simpa [φ_m, φ, show m ≠ 0 by omega] using (affine_fin1_props hΩ 1 0).2.2.1 x.1 x.2
        simp [h0, C]⟩
    have hL_lim : Filter.limsup Lseq atTop ≤ L := Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun _ ↦
        Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) hL_ev
    have hC_lim : Filter.limsup Cseq atTop ≤ C := Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun _ ↦
        Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) hC_ev
    have herr0_eq : err0 = M - 1 := by
      have hbd : ∀ x : ↥(closure Ω), |φ_m 0 0 x.1 - φ 0 x.1| ≤ M - 1 := fun x ↦ by
        rw [show φ_m 0 0 x.1 - φ 0 x.1 = (M - 1) * x.1 0 by
          simp only [φ_m, ↓reduceIte, φ, Matrix.cons_val_zero]; ring,
          abs_mul, abs_of_pos (by dsimp [M]; linarith)]
        exact mul_le_of_le_one_right (by dsimp [M]; linarith) (hcl_mem x.1 x.2)
      refine le_antisymm (ciSup_le hbd) ?_
      have hle : |φ_m 0 0 e - φ 0 e| ≤ err0 :=
        le_ciSup (f := fun x : ↥(closure Ω) ↦ |φ_m 0 0 x.1 - φ 0 x.1|)
          ⟨M - 1, by rintro _ ⟨x, rfl⟩; exact hbd x⟩ ⟨e, he_cl⟩
      simpa [φ_m, φ, e, EuclideanSpace.single, abs_of_pos (by dsimp [M]; linarith : 0 < M - 1)]
        using hle
    have herr0_pos : 0 < err0 := by rw [herr0_eq]; dsimp [M]; linarith
    have hlhs : (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart 1) (φ_m 0)) x -
        ∇ (minEnvelope φ) x) (ENNReal.ofReal 3) (volume.restrict Ω)).toReal =
        err0 * 2 ^ (1 / 3 : ℝ) := by
      have hdiff_eq : (fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart 1) (φ_m 0)) x -
          ∇ (minEnvelope φ) x) = fun _ ↦ (M - 1) • e := by
        ext x i
        rw [show smoothMinEnvelope (moreauPosPart 1) (φ_m 0) = fun y ↦ M * y 0 + 0 by
          ext y; simp [smoothMinEnvelope_def, smoothMin_one, φ_m],
          show minEnvelope φ = fun y ↦ 1 * y 0 + 0 by
            ext y; simp [minEnvelope_def, exactMin_one, φ],
          (affine_fin1_props hΩ M 0).2.2.2, (affine_fin1_props hΩ 1 0).2.2.2, ← sub_smul]
      rw [hdiff_eq, eLpNorm_const_restrict_Ioo_fin1 (by norm_num : (-1 : ℝ) < 1)
        ((M - 1) • e) (by norm_num), norm_smul, Real.norm_eq_abs, he_norm, mul_one,
        abs_of_pos (by dsimp [M]; linarith), herr0_eq]; norm_num
    have hlt : L ^ ((3 - 2 : ℝ) / 3) * (K * err0 * (C + L + err0)) ^ (1 / 3 : ℝ) <
        err0 * 2 ^ (1 / 3 : ℝ) := by
      rw [show L ^ ((3 - 2 : ℝ) / 3) = 1 by simp [L], one_mul]
      have hp : 2 * err0 ^ 3 - K * err0 * (C + L + err0) =
          err0 * (2 + 37 * K + 190 * K ^ 2) := by rw [herr0_eq]; simp only [M, C, L]; ring
      have hprod : K * err0 * (C + L + err0) < 2 * err0 ^ 3 := by
        linarith [mul_pos herr0_pos (by positivity : 0 < 2 + 37 * K + 190 * K ^ 2)]
      refine (Real.rpow_lt_rpow (by positivity) hprod (by norm_num : (0 : ℝ) < 1 / 3)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity),
        show (err0 ^ 3 : ℝ) = err0 ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul herr0_pos.le]
      norm_num [mul_comm]
    exact ⟨hφ_c2, hunif, ⟨L, hL_ev⟩, hL_lim, ⟨C, hC_ev⟩, hC_lim, herr0_eq, hlhs ▸ hlt⟩
  · intro φ φ_m Lseq Cseq
    have hφ_0 : φ 0 = fun x ↦ 1 * x 0 + 0 := by ext x; simp [φ]
    have hφ_1 : φ 1 = fun x ↦ (-1 : ℝ) * x 0 + 0 := by ext x; simp [φ]
    have hm_0 (m : ℕ) : φ_m m 0 = fun x ↦ 1 * x 0 + (-1 / ((m : ℝ) + 2)) := by
      ext x; simp only [φ_m, Matrix.cons_val_zero]; ring
    have hm_1 (m : ℕ) : φ_m m 1 = fun x ↦ (-1 : ℝ) * x 0 + 0 := by ext x; simp [φ_m]
    have hφ_c2 : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω) := fun m i ↦ by
      fin_cases i <;> dsimp
      · rw [hm_0]; exact (affine_fin1_props hΩ 1 (-1 / ((m : ℝ) + 2))).1.contDiffOn
      · rw [hm_1]; exact (affine_fin1_props hΩ (-1) 0).1.contDiffOn
    have hunif : ∀ i k, k ≤ 2 →
        TendstoUniformlyOn (fun m x ↦ iteratedFDerivWithin ℝ k (φ_m m i) (closure Ω) x)
          (iteratedFDerivWithin ℝ k (φ i) (closure Ω)) atTop (closure Ω) := by
      intro i k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [Metric.tendstoUniformlyOn_iff]; intro η hη
        have ht : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun m ↦ by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        filter_upwards [ht.eventually (Iio_mem_nhds hη)] with m hm x _
        let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
        rw [dist_eq_norm, ← LinearIsometryEquiv.norm_map e0, map_sub]
        simp only [e0, Real.norm_eq_abs]
        fin_cases i <;> dsimp
        · have hsub : φ 0 x - φ_m m 0 x = ((m : ℝ) + 2)⁻¹ := by simp [φ, φ_m]
          have hpos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
          change |φ 0 x - φ_m m 0 x| < η
          rw [hsub, abs_of_pos hpos]; simpa [one_div] using hm
        · simpa [φ, φ_m] using hη
      · refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ Eventually.of_forall fun m x hx ↦ ?_
        have hu := hΩ.uniqueDiffOn_closure x hx
        rw [dist_iteratedFDerivWithin_one (φ i) (φ_m m i) hu hu]
        have hfd_eq : fderivWithin ℝ (φ i) (closure Ω) x =
            fderivWithin ℝ (φ_m m i) (closure Ω) x := by
          let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
          fin_cases i <;> dsimp
          · have h1 : HasFDerivAt (φ 0) p0 x := by rw [hφ_0]; simpa [p0] using p0.hasFDerivAt
            have h2 : HasFDerivAt (φ_m m 0) p0 x := by
              rw [hm_0]; simpa [p0] using p0.hasFDerivAt.add_const (-1 / ((m : ℝ) + 2))
            rw [h1.hasFDerivWithinAt.fderivWithin hu, h2.hasFDerivWithinAt.fderivWithin hu]
          · simp [φ, φ_m]
        simpa [hfd_eq] using hη
      · refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ Eventually.of_forall fun m x hx ↦ ?_
        have hz (a b) := (affine_fin1_props hΩ a b).2.2.1 x hx
        fin_cases i <;> dsimp <;> [rw [hφ_0, hm_0, hz, hz]; rw [hφ_1, hm_1, hz]] <;>
          simpa using hη
    have hL_pt : ∀ m i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ_m m i) (closure Ω) x‖ ≤ L := by
      intro m i x hx; fin_cases i <;> dsimp
      · rw [hm_0]; simpa [L] using (affine_fin1_props hΩ 1 (-1 / ((m : ℝ) + 2))).2.1 x hx
      · rw [hm_1]; simpa [L] using (affine_fin1_props hΩ (-1) 0).2.1 x hx
    have hC_bd : ∀ m, Cseq m ≤ C := fun m ↦ ciSup_le fun i ↦ ciSup_le fun x ↦ by
      fin_cases i <;> dsimp <;>
        [rw [hm_0, (affine_fin1_props hΩ _ _).2.2.1 x.1 x.2];
         rw [hm_1, (affine_fin1_props hΩ _ _).2.2.1 x.1 x.2]] <;> simp [C]
    refine ⟨hφ_c2, hunif, fun m ↦ ciSup_le fun i ↦ ciSup_le fun x ↦ hL_pt m i x.1 x.2,
      hC_bd, fun K hK ↦ ?_⟩
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (27 * K / 2) one_lt_two
    let P : ℕ := max N 2
    let p : ℝ := P
    have hp2 : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast le_max_right N 2
    have hp_pos : 0 < p := by linarith
    have h2p_gt : 27 * K / 2 < (2 : ℝ) ^ p := by
      rw [show p = (P : ℝ) from rfl, Real.rpow_natCast]
      exact hN.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left N 2))
    refine ⟨p, hp2, fun m ↦ ?_⟩
    intro ε_m err_m
    have hδ_le : ∀ i : Fin 2, ∀ x ∈ closure Ω, |φ_m m i x - φ i x| ≤ 1 / ((m : ℝ) + 2) := by
      intro i x _; fin_cases i <;> dsimp
      · rw [show φ_m m 0 x - φ 0 x = -1 / ((m : ℝ) + 2) by rw [hm_0, hφ_0]; ring,
          abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      · rw [hm_1, hφ_1, sub_self, abs_zero]; positivity
    let len_m : ℝ := 1 / (4 * ((m : ℝ) + 2))
    have hlen_pos : 0 < len_m := by positivity
    let I_m : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) len_m}
    have hIm_o : IsOpen I_m := (isPaperDomain_Ioo hlen_pos).isOpen
    have hφ_lip : LipschitzOnWith 1 (minEnvelope φ) Ω :=
      LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, minEnvelope_def, minEnvelope_def]
        refine abs_exactMin_sub_le_of_forall (norm_nonneg (x - y)) fun i ↦ ?_
        have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
        fin_cases i <;> dsimp
        · simpa [φ] using hxy
        · dsimp [φ]; rw [show -x 0 - -y 0 = -(x 0 - y 0) by ring, abs_neg]; exact hxy
    let diff : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ ∇ (smoothMinEnvelope (moreauPosPart ε_m) (φ_m m)) x - ∇ (minEnvelope φ) x
    have hdiff_on_Im : ∀ x ∈ I_m, diff x = (2 : ℝ) • e := fun x hx ↦ by
      have hg_sm : smoothMinEnvelope (moreauPosPart ε_m) (φ_m m) =ᶠ[𝓝 x]
          fun y ↦ 1 * y 0 + (-1 / ((m : ℝ) + 2) + ε_m / 2) := by
        refine eventually_of_mem (hIm_o.mem_nhds hx) fun y hy ↦ ?_
        have ha_ge : ε_m ≤ φ_m m 1 y - φ_m m 0 y := by
          have hsub : φ_m m 1 y - φ_m m 0 y = 1 / ((m : ℝ) + 2) - 2 * y 0 := by
            rw [hm_1, hm_0]; ring
          have hcalc : (1 : ℝ) / ((m : ℝ) + 2) - 2 * (1 / (4 * ((m : ℝ) + 2))) =
              4 * (1 / (8 * ((m : ℝ) + 2))) := by
            field_simp [show (m : ℝ) + 2 ≠ 0 by positivity]; ring
          linarith [hy.2, show (0 : ℝ) ≤ 1 / (8 * ((m : ℝ) + 2)) by positivity]
        let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ φ_m m i y
        rw [smoothMinEnvelope_def]; change smoothMin (moreauPosPart ε_m) (1 + 1) a = _
        rw [smoothMin_succ (moreauPosPart ε_m) le_rfl a, smoothMin_one, dropLast_ofLp]
        change a.ofLp (Fin.last 1) - moreauPosPart ε_m (a.ofLp (Fin.last 1) -
          a.ofLp (Fin.castSucc 0)) = _
        rw [show a.ofLp (Fin.castSucc 0) = φ_m m 0 y from rfl,
          show a.ofLp (Fin.last 1) = φ_m m 1 y from rfl, moreauPosPart_of_le (by positivity) ha_ge]
        rw [hm_1, hm_0]; ring
      have hg_min : minEnvelope φ =ᶠ[𝓝 x] fun y ↦ (-1 : ℝ) * y 0 + 0 := by
        refine eventually_of_mem (hIm_o.mem_nhds hx) fun y hy ↦ ?_
        rw [minEnvelope_eq_inf' (by norm_num)]
        have hmin : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ φ i y) = -y 0 := by
          refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 1))
            (Finset.le_inf' _ _ fun i _ ↦ ?_)
          fin_cases i <;> dsimp [φ]
          · linarith [hy.1]
          · exact le_rfl
        rw [hmin]; ring
      dsimp only [diff]
      rw [hg_sm.gradient_eq, hg_min.gradient_eq, (affine_fin1_props hΩ _ _).2.2.2,
        (affine_fin1_props hΩ _ _).2.2.2, ← sub_smul]
      norm_num; rfl
    have hdiff_ne_top : eLpNorm diff (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤ := by
      have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
      refine ((eLpNorm_le_of_ae_bound (C := 2)
        ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable
        ?_).trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _))
          ENNReal.ofReal_lt_top)).ne
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have h1 := norm_gradient_smoothMinEnvelope_le hΩ (by norm_num) (hφ_c2 m) (hL_pt m)
        (isPositivePartReg_moreauPosPart (by positivity : 0 < ε_m)) hx
      have h2 : ‖∇ (minEnvelope φ) x‖ ≤ 1 := by
        simpa using norm_gradient_le_of_lipschitzOnWith hΩ.isOpen hφ_lip x hx
      exact (norm_sub_le _ _).trans (by linarith)
    have hlhs_ge : 2 * len_m ^ (1 / p) ≤
        (eLpNorm diff (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
      have hconst := eLpNorm_congr_ae (p := ENNReal.ofReal p)
        (ae_restrict_of_forall_mem (μ := volume) hIm_o.measurableSet fun x hx ↦
          (hdiff_on_Im x hx).symm)
      have hIm_sub : I_m ⊆ Ω := fun x hx ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.1, hx.2.trans
        (by dsimp [len_m]; rw [div_lt_one (by positivity)]
            linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])⟩
      have htoReal := ENNReal.toReal_mono hdiff_ne_top
        (hconst.le.trans (eLpNorm_mono_measure diff (Measure.restrict_mono hIm_sub le_rfl)))
      rwa [eLpNorm_const_restrict_Ioo_fin1 hlen_pos ((2 : ℝ) • e) hp_pos, norm_smul,
        Real.norm_of_nonneg (by norm_num), he_norm, mul_one, sub_zero] at htoReal
    have hrhs_lt : L ^ ((p - 2) / p) * (K * err_m * (C + L + err_m)) ^ (1 / p) <
        2 * len_m ^ (1 / p) := by
      rw [show L ^ ((p - 2) / p) = 1 by simp [L], one_mul]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      have herr_le : C + L + err_m ≤ 3 := by
        have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hm2
        have h2 : 1 / (8 * ((m : ℝ) + 2)) ≤ 1 / 16 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        simp only [C, L, err_m, ε_m]; linarith
      have herr_eq : err_m * 3 = (27 / 2) * len_m := by
        dsimp only [err_m, ε_m, len_m]; field_simp [show (m : ℝ) + 2 ≠ 0 by positivity]; ring
      have hprod_lt : K * err_m * (C + L + err_m) < (2 : ℝ) ^ p * len_m :=
        (mul_le_mul_of_nonneg_left herr_le (by positivity)).trans_lt (by
          rw [mul_assoc, herr_eq, show K * ((27 / 2) * len_m) = (27 * K / 2) * len_m by ring]
          exact mul_lt_mul_of_pos_right h2p_gt hlen_pos)
      have hpow_eq : ((2 : ℝ) ^ p * len_m) ^ (1 / p) = 2 * len_m ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hlen_pos.le, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      exact (Real.rpow_lt_rpow (by positivity) hprod_lt (by positivity : 0 < 1 / p)).trans_eq
        hpow_eq
    exact ⟨hδ_le, hrhs_lt.trans_le hlhs_ge⟩

private lemma bv_interpolation_semiconcave_diff_lp {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {f fn : EuclideanSpace ℝ (Fin d) → ℝ} {L_f C_f L_fn C_fn err : ℝ},
      0 ≤ L_f → 0 ≤ C_f → 0 ≤ L_fn → 0 ≤ C_fn → 0 ≤ err →
      LipschitzOnWith L_f.toNNReal f (closure Ω) → TauCeti.IsSemiConcaveOn C_f Ω f →
      LipschitzOnWith L_fn.toNNReal fn (closure Ω) → TauCeti.IsSemiConcaveOn C_fn Ω fn →
      (∀ x ∈ closure Ω, |f x - fn x| ≤ err) →
      ∀ {p : ℝ}, 1 ≤ p →
        (2 ≤ p → (eLpNorm (fun x ↦ ∇ f x - ∇ fn x) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal ≤
            (L_f + L_fn) ^ ((p - 2) / p) * (K * err * (C_f + C_fn + L_f + L_fn)) ^ (1 / p)) ∧
        (p < 2 → (eLpNorm (fun x ↦ ∇ f x - ∇ fn x) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal ≤
            (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
              (K * err * (C_f + C_fn + L_f + L_fn)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K_int, hK_int_pos, hK_int⟩ := exists_bv_interpolation_diff_ineq hΩ
  obtain ⟨K_bv, hK_bv_pos, hK_bv⟩ := memBV_grad_and_bound_shift_of_isSemiConcaveOn hΩ
  refine ⟨K_int * K_bv, mul_pos hK_int_pos hK_bv_pos,
    fun {f} {fn} {L_f} {C_f} {L_fn} {C_fn} {err} hLf hCf hLfn hCfn herr
      hf_lip hf_sc hfn_lip hfn_sc herr_le {p} hp1 ↦ ?_⟩
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  have hbv_le : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ} {Lu Cu : ℝ}, 0 ≤ Lu → 0 ≤ Cu →
      LipschitzOnWith Lu.toNNReal u (closure Ω) → TauCeti.IsSemiConcaveOn Cu Ω u →
      IsGradBVOn hΩ u ∧ bvVecNorm hΩ (∇ u) ≤ K_bv * (Lu + Cu) :=
    fun {u} {Lu} {Cu} hLu hCu hu_l hu_s ↦ by
    obtain ⟨hm, hsum⟩ := hK_bv hCu hu_l hu_s
    have htop : (eLpNorm (∇ u) ⊤ (volume.restrict Ω)).toReal ≤ Lu := by
      rw [eLpNorm_exponent_top (TauCeti.measurable_gradient u).aestronglyMeasurable.restrict]
      exact ENNReal.toReal_le_of_le_ofReal hLu (eLpNormEssSup_le_of_ae_bound
        (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx ↦
          (norm_gradient_le_of_lipschitzOnWith hΩ.isOpen
            (hu_l.mono subset_closure) x hx).trans_eq (Real.coe_toNNReal _ hLu)))
    exact ⟨(isGradBVOn_iff hΩ).2 hm,
      (bvVecNorm_def hΩ (∇ u)).symm ▸ hsum.trans (mul_le_mul_of_nonneg_left
        (add_le_add htop le_rfl) hK_bv_pos.le)⟩
  obtain ⟨hf_bv, hf_bv_le⟩ := hbv_le hLf hCf hf_lip hf_sc
  obtain ⟨hfn_bv, hfn_bv_le⟩ := hbv_le hLfn hCfn hfn_lip hfn_sc
  have hB_nn : 0 ≤ K_int * (⨆ x : ↥(closure Ω), |f x.1 - fn x.1|) *
      (bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn)) :=
    mul_nonneg (mul_nonneg hK_int_pos.le (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
      (add_nonneg (bvVecNorm_nonneg hΩ _) (bvVecNorm_nonneg hΩ _))
  have hB_le : K_int * (⨆ x : ↥(closure Ω), |f x.1 - fn x.1|) *
        (bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn)) ≤
      K_int * K_bv * err * (C_f + C_fn + L_f + L_fn) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (ciSup_le fun x : ↥(closure Ω) ↦ herr_le x.1 x.2)
      hK_int_pos.le) (by linarith : bvVecNorm hΩ (∇ f) + bvVecNorm hΩ (∇ fn) ≤
        K_bv * (C_f + C_fn + L_f + L_fn))
      (add_nonneg (bvVecNorm_nonneg hΩ _) (bvVecNorm_nonneg hΩ _))
      (mul_nonneg hK_int_pos.le herr)).trans_eq (by ring)
  obtain ⟨hge2, hlt2⟩ := (hK_int hf_lip hfn_lip hf_bv hfn_bv).2.2 hp1
  refine ⟨fun hp2 ↦ ?_, fun hplt2 ↦ ?_⟩
  · have h1 := hge2 hp2
    rw [Real.coe_toNNReal _ hLf, Real.coe_toNNReal _ hLfn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hB_nn hB_le (by positivity)) (Real.rpow_nonneg (add_nonneg hLf hLfn) _))
  · exact (hlt2 hplt2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hB_nn hB_le (by norm_num)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- Repaired Theorem 4.1 (`Theo:errorbounds`, `(4.17)`–`(4.18)`): quantitative `L^p(Ω)` gradient
error estimate between `smoothMinEnvelope g φ_m` and `minEnvelope φ` via `BV` interpolation and
the semiconcave `BV` gradient bound. -/
theorem errorbounds_lp_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {φ_m φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_m C_m L C : ℝ},
        0 ≤ L_m → 0 ≤ C_m → 0 ≤ L → 0 ≤ C →
        (∀ i, ContDiffOn ℝ 2 (φ_m i) (closure Ω)) →
        (∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ L_m) →
        (∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ_m i) (closure Ω) x‖ ≤ C_m) →
        LipschitzOnWith L.toNNReal (minEnvelope φ) (closure Ω) →
        TauCeti.IsSemiConcaveOn C Ω (minEnvelope φ) →
        ∀ {ε : ℝ} {g : ℝ → ℝ}, 0 < ε → IsPositivePartReg ε g →
        ∀ {δ_m : ℝ}, 0 ≤ δ_m →
        (∀ i : Fin n, ∀ x ∈ closure Ω, |φ_m i x - φ i x| ≤ δ_m) →
        let err := δ_m + ((n : ℝ) - 1) * ε
        ∀ {p : ℝ}, 1 ≤ p →
          (2 ≤ p →
            (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope g φ_m) x - ∇ (minEnvelope φ) x)
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
              (L_m + L) ^ ((p - 2) / p) * (K * err * (C_m + C + L_m + L)) ^ (1 / p)) ∧
          (p < 2 →
            (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope g φ_m) x - ∇ (minEnvelope φ) x)
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
              (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
                (K * err * (C_m + C + L_m + L)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := bv_interpolation_semiconcave_diff_lp hΩ
  refine ⟨K, hK_pos, fun {n} hn {φ_m} {φ} {L_m} {C_m} {L} {C}
      hLm hCm hL hC hφ_c2 hL_pt hC_pt hφ_lip hφ_sc {ε} {g} hε hg {δ_m} hδ_nn hδ {p} hp1 ↦ ?_⟩
  exact hK hLm hCm hL hC (add_nonneg hδ_nn (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) hε.le))
    (lipschitzOnWith_smoothMinEnvelope hΩ hn hφ_c2 hL_pt hg)
    (isSemiConcaveOn_smoothMinEnvelope hΩ hn hφ_c2 hC_pt hg) hφ_lip hφ_sc
    (fun x hx ↦ by
      have h1 := abs_smoothMinEnvelope_sub_minEnvelope_le hn φ_m hg x hx
      have h2 := abs_exactMin_sub_le_of_forall (a := WithLp.toLp 2 fun i ↦ φ_m i x)
        (b := WithLp.toLp 2 fun i ↦ φ i x) hδ_nn fun i ↦ hδ i x hx
      rw [← minEnvelope_def, ← minEnvelope_def] at h2
      exact (abs_sub_le _ (minEnvelope φ_m x) _).trans (by linarith)) hp1

/-- Repaired Theorem 4.1 (`ε = 0` exact-envelope counterpart of `(4.17)`–`(4.18)`): quantitative
`L^p(Ω)` gradient error estimate between `minEnvelope φ_m` and `minEnvelope φ`. -/
theorem errorbounds_exact_lp_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {φ_m φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L_m C_m L C : ℝ},
        0 ≤ L_m → 0 ≤ C_m → 0 ≤ L → 0 ≤ C →
        (∀ i, ContDiffOn ℝ 2 (φ_m i) (closure Ω)) →
        (∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ L_m) →
        (∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ_m i) (closure Ω) x‖ ≤ C_m) →
        LipschitzOnWith L.toNNReal (minEnvelope φ) (closure Ω) →
        TauCeti.IsSemiConcaveOn C Ω (minEnvelope φ) →
        ∀ {δ_m : ℝ}, 0 ≤ δ_m →
        (∀ i : Fin n, ∀ x ∈ closure Ω, |φ_m i x - φ i x| ≤ δ_m) →
        ∀ {p : ℝ}, 1 ≤ p →
          (2 ≤ p →
            (eLpNorm (fun x ↦ ∇ (minEnvelope φ_m) x - ∇ (minEnvelope φ) x)
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
              (L_m + L) ^ ((p - 2) / p) * (K * δ_m * (C_m + C + L_m + L)) ^ (1 / p)) ∧
          (p < 2 →
            (eLpNorm (fun x ↦ ∇ (minEnvelope φ_m) x - ∇ (minEnvelope φ) x)
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
              (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
                (K * δ_m * (C_m + C + L_m + L)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := bv_interpolation_semiconcave_diff_lp hΩ
  refine ⟨K, hK_pos, fun {n} hn {φ_m} {φ} {L_m} {C_m} {L} {C}
      hLm hCm hL hC hφ_c2 hL_pt hC_pt hφ_lip hφ_sc {δ_m} hδ_nn hδ {p} hp1 ↦ ?_⟩
  have hf_res := minEnvelope_lipschitz_and_isSemiConcaveOn hΩ hn hLm hφ_c2 hL_pt hC_pt
  exact hK hLm hCm hL hC hδ_nn hf_res.1 hf_res.2 hφ_lip hφ_sc
    (fun x hx ↦ by
      simpa [minEnvelope_def] using abs_exactMin_sub_le_of_forall hδ_nn fun i ↦ hδ i x hx)
    hp1

/-- Asymptotic repaired Theorem 4.1 (`Theo:errorbounds`, `(4.17)`–`(4.18)`): under `0 < L`,
`0 < C`, `limsup L_m ≤ L`, and `limsup C_m ≤ C`, there exists `K > 0` such that eventually as
`m → ∞`, `(4.17)`–`(4.18)` hold with `(3 * L)` in place of `L` and `(C + L)` in place of
`(C + L + err)`. -/
theorem errorbounds_lp_eventually_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω))
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω))
    {L C : ℝ} (hL_pos : 0 < L) (hC_pos : 0 < C)
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ C) :
    ∃ K > 0, ∀ᶠ m in atTop, ∀ {ε : ℝ} {g : ℝ → ℝ}, 0 < ε → IsPositivePartReg ε g →
      ∀ {δ_m : ℝ}, 0 ≤ δ_m →
      (∀ i : Fin n, ∀ x ∈ closure Ω, |φ_m m i x - φ i x| ≤ δ_m) →
      let err := δ_m + ((n : ℝ) - 1) * ε
      ∀ {p : ℝ}, 1 ≤ p →
        (2 ≤ p →
          (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope g (φ_m m)) x - ∇ (minEnvelope φ) x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
            (3 * L) ^ ((p - 2) / p) * (K * err * (C + L)) ^ (1 / p)) ∧
        (p < 2 →
          (eLpNorm (fun x ↦ ∇ (smoothMinEnvelope g (φ_m m)) x - ∇ (minEnvelope φ) x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
            (volume Ω).toReal ^ ((2 - p) / (2 * p)) *
              (K * err * (C + L)) ^ (1 / 2 : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := errorbounds_lp_le hΩ
  obtain ⟨_, _, hφ_lip, hφ_sc⟩ := minEnvelope_isSemiConcaveOn_and_lipschitzOnWith hΩ hn hφ_m
    hunif hL_bdd hL_lim hC_bdd hC_lim
  let Lseq : ℕ → ℝ := fun m ↦
    ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖
  let Cseq : ℕ → ℝ := fun m ↦
    ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖
  have hLseq_nn : ∀ m, 0 ≤ Lseq m := fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    norm_nonneg _
  have hCseq_nn : ∀ m, 0 ≤ Cseq m := fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    norm_nonneg _
  refine ⟨3 * K₀, by positivity, ?_⟩
  filter_upwards [eventually_le_add_of_limsup_le hLseq_nn hL_bdd hL_lim hL_pos,
    eventually_le_add_of_limsup_le hCseq_nn hC_bdd hC_lim hC_pos] with m hmLm hmCm
  intro ε g hε hg δ_m hδ_nn hδ err p hp1
  obtain ⟨hL_pt, hC_pt⟩ := fderivWithin_and_hessian_le_iSup hΩ (hφ_m m)
  obtain ⟨hge2, hlt2⟩ := hK₀ hn (hLseq_nn m) (hCseq_nn m) hL_pos.le hC_pos.le (hφ_m m) hL_pt hC_pt
    hφ_lip hφ_sc hε hg hδ_nn hδ hp1
  have herr_nn : 0 ≤ err :=
    add_nonneg hδ_nn (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) hε.le)
  have hB_nn : 0 ≤ K₀ * err * (Cseq m + C + Lseq m + L) :=
    mul_nonneg (mul_nonneg hK₀_pos.le herr_nn) (by linarith [hLseq_nn m, hCseq_nn m])
  have hB_le : K₀ * err * (Cseq m + C + Lseq m + L) ≤ 3 * K₀ * err * (C + L) :=
    (mul_le_mul_of_nonneg_left (by linarith : Cseq m + C + Lseq m + L ≤ 3 * (C + L))
      (mul_nonneg hK₀_pos.le herr_nn)).trans_eq (by ring)
  refine ⟨fun hp2 ↦ (hge2 hp2).trans (mul_le_mul
      (Real.rpow_le_rpow (add_nonneg (hLseq_nn m) hL_pos.le) (by linarith)
        (div_nonneg (sub_nonneg.2 hp2) (by linarith)))
      (Real.rpow_le_rpow hB_nn hB_le (by positivity))
      (Real.rpow_nonneg hB_nn _) (Real.rpow_nonneg (by positivity) _)),
    fun hplt2 ↦ (hlt2 hplt2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hB_nn hB_le (by norm_num)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))⟩

/-- Repaired Theorem 4.1 (uniform convergence): `smoothMinEnvelope (g s.2) (φ_m s.1)` converges
uniformly on `closure Ω` to `minEnvelope φ` along `atTop ×ˢ 𝓝[>] 0`. -/
theorem tendsto_smoothMinEnvelope_joint {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hn : 1 ≤ n)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω))
    {g : ℝ → ℝ → ℝ} (hg : ∀ ε > 0, IsPositivePartReg ε (g ε)) :
    TendstoUniformlyOn (fun s : ℕ × ℝ ↦ smoothMinEnvelope (g s.2) (φ_m s.1))
      (minEnvelope φ) (atTop ×ˢ 𝓝[>] 0) (closure Ω) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hm_ev := eventually_all.2 fun i ↦
    Metric.tendstoUniformlyOn_iff.1 (hunif i) (η / 2) (half_pos hη)
  have hε_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ((n : ℝ) - 1) * ε < η / 2 :=
    eventually_mem_nhdsWithin.and
      (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds (half_pos hη)))
  filter_upwards [hm_ev.prod_mk hε_ev] with s ⟨hm, hε_pos, hε_sm⟩ x hx
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := abs_smoothMinEnvelope_sub_minEnvelope_le hn (φ_m s.1) (hg s.2 hε_pos) x hx
  have h2 := abs_exactMin_sub_le_of_forall (a := WithLp.toLp 2 fun i ↦ φ_m s.1 i x)
    (b := WithLp.toLp 2 fun i ↦ φ i x) (half_pos hη).le fun i ↦ by
      have hi := hm i x hx; rw [Real.dist_eq, abs_sub_comm] at hi; exact hi.le
  rw [← minEnvelope_def, ← minEnvelope_def] at h2
  calc |smoothMinEnvelope (g s.2) (φ_m s.1) x - minEnvelope φ x|
      ≤ |smoothMinEnvelope (g s.2) (φ_m s.1) x - minEnvelope (φ_m s.1) x| +
          |minEnvelope (φ_m s.1) x - minEnvelope φ x| := abs_sub_le _ _ _
    _ ≤ ((n : ℝ) - 1) * s.2 + η / 2 := add_le_add h1 h2
    _ < η := by linarith

private lemma smoothMinEnvelope_eventually_bounds {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω))
    {L C : ℝ}
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ C)
    {g : ℝ → ℝ → ℝ} (hg : ∀ ε > 0, IsPositivePartReg ε (g ε)) :
    ∀ᶠ s : ℕ × ℝ in atTop ×ˢ 𝓝[>] 0,
      0 < s.2 ∧
      LipschitzOnWith (L + 1).toNNReal (smoothMinEnvelope (g s.2) (φ_m s.1)) (closure Ω) ∧
      TauCeti.IsSemiConcaveOn (C + 1) Ω (smoothMinEnvelope (g s.2) (φ_m s.1)) ∧
      ContDiffOn ℝ 1 (smoothMinEnvelope (g s.2) (φ_m s.1)) (closure Ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  have hLseq_nn : ∀ m : ℕ, 0 ≤ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
      ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖ := fun _ ↦
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hCseq_nn : ∀ m : ℕ, 0 ≤ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
      ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖ := fun _ ↦
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hmL := eventually_le_add_of_limsup_le hLseq_nn hL_bdd hL_lim one_pos
  have hmC := eventually_le_add_of_limsup_le hCseq_nn hC_bdd hC_lim one_pos
  filter_upwards [(hmL.and hmC).prod_mk eventually_mem_nhdsWithin] with s ⟨⟨hsL, hsC⟩, hsε⟩
  obtain ⟨hL_pt', hC_pt'⟩ := fderivWithin_and_hessian_le_iSup hΩ (hφ_m s.1)
  exact ⟨hsε,
    lipschitzOnWith_smoothMinEnvelope hΩ hn (hφ_m s.1)
      (fun i x hx ↦ (hL_pt' i x hx).trans hsL) (hg s.2 hsε),
    isSemiConcaveOn_smoothMinEnvelope hΩ hn (hφ_m s.1)
      (fun i x hx ↦ (hC_pt' i x hx).trans hsC) (hg s.2 hsε),
    contDiffOn_one_smoothMinEnvelope (hφ_m s.1) (hg s.2 hsε)⟩

/-- Repaired Theorem 4.1 (almost-everywhere gradient convergence): along the joint filter
`atTop ×ˢ 𝓝[>] 0`, `∇ (smoothMinEnvelope (g s.2) (φ_m s.1)) x → ∇ (minEnvelope φ) x`
almost everywhere on `Ω`. -/
theorem ae_tendsto_gradient_smoothMinEnvelope_joint {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω))
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω))
    {L C : ℝ}
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ C)
    {g : ℝ → ℝ → ℝ} (hg : ∀ ε > 0, IsPositivePartReg ε (g ε)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun s : ℕ × ℝ ↦ ∇ (smoothMinEnvelope (g s.2) (φ_m s.1)) x)
        (atTop ×ˢ 𝓝[>] 0) (𝓝 (∇ (minEnvelope φ) x)) := by
  have hv_sc := (minEnvelope_isSemiConcaveOn_and_lipschitzOnWith hΩ hn hφ_m hunif
    hL_bdd hL_lim hC_bdd hC_lim).2.2.2
  have hev := smoothMinEnvelope_eventually_bounds hΩ hn hφ_m hL_bdd hL_lim hC_bdd hC_lim hg
  have hunif_open := (tendsto_smoothMinEnvelope_joint hn hunif hg).mono subset_closure
  let S : Set (ℕ × ℝ) := {s | 0 < s.2 ∧
    LipschitzOnWith (L + 1).toNNReal (smoothMinEnvelope (g s.2) (φ_m s.1)) (closure Ω) ∧
    TauCeti.IsSemiConcaveOn (C + 1) Ω (smoothMinEnvelope (g s.2) (φ_m s.1)) ∧
    ContDiffOn ℝ 1 (smoothMinEnvelope (g s.2) (φ_m s.1)) (closure Ω)}
  let l' : Filter S := Filter.comap Subtype.val (atTop ×ˢ 𝓝[>] 0)
  have hunif_S : TendstoUniformlyOn (fun k : S ↦ smoothMinEnvelope (g k.1.2) (φ_m k.1.1))
      (minEnvelope φ) l' Ω := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_open ⊢
    exact fun ε hε ↦ Filter.eventually_comap.2 ((hunif_open ε hε).mono fun s hs _ h ↦ h ▸ hs)
  have hdv : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (minEnvelope φ) x := by
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    filter_upwards [hv_sc.ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩ.isOpen]
      with x hx hxΩ
    exact (hx hxΩ).1
  filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hdv] with x hxΩ hdx
  have hsub := tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn_filter
    (l := l') hΩ.isOpen hxΩ (fun k ↦ k.2.2.2.1) hunif_S hdx fun k ↦
      ((k.2.2.2.2.mono subset_closure).differentiableOn one_ne_zero x hxΩ).differentiableAt
        (hΩ.isOpen.mem_nhds hxΩ)
  have hs_mem : Set.range (Subtype.val : S → ℕ × ℝ) ∈ atTop ×ˢ 𝓝[>] 0 := by
    rw [Subtype.range_val]; exact hev
  exact (Filter.tendsto_comap'_iff hs_mem).1 hsub

/-- Repaired Theorem 4.1 (`L^p(Ω)` gradient convergence): for `1 ≤ p < ⊤`,
`∇ (smoothMinEnvelope (g s.2) (φ_m s.1)) → ∇ (minEnvelope φ)` in `L^p(Ω)` along
`atTop ×ˢ 𝓝[>] 0`. -/
theorem tendsto_eLpNorm_gradient_smoothMinEnvelope_joint {d n : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω))
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω))
    {L C : ℝ}
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ C)
    {g : ℝ → ℝ → ℝ} (hg : ∀ ε > 0, IsPositivePartReg ε (g ε)) :
    Tendsto (fun s : ℕ × ℝ ↦
        eLpNorm (fun x ↦ ∇ (smoothMinEnvelope (g s.2) (φ_m s.1)) x - ∇ (minEnvelope φ) x)
          p (volume.restrict Ω))
      (atTop ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have hv_sc := (minEnvelope_isSemiConcaveOn_and_lipschitzOnWith hΩ hn hφ_m hunif
    hL_bdd hL_lim hC_bdd hC_lim).2.2.2
  have hev := smoothMinEnvelope_eventually_bounds hΩ hn hφ_m hL_bdd hL_lim hC_bdd hC_lim hg
  have hunif_open := (tendsto_smoothMinEnvelope_joint hn hunif hg).mono subset_closure
  rw [Filter.tendsto_iff_seq_tendsto]
  intro s hs
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hs.eventually hev)
  have hunif_shift : TendstoUniformlyOn
      (fun k : ℕ ↦ smoothMinEnvelope (g (s (k + K)).2) (φ_m (s (k + K)).1))
      (minEnvelope φ) atTop Ω := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_open ⊢
    exact fun ε hε ↦ (hs.comp (tendsto_add_atTop_nat K)).eventually (hunif_open ε hε)
  exact (tendsto_add_atTop_iff_nat K).1 <|
    tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn hΩ hp1 hp_top
      (hv_sc.mono (by linarith : C ≤ C + 1))
      (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2.2.1)
      (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2.1.mono subset_closure) hunif_shift

/-- Repaired Theorem 4.1 (`W^{1,p}(Ω)` convergence): for `1 ≤ p < ⊤`, any `W^{1,p}(Ω)`
representatives `U s` of `smoothMinEnvelope (g s.2) (φ_m s.1)` converge in `TauCeti.W1p` along
`atTop ×ˢ 𝓝[>] 0` to the `W^{1,p}(Ω)` representative of `minEnvelope φ`. -/
theorem tendsto_w1p_smoothMinEnvelope_joint {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) (hp_top : p ≠ ⊤)
    {φ_m : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_m : ∀ m i, ContDiffOn ℝ 2 (φ_m m i) (closure Ω))
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ φ_m m i x) (φ i) atTop (closure Ω))
    {L C : ℝ}
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖iteratedFDerivWithin ℝ 2 (φ_m m i) (closure Ω) x.1‖)
      atTop ≤ C)
    {g : ℝ → ℝ → ℝ} (hg : ∀ ε > 0, IsPositivePartReg ε (g ε))
    {U : ℕ × ℝ → TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p}
    {V : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p}
    (hU_val : ∀ᶠ s in atTop ×ˢ 𝓝[>] 0,
      TauCeti.W1p.value (U s) =ᵐ[volume.restrict Ω] smoothMinEnvelope (g s.2) (φ_m s.1))
    (hV_val : TauCeti.W1p.value V =ᵐ[volume.restrict Ω] minEnvelope φ) :
    Tendsto U (atTop ×ˢ 𝓝[>] 0) (𝓝 V) := by
  have hv_sc := (minEnvelope_isSemiConcaveOn_and_lipschitzOnWith hΩ hn hφ_m hunif
    hL_bdd hL_lim hC_bdd hC_lim).2.2.2
  have hev := smoothMinEnvelope_eventually_bounds hΩ hn hφ_m hL_bdd hL_lim hC_bdd hC_lim hg
  have hunif_open := (tendsto_smoothMinEnvelope_joint hn hunif hg).mono subset_closure
  rw [Filter.tendsto_iff_seq_tendsto]
  intro s hs
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hs.eventually (hev.and hU_val))
  have hunif_shift : TendstoUniformlyOn
      (fun k : ℕ ↦ smoothMinEnvelope (g (s (k + K)).2) (φ_m (s (k + K)).1))
      (minEnvelope φ) atTop Ω := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_open ⊢
    exact fun ε hε ↦ (hs.comp (tendsto_add_atTop_nat K)).eventually (hunif_open ε hε)
  exact (tendsto_add_atTop_iff_nat K).1 <|
    tendsto_w1p_of_tendstoUniformlyOn_isSemiConcaveOn hΩ hp_top
      (hv_sc.mono (by linarith : C ≤ C + 1))
      (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).1.2.2.1)
      (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).1.2.1.mono subset_closure)
      hunif_shift (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2) hV_val

end Theorem41

end Papers.arxiv_2602_07770
