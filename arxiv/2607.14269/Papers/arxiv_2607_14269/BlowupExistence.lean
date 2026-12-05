module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic
public import Papers.arxiv_2607_14269.TmaxCriterion
public import Papers.arxiv_2607_14269.PlanarNoBlowup

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Stable-Manifold Blow-Up Existence and Full `prop:decomp` Classification

This module formalizes the higher-degree (`1 < n`) blow-up existence theorem via the local stable
manifold of a radially attracting (`μ_⊥ < 0`) hyperbolic equilibrium at infinity, together with its
positive-orthant counterpart and the unified Proposition `prop:decomp` for Graf, Kevrekidis, and
Townsend, *Blow-up Parameter Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`).

## Main declarations

* `Papers.arxiv_2607_14269.exists_compactified_stable_blowup_of_isHyperbolicAtInf_neg`: for
  `1 < n` and a hyperbolic equilibrium at infinity `e` with `radialEigenvalue f n e < 0`,
  constructs a compactified stable-manifold trajectory `(z, y)` on `Ici 0` in the upper hemisphere
  converging exponentially to `(e, 0)` and lifting to a directional finite-time blow-up.
* `Papers.arxiv_2607_14269.systemHasBlowup_of_isHyperbolicAtInf_neg`: `SystemHasBlowup f` under
  the same hypotheses.
* `Papers.arxiv_2607_14269.systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_neg`,
  `Papers.arxiv_2607_14269.systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_nonneg`:
  positive-orthant blow-up when `e ∈ PositiveOrthant d` (or `0 ≤ e i` outside `posDiscriminant`).
* `Papers.arxiv_2607_14269.prop_decomp`,
  `Papers.arxiv_2607_14269.prop_decomp_positive_orthant`: full Proposition `prop:decomp`
  combining the `n = 1`, `1 < n` (`μ_⊥ < 0`), and `d ≤ 2` (`0 ≤ μ_⊥`) regimes.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Proposition `prop:decomp` (`lines 272–275`), positive-orthant
  counterpart (`line 287`), and Supplementary Material Section `subsec:decompproof`
  (`lines 849–898`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2607_14269

/-! ### 1. Block Linearization of `compactifiedField` and Real-Pair Hyperbolicity -/

section LinearizationAndHyperbolicity

private lemma compactifiedField_at_eq_zero {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} (he : IsEquilibriumAtInf f n e) :
    compactifiedField f n (e, (0 : ℝ)) = 0 := by
  ext1
  · rw [compactifiedField_fst, tangentialField_zero_right,
      ((isEquilibriumAtInf_iff f n e).mp he).2]
    rfl
  · simp [compactifiedField_snd]

private lemma fderiv_compactifiedField_inl {d n : ℕ} (f : PolyField d)
    (e u : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (compactifiedField f n) (e, (0 : ℝ)) (u, (0 : ℝ))).1 =
      fderiv ℝ (infTangentialField f n) e u := by
  have hV_fd : HasFDerivAt (compactifiedField f n)
      (fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))) (e, (0 : ℝ)) :=
    ((contDiff_compactifiedField f n (k := 1)).differentiable one_ne_zero _).hasFDerivAt
  have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, (0 : ℝ)))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) e :=
    (hasFDerivAt_id e).prodMk (hasFDerivAt_const (0 : ℝ) e)
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
      (compactifiedField f n (z, (0 : ℝ))).1)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
        ((fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ))) e :=
    hasFDerivAt_fst.comp e (hV_fd.comp e hinl)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (compactifiedField f n (z, (0 : ℝ))).1) =
      infTangentialField f n := by
    ext z; simp [compactifiedField_fst, tangentialField_zero_right]
  rw [hfun] at hcomp
  have hinf_fd : HasFDerivAt (infTangentialField f n)
      (fderiv ℝ (infTangentialField f n) e) e :=
    ((contDiff_infTangentialField f n (k := 1)).differentiable one_ne_zero e).hasFDerivAt
  exact congr_arg (fun L ↦ L u) (hcomp.unique hinf_fd)

private lemma fderiv_compactifiedField_snd {d n : ℕ} (f : PolyField d)
    (e : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d) × ℝ) :
    (fderiv ℝ (compactifiedField f n) (e, (0 : ℝ)) v).2 = radialEigenvalue f n e * v.2 := by
  let V := compactifiedField f n
  let pStar : EuclideanSpace ℝ (Fin d) × ℝ := (e, (0 : ℝ))
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ -⟪p.1, rescaledField f n p⟫
  have hV_fd : HasFDerivAt V (fderiv ℝ V pStar) pStar :=
    ((contDiff_compactifiedField f n (k := 1)).differentiable one_ne_zero pStar).hasFDerivAt
  have hV2 : HasFDerivAt (fun p ↦ (V p).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp (fderiv ℝ V pStar))
      pStar :=
    hasFDerivAt_snd.comp pStar hV_fd
  have hH_fd : HasFDerivAt H (fderiv ℝ H pStar) pStar :=
    (((contDiff_fst.inner ℝ (contDiff_rescaledField f n) :
      ContDiff ℝ 1 _).neg).differentiable one_ne_zero pStar).hasFDerivAt
  have hmul := (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)
    (p := pStar)).mul hH_fd
  have hfun : (Prod.snd * H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) = fun p ↦ (V p).2 := by
    ext p; simp only [V, H, compactifiedField_snd, Pi.mul_apply]; ring
  rw [hfun] at hmul
  have hHp : H pStar = radialEigenvalue f n e := by
    simp [H, pStar, rescaledField_zero_right, radialEigenvalue_apply]
  have hp0 : pStar.2 = 0 := rfl
  have hv := congr_arg (fun L ↦ L v) (hV2.unique hmul)
  simpa [hp0, hHp, smul_eq_mul] using hv

private lemma fderiv_compactifiedField_rad_eigenvector {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} (he : IsEquilibriumAtInf f n e) :
    fderiv ℝ (compactifiedField f n) (e, (0 : ℝ)) (e, (0 : ℝ)) =
      (2 * radialEigenvalue f n e) • (e, (0 : ℝ)) := by
  ext1
  · rw [fderiv_compactifiedField_inl, fderiv_infTangentialField_self he]; rfl
  · rw [fderiv_compactifiedField_snd]; simp

private lemma aeval_charpoly_eq_zero_of_pair_rot {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [FiniteDimensional ℝ E₀] (J : E₀ →ₗ[ℝ] E₀)
    (hroots : ∀ z₀ : ℂ, Polynomial.aeval z₀ J.charpoly = 0 → z₀.re ≠ 0)
    {ω : ℝ} {v w : E₀} (hv : J v = -ω • w) (hw : J w = ω • v) : v = 0 := by
  by_contra hv0
  let p : Polynomial ℝ := J.charpoly
  let q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (ω ^ 2)
  let g : Polynomial ℝ := EuclideanDomain.gcd p q
  have hq_apply : Polynomial.aeval J q v = 0 := by
    have hJJ : J (J v) = -(ω ^ 2) • v := by
      rw [hv, map_smul, hw, smul_smul]; congr 1; ring
    dsimp [q]
    rw [map_add, LinearMap.add_apply, map_pow, Polynomial.aeval_X, pow_two, mul_apply_eq_comp,
      Polynomial.aeval_C, Module.algebraMap_end_apply, hJJ, neg_smul, neg_add_cancel]
  have hg_apply : Polynomial.aeval J g v = 0 := by
    have hg_eq : g = EuclideanDomain.gcdA p q * p + EuclideanDomain.gcdB p q * q := by
      dsimp [g]; rw [EuclideanDomain.gcd_eq_gcd_ab p q, mul_comm p, mul_comm q]
    rw [hg_eq, map_add, map_mul, map_mul, LinearMap.aeval_self_charpoly, mul_zero, zero_add]
    change (Polynomial.aeval J (EuclideanDomain.gcdB p q) * Polynomial.aeval J q) v = 0
    rw [mul_apply_eq_comp, hq_apply, map_zero]
  have hg_nunit : ¬ IsUnit g := by
    rintro ⟨u, hu⟩
    have h1 : (u⁻¹ : (Polynomial ℝ)ˣ) * g = 1 := by rw [← hu]; exact u.inv_mul
    have hv1 := congr_arg (fun r : Polynomial ℝ ↦ Polynomial.aeval J r v) h1
    rw [map_mul, map_one, mul_apply_eq_comp, hg_apply, map_zero, one_apply_eq_self] at hv1
    exact hv0 hv1.symm
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun r : Polynomial ℝ ↦ r.eval 1) h0
    simp [q] at h1
    nlinarith [sq_nonneg ω]
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero hq_ne hg_dvd_q
  have hg_deg : g.degree ≠ 0 := mt Polynomial.isUnit_iff_degree_eq_zero.mpr hg_nunit
  let gC : Polynomial ℂ := g.map (algebraMap ℝ ℂ)
  have hgC_deg : gC.degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root gC hgC_deg
  have hz₀_g : Polynomial.aeval z₀ g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℂ z₀ g]; simpa [gC, Polynomial.IsRoot] using hz₀
  have hz₀_p : Polynomial.aeval z₀ p = 0 := by
    rcases hg_dvd_p with ⟨c, hc⟩; rw [hc, map_mul, hz₀_g, zero_mul]
  have hz₀_q : Polynomial.aeval z₀ q = 0 := by
    rcases hg_dvd_q with ⟨c, hc⟩; rw [hc, map_mul, hz₀_g, zero_mul]
  have hsq : z₀ ^ 2 + (ω : ℂ) ^ 2 = 0 := by simpa [q] using hz₀_q
  have hre_eq : z₀.re ^ 2 - z₀.im ^ 2 + ω ^ 2 = 0 := by
    have h1 := congr_arg Complex.re hsq
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] at h1
    linarith
  have him_eq : 2 * z₀.re * z₀.im = 0 := by
    have h1 := congr_arg Complex.im hsq
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, Complex.zero_im] at h1
    linarith
  have hre0 : z₀.re = 0 := by
    rcases mul_eq_zero.mp him_eq with h2re | him
    · exact (mul_eq_zero.mp h2re).resolve_left two_ne_zero
    · have hsq0 : z₀.re ^ 2 + ω ^ 2 = 0 := by nlinarith
      nlinarith [sq_nonneg z₀.re, sq_nonneg ω]
  exact hroots z₀ hz₀_p hre0

private lemma fderiv_compactifiedField_real_pair_hyp {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} (hhyp : IsHyperbolicAtInf f n e)
    (hμ : radialEigenvalue f n e < 0) :
    ∀ (ω : ℝ) (v w : EuclideanSpace ℝ (Fin d) × ℝ),
      fderiv ℝ (compactifiedField f n) (e, (0 : ℝ)) v = -ω • w →
      fderiv ℝ (compactifiedField f n) (e, (0 : ℝ)) w = ω • v → v = 0 ∧ w = 0 := by
  intro ω v w hv hw
  set A := fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))
  set μ := radialEigenvalue f n e
  have hv2 : μ * v.2 = -ω * w.2 := by
    simpa [A, μ, fderiv_compactifiedField_snd] using congr_arg Prod.snd hv
  have hw2 : μ * w.2 = ω * v.2 := by
    simpa [A, μ, fderiv_compactifiedField_snd] using congr_arg Prod.snd hw
  have hμω : 0 < μ ^ 2 + ω ^ 2 := by nlinarith [sq_pos_of_neg hμ, sq_nonneg ω]
  have hv2_zero : v.2 = 0 := by
    have h0 : (μ ^ 2 + ω ^ 2) * v.2 = 0 := calc
      (μ ^ 2 + ω ^ 2) * v.2 = μ * (μ * v.2) + ω * (ω * v.2) := by ring
      _ = μ * (-ω * w.2) + ω * (μ * w.2) := by rw [hv2, hw2]
      _ = 0 := by ring
    exact (mul_eq_zero.mp h0).resolve_left hμω.ne'
  have hw2_zero : w.2 = 0 := by
    have h0 : (μ ^ 2 + ω ^ 2) * w.2 = 0 := calc
      (μ ^ 2 + ω ^ 2) * w.2 = μ * (μ * w.2) + ω * (ω * w.2) := by ring
      _ = μ * (ω * v.2) - ω * (-ω * w.2) := by rw [hw2]; ring
      _ = μ * (ω * v.2) - ω * (μ * v.2) := by rw [hv2]
      _ = 0 := by ring
    exact (mul_eq_zero.mp h0).resolve_left hμω.ne'
  have hv_fst : v = (v.1, (0 : ℝ)) := Prod.ext rfl hv2_zero
  have hw_fst : w = (w.1, (0 : ℝ)) := Prod.ext rfl hw2_zero
  let J : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (fderiv ℝ (infTangentialField f n) e :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hJv : J v.1 = -ω • w.1 := by
    have h1 : (A (v.1, (0 : ℝ))).1 = fderiv ℝ (infTangentialField f n) e v.1 :=
      fderiv_compactifiedField_inl f e v.1
    rw [← hv_fst] at h1
    simpa [J, h1] using congr_arg Prod.fst hv
  have hJw : J w.1 = ω • v.1 := by
    have h1 : (A (w.1, (0 : ℝ))).1 = fderiv ℝ (infTangentialField f n) e w.1 :=
      fderiv_compactifiedField_inl f e w.1
    rw [← hw_fst] at h1
    simpa [J, h1] using congr_arg Prod.fst hw
  have hroots := ((isHyperbolicAtInf_iff f n e).mp hhyp).2
  have hv1_zero : v.1 = 0 := aeval_charpoly_eq_zero_of_pair_rot J hroots hJv hJw
  have hw1_zero : w.1 = 0 := by
    refine aeval_charpoly_eq_zero_of_pair_rot J hroots (ω := -ω) (w := v.1) ?_ ?_
    · simpa [neg_neg] using hJw
    · simpa [neg_smul] using hJv
  exact ⟨Prod.ext hv1_zero hv2_zero, Prod.ext hw1_zero hw2_zero⟩

end LinearizationAndHyperbolicity

/-! ### 2. Exponential Dichotomy Projections and Stable-Manifold Slice -/

section ProjectionAndSlice

private lemma exp_smul_fderiv_compactified_snd {d n : ℕ} (f : PolyField d)
    (e : EuclideanSpace ℝ (Fin d)) (t : ℝ) (w : EuclideanSpace ℝ (Fin d) × ℝ) :
    (NormedSpace.exp (t • fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))) w).2 =
      Real.exp (t * radialEigenvalue f n e) * w.2 := by
  set A := fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))
  set μ := radialEigenvalue f n e
  let φ : ℝ → ℝ := fun u ↦ (NormedSpace.exp (u • A) w).2 * Real.exp (-u * μ)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ 0 u := fun u ↦ by
    have happ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) w)
        ((A * NormedSpace.exp (u • A)) w) u :=
      ((hasDerivAt_exp_smul_const' A u).clm_apply (hasDerivAt_const u w)).congr_deriv (by simp)
    have hsnd : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) w).2)
        (μ * (NormedSpace.exp (u • A) w).2) u :=
      (hasFDerivAt_snd.comp_hasDerivAt u happ).congr_deriv (fderiv_compactifiedField_snd f e _)
    have hre : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * μ)) (Real.exp (-u * μ) * (-μ)) u :=
      (((hasDerivAt_neg u).mul_const μ).exp).congr_deriv (by ring)
    exact (hsnd.mul hre).congr_deriv (by ring)
  have hφ_const : φ t = φ 0 := is_const_of_deriv_eq_zero
    (fun u ↦ (hφ_deriv u).differentiableAt) (fun u ↦ (hφ_deriv u).deriv) t 0
  have hφ0 : φ 0 = w.2 := by simp [φ, zero_smul, NormedSpace.exp_zero]
  rw [hφ0] at hφ_const
  calc
    (NormedSpace.exp (t • A) w).2
        = φ t * Real.exp (t * μ) := by
          dsimp [φ]
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (t * μ) * w.2 := by rw [hφ_const, mul_comm]

private lemma stable_proj_snd_eq_one {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} (hμ : radialEigenvalue f n e < 0)
    {P : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ)}
    {K α : ℝ≥0} (hα : 0 < α)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v,
      ‖NormedSpace.exp (t • fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))) (v - P v)‖ ≤
        K * Real.exp (α * t) * ‖v‖) :
    (P ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).2 = 1 := by
  let v₀ : EuclideanSpace ℝ (Fin d) × ℝ := (0, 1)
  have hbd : ∀ t ≤ (0 : ℝ), |1 - (P v₀).2| ≤ (K : ℝ) * Real.exp (α * t) * ‖v₀‖ := fun t ht ↦ by
    have hexp_ge : 1 ≤ Real.exp (t * radialEigenvalue f n e) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos ht hμ.le)
    have hsnd : |(NormedSpace.exp (t • fderiv ℝ (compactifiedField f n) (e, (0 : ℝ)))
        (v₀ - P v₀)).2| = Real.exp (t * radialEigenvalue f n e) * |1 - (P v₀).2| := by
      rw [exp_smul_fderiv_compactified_snd, abs_mul, abs_of_pos (Real.exp_pos _)]; rfl
    have hnorm := norm_snd_le
      (NormedSpace.exp (t • fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))) (v₀ - P v₀))
    rw [Real.norm_eq_abs, hsnd] at hnorm
    exact (le_mul_of_one_le_left (abs_nonneg _) hexp_ge).trans (hnorm.trans (hu t ht v₀))
  have htend : Tendsto (fun t : ℝ ↦ (K : ℝ) * Real.exp (α * t) * ‖v₀‖) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (NNReal.coe_pos.mpr hα))
    simpa only [mul_zero, zero_mul] using (h1.const_mul (K : ℝ)).mul_const ‖v₀‖
  have hle : |1 - (P v₀).2| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend ((eventually_le_atBot (0 : ℝ)).mono hbd)
  linarith [abs_nonpos_iff.mp hle]

private lemma stable_proj_rad_eq_self {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} (he : IsEquilibriumAtInf f n e)
    (hμ : radialEigenvalue f n e < 0)
    {P : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hAP : Commute (fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))) P)
    {K α : ℝ≥0} (hα : 0 < α)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v,
      ‖NormedSpace.exp (t • fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))) (v - P v)‖ ≤
        K * Real.exp (α * t) * ‖v‖) :
    P (e, (0 : ℝ)) = (e, (0 : ℝ)) := by
  set A := fderiv ℝ (compactifiedField f n) (e, (0 : ℝ))
  set μ := radialEigenvalue f n e
  let u₀ : EuclideanSpace ℝ (Fin d) × ℝ := (e, 0)
  have hAu₀ : A u₀ = (2 * μ) • u₀ := fderiv_compactifiedField_rad_eigenvector he
  have hbd : ∀ t ≤ (0 : ℝ), ‖u₀ - P u₀‖ ≤ (K : ℝ) * Real.exp (α * t) * ‖u₀‖ := fun t ht ↦ by
    have hcomm : Commute (NormedSpace.exp (t • A)) P := (hAP.smul_left t).exp_left
    have hP_comm : ∀ v, NormedSpace.exp (t • A) (P v) = P (NormedSpace.exp (t • A) v) := fun v ↦ by
      have h := congr_arg (fun L : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] _ ↦ L v) hcomm.eq
      simpa [ContinuousLinearMap.mul_def] using h
    have heig : (t • A) u₀ = (t * (2 * μ)) • u₀ := by rw [smul_apply, hAu₀, smul_smul]
    have hexp_u₀ : NormedSpace.exp (t • A) u₀ = Real.exp (t * (2 * μ)) • u₀ := by
      rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) heig, ← Real.exp_eq_exp_ℝ]
    have hexp_diff : NormedSpace.exp (t • A) (u₀ - P u₀) =
        Real.exp (t * (2 * μ)) • (u₀ - P u₀) := by
      rw [map_sub, hP_comm, hexp_u₀, map_smul, smul_sub]
    have hexp_ge : 1 ≤ Real.exp (t * (2 * μ)) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos ht (by linarith))
    have hnorm : ‖NormedSpace.exp (t • A) (u₀ - P u₀)‖ =
        Real.exp (t * (2 * μ)) * ‖u₀ - P u₀‖ := by
      rw [hexp_diff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (le_mul_of_one_le_left (norm_nonneg _) hexp_ge).trans (hnorm ▸ hu t ht u₀)
  have htend : Tendsto (fun t : ℝ ↦ (K : ℝ) * Real.exp (α * t) * ‖u₀‖) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (NNReal.coe_pos.mpr hα))
    simpa only [mul_zero, zero_mul] using (h1.const_mul (K : ℝ)).mul_const ‖u₀‖
  have hle : ‖u₀ - P u₀‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend ((eventually_le_atBot (0 : ℝ)).mono hbd)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

private lemma exists_stable_manifold_sphere_initial {d : ℕ}
    {e : EuclideanSpace ℝ (Fin d)} (he_norm : ‖e‖ = 1)
    {P : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP_rad : (P ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).2 = 1)
    (hP_e : P (e, (0 : ℝ)) = (e, (0 : ℝ)))
    {ρ : ℝ} (hρ : 0 < ρ) {g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ}
    (hg0 : g 0 = 0) (hg' : HasFDerivAt g (0 : _ →L[ℝ] _) 0) (hg_cont : Continuous g) :
    ∃ w₀ ∈ Set.range P ∩ closedBall 0 ρ,
      let q₀ := w₀ + g w₀
      ‖e + q₀.1‖ ^ 2 + q₀.2 ^ 2 = 1 ∧ 0 < q₀.2 := by
  let p_rad : EuclideanSpace ℝ (Fin d) × ℝ := P (0, 1)
  let u₀ : EuclideanSpace ℝ (Fin d) × ℝ := (e, 0)
  let M : ℝ := ‖p_rad‖ + (|⟪e, p_rad.1⟫| + 1) * ‖u₀‖ + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ ‖p_rad‖ + (|⟪e, p_rad.1⟫| + 1) * ‖u₀‖ := by positivity
    dsimp [M]; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let η : ℝ := 1 / (10 * M)
  have hη : 0 < η := by positivity
  obtain ⟨r_g, hr_g, hr_ball⟩ := Metric.mem_nhds_iff.mp (hg'.isLittleO.bound hη)
  let δ : ℝ := min (ρ / M) (min (r_g / (2 * M)) (1 / (80 * M ^ 2)))
  have hδ_pos : 0 < δ := by positivity
  let w : ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun t ↦ δ • p_rad + (-δ * ⟪e, p_rad.1⟫ + t * δ) • u₀
  have hw_mem : ∀ t : ℝ, w t ∈ Set.range P := fun t ↦ by
    refine ⟨δ • (0, 1) + (-δ * ⟪e, p_rad.1⟫ + t * δ) • (e, 0), ?_⟩
    simp only [map_add, map_smul, hP_e]; rfl
  have hw_norm : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), ‖w t‖ ≤ M * δ := fun t ht ↦ by
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc1 : |-δ * ⟪e, p_rad.1⟫ + t * δ| ≤ (|⟪e, p_rad.1⟫| + 1) * δ := by
      have h1 := abs_add_le (-δ * ⟪e, p_rad.1⟫) (t * δ)
      rw [abs_mul, abs_neg, abs_of_pos hδ_pos, abs_mul, abs_of_pos hδ_pos] at h1
      nlinarith [hδ_pos]
    have h2 := norm_add_le (δ • p_rad) ((-δ * ⟪e, p_rad.1⟫ + t * δ) • u₀)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ_pos.le, Real.norm_eq_abs] at h2
    have h3 : |-δ * ⟪e, p_rad.1⟫ + t * δ| * ‖u₀‖ ≤ (|⟪e, p_rad.1⟫| + 1) * δ * ‖u₀‖ :=
      mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    dsimp [w, M] at h2 ⊢; nlinarith [hδ_pos]
  have hw_rho : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), w t ∈ closedBall 0 ρ := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : M * δ ≤ M * (ρ / M) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
    rw [mul_div_cancel₀ _ hM_pos.ne'] at h1
    exact (hw_norm t ht).trans h1
  have hg_bd : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), ‖g (w t)‖ ≤ δ / 10 := fun t ht ↦ by
    have h1 : M * δ ≤ M * (r_g / (2 * M)) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM_pos.le
    have h2 : M * (r_g / (2 * M)) = r_g / 2 := by field_simp [hM_pos.ne']
    have hwt : ‖w t‖ < r_g := by linarith [hw_norm t ht]
    have hb := hr_ball ((mem_ball_zero_iff (a := w t)).mpr hwt)
    simp only [hg0, sub_zero, zero_apply] at hb
    calc
      ‖g (w t)‖ ≤ η * ‖w t‖ := hb
      _ ≤ η * (M * δ) := mul_le_mul_of_nonneg_left (hw_norm t ht) hη.le
      _ = δ / 10 := by dsimp [η]; field_simp [hM_pos.ne']
  have hw_snd : ∀ t : ℝ, (w t).2 = δ := fun t ↦ by simp [w, u₀, hP_rad, p_rad]
  have hw_inner : ∀ t : ℝ, ⟪e, (w t).1⟫ = t * δ := fun t ↦ by
    simp [w, u₀, inner_add_right, inner_smul_right, he_norm]
  let Φ : ℝ → ℝ := fun t ↦ ‖e + (w t + g (w t)).1‖ ^ 2 + (w t + g (w t)).2 ^ 2 - 1
  have hΦ_eq : ∀ t : ℝ,
      Φ t = 2 * t * δ + 2 * ⟪e, (g (w t)).1⟫ +
        ‖(w t + g (w t)).1‖ ^ 2 + (w t + g (w t)).2 ^ 2 := fun t ↦ by
    have hadd : (w t + g (w t)).1 = (w t).1 + (g (w t)).1 := rfl
    have hsq : ‖e + (w t + g (w t)).1‖ ^ 2 =
        1 + 2 * t * δ + 2 * ⟪e, (g (w t)).1⟫ + ‖(w t + g (w t)).1‖ ^ 2 := by
      rw [norm_add_sq_real, he_norm, one_pow, hadd, inner_add_right, hw_inner, ← hadd]; ring
    change ‖e + (w t + g (w t)).1‖ ^ 2 + (w t + g (w t)).2 ^ 2 - 1 = _
    rw [hsq]; ring
  have hΦ_err : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ),
      |2 * ⟪e, (g (w t)).1⟫| ≤ δ / 5 ∧
        ‖(w t + g (w t)).1‖ ^ 2 + (w t + g (w t)).2 ^ 2 ≤ δ / 10 := fun t ht ↦ by
    have hgn := hg_bd t ht
    have hg1 : ‖(g (w t)).1‖ ≤ δ / 10 := (norm_fst_le _).trans hgn
    have hg2 : |(g (w t)).2| ≤ δ / 10 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans hgn
    refine ⟨?_, ?_⟩
    · have hcs := abs_real_inner_le_norm e (g (w t)).1
      rw [he_norm, one_mul] at hcs
      rw [abs_mul, abs_of_pos two_pos]; linarith
    · have hz_bd : ‖(w t + g (w t)).1‖ ≤ 2 * M * δ := by
        have h1 : ‖(w t + g (w t)).1‖ ≤ M * δ + δ / 10 :=
          (norm_add_le (w t).1 (g (w t)).1).trans
            (add_le_add ((norm_fst_le _).trans (hw_norm t ht)) hg1)
        nlinarith [hM, hδ_pos]
      have hy_bd : |(w t + g (w t)).2| ≤ 2 * M * δ := by
        have h1 : |(w t + g (w t)).2| ≤ |δ| + |(g (w t)).2| := by
          rw [Prod.snd_add, hw_snd]; exact abs_add_le _ _
        rw [abs_of_pos hδ_pos] at h1; nlinarith [hM, hδ_pos]
      have hsq1 : ‖(w t + g (w t)).1‖ ^ 2 ≤ 4 * M ^ 2 * δ ^ 2 := by
        nlinarith [norm_nonneg (w t + g (w t)).1]
      have hsq2 : (w t + g (w t)).2 ^ 2 ≤ 4 * M ^ 2 * δ ^ 2 := by
        rw [← sq_abs ((w t + g (w t)).2)]; nlinarith [abs_nonneg (w t + g (w t)).2]
      have h1 : δ ≤ 1 / (80 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : 80 * M ^ 2 * δ ≤ 1 := by
        calc
          80 * M ^ 2 * δ ≤ 80 * M ^ 2 * (1 / (80 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := by field_simp [hM_pos.ne']
      nlinarith [hδ_pos]
  have hΦ_neg : Φ (-1 / 4) < 0 := by
    obtain ⟨hlin, _⟩ := hΦ_err (-1 / 4) ⟨le_rfl, by norm_num⟩
    rw [hΦ_eq]; linarith [(abs_le.mp hlin).2]
  have hΦ_pos : 0 < Φ (1 / 4) := by
    obtain ⟨hlin, _⟩ := hΦ_err (1 / 4) ⟨by norm_num, le_rfl⟩
    rw [hΦ_eq]
    linarith [(abs_le.mp hlin).1, sq_nonneg ‖(w (1 / 4) + g (w (1 / 4))).1‖,
      sq_nonneg (w (1 / 4) + g (w (1 / 4))).2]
  have hw_cont : Continuous w :=
    continuous_const.add ((continuous_const.add (continuous_id.mul continuous_const)).smul
      continuous_const)
  have hΦ_cont : ContinuousOn Φ (Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)) := by
    refine Continuous.continuousOn ?_
    have hsum : Continuous (fun t ↦ w t + g (w t)) := hw_cont.add (hg_cont.comp hw_cont)
    exact ((continuous_const.add (continuous_fst.comp hsum)).norm.pow 2).add
      ((continuous_snd.comp hsum).pow 2) |>.sub continuous_const
  obtain ⟨tStar, htStar, hΦ0⟩ := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
    hΦ_cont ⟨hΦ_neg.le, hΦ_pos.le⟩
  refine ⟨w tStar, ⟨hw_mem tStar, hw_rho tStar htStar⟩, ?_, ?_⟩
  · exact sub_eq_zero.mp hΦ0
  · have hg2 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans (hg_bd tStar htStar)
    rw [Prod.snd_add, hw_snd]; linarith [(abs_le.mp hg2).1]

end ProjectionAndSlice

/-! ### 3. Sphere Invariance, Positivity, and Exponential Decay on `[0, ∞)` -/

section OrbitProperties

private lemma compactified_orbit_sphere_and_pos {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} {r : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin d) × ℝ}
    (hq_curve : IsIntegralCurveOn q (fun _ w ↦ compactifiedField f n ((e, (0 : ℝ)) + w))
      (Ici 0))
    (hq_maps : MapsTo q (Ici 0) (closedBall 0 r))
    (h0_sph : ‖e + (q 0).1‖ ^ 2 + (q 0).2 ^ 2 = 1) (h0_pos : 0 < (q 0).2) :
    let z : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ e + (q τ).1
    let y : ℝ → ℝ := fun τ ↦ (q τ).2
    (∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
      (compactifiedField f n (z τ, y τ)) (Ici 0) τ) ∧
    (∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) ∧
    (∀ τ ≥ 0, 0 < y τ) := by
  intro z y
  have hp_eq : (fun s ↦ (z s, y s)) = fun s ↦ (e, (0 : ℝ)) + q s := by
    ext s <;> simp [z, y]
  have hp_deriv : ∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
      (compactifiedField f n (z τ, y τ)) (Ici 0) τ := fun τ hτ ↦ by
    have h1 := (hasDerivWithinAt_const τ (Ici 0) (e, (0 : ℝ))).add (hq_curve τ hτ)
    rw [zero_add] at h1
    change HasDerivWithinAt (fun s ↦ (z s, y s))
      (compactifiedField f n ((fun s ↦ (z s, y s)) τ)) (Ici 0) τ
    rwa [hp_eq]
  have hz_deriv : ∀ τ > 0, HasDerivAt z (tangentialField f n (z τ, y τ)) τ := fun τ hτ ↦ by
    have h1 := (hp_deriv τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)
    simpa [Function.comp_def, compactifiedField_fst] using hasFDerivAt_fst.comp_hasDerivAt τ h1
  have hy_deriv : ∀ τ > 0, HasDerivAt y (-y τ * ⟪z τ, rescaledField f n (z τ, y τ)⟫) τ :=
    fun τ hτ ↦ by
    have h1 := (hp_deriv τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)
    simpa [Function.comp_def, compactifiedField_snd] using hasFDerivAt_snd.comp_hasDerivAt τ h1
  have hz_cont : ContinuousOn z (Ici 0) := fun τ hτ ↦ by
    have h1 := hasFDerivAt_fst.comp_hasDerivWithinAt τ (hp_deriv τ hτ)
    dsimp only [Function.comp_def] at h1; exact h1.continuousWithinAt
  have hy_cont : ContinuousOn y (Ici 0) := fun τ hτ ↦ by
    have h1 := hasFDerivAt_snd.comp_hasDerivWithinAt τ (hp_deriv τ hτ)
    dsimp only [Function.comp_def] at h1; exact h1.continuousWithinAt
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := closedBall (e, (0 : ℝ)) r
  have hbound_cont : ContinuousOn (fun w : EuclideanSpace ℝ (Fin d) × ℝ ↦
      4 * |⟪w.1, rescaledField f n w⟫|) K :=
    (continuous_const.mul (continuous_fst.inner
      (contDiff_rescaledField f n (k := 0)).continuous).abs).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (e, (0 : ℝ)) r).exists_bound_of_continuousOn
    hbound_cont
  have hsph : ∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1 := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact h0_sph
    let E : ℝ → ℝ := fun τ ↦ (‖z τ‖ ^ 2 + y τ ^ 2 - 1) ^ 2
    have hE_cont : ContinuousOn E (Icc 0 b) :=
      (((hz_cont.mono Icc_subset_Ici_self).norm.pow 2).add
        ((hy_cont.mono Icc_subset_Ici_self).pow 2) |>.sub continuousOn_const).pow 2
    have hE_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt E
        (-4 * ⟪z t, rescaledField f n (z t, y t)⟫ * E t) t := by
      intro t ht
      have hzt : HasDerivAt (fun s ↦ ‖z s‖ ^ 2)
          (2 * ⟪z t, tangentialField f n (z t, y t)⟫) t :=
        ((hasStrictFDerivAt_norm_sq (z t)).hasFDerivAt.comp_hasDerivAt t
          (hz_deriv t ht.1)).congr_deriv (by simp [two_smul, two_mul])
      have hyt : HasDerivAt (fun s ↦ y s ^ 2)
          (2 * y t * (-y t * ⟪z t, rescaledField f n (z t, y t)⟫)) t :=
        ((hy_deriv t ht.1).pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      have hinner_diff : HasDerivAt (fun s ↦ ‖z s‖ ^ 2 + y s ^ 2 - 1)
          (-2 * ⟪z t, rescaledField f n (z t, y t)⟫ * (‖z t‖ ^ 2 + y t ^ 2 - 1)) t := by
        refine ((hzt.add hyt).sub_const 1).congr_deriv ?_
        have htang : ⟪z t, tangentialField f n (z t, y t)⟫ =
            ⟪z t, rescaledField f n (z t, y t)⟫ * (1 - ‖z t‖ ^ 2) := by
          rw [tangentialField_apply, ODE.sphereProject_apply, inner_sub_right, inner_smul_right,
            real_inner_self_eq_norm_sq]
          ring
        rw [htang]; ring
      exact (hinner_diff.pow 2).congr_deriv (by simp only [Nat.cast_ofNat, E]; ring)
    have hE_le : ∀ t ∈ Ioo 0 b, deriv E t ≤ C * E t := by
      intro t ht
      rw [(hE_deriv t ht).deriv]
      have hpt : (z t, y t) ∈ K := by
        have hqt := hq_maps ht.1.le
        rw [mem_closedBall_zero_iff] at hqt
        have hsub : (z t, y t) - (e, (0 : ℝ)) = q t := by ext <;> simp [z, y]
        dsimp [K]; rwa [mem_closedBall, dist_eq_norm, hsub]
      have hbd := hC (z t, y t) hpt
      rw [Real.norm_of_nonneg (by positivity)] at hbd
      have h1 : -4 * ⟪z t, rescaledField f n (z t, y t)⟫ ≤ C := by
        calc
          -4 * ⟪z t, rescaledField f n (z t, y t)⟫ ≤
              |-4 * ⟪z t, rescaledField f n (z t, y t)⟫| := le_abs_self _
          _ = 4 * |⟪z t, rescaledField f n (z t, y t)⟫| := by
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
          _ ≤ C := hbd
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hE_eq := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun t ht ↦ (hE_deriv t ht).differentiableAt) (by simp [E, z, y, h0_sph])
      (fun t _ ↦ sq_nonneg _) hE_le
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hE_eq (right_mem_Icc.mpr hb_pos.le)))
  have hy_pos : ∀ τ ≥ 0, 0 < y τ := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · exact h0_pos
    let Q : ℝ → ℝ := fun t ↦ ⟪z t, rescaledField f n (z t, y t)⟫
    have hQ_cont : ContinuousOn Q (Icc 0 τ) :=
      (continuous_fst.inner (contDiff_rescaledField f n (k := 0)).continuous).comp_continuousOn
        ((hz_cont.mono Icc_subset_Ici_self).prodMk (hy_cont.mono Icc_subset_Ici_self))
    have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hτ_pos.le
      (hy_cont.mono Icc_subset_Ici_self) (hQ_cont.mono Ioo_subset_Icc_self)
      (hQ_cont.intervalIntegrable_of_Icc hτ_pos.le) (fun t ht ↦ hy_deriv t ht.1)
      (fun t _ ↦ by dsimp [Q]; linarith)
    exact lt_of_lt_of_le (mul_pos h0_pos (Real.exp_pos _)) hcmp
  exact ⟨hp_deriv, hsph, hy_pos⟩

private lemma compactified_orbit_exp_decay {d n : ℕ} {f : PolyField d}
    {e : EuclideanSpace ℝ (Fin d)} (hμ : radialEigenvalue f n e < 0)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {y : ℝ → ℝ}
    (hsol : ∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
      (compactifiedField f n (z τ, y τ)) (Ici 0) τ)
    (hy_pos : ∀ τ ≥ 0, 0 < y τ)
    (hz_lim : Tendsto z atTop (𝓝 e)) (hy_lim : Tendsto y atTop (𝓝 0)) :
    ∃ C > 0, ∃ α > 0, ∀ τ ≥ 0, y τ ≤ C * Real.exp (-α * τ) := by
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ -⟪p.1, rescaledField f n p⟫
  have hH_cont : Continuous H :=
    (continuous_fst.inner (contDiff_rescaledField f n (k := 0)).continuous).neg
  have hH_lim : Tendsto (fun τ ↦ H (z τ, y τ)) atTop (𝓝 (radialEigenvalue f n e)) := by
    have h1 := (hH_cont.tendsto (e, (0 : ℝ))).comp (hz_lim.prodMk_nhds hy_lim)
    simpa only [H, Function.comp_def, rescaledField_zero_right, radialEigenvalue_apply] using h1
  let α : ℝ := -(radialEigenvalue f n e) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hμ_lt : radialEigenvalue f n e < -α := by dsimp [α]; linarith
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp (hH_lim.eventually (ge_mem_nhds hμ_lt))
  let τ₀ : ℝ := max T 0
  have hτ₀_nn : 0 ≤ τ₀ := le_max_right _ _
  have hy_cont : ContinuousOn y (Ici 0) := fun τ hτ ↦ by
    have h1 := hasFDerivAt_snd.comp_hasDerivWithinAt τ (hsol τ hτ)
    dsimp only [Function.comp_def] at h1; exact h1.continuousWithinAt
  have hy_deriv : ∀ τ > 0, HasDerivAt y (y τ * H (z τ, y τ)) τ := fun τ hτ ↦ by
    have h1 := (hsol τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)
    have h2 := hasFDerivAt_snd.comp_hasDerivAt τ h1
    dsimp only [Function.comp_def] at h2
    refine h2.congr_deriv ?_
    change (compactifiedField f n (z τ, y τ)).2 = y τ * H (z τ, y τ)
    rw [compactifiedField_snd]; dsimp [H]; ring
  have htail : ∀ τ ≥ τ₀, y τ ≤ (y τ₀ * Real.exp (α * τ₀)) * Real.exp (-α * τ) := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hτ_lt
    · rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    have hIcc : Icc τ₀ τ ⊆ Ici 0 := fun s hs ↦ hτ₀_nn.trans hs.1
    have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul hτ_lt.le
      (hy_cont.mono hIcc) continuousOn_const intervalIntegrable_const
      (fun s hs ↦ hy_deriv s (hτ₀_nn.trans_lt hs.1))
      (fun s hs ↦ (mul_le_mul_of_nonneg_left
        (hT s ((le_max_left T 0).trans hs.1.le))
        (hy_pos s (hτ₀_nn.trans hs.1.le)).le).trans_eq (mul_comm _ _))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hcmp
    refine hcmp.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy_cont.mono (Icc_subset_Ici_self : Icc 0 τ₀ ⊆ Ici 0))
  have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg (y 0)) (hC₁ 0 ⟨le_rfl, hτ₀_nn⟩)
  let C : ℝ := max (y τ₀ * Real.exp (α * τ₀)) (C₁ * Real.exp (α * τ₀))
  have hC_pos : 0 < C := lt_of_lt_of_le
    (mul_pos (hy_pos τ₀ hτ₀_nn) (Real.exp_pos _)) (le_max_left _ _)
  refine ⟨C, hC_pos, α, hα, fun τ hτ ↦ ?_⟩
  rcases le_or_gt τ τ₀ with hle | hgt
  · have hyτ_le : y τ ≤ C₁ := by
      have h1 := hC₁ τ ⟨hτ, hle⟩
      rwa [Real.norm_of_nonneg (hy_pos τ hτ).le] at h1
    have hexp_le : Real.exp (-α * τ₀) ≤ Real.exp (-α * τ) := Real.exp_le_exp.mpr (by nlinarith)
    calc
      y τ ≤ C₁ := hyτ_le
      _ = (C₁ * Real.exp (α * τ₀)) * Real.exp (-α * τ₀) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (C₁ * Real.exp (α * τ₀)) * Real.exp (-α * τ) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC₁_nn (Real.exp_pos _).le)
      _ ≤ C * Real.exp (-α * τ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · exact (htail τ hgt.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end OrbitProperties

/-! ### 4. Stable-Manifold Blow-Up Existence and Full `prop:decomp` -/

section MainTheorems

/-- For `1 < n` and a hyperbolic equilibrium at infinity `e` with `radialEigenvalue f n e < 0`,
there exists a finite initial point `x₀` whose compactified trajectory `(z, y)` starts at
`(ODE.poincareDir x₀, ODE.poincareRad x₀)`, stays in the upper hemisphere `‖z‖² + y² = 1, y > 0`,
converges exponentially to `(e, 0)`, and lifts to a finite-time blow-up in direction `e`. -/
theorem exists_compactified_stable_blowup_of_isHyperbolicAtInf_neg {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n) {e : EuclideanSpace ℝ (Fin d)}
    (hhyp : IsHyperbolicAtInf f n e) (hμ : radialEigenvalue f n e < 0) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (z : ℝ → EuclideanSpace ℝ (Fin d)) (y : ℝ → ℝ)
      (C α : ℝ), 0 < C ∧ 0 < α ∧
      z 0 = ODE.poincareDir x₀ ∧ y 0 = ODE.poincareRad x₀ ∧
      (∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
        (compactifiedField f n (z τ, y τ)) (Ici 0) τ) ∧
      (∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1 ∧ 0 < y τ) ∧
      Tendsto z atTop (𝓝 e) ∧ Tendsto y atTop (𝓝 0) ∧
      (∀ τ ≥ 0, y τ ≤ C * Real.exp (-α * τ)) ∧
      ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
        x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧
        Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧
        Tendsto (fun t ↦ ODE.poincareDir (x t)) (𝓝[<] tStar) (𝓝 e) := by
  have he : IsEquilibriumAtInf f n e := ((isHyperbolicAtInf_iff f n e).mp hhyp).1
  have he_norm : ‖e‖ = 1 := ((isEquilibriumAtInf_iff f n e).mp he).1
  let V := compactifiedField f n
  let pStar : EuclideanSpace ℝ (Fin d) × ℝ := (e, (0 : ℝ))
  let A := fderiv ℝ V pStar
  have hA_hyp := fderiv_compactifiedField_real_pair_hyp hhyp hμ
  obtain ⟨P, hP, hAP, K, αd, _, hαd, hs, hu⟩ := A.exists_projection_exponential_bounds hA_hyp
  have hP_rad : (P ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).2 = 1 :=
    stable_proj_snd_eq_one hμ hαd hu
  have hP_e : P pStar = pStar := stable_proj_rad_eq_self he hμ hAP hαd hu
  have hV_cd : ContDiffAt ℝ 1 V pStar := (contDiff_compactifiedField f n).contDiffAt
  have hV_fd : HasFDerivAt V A pStar :=
    ((contDiff_compactifiedField f n (k := 1)).differentiable one_ne_zero pStar).hasFDerivAt
  obtain ⟨r, _, ρ, hρ, g, _, hg_lip, hg0, hg', _, _, _, hset, htend⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt
      A P hs hu hαd hP hAP le_rfl hV_cd (compactifiedField_at_eq_zero he) hV_fd
  obtain ⟨w₀, hw₀_mem, hq₀_sph, hq₀_pos⟩ := exists_stable_manifold_sphere_initial
    he_norm hP_rad hP_e hρ hg0 hg' hg_lip.continuous
  have hmem_set : w₀ + g w₀ ∈ {z : EuclideanSpace ℝ (Fin d) × ℝ |
      (∃ q : ℝ → EuclideanSpace ℝ (Fin d) × ℝ,
        IsIntegralCurveOn q (fun _ w ↦ V (pStar + w)) (Ici 0) ∧
        q 0 = z ∧ MapsTo q (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} := by
    rw [hset]; exact ⟨w₀, hw₀_mem, rfl⟩
  obtain ⟨⟨q, hq_curve, hq0, hq_maps⟩, _⟩ := hmem_set
  have hq_lim : Tendsto q atTop (𝓝 0) := htend q hq_curve hq_maps
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ e + (q τ).1
  let y : ℝ → ℝ := fun τ ↦ (q τ).2
  obtain ⟨hp_sol, hsph, hy_pos⟩ := compactified_orbit_sphere_and_pos hq_curve hq_maps
    (by rw [hq0]; exact hq₀_sph) (by rw [hq0]; exact hq₀_pos)
  have hz_lim : Tendsto z atTop (𝓝 e) := by
    have h1 := (continuous_fst.tendsto 0).comp hq_lim
    simpa [z] using tendsto_const_nhds.add h1
  have hy_lim : Tendsto y atTop (𝓝 0) := (continuous_snd.tendsto 0).comp hq_lim
  obtain ⟨C, hC, α, hα, hdecay⟩ :=
    compactified_orbit_exp_decay hμ hp_sol hy_pos hz_lim hy_lim
  have htmax : tmaxIntegral n z < ⊤ :=
    tmaxIntegral_lt_top_of_exp_decay hn hα hsph hy_pos hdecay
  obtain ⟨tStar, htStar, x, hx0, hx_sol, hx_blow, τInv, hτInv_maps, hτInv_top, hx_inv⟩ :=
    exists_directional_blowup_of_compactified_tmax_lt_top hn.le hdeg hp_sol hsph hy_pos hy_lim
      htmax
  let x₀ := ODE.poincareInv (z 0)
  have hz0_lt : ‖z 0‖ < 1 := by
    have hsq : ‖z 0‖ ^ 2 < 1 := by nlinarith [hsph 0 le_rfl, sq_pos_of_pos (hy_pos 0 le_rfl)]
    nlinarith [norm_nonneg (z 0)]
  have hrad0 : ODE.poincareRad x₀ = y 0 := by
    rw [ODE.poincareRad_poincareInv hz0_lt,
      show 1 - ‖z 0‖ ^ 2 = y 0 ^ 2 by linarith [hsph 0 le_rfl],
      Real.sqrt_sq (hy_pos 0 le_rfl).le]
  have hdir_lim : Tendsto (fun t ↦ ODE.poincareDir (x t)) (𝓝[<] tStar) (𝓝 e) := by
    refine (hz_lim.comp hτInv_top).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT htStar] with t ht
    have ht_mem : t ∈ Ico 0 tStar := ⟨ht.1.le, ht.2⟩
    have hτ := hτInv_maps ht_mem
    have hzτ_lt : ‖z (τInv t)‖ < 1 := by
      have hsq : ‖z (τInv t)‖ ^ 2 < 1 := by
        nlinarith [hsph (τInv t) hτ, sq_pos_of_pos (hy_pos (τInv t) hτ)]
      nlinarith [norm_nonneg (z (τInv t))]
    simp only [Function.comp_def, hx_inv t ht_mem]
    change z (τInv t) = ODE.poincareDir (ODE.poincareInv (z (τInv t)))
    exact (ODE.poincareDir_poincareInv hzτ_lt).symm
  exact ⟨x₀, z, y, C, α, hC, hα, (ODE.poincareDir_poincareInv hz0_lt).symm, hrad0.symm, hp_sol,
    fun τ hτ ↦ ⟨hsph τ hτ, hy_pos τ hτ⟩, hz_lim, hy_lim, hdecay,
    tStar, htStar, x, hx0, hx_sol, hx_blow, hdir_lim⟩

/-- **Proposition `prop:decomp` (`1 < n`, `μ_⊥ < 0`)**: if `1 < n`, `deg f ≤ n`, and `e` is a
hyperbolic equilibrium at infinity with `radialEigenvalue f n e < 0`, then the system `ẋ = f(x)`
admits a finite-time blow-up. -/
theorem systemHasBlowup_of_isHyperbolicAtInf_neg {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n) {e : EuclideanSpace ℝ (Fin d)}
    (hhyp : IsHyperbolicAtInf f n e) (hμ : radialEigenvalue f n e < 0) :
    SystemHasBlowup f := by
  obtain ⟨x₀, _, _, _, _, _, _, _, _, _, _, _, _, _, tStar, htStar, x, hx0, hx_sol, hx_blow, _⟩ :=
    exists_compactified_stable_blowup_of_isHyperbolicAtInf_neg hn hdeg hhyp hμ
  exact (systemHasBlowup_iff f).mpr
    ⟨x₀, (hasFiniteTimeBlowup_iff f x₀).mpr ⟨tStar, htStar, x, hx0, hx_sol, hx_blow⟩⟩

/-- **Positive-orthant blow-up existence (`1 < n`, `μ_⊥ < 0`)**: if `1 < n`, `deg f ≤ n`, and `e`
is a hyperbolic equilibrium at infinity in the open positive orthant with
`radialEigenvalue f n e < 0`, then `ẋ = f(x)` admits a finite-time blow-up trajectory remaining in
`PositiveOrthant d`. -/
theorem systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_neg {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n) {e : EuclideanSpace ℝ (Fin d)}
    (hhyp : IsHyperbolicAtInf f n e) (he_pos : e ∈ PositiveOrthant d)
    (hμ : radialEigenvalue f n e < 0) :
    SystemHasPositiveOrthantBlowup f := by
  obtain ⟨_, z, y, C, α, hC, hα, _, _, hp_sol, hny, hz_lim, hy_lim, hdecay, _⟩ :=
    exists_compactified_stable_blowup_of_isHyperbolicAtInf_neg hn hdeg hhyp hμ
  have hev_pos : ∀ᶠ τ in atTop, ∀ i : Fin d, 0 < z τ i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hi : Tendsto (fun τ ↦ z τ i) atTop (𝓝 (e i)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp hz_lim
    exact hi.eventually (lt_mem_nhds (mem_positiveOrthant_iff.mp he_pos i))
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp hev_pos
  let τ₁ : ℝ := max T 0
  have hτ₁_nn : 0 ≤ τ₁ := le_max_right _ _
  let z₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ z (τ + τ₁)
  let y₁ : ℝ → ℝ := fun τ ↦ y (τ + τ₁)
  have hp₁_sol : ∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z₁ s, y₁ s))
      (compactifiedField f n (z₁ τ, y₁ τ)) (Ici 0) τ := fun τ hτ ↦ by
    have hshift : HasDerivWithinAt (fun s ↦ s + τ₁) 1 (Ici 0) τ :=
      ((hasDerivAt_id τ).add_const τ₁).hasDerivWithinAt
    have hmaps : MapsTo (fun s ↦ s + τ₁) (Ici 0) (Ici 0) := fun s hs ↦ add_nonneg hs hτ₁_nn
    simpa [Function.comp_def, one_smul, z₁, y₁] using
      (hp_sol (τ + τ₁) (hmaps hτ)).scomp τ hshift hmaps
  have hsph₁ : ∀ τ ≥ 0, ‖z₁ τ‖ ^ 2 + y₁ τ ^ 2 = 1 := fun τ hτ ↦
    (hny (τ + τ₁) (add_nonneg hτ hτ₁_nn)).1
  have hy₁_pos : ∀ τ ≥ 0, 0 < y₁ τ := fun τ hτ ↦
    (hny (τ + τ₁) (add_nonneg hτ hτ₁_nn)).2
  have hy₁_lim : Tendsto y₁ atTop (𝓝 0) :=
    hy_lim.comp (tendsto_atTop_add_const_right _ τ₁ tendsto_id)
  have hdecay₁ : ∀ τ ≥ 0, y₁ τ ≤ C * Real.exp (-α * τ) := fun τ hτ ↦ by
    have h1 := hdecay (τ + τ₁) (add_nonneg hτ hτ₁_nn)
    have h2 : Real.exp (-α * (τ + τ₁)) ≤ Real.exp (-α * τ) := Real.exp_le_exp.mpr (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have hz₁_pos : ∀ τ ≥ 0, ∀ i : Fin d, 0 < z₁ τ i := fun τ _ i ↦
    hT (τ + τ₁) (by linarith [le_max_left T 0]) i
  have htmax₁ : tmaxIntegral n z₁ < ⊤ :=
    tmaxIntegral_lt_top_of_exp_decay hn hα hsph₁ hy₁_pos hdecay₁
  obtain ⟨tStar, htStar, x, hx0, hx_sol, hx_blow, τInv, hτInv_maps, _, hx_inv⟩ :=
    exists_directional_blowup_of_compactified_tmax_lt_top hn.le hdeg hp₁_sol hsph₁ hy₁_pos
      hy₁_lim htmax₁
  have hx_orth : ∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant d := fun t ht ↦ by
    rw [mem_positiveOrthant_iff, hx_inv t ht]
    intro i
    have hτ := hτInv_maps ht
    have hsqrt : √(1 - ‖z₁ (τInv t)‖ ^ 2) = y₁ (τInv t) := by
      rw [show 1 - ‖z₁ (τInv t)‖ ^ 2 = y₁ (τInv t) ^ 2 by linarith [hsph₁ (τInv t) hτ],
        Real.sqrt_sq (hy₁_pos (τInv t) hτ).le]
    rw [ODE.poincareInv_apply, hsqrt, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hy₁_pos (τInv t) hτ)) (hz₁_pos (τInv t) hτ i)
  have hx₀_orth : ODE.poincareInv (z₁ 0) ∈ PositiveOrthant d := by
    rw [← hx0]; exact hx_orth 0 ⟨le_rfl, htStar⟩
  exact (systemHasPositiveOrthantBlowup_iff f).mpr
    ⟨ODE.poincareInv (z₁ 0), (hasPositiveOrthantBlowup_iff f _).mpr
      ⟨hx₀_orth, tStar, htStar, x, hx0, hx_sol, hx_orth, hx_blow⟩⟩

/-- **Positive-orthant blow-up existence outside `X_P`**: if `1 < n`, `deg f ≤ n`, no
equilibrium at infinity lies on a coordinate hyperplane (`λ ∉ X_P`), and `e` is a hyperbolic
equilibrium at infinity with nonnegative coordinates and `radialEigenvalue f n e < 0`, then `e`
lies in `PositiveOrthant d` and `ẋ = f(x)` blows up in `PositiveOrthant d`. -/
theorem systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_nonneg {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n)
    (hnoP : ∀ z, IsEquilibriumAtInf f n z → ∀ i, z i ≠ 0)
    {e : EuclideanSpace ℝ (Fin d)} (hhyp : IsHyperbolicAtInf f n e)
    (he_nonneg : ∀ i, 0 ≤ e i) (hμ : radialEigenvalue f n e < 0) :
    SystemHasPositiveOrthantBlowup f := by
  have he : IsEquilibriumAtInf f n e := ((isHyperbolicAtInf_iff f n e).mp hhyp).1
  have he_pos : e ∈ PositiveOrthant d := mem_positiveOrthant_iff.mpr fun i ↦
    lt_of_le_of_ne (he_nonneg i) (hnoP e he i).symm
  exact systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_neg hn hdeg hhyp he_pos hμ

/-- **Proposition `prop:decomp`**: for a polynomial ODE `ẋ = f(x)` of degree `n` (`1 ≤ n`,
split across `n = 1` and `1 < n`) whose equilibria at infinity are all hyperbolic (`λ ∉ X_S`):
1. If `n = 1`, there is no finite-time blow-up for any initial condition.
2. If `1 < n` and some equilibrium at infinity has `μ_⊥ < 0`, there exists a finite-time blow-up.
3. If `1 < n`, `d ≤ 2`, at least one equilibrium at infinity exists, and every equilibrium at
   infinity has `0 ≤ μ_⊥`, there is no finite-time blow-up for any initial condition. -/
theorem prop_decomp {d n : ℕ} {f : PolyField d} (hdeg : polyFieldDeg f = n)
    (hhyp : ∀ z, IsEquilibriumAtInf f n z → IsHyperbolicAtInf f n z) :
    (n = 1 → ¬ SystemHasBlowup f) ∧
      (1 < n → (∃ z, IsEquilibriumAtInf f n z ∧ radialEigenvalue f n z < 0) →
        SystemHasBlowup f) ∧
      (1 < n → d ≤ 2 → (∃ z, IsEquilibriumAtInf f n z) →
        (∀ z, IsEquilibriumAtInf f n z → 0 ≤ radialEigenvalue f n z) →
        ¬ SystemHasBlowup f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn1; exact no_blowup_of_polyFieldDeg_eq_one (hn1 ▸ hdeg)
  · rintro hn ⟨e, he, hμ⟩; exact systemHasBlowup_of_isHyperbolicAtInf_neg hn hdeg.le (hhyp e he) hμ
  · intro _ hd hex hnonneg; exact no_blowup_of_dim_le_two hd hdeg hhyp hex hnonneg

/-- **Positive-orthant Proposition `prop:decomp`** (`BlowupLandscapesarxiv.tex:287`): for a
polynomial ODE `ẋ = f(x)` of degree `n` whose equilibria at infinity are all hyperbolic and
disjoint from the coordinate hyperplanes (`λ ∉ X_S ∪ X_P`):
1. If `n = 1`, there is no positive-orthant finite-time blow-up.
2. If `1 < n` and some equilibrium at infinity in `[0, ∞)^d` has `μ_⊥ < 0`, then there exists a
   positive-orthant finite-time blow-up.
3. If `1 < n`, `d ≤ 2`, at least one equilibrium at infinity exists, and every equilibrium at
   infinity in `[0, ∞)^d` has `0 ≤ μ_⊥`, there is no positive-orthant finite-time blow-up. -/
theorem prop_decomp_positive_orthant {d n : ℕ} {f : PolyField d} (hdeg : polyFieldDeg f = n)
    (hhyp : ∀ z, IsEquilibriumAtInf f n z → IsHyperbolicAtInf f n z)
    (hnoP : ∀ z, IsEquilibriumAtInf f n z → ∀ i, z i ≠ 0) :
    (n = 1 → ¬ SystemHasPositiveOrthantBlowup f) ∧
      (1 < n → (∃ z, IsEquilibriumAtInf f n z ∧ (∀ i, 0 ≤ z i) ∧ radialEigenvalue f n z < 0) →
        SystemHasPositiveOrthantBlowup f) ∧
      (1 < n → d ≤ 2 → (∃ z, IsEquilibriumAtInf f n z) →
        (∀ z, IsEquilibriumAtInf f n z → (∀ i, 0 ≤ z i) → 0 ≤ radialEigenvalue f n z) →
        ¬ SystemHasPositiveOrthantBlowup f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn1 hblow
    exact no_blowup_of_polyFieldDeg_eq_one (hn1 ▸ hdeg)
      (systemHasBlowup_of_systemHasPositiveOrthantBlowup hblow)
  · rintro hn ⟨e, he, he_nonneg, hμ⟩
    exact systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_nonneg hn hdeg.le hnoP (hhyp e he)
      he_nonneg hμ
  · intro _ hd hex hnonneg
    exact no_positive_orthant_blowup_of_dim_le_two hd hdeg hhyp hex hnonneg

end MainTheorems

end Papers.arxiv_2607_14269
