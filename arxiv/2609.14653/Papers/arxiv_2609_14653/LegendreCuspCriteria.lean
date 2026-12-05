module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.WaveFront.CuspNormalForm
public import Papers.arxiv_2609_14653.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Legendre-Data and Angular-Parameter Cusp Criteria

Higher-order Frenet derivative formulas for cooriented frontal germs with Legendre data `(ℓ, θ)`
and complete Legendre-data and angular-parameter criteria for `(2, 3)`-, `(3, 4)`-, `(2, 5)`-,
and `(3, 5)`-cusps, proved under standard Lean axioms.

## Main declarations
- `det2_eq_curveDet2`: agreement between `det2` and `WaveFront.curveDet2`.
- `HasLegendreDataAt.deriv_eq`, `HasLegendreDataAt.iteratedDeriv_two`,
  `HasLegendreDataAt.iteratedDeriv_three`, `HasLegendreDataAt.iteratedDeriv_four`,
  `HasLegendreDataAt.iteratedDeriv_four_of_vanish`,
  `HasLegendreDataAt.iteratedDeriv_five_of_vanish`: Frenet frame expansions of derivatives up to
  order 5.
- `HasLegendreDataAt.isCusp32At_iff`, `HasLegendreDataAt.isCusp43At_iff`,
  `HasLegendreDataAt.isCusp52At_iff`, `HasLegendreDataAt.isCusp53At_iff`: Lemma 2.2(i)–(iv).
- `HasAngularParamAt.hasLegendreDataAt`, `HasAngularParamAt.isFrontAt`,
  `HasAngularParamAt.isRegularCurveAt_iff`, `HasAngularParamAt.isCusp32At_iff`,
  `HasAngularParamAt.isCusp32At_iff_vanishingOrder`, `HasAngularParamAt.isCusp43At_iff`,
  `HasAngularParamAt.isCusp43At_iff_vanishingOrder`: angular-parameter characterizations.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{lem:cusp-criteria}` items (i)–(iv), and `\label{rem:angular-radius}` (orders 1 and 2).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Determinant Compatibility and Frenet Jet Induction -/

/-- Compatibility between `det2` and `WaveFront.curveDet2`. -/
theorem det2_eq_curveDet2 (u v : ℝ²) : det2 u v = WaveFront.curveDet2 u v := by
  rw [det2_apply, WaveFront.curveDet2_apply]

private lemma det2_tangent_frame (α a₁ a₂ b₂ : ℝ) :
    det2 (a₁ • unitTangent α) (a₂ • unitTangent α + b₂ • unitNormal α) = a₁ * b₂ := by
  rw [det2_add_right, det2_smul_left, det2_smul_right, det2_self,
    det2_smul_left, det2_smul_right, det2_unitTangent_unitNormal]
  ring

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n j : ℕ}
    (hf : ContDiffAt ℝ (((n + j : ℕ) : ℕ∞) : ℕ∞ω) f t) :
    ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (iteratedDeriv j f) t := by
  have hfF : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (iteratedFDeriv ℝ j f) t :=
    hf.iteratedFDeriv_right (m := ((n : ℕ∞) : ℕ∞ω)) (i := j) (by norm_cast)
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm.contDiff.contDiffAt.comp t
    hfF).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma differentiableAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n j : ℕ}
    (hjn : j + 1 ≤ n) (hf : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) f t) :
    DifferentiableAt ℝ (iteratedDeriv j f) t := by
  have hle : ContDiffAt ℝ (((1 + j : ℕ) : ℕ∞) : ℕ∞ω) f t :=
    hf.of_le (by norm_cast; omega)
  exact ((contDiffAt_iteratedDeriv hle).of_le le_rfl).differentiableAt one_ne_zero

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n j : ℕ}
    (hjn : j + 1 ≤ n) (hf : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) f t) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv hjn hf).hasDerivAt

private noncomputable def legendreCoeff (ℓ θ : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (ℓ, fun _ ↦ 0)
  | k + 1 =>
    let p := legendreCoeff ℓ θ k
    (fun t ↦ deriv p.1 t - p.2 t * deriv θ t,
     fun t ↦ deriv p.2 t + p.1 t * deriv θ t)

private lemma legendreCoeff_contDiffAt {ℓ θ : ℝ → ℝ} {t : ℝ} :
    ∀ {k n : ℕ},
      ContDiffAt ℝ (((n + k : ℕ) : ℕ∞) : ℕ∞ω) ℓ t →
      ContDiffAt ℝ (((n + k + 1 : ℕ) : ℕ∞) : ℕ∞ω) θ t →
      ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (legendreCoeff ℓ θ k).1 t ∧
        ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (legendreCoeff ℓ θ k).2 t
  | 0, n, hℓ, _ => by dsimp only [legendreCoeff]; exact ⟨hℓ, contDiffAt_const⟩
  | k + 1, n, hℓ, hθ => by
    obtain ⟨ha, hb⟩ := legendreCoeff_contDiffAt (k := k) (n := n + 1)
      (hℓ.of_le (by norm_cast; omega)) (hθ.of_le (by norm_cast; omega))
    have hda : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (deriv (legendreCoeff ℓ θ k).1) t := by
      simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv (n := n) (j := 1) ha
    have hdb : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (deriv (legendreCoeff ℓ θ k).2) t := by
      simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv (n := n) (j := 1) hb
    have hdθ : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (deriv θ) t := by
      simpa [iteratedDeriv_one] using
        contDiffAt_iteratedDeriv (n := n) (j := 1) (hθ.of_le (by norm_cast; omega))
    exact ⟨hda.sub ((hb.of_le (by norm_cast; omega)).mul hdθ),
      hdb.add ((ha.of_le (by norm_cast; omega)).mul hdθ)⟩

private lemma deriv_frame_combo {a b θ : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t)
    (hθ : DifferentiableAt ℝ θ t) :
    deriv (fun s ↦ a s • unitTangent (θ s) + b s • unitNormal (θ s)) t =
      (deriv a t - b t * deriv θ t) • unitTangent (θ t) +
        (deriv b t + a t * deriv θ t) • unitNormal (θ t) := by
  have h1 := ha.hasDerivAt.fun_smul (hasDerivAt_unitTangent_comp hθ)
  have h2 := hb.hasDerivAt.fun_smul (hasDerivAt_unitNormal_comp hθ)
  rw [(h1.fun_add h2).deriv, smul_smul, smul_smul]
  module

private lemma hasLegendreDataAt_iteratedDeriv_succ {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    ∀ k : ℕ, ∀ᶠ t in 𝓝 t₀,
      iteratedDeriv (k + 1) γ t =
        (legendreCoeff ℓ θ k).1 t • unitTangent (θ t) +
          (legendreCoeff ℓ θ k).2 t • unitNormal (θ t)
  | 0 => by
    filter_upwards [(hasLegendreDataAt_iff.mp h).2.2.2] with t ht
    simp [iteratedDeriv_one, legendreCoeff, ht]
  | k + 1 => by
    have ih := hasLegendreDataAt_iteratedDeriv_succ h k
    have hℓ : ContDiffAt ℝ ∞ ℓ t₀ := (hasLegendreDataAt_iff.mp h).2.1
    have hθ : ContDiffAt ℝ ∞ θ t₀ := (hasLegendreDataAt_iff.mp h).2.2.1
    have hℓ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ (((1 + k : ℕ) : ℕ∞) : ℕ∞ω) ℓ t :=
      (hℓ.of_le (by simp)).eventually (by exact_mod_cast ENat.natCast_ne_top (1 + k))
    have hθ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ (((1 + k + 1 : ℕ) : ℕ∞) : ℕ∞ω) θ t :=
      (hθ.of_le (by simp)).eventually (by exact_mod_cast ENat.natCast_ne_top (1 + k + 1))
    filter_upwards [ih.eventually_nhds, hℓ_ev, hθ_ev] with t ht_eq htℓ htθ
    obtain ⟨ha, hb⟩ := legendreCoeff_contDiffAt (n := 1) htℓ htθ
    have hda : DifferentiableAt ℝ (legendreCoeff ℓ θ k).1 t :=
      (ha.of_le le_rfl).differentiableAt one_ne_zero
    have hdb : DifferentiableAt ℝ (legendreCoeff ℓ θ k).2 t :=
      (hb.of_le le_rfl).differentiableAt one_ne_zero
    have hdθ : DifferentiableAt ℝ θ t :=
      (htθ.of_le (by norm_cast; omega)).differentiableAt one_ne_zero
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq ht_eq, deriv_frame_combo hda hdb hdθ]
    rfl

private lemma legendreCoeff_one_eq (ℓ θ : ℝ → ℝ) (t : ℝ) :
    (legendreCoeff ℓ θ 1).1 t = deriv ℓ t ∧
      (legendreCoeff ℓ θ 1).2 t = ℓ t * deriv θ t := by
  simp [legendreCoeff]

private lemma legendreCoeff_two_eq {ℓ θ : ℝ → ℝ} {t : ℝ}
    (hℓ : ContDiffAt ℝ (2 : ℕ∞) ℓ t) (hθ : ContDiffAt ℝ (2 : ℕ∞) θ t) :
    (legendreCoeff ℓ θ 2).1 t = iteratedDeriv 2 ℓ t - ℓ t * deriv θ t ^ 2 ∧
      (legendreCoeff ℓ θ 2).2 t = 2 * deriv ℓ t * deriv θ t + ℓ t * iteratedDeriv 2 θ t := by
  have hdℓ : HasDerivAt ℓ (deriv ℓ t) t := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 2) (j := 0) (by decide) hℓ
  have hddθ : HasDerivAt (deriv θ) (iteratedDeriv 2 θ t) t := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 2) (j := 1) (by decide) hθ
  have h1_fst : (legendreCoeff ℓ θ 1).1 = deriv ℓ :=
    funext fun s ↦ (legendreCoeff_one_eq ℓ θ s).1
  have h1_snd : (legendreCoeff ℓ θ 1).2 = fun s ↦ ℓ s * deriv θ s :=
    funext fun s ↦ (legendreCoeff_one_eq ℓ θ s).2
  change deriv (legendreCoeff ℓ θ 1).1 t - (legendreCoeff ℓ θ 1).2 t * deriv θ t = _ ∧
    deriv (legendreCoeff ℓ θ 1).2 t + (legendreCoeff ℓ θ 1).1 t * deriv θ t = _
  rw [h1_fst, h1_snd, (hdℓ.fun_mul hddθ).deriv]
  refine ⟨?_, by ring⟩
  rw [← iteratedDeriv_one (f := ℓ), ← iteratedDeriv_succ (n := 1)]
  ring

private lemma legendreCoeff_three_eq {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (hℓ : ContDiffAt ℝ (3 : ℕ∞) ℓ t₀) (hθ : ContDiffAt ℝ (3 : ℕ∞) θ t₀) :
    (legendreCoeff ℓ θ 3).1 t₀ =
        iteratedDeriv 3 ℓ t₀ - 3 * deriv ℓ t₀ * deriv θ t₀ ^ 2 -
          3 * ℓ t₀ * deriv θ t₀ * iteratedDeriv 2 θ t₀ ∧
      (legendreCoeff ℓ θ 3).2 t₀ =
        3 * iteratedDeriv 2 ℓ t₀ * deriv θ t₀ + 3 * deriv ℓ t₀ * iteratedDeriv 2 θ t₀ +
          ℓ t₀ * iteratedDeriv 3 θ t₀ - ℓ t₀ * deriv θ t₀ ^ 3 := by
  have hℓ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ (2 : ℕ∞) ℓ t :=
    (hℓ.of_le (by norm_cast)).eventually (by simp)
  have hθ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ (2 : ℕ∞) θ t :=
    (hθ.of_le (by norm_cast)).eventually (by simp)
  have heq_fst : (legendreCoeff ℓ θ 2).1 =ᶠ[𝓝 t₀]
      fun t ↦ iteratedDeriv 2 ℓ t - ℓ t * deriv θ t ^ 2 := by
    filter_upwards [hℓ_ev, hθ_ev] with t htℓ htθ; exact (legendreCoeff_two_eq htℓ htθ).1
  have heq_snd : (legendreCoeff ℓ θ 2).2 =ᶠ[𝓝 t₀]
      fun t ↦ 2 * deriv ℓ t * deriv θ t + ℓ t * iteratedDeriv 2 θ t := by
    filter_upwards [hℓ_ev, hθ_ev] with t htℓ htθ; exact (legendreCoeff_two_eq htℓ htθ).2
  have hℓ0 : HasDerivAt ℓ (deriv ℓ t₀) t₀ := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 3) (j := 0) (by decide) hℓ
  have hℓ1 : HasDerivAt (deriv ℓ) (iteratedDeriv 2 ℓ t₀) t₀ := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 3) (j := 1) (by decide) hℓ
  have hℓ2 := hasDerivAt_iteratedDeriv (n := 3) (j := 2) (by decide) hℓ
  have hθ1 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ t₀) t₀ := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 3) (j := 1) (by decide) hθ
  have hθ2 := hasDerivAt_iteratedDeriv (n := 3) (j := 2) (by decide) hθ
  have hda := hℓ2.fun_sub (hℓ0.fun_mul (hθ1.fun_pow 2))
  have hdb := (((hℓ1.const_mul 2).fun_mul hθ1).fun_add (hℓ0.fun_mul hθ2)).congr_deriv
    (show 2 * iteratedDeriv 2 ℓ t₀ * deriv θ t₀ + 2 * deriv ℓ t₀ * iteratedDeriv 2 θ t₀ +
      (deriv ℓ t₀ * iteratedDeriv 2 θ t₀ + ℓ t₀ * iteratedDeriv 3 θ t₀) =
      2 * iteratedDeriv 2 ℓ t₀ * deriv θ t₀ + 3 * deriv ℓ t₀ * iteratedDeriv 2 θ t₀ +
      ℓ t₀ * iteratedDeriv 3 θ t₀ by ring)
  change deriv (legendreCoeff ℓ θ 2).1 t₀ - (legendreCoeff ℓ θ 2).2 t₀ * deriv θ t₀ = _ ∧
    deriv (legendreCoeff ℓ θ 2).2 t₀ + (legendreCoeff ℓ θ 2).1 t₀ * deriv θ t₀ = _
  rw [heq_fst.deriv_eq, heq_snd.deriv_eq, hda.deriv, hdb.deriv,
    (legendreCoeff_two_eq (hℓ.of_le (by norm_cast)) (hθ.of_le (by norm_cast))).1,
    (legendreCoeff_two_eq (hℓ.of_le (by norm_cast)) (hθ.of_le (by norm_cast))).2]
  refine ⟨by ring, by ring⟩

private lemma legendreCoeff_four_eq_of_vanish {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (hℓ : ContDiffAt ℝ (4 : ℕ∞) ℓ t₀) (hθ : ContDiffAt ℝ (4 : ℕ∞) θ t₀)
    (hℓ0 : ℓ t₀ = 0) (hθ0 : deriv θ t₀ = 0) :
    (legendreCoeff ℓ θ 4).1 t₀ = iteratedDeriv 4 ℓ t₀ ∧
      (legendreCoeff ℓ θ 4).2 t₀ =
        4 * deriv ℓ t₀ * iteratedDeriv 3 θ t₀ +
          6 * iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀ := by
  have hℓ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ (3 : ℕ∞) ℓ t :=
    (hℓ.of_le (by norm_cast)).eventually (by simp)
  have hθ_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ (3 : ℕ∞) θ t :=
    (hθ.of_le (by norm_cast)).eventually (by simp)
  have heq_fst : (legendreCoeff ℓ θ 3).1 =ᶠ[𝓝 t₀] fun t ↦
      iteratedDeriv 3 ℓ t - 3 * deriv ℓ t * deriv θ t ^ 2 -
        3 * ℓ t * deriv θ t * iteratedDeriv 2 θ t := by
    filter_upwards [hℓ_ev, hθ_ev] with t htℓ htθ
    exact (legendreCoeff_three_eq htℓ htθ).1
  have heq_snd : (legendreCoeff ℓ θ 3).2 =ᶠ[𝓝 t₀] fun t ↦
      3 * iteratedDeriv 2 ℓ t * deriv θ t + 3 * deriv ℓ t * iteratedDeriv 2 θ t +
        ℓ t * iteratedDeriv 3 θ t - ℓ t * deriv θ t ^ 3 := by
    filter_upwards [hℓ_ev, hθ_ev] with t htℓ htθ
    exact (legendreCoeff_three_eq htℓ htθ).2
  have hℓ0d : HasDerivAt ℓ (deriv ℓ t₀) t₀ := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 4) (j := 0) (by decide) hℓ
  have hℓ1d : HasDerivAt (deriv ℓ) (iteratedDeriv 2 ℓ t₀) t₀ := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 4) (j := 1) (by decide) hℓ
  have hℓ2d := hasDerivAt_iteratedDeriv (n := 4) (j := 2) (by decide) hℓ
  have hℓ3d := hasDerivAt_iteratedDeriv (n := 4) (j := 3) (by decide) hℓ
  have hθ1d : HasDerivAt (deriv θ) (iteratedDeriv 2 θ t₀) t₀ := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (n := 4) (j := 1) (by decide) hθ
  have hθ2d := hasDerivAt_iteratedDeriv (n := 4) (j := 2) (by decide) hθ
  have hθ3d := hasDerivAt_iteratedDeriv (n := 4) (j := 3) (by decide) hθ
  have hd_t1 : HasDerivAt (fun t ↦ 3 * deriv ℓ t * deriv θ t ^ 2) 0 t₀ := by
    simpa [hθ0] using (hℓ1d.const_mul 3).fun_mul (hθ1d.fun_pow 2)
  have hd_t2 : HasDerivAt (fun t ↦ 3 * ℓ t * deriv θ t * iteratedDeriv 2 θ t) 0 t₀ := by
    simpa [hℓ0, hθ0] using ((hℓ0d.const_mul 3).fun_mul hθ1d).fun_mul hθ2d
  have hda : HasDerivAt (fun t ↦ iteratedDeriv 3 ℓ t - 3 * deriv ℓ t * deriv θ t ^ 2 -
      3 * ℓ t * deriv θ t * iteratedDeriv 2 θ t) (iteratedDeriv 4 ℓ t₀) t₀ := by
    simpa using (hℓ3d.fun_sub hd_t1).fun_sub hd_t2
  have hd_s1 : HasDerivAt (fun t ↦ 3 * iteratedDeriv 2 ℓ t * deriv θ t)
      (3 * iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀) t₀ := by
    simpa [hθ0] using (hℓ2d.const_mul 3).fun_mul hθ1d
  have hd_s2 : HasDerivAt (fun t ↦ 3 * deriv ℓ t * iteratedDeriv 2 θ t)
      (3 * iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀ +
        3 * deriv ℓ t₀ * iteratedDeriv 3 θ t₀) t₀ := by
    simpa [mul_assoc] using (hℓ1d.const_mul 3).fun_mul hθ2d
  have hd_s3 : HasDerivAt (fun t ↦ ℓ t * iteratedDeriv 3 θ t)
      (deriv ℓ t₀ * iteratedDeriv 3 θ t₀) t₀ := by
    simpa [hℓ0] using hℓ0d.fun_mul hθ3d
  have hd_s4 : HasDerivAt (fun t ↦ ℓ t * deriv θ t ^ 3) 0 t₀ := by
    simpa [hℓ0, hθ0] using hℓ0d.fun_mul (hθ1d.fun_pow 3)
  have hdb : HasDerivAt (fun t ↦ 3 * iteratedDeriv 2 ℓ t * deriv θ t +
      3 * deriv ℓ t * iteratedDeriv 2 θ t + ℓ t * iteratedDeriv 3 θ t - ℓ t * deriv θ t ^ 3)
      (4 * deriv ℓ t₀ * iteratedDeriv 3 θ t₀ +
        6 * iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀) t₀ :=
    (((hd_s1.fun_add hd_s2).fun_add hd_s3).fun_sub hd_s4).congr_deriv (by ring)
  change deriv (legendreCoeff ℓ θ 3).1 t₀ - (legendreCoeff ℓ θ 3).2 t₀ * deriv θ t₀ = _ ∧
    deriv (legendreCoeff ℓ θ 3).2 t₀ + (legendreCoeff ℓ θ 3).1 t₀ * deriv θ t₀ = _
  rw [heq_fst.deriv_eq, heq_snd.deriv_eq, hda.deriv, hdb.deriv, hθ0, mul_zero, mul_zero,
    sub_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-! ### Higher-Derivative Formulas in the Frenet Frame -/

/-- First derivative of a frontal germ with Legendre data `(ℓ, θ)` at `t₀`. -/
theorem HasLegendreDataAt.deriv_eq {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    deriv γ t₀ = ℓ t₀ • unitTangent (θ t₀) :=
  (hasLegendreDataAt_iff.mp h).2.2.2.self_of_nhds

/-- Second derivative of a frontal germ with Legendre data `(ℓ, θ)` in the Frenet frame. -/
theorem HasLegendreDataAt.iteratedDeriv_two {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    iteratedDeriv 2 γ t₀ =
      deriv ℓ t₀ • unitTangent (θ t₀) + (ℓ t₀ * deriv θ t₀) • unitNormal (θ t₀) := by
  have heq := (hasLegendreDataAt_iteratedDeriv_succ h 1).self_of_nhds
  rw [heq, (legendreCoeff_one_eq ℓ θ t₀).1, (legendreCoeff_one_eq ℓ θ t₀).2]

/-- Third derivative of a frontal germ with Legendre data `(ℓ, θ)` in the Frenet frame. -/
theorem HasLegendreDataAt.iteratedDeriv_three {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    iteratedDeriv 3 γ t₀ =
      (iteratedDeriv 2 ℓ t₀ - ℓ t₀ * deriv θ t₀ ^ 2) • unitTangent (θ t₀) +
        (2 * deriv ℓ t₀ * deriv θ t₀ + ℓ t₀ * iteratedDeriv 2 θ t₀) • unitNormal (θ t₀) := by
  have hℓ : ContDiffAt ℝ (2 : ℕ∞) ℓ t₀ := (hasLegendreDataAt_iff.mp h).2.1.of_le (by simp)
  have hθ : ContDiffAt ℝ (2 : ℕ∞) θ t₀ := (hasLegendreDataAt_iff.mp h).2.2.1.of_le (by simp)
  have heq := (hasLegendreDataAt_iteratedDeriv_succ h 2).self_of_nhds
  rw [heq, (legendreCoeff_two_eq hℓ hθ).1, (legendreCoeff_two_eq hℓ hθ).2]

/-- Fourth derivative of a frontal germ with Legendre data `(ℓ, θ)` in the Frenet frame. -/
theorem HasLegendreDataAt.iteratedDeriv_four {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    iteratedDeriv 4 γ t₀ =
      (iteratedDeriv 3 ℓ t₀ - 3 * deriv ℓ t₀ * deriv θ t₀ ^ 2 -
          3 * ℓ t₀ * deriv θ t₀ * iteratedDeriv 2 θ t₀) • unitTangent (θ t₀) +
        (3 * iteratedDeriv 2 ℓ t₀ * deriv θ t₀ + 3 * deriv ℓ t₀ * iteratedDeriv 2 θ t₀ +
          ℓ t₀ * iteratedDeriv 3 θ t₀ - ℓ t₀ * deriv θ t₀ ^ 3) • unitNormal (θ t₀) := by
  have hℓ : ContDiffAt ℝ (3 : ℕ∞) ℓ t₀ := (hasLegendreDataAt_iff.mp h).2.1.of_le (by simp)
  have hθ : ContDiffAt ℝ (3 : ℕ∞) θ t₀ := (hasLegendreDataAt_iff.mp h).2.2.1.of_le (by simp)
  have heq := (hasLegendreDataAt_iteratedDeriv_succ h 3).self_of_nhds
  rw [heq, (legendreCoeff_three_eq hℓ hθ).1, (legendreCoeff_three_eq hℓ hθ).2]

/-- Fourth derivative in the Frenet frame when `ℓ t₀ = 0` and `deriv θ t₀ = 0`. -/
theorem HasLegendreDataAt.iteratedDeriv_four_of_vanish {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) (hℓ : ℓ t₀ = 0) (hθ : deriv θ t₀ = 0) :
    iteratedDeriv 4 γ t₀ =
      iteratedDeriv 3 ℓ t₀ • unitTangent (θ t₀) +
        (3 * deriv ℓ t₀ * iteratedDeriv 2 θ t₀) • unitNormal (θ t₀) := by
  rw [h.iteratedDeriv_four, hℓ, hθ]; simp

/-- Fifth derivative in the Frenet frame when `ℓ t₀ = 0` and `deriv θ t₀ = 0`. -/
theorem HasLegendreDataAt.iteratedDeriv_five_of_vanish {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) (hℓ : ℓ t₀ = 0) (hθ : deriv θ t₀ = 0) :
    iteratedDeriv 5 γ t₀ =
      iteratedDeriv 4 ℓ t₀ • unitTangent (θ t₀) +
        (4 * deriv ℓ t₀ * iteratedDeriv 3 θ t₀ +
          6 * iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀) • unitNormal (θ t₀) := by
  have hℓ4 : ContDiffAt ℝ (4 : ℕ∞) ℓ t₀ := (hasLegendreDataAt_iff.mp h).2.1.of_le (by simp)
  have hθ4 : ContDiffAt ℝ (4 : ℕ∞) θ t₀ := (hasLegendreDataAt_iff.mp h).2.2.1.of_le (by simp)
  have heq := (hasLegendreDataAt_iteratedDeriv_succ h 4).self_of_nhds
  have hc := legendreCoeff_four_eq_of_vanish hℓ4 hθ4 hℓ hθ
  rw [heq, hc.1, hc.2]

/-! ### Lemma 2.2(i)–(iv): Legendre-Data Cusp Criteria -/

/-- Lemma 2.2(i): a frontal germ with Legendre data `(ℓ, θ)` is a `3/2`-cusp at `t₀` iff
`ℓ(t₀) = 0` and `ℓ'(t₀) θ'(t₀) ≠ 0`. -/
theorem HasLegendreDataAt.isCusp32At_iff {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    WaveFront.IsCusp32At γ t₀ ↔ ℓ t₀ = 0 ∧ deriv ℓ t₀ * deriv θ t₀ ≠ 0 := by
  have hγ : ContDiffAt ℝ ∞ γ t₀ := (hasLegendreDataAt_iff.mp h).1
  rw [WaveFront.isCusp32At_iff hγ.continuousAt, and_iff_right hγ, h.deriv_eq, smul_eq_zero,
    or_iff_left (unitTangent_ne_zero (θ t₀))]
  constructor
  · rintro ⟨hℓ0, hd2, hdet⟩
    rw [h.iteratedDeriv_two, hℓ0, zero_mul, zero_smul, add_zero] at hd2
    rw [← det2_eq_curveDet2, h.iteratedDeriv_two, h.iteratedDeriv_three, hℓ0] at hdet
    simp only [zero_mul, zero_smul, add_zero, sub_zero, det2_tangent_frame] at hdet
    exact ⟨hℓ0, mul_ne_zero (by simpa [smul_eq_zero] using hd2) (fun hz ↦ hdet (by simp [hz]))⟩
  · rintro ⟨hℓ0, hmul⟩
    obtain ⟨hℓ', hθ'⟩ := mul_ne_zero_iff.mp hmul
    refine ⟨hℓ0, ?_, ?_⟩
    · rw [h.iteratedDeriv_two, hℓ0, zero_mul, zero_smul, add_zero]
      exact smul_ne_zero hℓ' (unitTangent_ne_zero (θ t₀))
    · rw [← det2_eq_curveDet2, h.iteratedDeriv_two, h.iteratedDeriv_three, hℓ0]
      simp only [zero_mul, zero_smul, add_zero, sub_zero, det2_tangent_frame]
      exact mul_ne_zero hℓ' (mul_ne_zero (mul_ne_zero (by norm_num) hℓ') hθ')

/-- Lemma 2.2(ii): a frontal germ with Legendre data `(ℓ, θ)` is a `4/3`-cusp at `t₀` iff
`ℓ(t₀) = ℓ'(t₀) = 0` and `ℓ''(t₀) θ'(t₀) ≠ 0`. -/
theorem HasLegendreDataAt.isCusp43At_iff {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    WaveFront.IsCusp43At γ t₀ ↔
      ℓ t₀ = 0 ∧ deriv ℓ t₀ = 0 ∧ iteratedDeriv 2 ℓ t₀ * deriv θ t₀ ≠ 0 := by
  have hγ : ContDiffAt ℝ ∞ γ t₀ := (hasLegendreDataAt_iff.mp h).1
  rw [WaveFront.isCusp43At_iff hγ.continuousAt, and_iff_right hγ, h.deriv_eq, smul_eq_zero,
    or_iff_left (unitTangent_ne_zero (θ t₀))]
  constructor
  · rintro ⟨hℓ0, hd2, hd3, hdet⟩
    rw [h.iteratedDeriv_two, hℓ0, zero_mul, zero_smul, add_zero, smul_eq_zero] at hd2
    have hℓ1 : deriv ℓ t₀ = 0 := hd2.resolve_right (unitTangent_ne_zero (θ t₀))
    rw [h.iteratedDeriv_three, hℓ0, hℓ1] at hd3
    simp only [zero_mul, add_zero, sub_zero] at hd3
    have hℓ2 : iteratedDeriv 2 ℓ t₀ ≠ 0 := by simpa [smul_eq_zero] using hd3
    rw [← det2_eq_curveDet2, h.iteratedDeriv_three, h.iteratedDeriv_four, hℓ0, hℓ1] at hdet
    simp only [zero_mul, zero_smul, add_zero, sub_zero, mul_zero, det2_tangent_frame] at hdet
    exact ⟨hℓ0, hℓ1, mul_ne_zero hℓ2 (fun hz ↦ hdet (by simp [hz]))⟩
  · rintro ⟨hℓ0, hℓ1, hmul⟩
    obtain ⟨hℓ2, hθ'⟩ := mul_ne_zero_iff.mp hmul
    refine ⟨hℓ0, ?_, ?_, ?_⟩
    · rw [h.iteratedDeriv_two, hℓ0, hℓ1]; simp
    · rw [h.iteratedDeriv_three, hℓ0, hℓ1]; simp [hℓ2]
    · rw [← det2_eq_curveDet2, h.iteratedDeriv_three, h.iteratedDeriv_four, hℓ0, hℓ1]
      simp only [zero_mul, zero_smul, add_zero, sub_zero, mul_zero, det2_tangent_frame]
      exact mul_ne_zero hℓ2 (mul_ne_zero (mul_ne_zero (by norm_num) hℓ2) hθ')

/-- Lemma 2.2(iii): a frontal germ with Legendre data `(ℓ, θ)` is a `5/2`-cusp at `t₀` iff
`ℓ(t₀) = θ'(t₀) = 0`, `ℓ'(t₀) ≠ 0`, and `ℓ'(t₀) θ'''(t₀) - ℓ''(t₀) θ''(t₀) ≠ 0`. -/
theorem HasLegendreDataAt.isCusp52At_iff {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    WaveFront.IsCusp52At γ t₀ ↔
      ℓ t₀ = 0 ∧ deriv θ t₀ = 0 ∧ deriv ℓ t₀ ≠ 0 ∧
        deriv ℓ t₀ * iteratedDeriv 3 θ t₀ - iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀ ≠ 0 := by
  have hγ : ContDiffAt ℝ ∞ γ t₀ := (hasLegendreDataAt_iff.mp h).1
  rw [WaveFront.isCusp52At_iff hγ.continuousAt, and_iff_right hγ, h.deriv_eq, smul_eq_zero,
    or_iff_left (unitTangent_ne_zero (θ t₀))]
  constructor
  · rintro ⟨hℓ0, hd2, hdet23, hinv⟩
    rw [h.iteratedDeriv_two, hℓ0, zero_mul, zero_smul, add_zero] at hd2
    have hℓ1 : deriv ℓ t₀ ≠ 0 := by simpa [smul_eq_zero] using hd2
    rw [← det2_eq_curveDet2, h.iteratedDeriv_two, h.iteratedDeriv_three, hℓ0] at hdet23
    simp only [zero_mul, zero_smul, add_zero, sub_zero, det2_tangent_frame] at hdet23
    have hθ1 : deriv θ t₀ = 0 := by simpa [mul_eq_zero, hℓ1] using hdet23
    rw [WaveFront.cusp52JetInvariant_apply, ← det2_eq_curveDet2, ← det2_eq_curveDet2,
      h.iteratedDeriv_two, h.iteratedDeriv_three, h.iteratedDeriv_four_of_vanish hℓ0 hθ1,
      h.iteratedDeriv_five_of_vanish hℓ0 hθ1, hℓ0, hθ1] at hinv
    simp only [zero_mul, zero_smul, add_zero, sub_zero, mul_zero, det2_tangent_frame] at hinv
    have hinv' : 12 * deriv ℓ t₀ *
        (deriv ℓ t₀ * iteratedDeriv 3 θ t₀ - iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀) ≠
        0 := by convert hinv using 1; ring
    exact ⟨hℓ0, hθ1, hℓ1, (mul_ne_zero_iff.mp hinv').2⟩
  · rintro ⟨hℓ0, hθ1, hℓ1, hres⟩
    refine ⟨hℓ0, ?_, ?_, ?_⟩
    · rw [h.iteratedDeriv_two, hℓ0, hθ1]; simp [hℓ1]
    · rw [← det2_eq_curveDet2, h.iteratedDeriv_two, h.iteratedDeriv_three, hℓ0, hθ1]
      simp [det2_smul_left, det2_smul_right]
    · rw [WaveFront.cusp52JetInvariant_apply, ← det2_eq_curveDet2, ← det2_eq_curveDet2,
        h.iteratedDeriv_two, h.iteratedDeriv_three, h.iteratedDeriv_four_of_vanish hℓ0 hθ1,
        h.iteratedDeriv_five_of_vanish hℓ0 hθ1, hℓ0, hθ1]
      simp only [zero_mul, zero_smul, add_zero, sub_zero, mul_zero, det2_tangent_frame]
      have hne := mul_ne_zero (mul_ne_zero (by norm_num : (12 : ℝ) ≠ 0) hℓ1) hres
      convert hne using 1; ring

/-- Lemma 2.2(iv): a frontal germ with Legendre data `(ℓ, θ)` is a `5/3`-cusp at `t₀` iff
`ℓ(t₀) = ℓ'(t₀) = θ'(t₀) = 0` and `ℓ''(t₀) θ''(t₀) ≠ 0`. -/
theorem HasLegendreDataAt.isCusp53At_iff {γ : ℝ → ℝ²} {ℓ θ : ℝ → ℝ} {t₀ : ℝ}
    (h : HasLegendreDataAt γ ℓ θ t₀) :
    WaveFront.IsCusp53At γ t₀ ↔
      ℓ t₀ = 0 ∧ deriv ℓ t₀ = 0 ∧ deriv θ t₀ = 0 ∧
        iteratedDeriv 2 ℓ t₀ * iteratedDeriv 2 θ t₀ ≠ 0 := by
  have hγ : ContDiffAt ℝ ∞ γ t₀ := (hasLegendreDataAt_iff.mp h).1
  rw [WaveFront.isCusp53At_iff hγ.continuousAt, and_iff_right hγ, h.deriv_eq, smul_eq_zero,
    or_iff_left (unitTangent_ne_zero (θ t₀))]
  constructor
  · rintro ⟨hℓ0, hd2, hd3, hdet34, hdet35⟩
    rw [h.iteratedDeriv_two, hℓ0, zero_mul, zero_smul, add_zero, smul_eq_zero] at hd2
    have hℓ1 : deriv ℓ t₀ = 0 := hd2.resolve_right (unitTangent_ne_zero (θ t₀))
    rw [h.iteratedDeriv_three, hℓ0, hℓ1] at hd3
    simp only [zero_mul, zero_smul, add_zero, sub_zero, mul_zero] at hd3
    have hℓ2 : iteratedDeriv 2 ℓ t₀ ≠ 0 := by simpa [smul_eq_zero] using hd3
    rw [← det2_eq_curveDet2, h.iteratedDeriv_three, h.iteratedDeriv_four, hℓ0, hℓ1] at hdet34
    simp only [zero_mul, zero_smul, add_zero, sub_zero, mul_zero, det2_tangent_frame] at hdet34
    have hθ1 : deriv θ t₀ = 0 := by simpa [mul_eq_zero, hℓ2] using hdet34
    rw [← det2_eq_curveDet2, h.iteratedDeriv_three, h.iteratedDeriv_five_of_vanish hℓ0 hθ1,
      hℓ0, hℓ1, hθ1] at hdet35
    simp only [zero_mul, zero_smul, add_zero, zero_add, sub_zero, mul_zero,
      det2_tangent_frame] at hdet35
    exact ⟨hℓ0, hℓ1, hθ1, mul_ne_zero hℓ2 (fun hz ↦ hdet35 (by simp [hz]))⟩
  · rintro ⟨hℓ0, hℓ1, hθ1, hmul⟩
    obtain ⟨hℓ2, hθ2⟩ := mul_ne_zero_iff.mp hmul
    refine ⟨hℓ0, ?_, ?_, ?_, ?_⟩
    · rw [h.iteratedDeriv_two, hℓ0, hℓ1]; simp
    · rw [h.iteratedDeriv_three, hℓ0, hℓ1, hθ1]; simp [hℓ2]
    · rw [← det2_eq_curveDet2, h.iteratedDeriv_three, h.iteratedDeriv_four_of_vanish hℓ0 hθ1,
        hℓ0, hℓ1, hθ1]
      simp [det2_smul_left, det2_smul_right]
    · rw [← det2_eq_curveDet2, h.iteratedDeriv_three, h.iteratedDeriv_five_of_vanish hℓ0 hθ1,
        hℓ0, hℓ1, hθ1]
      simp only [zero_mul, zero_smul, add_zero, zero_add, sub_zero, mul_zero, det2_tangent_frame]
      exact mul_ne_zero hℓ2 (mul_ne_zero (mul_ne_zero (by norm_num) hℓ2) hθ2)

/-! ### Angular-Parameter Specializations (Orders 1 and 2) -/

private lemma deriv_add_const_self (θ₀ u₀ : ℝ) :
    deriv (fun u : ℝ ↦ u + θ₀) u₀ = 1 :=
  ((hasDerivAt_id u₀).add_const θ₀).deriv

/-- An angularly parametrized frontal germ carries canonical Legendre data `(ρ, u ↦ u + θ₀)`. -/
theorem HasAngularParamAt.hasLegendreDataAt {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    HasLegendreDataAt γ ρ (fun u ↦ u + θ₀) u₀ := by
  rw [hasAngularParamAt_iff] at h
  rw [hasLegendreDataAt_iff]
  exact ⟨h.1, h.2.1, contDiffAt_id.add contDiffAt_const, h.2.2⟩

/-- Every angularly parametrized frontal germ is a front at `u₀`. -/
theorem HasAngularParamAt.isFrontAt {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    IsFrontAt γ (unitNormal ∘ fun u ↦ u + θ₀) u₀ :=
  h.hasLegendreDataAt.isFrontAt_iff.mpr (Or.inr (by rw [deriv_add_const_self]; exact one_ne_zero))

/-- Regular-curve criterion in an angular parameter: `γ` is regular at `u₀` iff `ρ(u₀) ≠ 0`. -/
theorem HasAngularParamAt.isRegularCurveAt_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    WaveFront.IsRegularCurveAt γ u₀ ↔ ρ u₀ ≠ 0 := by
  rw [WaveFront.isRegularCurveAt_iff, and_iff_right (hasAngularParamAt_iff.mp h).1,
    h.hasLegendreDataAt.deriv_eq, ne_eq, smul_eq_zero, or_iff_left (unitTangent_ne_zero _)]

/-- `3/2`-cusp criterion in an angular parameter: `γ` has a `3/2`-cusp at `u₀` iff `ρ(u₀) = 0`
and `ρ'(u₀) ≠ 0`. -/
theorem HasAngularParamAt.isCusp32At_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    WaveFront.IsCusp32At γ u₀ ↔ ρ u₀ = 0 ∧ deriv ρ u₀ ≠ 0 := by
  rw [h.hasLegendreDataAt.isCusp32At_iff, deriv_add_const_self, mul_one]

/-- Vanishing-order characterization of a `3/2`-cusp in an angular parameter: `γ` has a
`3/2`-cusp at `u₀` iff `ρ` vanishes to exact order `1` at `u₀`. -/
theorem HasAngularParamAt.isCusp32At_iff_vanishingOrder {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    WaveFront.IsCusp32At γ u₀ ↔ ContDiff.HasVanishingOrderAt ρ u₀ 1 := by
  rw [h.isCusp32At_iff, ContDiff.hasVanishingOrderAt_iff, iteratedDeriv_one]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun k hk ↦ ?_, h1⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simpa [iteratedDeriv_zero] using h0
  · rintro ⟨hvan, h1⟩
    exact ⟨by simpa [iteratedDeriv_zero] using hvan 0 Nat.zero_lt_one, h1⟩

/-- `4/3`-cusp criterion in an angular parameter: `γ` has a `4/3`-cusp at `u₀` iff
`ρ(u₀) = ρ'(u₀) = 0` and `ρ''(u₀) ≠ 0`. -/
theorem HasAngularParamAt.isCusp43At_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    WaveFront.IsCusp43At γ u₀ ↔ ρ u₀ = 0 ∧ deriv ρ u₀ = 0 ∧ iteratedDeriv 2 ρ u₀ ≠ 0 := by
  rw [h.hasLegendreDataAt.isCusp43At_iff, deriv_add_const_self, mul_one]

/-- Vanishing-order characterization of a `4/3`-cusp in an angular parameter: `γ` has a
`4/3`-cusp at `u₀` iff `ρ` vanishes to exact order `2` at `u₀`. -/
theorem HasAngularParamAt.isCusp43At_iff_vanishingOrder {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ u₀ : ℝ}
    (h : HasAngularParamAt γ ρ θ₀ u₀) :
    WaveFront.IsCusp43At γ u₀ ↔ ContDiff.HasVanishingOrderAt ρ u₀ 2 := by
  rw [h.isCusp43At_iff, ContDiff.hasVanishingOrderAt_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k hk ↦ ?_, h2⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa [iteratedDeriv_zero] using h0
    · simpa [iteratedDeriv_one] using h1
  · rintro ⟨hvan, h2⟩
    exact ⟨by simpa [iteratedDeriv_zero] using hvan 0 (by decide),
      by simpa [iteratedDeriv_one] using hvan 1 (by decide), h2⟩

end Papers.arxiv_2609_14653
