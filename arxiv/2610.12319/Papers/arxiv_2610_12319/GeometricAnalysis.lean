module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2610_12319.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Geometric Analysis of the Fixed-Parameter Slow-Fast Allee Model

Normal hyperbolicity of the critical manifolds `S₀⁰` and `S₀¹`, derivation of the reduced flow
on `S₀⁰` and `S₀¹ \ {F}`, stability classification of the equilibria `O`, `P₁`, `P₂`, and `S`,
edge-case remarks on degeneracy (`\phi = 1 = a`), fold separation of `P₁, P₂`, singular Hopf /
transcritical thresholds at `\phi_{\min}` and `\phi_{\max}`, and 2D bistability of `O` and `S`
under the full slow and fast flows for all `\varepsilon > 0`.

## Main declarations

- `Papers.arxiv_2610_12319.layerFastRHS`, `layerFastDerivU`, `lem1_normalHyperbolicity`,
  `lem1_foldPoint_globalMax`: Lemma 1.
- `Papers.arxiv_2610_12319.reducedPredatorFlow`, `reducedPreyFlow`: reduced vector fields on
  `S₀⁰` and `S₀¹ \ {F}`.
- `Papers.arxiv_2610_12319.prop1_reducedFlow_critManifold0`,
  `prop1_reducedFlow_critManifold1`, `prop1_lift_critManifold1`: Proposition 1.
- `Papers.arxiv_2610_12319.prop2_stability_O`, `prop2_stability_P1`, `prop2_stability_P2`,
  `prop2_stability_S`: Proposition 2.
- `Papers.arxiv_2610_12319.remark_intersection_outside_nonneg`, `remark_degenerate_case`,
  `remark_Pi_ne_foldPoint`, `remark_eqS_foldPoint_iff`, `remark_eqS_eq_eqP2_iff`: edge-case and
  bifurcation remarks.
- `Papers.arxiv_2610_12319.slowVecField_bistable`, `fastVecField_bistable`: 2D bistability of
  `O` and `S` for `\phi \in (\phi_{\min}, \phi_{\max})` and `\varepsilon > 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Section 3 and
Appendix A.1–A.3:
- Lemma 1.
- Proposition 1 (`\label{prop-1}`, `\eqref{eq-5}`).
- Proposition 2.
- Remarks at lines 174–176 and 200–206, and 2D bistability at lines 208–211.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2610_12319

/-! ### 1. Lemma 1: Normal Hyperbolicity and the Fold Point -/

section Lemma1

/-- Fast prey right-hand side `u (1 - \phi u)(u - a) - u v` of the layer problem `\eqref{eq-4}`. -/
def layerFastRHS (a φ u v : ℝ) : ℝ :=
  u * (1 - φ * u) * (u - a) - u * v

theorem layerFastRHS_def (a φ u v : ℝ) :
    layerFastRHS a φ u v = u * (1 - φ * u) * (u - a) - u * v := rfl

/-- Partial derivative `\partial_u (u') = (1 - \phi u)(u - a) + u (1 + a \phi - 2 \phi u) - v`. -/
def layerFastDerivU (a φ u v : ℝ) : ℝ :=
  (1 - φ * u) * (u - a) + u * (1 + a * φ - 2 * φ * u) - v

theorem layerFastDerivU_def (a φ u v : ℝ) :
    layerFastDerivU a φ u v = (1 - φ * u) * (u - a) + u * (1 + a * φ - 2 * φ * u) - v := rfl

theorem hasDerivAt_layerFastRHS (a φ u v : ℝ) :
    HasDerivAt (fun x ↦ layerFastRHS a φ x v) (layerFastDerivU a φ u v) u := by
  have hpoly : (fun x : ℝ ↦ layerFastRHS a φ x v) =
      fun x ↦ x * (1 - φ * x) * (x - a) - x * v := rfl
  rw [hpoly]
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - φ * x)) (1 - 2 * φ * u) u := by
    have hmul := (hasDerivAt_id' u).mul
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_const u φ).mul (hasDerivAt_id' u)))
    refine hmul.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have h2 := h1.mul ((hasDerivAt_id' u).sub_const a)
  have h3 := h2.sub ((hasDerivAt_id' u).mul_const v)
  refine h3.congr_deriv ?_
  rw [layerFastDerivU_def]
  ring

theorem layerFastDerivU_on_critManifold0 {a φ v : ℝ} :
    layerFastDerivU a φ 0 v = -a - v := by
  simp [layerFastDerivU]

theorem layerFastDerivU_on_critManifold1 {a φ u : ℝ} :
    layerFastDerivU a φ u (critGraph a φ u) = u * (1 + a * φ - 2 * φ * u) := by
  rw [layerFastDerivU_def, critGraph_def]
  ring

/-- Global maximum property of the parabola `v = (1 - \phi u)(u - a)` at the fold point `F`. -/
theorem lem1_foldPoint_globalMax {a φ : ℝ} (hφ : 0 < φ) (u : ℝ) :
    critGraph a φ u ≤ foldV a φ ∧ (critGraph a φ u = foldV a φ ↔ u = foldU a φ) := by
  have hdiff : foldV a φ - critGraph a φ u = φ * (u - foldU a φ) ^ 2 := by
    rw [foldV_def, foldU_def, critGraph_def]
    field_simp [hφ.ne']
    ring
  constructor
  · have hnonneg : 0 ≤ φ * (u - foldU a φ) ^ 2 := mul_nonneg hφ.le (sq_nonneg _)
    linarith
  · constructor
    · intro heq
      have h0 : φ * (u - foldU a φ) ^ 2 = 0 := by linarith
      have hsq : (u - foldU a φ) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hφ.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro rfl
      exact critGraph_foldU hφ.ne'

/-- Normal hyperbolicity of `S₀ = S₀⁰ ∪ S₀¹` under the layer problem `u' = u(1 - φu)(u - a) - uv`,
`v' = 0`:
1. `S₀⁰` is normally attracting (`∂_u (u') < 0`) everywhere on `S₀⁰` for `a > 0`.
2. On `S₀¹` with `u > 0`, `S₀¹` is normally repelling (`> 0`) for `u < u_F`, normally attracting
   (`< 0`) for `u > u_F`, and loses hyperbolicity (`= 0`) at `F = (u_F, v_F)` (plus the
   intersection `(0, -a)` outside `ℝ₊²`). -/
theorem lem1_normalHyperbolicity {a φ : ℝ} (ha0 : 0 < a) (hφ0 : 0 < φ) :
    (∀ z ∈ critManifold0, layerFastDerivU a φ z.1 z.2 < 0) ∧
    (∀ z ∈ critManifold1 a φ, 0 < z.1 →
      (z.1 < foldU a φ → 0 < layerFastDerivU a φ z.1 z.2) ∧
      (foldU a φ < z.1 → layerFastDerivU a φ z.1 z.2 < 0) ∧
      (z.1 = foldU a φ → layerFastDerivU a φ z.1 z.2 = 0)) ∧
    layerFastDerivU a φ 0 (-a) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ hz
    simp only [mem_critManifold0_iff] at hz
    rw [hz.2, layerFastDerivU_on_critManifold0]
    linarith [hz.1]
  · rintro ⟨u, v⟩ hz hu_pos
    simp only [mem_critManifold1_iff] at hz
    have hv : v = critGraph a φ u := by rw [critGraph_def]; exact hz.2.2
    rw [hv, layerFastDerivU_on_critManifold1]
    have hfac : 1 + a * φ - 2 * φ * u = 2 * φ * (foldU a φ - u) := by
      rw [foldU_def]
      field_simp [hφ0.ne']
    rw [hfac]
    refine ⟨fun hlt ↦ mul_pos hu_pos (mul_pos (by positivity) (by linarith)),
      fun hgt ↦ mul_neg_of_pos_of_neg hu_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)),
      fun heq ↦ by dsimp only at heq; simp [heq]⟩
  · rw [layerFastDerivU_def]
    ring

end Lemma1

/-! ### 2. Proposition 1: Reduced Flows on `S₀⁰` and `S₀¹` -/

section Proposition1

/-- Reduced flow on `S₀⁰`: `\dot v = -v` (`\eqref{eq-5a}`). -/
def reducedPredatorFlow (v : ℝ) : ℝ := -v

theorem reducedPredatorFlow_def (v : ℝ) : reducedPredatorFlow v = -v := rfl

/-- Reduced flow on `S₀¹ \ {F}` parameterized by `u` (`\eqref{eq-5b}`). -/
noncomputable def reducedPreyFlow (a φ u : ℝ) : ℝ :=
  (u - a) * ((1 - φ * u) * (u - 1)) / (1 + a * φ - 2 * φ * u)

theorem reducedPreyFlow_def (a φ u : ℝ) :
    reducedPreyFlow a φ u = (u - a) * ((1 - φ * u) * (u - 1)) / (1 + a * φ - 2 * φ * u) := rfl

/-- Along `S₀⁰`, the reduced problem `\eqref{eq-2}` is `\dot v = -v` (`\eqref{eq-5a}`). -/
theorem prop1_reducedFlow_critManifold0 {a : ℝ} (v : ℝ → ℝ) (τ : ℝ) :
    ((0 : ℝ) = (0 : ℝ) * (1 - 0) * (0 - a) - 0 * v τ ∧ deriv v τ = v τ * (0 - 1)) ↔
    deriv v τ = reducedPredatorFlow (v τ) := by
  simp [reducedPredatorFlow_def]

/-- Along a differentiable curve `(u(\tau), v(\tau)) \in S₀¹ \ {F}` satisfying `\dot v = v(u - 1)`
from `\eqref{eq-2}`, `u` satisfies
`\dot u = (u - a)(1 - \phi u)(u - 1) / (1 + a \phi - 2 \phi u)` (`\eqref{eq-5b}`). -/
theorem prop1_reducedFlow_critManifold1 {a φ : ℝ} {u v : ℝ → ℝ} {s : Set ℝ} {τ : ℝ}
    (hs_uniq : UniqueDiffWithinAt ℝ s τ)
    (hcurve : ∀ t ∈ s, v t = critGraph a φ (u t))
    (hdiff : HasDerivWithinAt u (deriv u τ) s τ)
    (hnonfold : 1 + a * φ - 2 * φ * u τ ≠ 0)
    (hτ : τ ∈ s) :
    HasDerivWithinAt v ((1 + a * φ - 2 * φ * u τ) * deriv u τ) s τ ∧
    (HasDerivWithinAt v (v τ * (u τ - 1)) s τ ↔
      deriv u τ = reducedPreyFlow a φ (u τ)) := by
  have hcomp : HasDerivWithinAt (fun t ↦ critGraph a φ (u t))
      (((1 - φ * u τ) - φ * (u τ - a)) * deriv u τ) s τ := by
    simp only [critGraph_def]
    have h1 := ((hasDerivWithinAt_const τ s (1 : ℝ)).sub (hdiff.const_mul φ))
    have h2 := hdiff.sub_const a
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hv_deriv : HasDerivWithinAt v ((1 + a * φ - 2 * φ * u τ) * deriv u τ) s τ := by
    have hcongr := hcomp.congr (fun t ht ↦ hcurve t ht) (hcurve τ hτ)
    refine hcongr.congr_deriv ?_
    ring
  refine ⟨hv_deriv, ?_⟩
  constructor
  · intro hv_ode
    have heq : (1 + a * φ - 2 * φ * u τ) * deriv u τ = v τ * (u τ - 1) :=
      (hv_deriv.derivWithin hs_uniq).symm.trans (hv_ode.derivWithin hs_uniq)
    rw [hcurve τ hτ, critGraph_def] at heq
    rw [reducedPreyFlow_def, eq_div_iff hnonfold]
    linarith
  · intro hdu
    refine hv_deriv.congr_deriv ?_
    rw [hdu, reducedPreyFlow_def, hcurve τ hτ, critGraph_def]
    calc (1 + a * φ - 2 * φ * u τ) *
          ((u τ - a) * ((1 - φ * u τ) * (u τ - 1)) / (1 + a * φ - 2 * φ * u τ))
        = (u τ - a) * ((1 - φ * u τ) * (u τ - 1)) := mul_div_cancel₀ _ hnonfold
      _ = (1 - φ * u τ) * (u τ - a) * (u τ - 1) := by ring

/-- Conversely, any curve `u(\tau)` solving the 1D reduced ODE `\dot u = reducedPreyFlow a \phi u`
lifts via `v(\tau) = (1 - \phi u(\tau))(u(\tau) - a)` to a solution of the reduced problem
`\eqref{eq-2}` on `S₀¹`. -/
theorem prop1_lift_critManifold1 {a φ : ℝ} {u : ℝ → ℝ} {s : Set ℝ}
    (hu : IsIntegralCurveOn u (fun _ x ↦ reducedPreyFlow a φ x) s)
    (hnonfold : ∀ τ ∈ s, 1 + a * φ - 2 * φ * u τ ≠ 0) :
    ∀ τ ∈ s,
      (0 : ℝ) = u τ * (1 - φ * u τ) * (u τ - a) - u τ * critGraph a φ (u τ) ∧
      HasDerivWithinAt (fun t ↦ critGraph a φ (u t))
        (critGraph a φ (u τ) * (u τ - 1)) s τ := by
  intro τ hτ
  constructor
  · rw [critGraph_def]; ring
  · have hdiff := hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hu τ hτ)
    simp only [critGraph_def]
    have h1 := ((hasDerivWithinAt_const τ s (1 : ℝ)).sub (hdiff.const_mul φ))
    have h2 := hdiff.sub_const a
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    dsimp only
    rw [reducedPreyFlow_def]
    calc (0 - φ * ((u τ - a) * ((1 - φ * u τ) * (u τ - 1)) / (1 + a * φ - 2 * φ * u τ))) *
            (u τ - a) +
          (1 - φ * u τ) * ((u τ - a) * ((1 - φ * u τ) * (u τ - 1)) / (1 + a * φ - 2 * φ * u τ))
        = (1 + a * φ - 2 * φ * u τ) *
            ((u τ - a) * ((1 - φ * u τ) * (u τ - 1)) / (1 + a * φ - 2 * φ * u τ)) := by ring
      _ = (u τ - a) * ((1 - φ * u τ) * (u τ - 1)) := mul_div_cancel₀ _ (hnonfold τ hτ)
      _ = (1 - φ * u τ) * (u τ - a) * (u τ - 1) := by ring

end Proposition1

/-! ### 3. Proposition 2: Stability of Singular Equilibria and Remarks -/

section Proposition2

theorem foldU_bounds_of_unit {a φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    a < foldU a φ ∧ foldU a φ < φ⁻¹ := by
  have haφ : a * φ < 1 := by nlinarith
  constructor
  · rw [foldU_def, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [foldU_def, div_lt_iff₀ (by positivity)]
    have h1 : φ⁻¹ * (2 * φ) = 2 := by field_simp [hφ0.ne']
    linarith

theorem foldU_vs_one {a φ : ℝ} (ha1 : a < 1) (hφ0 : 0 < φ) :
    (φ < phiMin a ↔ 1 < foldU a φ) ∧
    (phiMin a < φ ↔ foldU a φ < 1) ∧
    (φ = phiMin a ↔ foldU a φ = 1) := by
  rw [phiMin_def, foldU_def]
  have h2a : 0 < 2 - a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_eq_one_div, lt_div_iff₀ h2a, one_lt_div (by positivity)]
    constructor <;> intro h <;> nlinarith
  · rw [inv_eq_one_div, div_lt_iff₀ h2a, div_lt_one (by positivity)]
    constructor <;> intro h <;> nlinarith
  · constructor
    · intro h
      rw [h]
      field_simp [h2a.ne']
      ring
    · intro h
      have hmul : 1 + a * φ = 2 * φ := (div_eq_one_iff_eq (by positivity)).mp h
      have hφ_eq : φ * (2 - a) = 1 := by linarith
      exact eq_inv_of_mul_eq_one_left hφ_eq

/-- 1D scalar ODE asymptotic stability on `ℝ`: if `f(x₀) = 0` and `(x - x₀) * f x ≤ -c * (x - x₀)^2`
on a neighborhood of `x₀` with `c > 0`, then `x₀` is locally asymptotically stable under `f`. -/
private lemma scalar_attracting_of_quad_neg {f : ℝ → ℝ} {x₀ c : ℝ} (hc : 0 < c)
    (hf0 : f x₀ = 0)
    (hf_lin : ∀ᶠ x in 𝓝 x₀, (x - x₀) * f x ≤ -c * (x - x₀) ^ 2) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hf_lin
  have hbound : ∀ x : ℝ, |x - x₀| < ρ → (x - x₀) * f x ≤ -c * (x - x₀) ^ 2 := fun x hx ↦
    hρ_sub (by simpa [Real.dist_eq] using hx)
  have htrap : ∀ (δ : ℝ) (T : ℝ) (x : ℝ → ℝ), 0 < δ → δ ≤ ρ → 0 ≤ T →
      |x 0 - x₀| < δ →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, (x t - x₀) ^ 2 < δ ^ 2 := by
    intro δ T x hδ hδρ hT hx0 hx_deriv t ht
    have hB_lt : (x 0 - x₀) ^ 2 < δ ^ 2 :=
      sq_lt_sq' (by linarith [abs_lt.mp hx0]) (abs_lt.mp hx0).2
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · rcases eq_of_le_of_ge ht.1 ht.2 with rfl
      exact hB_lt
    let B : ℝ := (δ ^ 2 + (x 0 - x₀) ^ 2) / 2
    have h0B : (x 0 - x₀) ^ 2 < B := by dsimp [B]; linarith
    have hBδ : B < δ ^ 2 := by dsimp [B]; linarith
    have hx_cont : ContinuousOn x (Icc 0 T) := fun s hs ↦ (hx_deriv s hs).continuousWithinAt
    have hcont : ContinuousOn (fun s ↦ (x s - x₀) ^ 2) (Icc 0 T) :=
      (hx_cont.sub continuousOn_const).pow 2
    by_contra hnot
    let K : Set ℝ := Icc 0 T ∩ (fun s ↦ (x s - x₀) ^ 2) ⁻¹' Ici B
    have hK_ne : K.Nonempty := ⟨t, ht, hBδ.le.trans (not_lt.mp hnot)⟩
    have hK_closed : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf K
    have ht₁_mem : t₁ ∈ K := hK_closed.csInf_mem hK_ne ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_le : ∀ s ∈ K, t₁ ≤ s := fun s hs ↦ csInf_le ⟨0, fun _ hs' ↦ hs'.1.1⟩ hs
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with heq | hpos
      · exfalso
        have : B ≤ (x 0 - x₀) ^ 2 := heq ▸ ht₁_mem.2
        linarith
      · exact hpos
    have hpre_lt : ∀ s ∈ Ico 0 t₁, (x s - x₀) ^ 2 < B := fun s hs ↦ by
      by_contra hge
      push Not at hge
      have hmem : s ∈ K := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩
      linarith [ht₁_le s hmem, hs.2]
    have hxt₁_eq : (x t₁ - x₀) ^ 2 = B := by
      apply le_antisymm _ ht₁_mem.2
      have htend : Tendsto (fun s ↦ (x s - x₀) ^ 2) (𝓝[<] t₁) (𝓝 ((x t₁ - x₀) ^ 2)) :=
        (hcont t₁ ht₁_mem.1).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT ht₁_pos)
            fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩))
      exact le_of_tendsto htend
        (mem_of_superset (Ico_mem_nhdsLT ht₁_pos) fun s hs ↦ (hpre_lt s hs).le)
    -- Every `s ∈ [0, t₁]` satisfies `(x s - x₀)^2 ≤ B < δ^2 ≤ ρ^2`, so `|x s - x₀| < ρ`,
    -- making `s ↦ (x s - x₀)^2` antitone on `[0, t₁]` and forcing `B ≤ (x 0 - x₀)^2 < B`.
    have hnonpos_all : ∀ s ∈ Icc 0 t₁,
        (x s - x₀) ^ 2 ≤ B := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hxt₁_eq.le
      · exact (hpre_lt s ⟨hs.1, hlt⟩).le
    have hanti : AntitoneOn (fun s ↦ (x s - x₀) ^ 2) (Icc 0 t₁) := by
      have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₁_mem.1.2
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ 2 * (x s - x₀) * f (x s))
        (convex_Icc 0 t₁) (hcont.mono hsub) ?_ fun s hs ↦ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hIoo : Ioo 0 t₁ ⊆ Icc 0 T := fun u hu ↦ hsub ⟨hu.1.le, hu.2.le⟩
        have hd := ((hx_deriv s (hsub ⟨hs.1.le, hs.2.le⟩)).sub_const x₀).pow 2
        have hda := hd.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hIoo)
        refine hda.hasDerivWithinAt.congr_deriv ?_
        ring
      · rw [interior_Icc] at hs
        have hs_leB : (x s - x₀) ^ 2 < δ ^ 2 :=
          lt_of_le_of_lt (hnonpos_all s ⟨hs.1.le, hs.2.le⟩) hBδ
        have hs_abs : |x s - x₀| < ρ := by
          have : |x s - x₀| < δ := by rwa [← abs_of_pos hδ, ← sq_lt_sq]
          exact this.trans_le hδρ
        have hquad := hbound (x s) hs_abs
        nlinarith [sq_nonneg (x s - x₀)]
    have hcomp := hanti ⟨le_rfl, ht₁_mem.1.1⟩ ⟨ht₁_mem.1.1, le_rfl⟩ ht₁_mem.1.1
    linarith [h0B, hxt₁_eq]
  have hexp : ∀ (δ : ℝ) (x : ℝ → ℝ), 0 < δ → δ ≤ ρ → |x 0 - x₀| < δ →
      (∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Ici 0) t) →
      ∀ t ≥ 0, (x t - x₀) ^ 2 ≤ (x 0 - x₀) ^ 2 * Real.exp (-2 * c * t) := by
    intro δ x hδ hδρ hx0 hx_deriv t ht
    have hx_sub : ∀ s ∈ Icc 0 t, (x s - x₀) ^ 2 < δ ^ 2 :=
      htrap δ t x hδ hδρ ht hx0 (fun s hs ↦ (hx_deriv s hs.1).mono Icc_subset_Ici_self)
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * c * s) * (x s - x₀) ^ 2
    have hcont_x : ContinuousOn x (Icc 0 t) :=
      fun s hs ↦ ((hx_deriv s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
    have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
      ((continuous_const.mul continuous_id).rexp.continuousOn).mul
        ((hcont_x.sub continuousOn_const).pow 2)
    have hanti : AntitoneOn ψ (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ 2 * Real.exp (2 * c * s) * ((x s - x₀) * f (x s) + c * (x s - x₀) ^ 2))
        (convex_Icc 0 t) hψ_cont ?_ fun s hs ↦ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hIoo : Ioo 0 t ⊆ Ici 0 := fun u hu ↦ hu.1.le
        have hx_da : HasDerivAt x (f (x s)) s :=
          (hx_deriv s hs.1.le).hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hIoo)
        have hsq := (hx_da.sub_const x₀).pow 2
        have hex := ((hasDerivAt_id' s).const_mul (2 * c)).exp
        refine (hex.mul hsq).hasDerivWithinAt.congr_deriv ?_
        simp only [Pi.pow_apply]
        ring
      · rw [interior_Icc] at hs
        have hs_lt : |x s - x₀| < ρ := by
          have : |x s - x₀| < δ := by
            rw [← abs_of_pos hδ, ← sq_lt_sq]
            exact hx_sub s ⟨hs.1.le, hs.2.le⟩
          exact this.trans_le hδρ
        have hquad := hbound (x s) hs_lt
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith)
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp
    · have hle : (x t - x₀) ^ 2 * Real.exp (2 * c * t) ≤ (x 0 - x₀) ^ 2 := by
        simpa [ψ, mul_zero, Real.exp_zero, one_mul, mul_comm] using
          hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      have hle' : Real.exp (2 * c * t) * (x t - x₀) ^ 2 ≤
          Real.exp (2 * c * t) * ((x 0 - x₀) ^ 2 * Real.exp (-2 * c * t)) := by
        calc
          Real.exp (2 * c * t) * (x t - x₀) ^ 2 ≤ (x 0 - x₀) ^ 2 := by
            simpa [mul_comm] using hle
          _ = Real.exp (2 * c * t) * ((x 0 - x₀) ^ 2 * Real.exp (-2 * c * t)) := by
            rw [mul_left_comm, ← Real.exp_add, show 2 * c * t + -2 * c * t = 0 by ring,
              Real.exp_zero, mul_one]
      exact le_of_mul_le_mul_left hle' (Real.exp_pos (2 * c * t))
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, ρ, hρ, fun x hx hx0 ↦ ?_⟩
  · refine ⟨min ε ρ, lt_min hε hρ, fun T hT x hx hx0 t ht ↦ ?_⟩
    have hlt := htrap (min ε ρ) T x (lt_min hε hρ) (min_le_right _ _) hT
      (by simpa [Real.norm_eq_abs] using hx0) (fun s hs ↦ hx.hasDerivWithinAt hs) t ht
    have habs : |x t - x₀| < min ε ρ := by
      rw [← abs_of_pos (lt_min hε hρ), ← sq_lt_sq]
      exact hlt
    simpa [Real.norm_eq_abs] using habs.trans_le (min_le_left _ _)
  · have hbd : ∀ t ≥ 0, (x t - x₀) ^ 2 ≤ (x 0 - x₀) ^ 2 * Real.exp (-2 * c * t) :=
      hexp ρ x hρ le_rfl (by simpa [Real.norm_eq_abs] using hx0)
        (fun t ht ↦ hx.hasDerivWithinAt ht)
    have hnorm_sq : Tendsto (fun t ↦ (x 0 - x₀) ^ 2 * Real.exp (-2 * c * t)) atTop (𝓝 0) := by
      have h_lin : Tendsto (fun t ↦ (-2 * c) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h_lin).const_mul ((x 0 - x₀) ^ 2)
    have hsq_tend : Tendsto (fun t ↦ (x t - x₀) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (eventually_ge_atTop 0 |>.mono hbd)
    have habs_tend : Tendsto (fun t ↦ |x t - x₀|) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun t ↦ √((x t - x₀) ^ 2)) atTop (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      simpa [Real.sqrt_sq_eq_abs] using hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)

private lemma scalar_attracting_of_deriv_neg {f : ℝ → ℝ} {x₀ k : ℝ} (hk : k < 0)
    (hf0 : f x₀ = 0) (hf' : HasDerivAt f k x₀) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  have hslope : ∀ᶠ x in 𝓝[≠] x₀, slope f x₀ x < k / 2 :=
    (hasDerivAt_iff_tendsto_slope.mp hf').eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at hslope
  refine scalar_attracting_of_quad_neg (c := -k / 2) (by linarith) hf0 ?_
  refine hslope.mono fun x hx ↦ ?_
  rcases eq_or_ne x x₀ with rfl | hne
  · simp [hf0]
  · have hsl : (f x - 0) / (x - x₀) < k / 2 := by
      simpa [slope_def_field, hf0] using hx hne
    have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg _
    have hmul : (x - x₀) * f x = (x - x₀) ^ 2 * ((f x - 0) / (x - x₀)) := by
      field_simp [sub_ne_zero.mpr hne]
      ring
    rw [hmul]
    calc
      (x - x₀) ^ 2 * ((f x - 0) / (x - x₀)) ≤ (x - x₀) ^ 2 * (k / 2) :=
        mul_le_mul_of_nonneg_left hsl.le hsq
      _ = -(-k / 2) * (x - x₀) ^ 2 := by ring

private noncomputable def mat2 (m00 m01 m10 m11 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then m00 else m01) else (if j = 0 then m10 else m11)

private lemma mat2_trace (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11).trace = m00 + m11 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, mat2]

private lemma mat2_det (m00 m01 m10 m11 : ℝ) :
    (mat2 m00 m01 m10 m11).det = m00 * m11 - m01 * m10 := by
  simp [Matrix.det_fin_two, mat2]

private lemma prodMatrixCLM_mat2 (m00 m01 m10 m11 : ℝ) :
    ODE.prodMatrixCLM (mat2 m00 m01 m10 m11) =
      ((m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp [ODE.prodMatrixCLM_apply, mat2]

private lemma scalar_repelling_of_contDiffAt_deriv_pos {f : ℝ → ℝ} {x₀ k : ℝ} (hk : 0 < k)
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf' : HasDerivAt f k x₀) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ (f z.1, -z.2)
  have hF0 : F (x₀, 0) = 0 := by simp [F, hf0]
  have hF_c1 : ContDiffAt ℝ 1 F (x₀, 0) :=
    (hf_c1.comp (x₀, 0) contDiffAt_fst).prodMk contDiffAt_snd.neg
  let M : Matrix (Fin 2) (Fin 2) ℝ := mat2 k 0 0 (-1)
  have hF' : HasFDerivAt F (ODE.prodMatrixCLM M) (x₀, 0) := by
    rw [prodMatrixCLM_mat2]
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ f z.1)
        (k • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x₀, 0) := by
      have hc := hf'.hasFDerivAt.comp (x₀, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
      simp [smul_eq_mul]
      ring
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ -z.2)
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x₀, 0) := by
      refine (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, 0))).neg.congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ ?_)
      simp
    exact h1.prodMk h2
  have hM_det : M.det < 0 := by rw [mat2_det]; linarith
  have hnot : ¬ ODE.IsLyapunovStable F (x₀, 0) :=
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg hF0 hF_c1 hF' hM_det
  intro hstab
  apply hnot
  refine ⟨hF0, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hstab₁⟩ := hstab.2 ε hε
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun T hT γ hγ hγ0 t ht ↦ ?_⟩
  have hx1 : ODE.IsLocalForwardODESol f univ (γ 0).1 T (fun s ↦ (γ s).1) := by
    refine ⟨hγ.nonneg, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt
      s (hγ.hasDerivWithinAt hs)
    exact hd.congr_deriv (by simp [F])
  have h0_fst : ‖(γ 0).1 - x₀‖ < δ₁ := by
    calc
      ‖(γ 0).1 - x₀‖ ≤ ‖γ 0 - (x₀, 0)‖ := le_max_left _ _
      _ < min δ₁ ε := hγ0
      _ ≤ δ₁ := min_le_left _ _
  have h1_lt : |(γ t).1 - x₀| < ε := by
    simpa [Real.norm_eq_abs] using hstab₁ T hT (fun s ↦ (γ s).1) hx1 h0_fst t ht
  have hy_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun u ↦ (γ u).2 ^ 2) (-2 * (γ s).2 ^ 2) (Icc 0 T) s := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun u ↦ (γ u).2) (-(γ s).2) (Icc 0 T) s :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt
        s (hγ.hasDerivWithinAt hs)).congr_deriv (by simp [F])
    have hpow := hd.pow 2
    refine hpow.congr_deriv ?_
    ring
  have hy_nonneg : ∀ s ∈ Icc 0 T, ContinuousWithinAt (fun u ↦ (γ u).2 ^ 2) (Icc 0 T) s :=
    fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have hanti : AntitoneOn (fun u ↦ (γ u).2 ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ -2 * (γ s).2 ^ 2) (convex_Icc 0 T) hy_nonneg ?_ fun s _ ↦ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hy_deriv s ⟨hs.1.le, hs.2.le⟩).mono interior_subset
    · nlinarith [sq_nonneg (γ s).2]
  have h0_snd : |(γ 0).2| < ε := by
    have hle : |(γ 0).2 - 0| ≤ ‖γ 0 - (x₀, 0)‖ := le_max_right _ _
    simp only [sub_zero] at hle
    exact hle.trans_lt (hγ0.trans_le (min_le_right _ _))
  have hy_sq : (γ t).2 ^ 2 ≤ (γ 0).2 ^ 2 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have h2_lt : |(γ t).2| < ε := by
    have hsq_lt : (γ t).2 ^ 2 < ε ^ 2 :=
      hy_sq.trans_lt (sq_lt_sq' (by linarith [abs_lt.mp h0_snd]) (abs_lt.mp h0_snd).2)
    rwa [← abs_of_pos hε, ← sq_lt_sq]
  exact max_lt h1_lt (by simpa [Real.norm_eq_abs] using h2_lt)

private lemma reducedPreyFlow_contDiffAt {a φ u₀ : ℝ}
    (hden : 1 + a * φ - 2 * φ * u₀ ≠ 0) :
    ContDiffAt ℝ 1 (reducedPreyFlow a φ) u₀ := by
  have hfun : reducedPreyFlow a φ =
      fun u ↦ (u - a) * ((1 - φ * u) * (u - 1)) / (1 + a * φ - 2 * φ * u) := by
    ext u; exact reducedPreyFlow_def a φ u
  rw [hfun]
  have hnum : ContDiffAt ℝ 1 (fun u : ℝ ↦ (u - a) * ((1 - φ * u) * (u - 1))) u₀ :=
    (contDiffAt_id.sub contDiffAt_const).mul
      (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).mul
        (contDiffAt_id.sub contDiffAt_const))
  have hden_cd : ContDiffAt ℝ 1 (fun u : ℝ ↦ 1 + a * φ - 2 * φ * u) u₀ :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact hnum.div hden_cd hden

private lemma reducedPreyFlow_hasDerivAt_at_zero {a φ u₀ num' : ℝ}
    (hzero : (u₀ - a) * ((1 - φ * u₀) * (u₀ - 1)) = 0)
    (hden : 1 + a * φ - 2 * φ * u₀ ≠ 0)
    (hnum' : HasDerivAt (fun u : ℝ ↦ (u - a) * ((1 - φ * u) * (u - 1))) num' u₀) :
    HasDerivAt (reducedPreyFlow a φ) (num' / (1 + a * φ - 2 * φ * u₀)) u₀ := by
  have hfun : reducedPreyFlow a φ =
      fun u ↦ (u - a) * ((1 - φ * u) * (u - 1)) / (1 + a * φ - 2 * φ * u) := by
    ext u; exact reducedPreyFlow_def a φ u
  rw [hfun]
  have hden' : HasDerivAt (fun u : ℝ ↦ 1 + a * φ - 2 * φ * u) (-2 * φ) u₀ := by
    have hd := (hasDerivAt_const u₀ (1 + a * φ)).sub ((hasDerivAt_const u₀ (2 * φ)).mul
      (hasDerivAt_id' u₀))
    refine hd.congr_deriv ?_
    ring
  have hq := hnum'.div hden' hden
  refine hq.congr_deriv ?_
  rw [hzero, zero_mul, sub_zero]
  field_simp [hden]

private lemma reducedPreyFlow_hasDerivAt_at_a {a φ : ℝ} (hden : 1 - a * φ ≠ 0) :
    HasDerivAt (reducedPreyFlow a φ) (a - 1) a := by
  have hden' : 1 + a * φ - 2 * φ * a ≠ 0 := by
    convert hden using 1
    ring
  have hnum' : HasDerivAt (fun u : ℝ ↦ (u - a) * ((1 - φ * u) * (u - 1)))
      ((1 - φ * a) * (a - 1)) a := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 a := (hasDerivAt_id' a).sub_const a
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - φ * u) * (u - 1))
        (-φ * (a - 1) + (1 - φ * a)) a := by
      have ha' := ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_const a φ).mul
        (hasDerivAt_id' a))).mul ((hasDerivAt_id' a).sub_const 1)
      refine ha'.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    ring
  have hres := reducedPreyFlow_hasDerivAt_at_zero (by ring) hden' hnum'
  refine hres.congr_deriv ?_
  have heq : 1 + a * φ - 2 * φ * a = 1 - φ * a := by ring
  rw [heq]
  field_simp [show 1 - φ * a ≠ 0 by simpa [mul_comm] using hden]

private lemma reducedPreyFlow_hasDerivAt_at_inv {a φ : ℝ} (hφ : φ ≠ 0) (hden : 1 - a * φ ≠ 0) :
    HasDerivAt (reducedPreyFlow a φ) (φ⁻¹ - 1) φ⁻¹ := by
  have hden' : 1 + a * φ - 2 * φ * φ⁻¹ ≠ 0 := by
    have : 1 + a * φ - 2 * φ * φ⁻¹ = -(1 - a * φ) := by
      field_simp [hφ]
      ring
    rw [this]
    exact neg_ne_zero.mpr hden
  have hzero : (φ⁻¹ - a) * ((1 - φ * φ⁻¹) * (φ⁻¹ - 1)) = 0 := by
    simp [mul_inv_cancel₀ hφ]
  have hnum' : HasDerivAt (fun u : ℝ ↦ (u - a) * ((1 - φ * u) * (u - 1)))
      (-φ * (φ⁻¹ - a) * (φ⁻¹ - 1)) φ⁻¹ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 φ⁻¹ := (hasDerivAt_id' φ⁻¹).sub_const a
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - φ * u) * (u - 1)) (-φ * (φ⁻¹ - 1)) φ⁻¹ := by
      have ha' := ((hasDerivAt_const φ⁻¹ (1 : ℝ)).sub ((hasDerivAt_const φ⁻¹ φ).mul
        (hasDerivAt_id' φ⁻¹))).mul ((hasDerivAt_id' φ⁻¹).sub_const 1)
      refine ha'.congr_deriv ?_
      simp [mul_inv_cancel₀ hφ]
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    simp [mul_inv_cancel₀ hφ]
    ring
  have hres := reducedPreyFlow_hasDerivAt_at_zero hzero hden' hnum'
  refine hres.congr_deriv ?_
  have h_eq : 1 + a * φ - 2 * φ * φ⁻¹ = -(1 - a * φ) := by
    rw [mul_assoc, mul_inv_cancel₀ hφ]
    ring
  have hnum_eq : -φ * (φ⁻¹ - a) * (φ⁻¹ - 1) = -(1 - a * φ) * (φ⁻¹ - 1) := by
    calc -φ * (φ⁻¹ - a) * (φ⁻¹ - 1)
        = -(φ * φ⁻¹ - a * φ) * (φ⁻¹ - 1) := by ring
      _ = -(1 - a * φ) * (φ⁻¹ - 1) := by rw [mul_inv_cancel₀ hφ]
  rw [h_eq, hnum_eq, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hden)]

private lemma reducedPreyFlow_hasDerivAt_at_one {a φ : ℝ} (hden : 1 - (2 - a) * φ ≠ 0) :
    HasDerivAt (reducedPreyFlow a φ) ((1 - a) * (1 - φ) / (1 - (2 - a) * φ)) 1 := by
  have hden' : 1 + a * φ - 2 * φ * 1 ≠ 0 := by
    convert hden using 1
    ring
  have hnum' : HasDerivAt (fun u : ℝ ↦ (u - a) * ((1 - φ * u) * (u - 1)))
      ((1 - a) * (1 - φ)) 1 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 1 := (hasDerivAt_id' 1).sub_const a
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - φ * u) * (u - 1)) (1 - φ) 1 := by
      have ha' := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub ((hasDerivAt_const (1 : ℝ) φ).mul
        (hasDerivAt_id' 1))).mul ((hasDerivAt_id' 1).sub_const 1)
      refine ha'.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    ring
  have hres := reducedPreyFlow_hasDerivAt_at_zero (by ring) hden' hnum'
  refine hres.congr_deriv ?_
  have heq : 1 + a * φ - 2 * φ * 1 = 1 - (2 - a) * φ := by ring
  rw [heq]

/-- Under the reduced flow `\dot v = -v` on `S₀⁰`, the extinction state `O = (0, 0)` is
attracting (locally and globally on `[0, \infty)`). -/
theorem prop2_stability_O :
    reducedPredatorFlow 0 = 0 ∧
    (∀ v > 0, reducedPredatorFlow v < 0) ∧
    ODE.IsLocallyAsymptoticallyStable reducedPredatorFlow 0 ∧
    ∀ (v : ℝ → ℝ), (∀ τ ≥ 0, HasDerivWithinAt v (reducedPredatorFlow (v τ)) (Ici 0) τ) →
      (∀ τ ≥ 0, v τ = v 0 * Real.exp (-τ)) ∧ Tendsto v atTop (𝓝 0) := by
  have hfun : reducedPredatorFlow = fun x ↦ -x := funext reducedPredatorFlow_def
  refine ⟨by simp [reducedPredatorFlow_def], fun v hv ↦ by rw [reducedPredatorFlow_def]; linarith,
    scalar_attracting_of_deriv_neg (k := -1) (by norm_num) (by simp [reducedPredatorFlow_def])
      (by rw [hfun]; exact (hasDerivAt_id' (0 : ℝ)).neg),
    fun v hv ↦ ?_⟩
  have hv' : ∀ τ ≥ 0, HasDerivWithinAt v (-1 * v τ) (Ici 0) τ := fun τ hτ ↦ by
    simpa [reducedPredatorFlow_def] using hv τ hτ
  exact ⟨fun τ hτ ↦ by simpa using ODE.eq_mul_exp_of_hasDerivWithinAt_mul hv' τ hτ,
    ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (c := -1) (by norm_num) hv'⟩

/-- For `a \in (0, 1)` and `\phi \in (0, 1)`, the prey-only equilibrium `P₁ = (a, 0)` is
attracting under the reduced flow on `S₀¹`: `\dot u < 0` on `(a, \min(1, u_F))` and `u = a` is
locally asymptotically stable under `reducedPreyFlow a \phi`. -/
theorem prop2_stability_P1 {a φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    reducedPreyFlow a φ a = 0 ∧
    (∀ u ∈ Ioo a (min 1 (foldU a φ)), reducedPreyFlow a φ u < 0) ∧
    ODE.IsLocallyAsymptoticallyStable (reducedPreyFlow a φ) a := by
  have haφ : 1 - a * φ ≠ 0 := by nlinarith
  refine ⟨by rw [reducedPreyFlow_def]; simp, fun u hu ↦ ?_,
    scalar_attracting_of_deriv_neg (by linarith) (by rw [reducedPreyFlow_def]; simp)
      (reducedPreyFlow_hasDerivAt_at_a haφ)⟩
  rw [reducedPreyFlow_def]
  have hu1 : u < 1 := hu.2.trans_le (min_le_left _ _)
  have huF : u < foldU a φ := hu.2.trans_le (min_le_right _ _)
  have h1φu : 0 < 1 - φ * u := by nlinarith
  have hden : 0 < 1 + a * φ - 2 * φ * u := by
    rw [foldU_def, lt_div_iff₀ (by positivity)] at huF
    linarith
  have hnum : (u - a) * ((1 - φ * u) * (u - 1)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hu.1]) (mul_neg_of_pos_of_neg h1φu (by linarith))
  exact div_neg_of_neg_of_pos hnum hden

/-- For `a \in (0, 1)` and `\phi \in (0, 1)`, the prey-only equilibrium `P₂ = (\phi^{-1}, 0)` is
repelling under the reduced flow on `S₀¹`: `\dot u < 0` on `(\max(1, u_F), \phi^{-1})`, `\dot u > 0`
for `u > \phi^{-1}`, and `u = \phi^{-1}` is not Lyapunov stable under `reducedPreyFlow a \phi`. -/
theorem prop2_stability_P2 {a φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    reducedPreyFlow a φ φ⁻¹ = 0 ∧
    max 1 (foldU a φ) < φ⁻¹ ∧
    (∀ u ∈ Ioo (max 1 (foldU a φ)) φ⁻¹, reducedPreyFlow a φ u < 0) ∧
    (∀ u, φ⁻¹ < u → 0 < reducedPreyFlow a φ u) ∧
    ¬ ODE.IsLyapunovStable (reducedPreyFlow a φ) φ⁻¹ := by
  have haφ : 1 - a * φ ≠ 0 := by nlinarith
  have hden_inv : 1 + a * φ - 2 * φ * φ⁻¹ ≠ 0 := by
    have : 1 + a * φ - 2 * φ * φ⁻¹ = -(1 - a * φ) := by field_simp [hφ0.ne']; ring
    rw [this]; exact neg_ne_zero.mpr haφ
  have h1_inv : 1 < φ⁻¹ := (one_lt_inv₀ hφ0).mpr hφ1
  have hF_inv : foldU a φ < φ⁻¹ := (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).2
  have hmax : max 1 (foldU a φ) < φ⁻¹ := max_lt h1_inv hF_inv
  refine ⟨by rw [reducedPreyFlow_def]; simp [mul_inv_cancel₀ hφ0.ne'], hmax,
    fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [reducedPreyFlow_def]
    have hu1 : 1 < u := (le_max_left _ _).trans_lt hu.1
    have huF : foldU a φ < u := (le_max_right _ _).trans_lt hu.1
    have hua : a < u := ha1.trans hu1
    have h1φu : 0 < 1 - φ * u := by
      have hmul : φ * u < 1 := by
        calc
          φ * u < φ * φ⁻¹ := mul_lt_mul_of_pos_left hu.2 hφ0
          _ = 1 := mul_inv_cancel₀ hφ0.ne'
      linarith
    have hden : 1 + a * φ - 2 * φ * u < 0 := by
      rw [foldU_def, div_lt_iff₀ (by positivity)] at huF
      linarith
    have hnum : 0 < (u - a) * ((1 - φ * u) * (u - 1)) :=
      mul_pos (by linarith) (mul_pos h1φu (by linarith))
    exact div_neg_of_pos_of_neg hnum hden
  · rw [reducedPreyFlow_def]
    have hφu : 1 < φ * u := by
      calc
        1 = φ * φ⁻¹ := (mul_inv_cancel₀ hφ0.ne').symm
        _ < φ * u := mul_lt_mul_of_pos_left hu hφ0
    have hu1 : 1 < u := h1_inv.trans hu
    have hua : a < u := ha1.trans hu1
    have huF : foldU a φ < u := hF_inv.trans hu
    have hden : 1 + a * φ - 2 * φ * u < 0 := by
      rw [foldU_def, div_lt_iff₀ (by positivity)] at huF
      linarith
    have hnum : (u - a) * ((1 - φ * u) * (u - 1)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    exact div_pos_of_neg_of_neg hnum hden
  · exact scalar_repelling_of_contDiffAt_deriv_pos (by linarith)
      (by rw [reducedPreyFlow_def]; simp [mul_inv_cancel₀ hφ0.ne'])
      (reducedPreyFlow_contDiffAt hden_inv)
      (reducedPreyFlow_hasDerivAt_at_inv hφ0.ne' haφ)

/-- For `a \in (0, 1)` and `\phi_{\min} = (2 - a)^{-1} \in (1/2, 1)`, under the reduced flow on
`S₀¹`, the coexistence state `S` (`u = 1`) is repelling for `\phi \in (0, \phi_{\min})` and
attracting for `\phi \in (\phi_{\min}, \phi_{\max})`. -/
theorem prop2_stability_S {a φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (φ ∈ Ioo 0 (phiMin a) →
      1 < foldU a φ ∧
      reducedPreyFlow a φ 1 = 0 ∧
      (∀ u ∈ Ioo a 1, reducedPreyFlow a φ u < 0) ∧
      (∀ u ∈ Ioo 1 (foldU a φ), 0 < reducedPreyFlow a φ u) ∧
      ¬ ODE.IsLyapunovStable (reducedPreyFlow a φ) 1) ∧
    (φ ∈ Ioo (phiMin a) phiMax →
      foldU a φ < 1 ∧
      reducedPreyFlow a φ 1 = 0 ∧
      (∀ u ∈ Ioo (foldU a φ) 1, 0 < reducedPreyFlow a φ u) ∧
      (∀ u ∈ Ioo 1 φ⁻¹, reducedPreyFlow a φ u < 0) ∧
      ODE.IsLocallyAsymptoticallyStable (reducedPreyFlow a φ) 1) := by
  have hphiMin_lt1 : phiMin a < 1 := (phiMin_mem_Ioo ha0 ha1).2
  constructor
  · rintro ⟨hφ0, hφ_lt⟩
    have h1F : 1 < foldU a φ := (foldU_vs_one ha1 hφ0).1.mp hφ_lt
    have hφ1 : φ < 1 := hφ_lt.trans hphiMin_lt1
    have hden1_pos : 0 < 1 - (2 - a) * φ := by
      rw [phiMin_def, inv_eq_one_div, lt_div_iff₀ (by linarith)] at hφ_lt
      linarith
    have hden1 : 1 + a * φ - 2 * φ * 1 ≠ 0 := by linarith
    refine ⟨h1F, by rw [reducedPreyFlow_def]; simp, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · rw [reducedPreyFlow_def]
      have h1φu : 0 < 1 - φ * u := by nlinarith [hu.2]
      have huF : u < foldU a φ := hu.2.trans h1F
      have hden : 0 < 1 + a * φ - 2 * φ * u := by
        rw [foldU_def, lt_div_iff₀ (by positivity)] at huF
        linarith
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith [hu.1])
          (mul_neg_of_pos_of_neg h1φu (by linarith [hu.2])))
        hden
    · rw [reducedPreyFlow_def]
      have hF_inv : foldU a φ < φ⁻¹ := (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).2
      have h1φu : 0 < 1 - φ * u := by
        have hlt : u < φ⁻¹ := hu.2.trans hF_inv
        have hmul : φ * u < 1 := by
          calc
            φ * u < φ * φ⁻¹ := mul_lt_mul_of_pos_left hlt hφ0
            _ = 1 := mul_inv_cancel₀ hφ0.ne'
        linarith
      have hden : 0 < 1 + a * φ - 2 * φ * u := by
        have huF := hu.2
        rw [foldU_def, lt_div_iff₀ (by positivity)] at huF
        linarith
      exact div_pos
        (mul_pos (by linarith [hu.1]) (mul_pos h1φu (by linarith [hu.1])))
        hden
    · refine scalar_repelling_of_contDiffAt_deriv_pos
        (div_pos (mul_pos (by linarith) (by linarith)) hden1_pos)
        (by rw [reducedPreyFlow_def]; simp)
        (reducedPreyFlow_contDiffAt hden1)
        (reducedPreyFlow_hasDerivAt_at_one hden1_pos.ne')
  · rintro ⟨hφ_gt, hφ1⟩
    rw [phiMax_def] at hφ1
    have hφ0 : 0 < φ :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans ((phiMin_mem_Ioo ha0 ha1).1.trans hφ_gt)
    have hF1 : foldU a φ < 1 := (foldU_vs_one ha1 hφ0).2.1.mp hφ_gt
    have haF : a < foldU a φ := (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).1
    have hden1_neg : 1 - (2 - a) * φ < 0 := by
      rw [phiMin_def, inv_lt_iff_one_lt_mul₀ (by linarith)] at hφ_gt
      linarith
    refine ⟨hF1, by rw [reducedPreyFlow_def]; simp, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · rw [reducedPreyFlow_def]
      have h1φu : 0 < 1 - φ * u := by nlinarith [hu.2]
      have hden : 1 + a * φ - 2 * φ * u < 0 := by
        have huF := hu.1
        rw [foldU_def, div_lt_iff₀ (by positivity)] at huF
        linarith
      exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith [haF, hu.1])
          (mul_neg_of_pos_of_neg h1φu (by linarith [hu.2])))
        hden
    · rw [reducedPreyFlow_def]
      have h1φu : 0 < 1 - φ * u := by
        have hmul : φ * u < 1 := by
          calc
            φ * u < φ * φ⁻¹ := mul_lt_mul_of_pos_left hu.2 hφ0
            _ = 1 := mul_inv_cancel₀ hφ0.ne'
        linarith
      have huF : foldU a φ < u := hF1.trans hu.1
      have hden : 1 + a * φ - 2 * φ * u < 0 := by
        rw [foldU_def, div_lt_iff₀ (by positivity)] at huF
        linarith
      exact div_neg_of_pos_of_neg
        (mul_pos (by linarith [hu.1]) (mul_pos h1φu (by linarith [hu.1])))
        hden
    · exact scalar_attracting_of_deriv_neg
        (div_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) hden1_neg)
        (by rw [reducedPreyFlow_def]; simp)
        (reducedPreyFlow_hasDerivAt_at_one hden1_neg.ne)

end Proposition2

/-! ### 4. Edge-Case Remarks and 2D Slow-Fast Bistability -/

section RemarksAndBistability

/-- `S₀⁰` and the extended parabola `v = (1 - \phi u)(u - a)` intersect solely at `(0, -a)`,
where normal hyperbolicity fails; for `a > 0` this point lies outside `\mathbb{R}_+^2` so
`S₀⁰ \cap S₀¹ = \emptyset`. -/
theorem remark_intersection_outside_nonneg {a φ : ℝ} (ha0 : 0 < a) :
    {z : ℝ × ℝ | z.1 = 0 ∧ z.2 = critGraph a φ z.1} = {(0, -a)} ∧
    (0, -a) ∉ nonnegQuadrant ∧
    critManifold0 ∩ critManifold1 a φ = ∅ ∧
    layerFastDerivU a φ 0 (-a) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨u, v⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.ext_iff, critGraph_def]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by ring⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by ring⟩
  · simp only [mem_nonnegQuadrant_iff, not_and]
    intro _
    linarith
  · rw [eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ ⟨h0, h1⟩
    simp only [mem_critManifold0_iff] at h0
    simp only [mem_critManifold1_iff] at h1
    rw [h0.2] at h1
    linarith [h1.2.1, h1.2.2]
  · rw [layerFastDerivU_def]
    ring

/-- In the degenerate case `\phi = 1 = a`, `S₀¹` degenerates to `v = -(u - 1)^2` and `P₁`,
`P₂`, `S`, `F` all merge at `(1, 0)`. -/
theorem remark_degenerate_case :
    (∀ u : ℝ, critGraph 1 1 u = -(u - 1) ^ 2) ∧
    foldPoint 1 1 = (1, 0) ∧
    eqP1 1 = (1, 0) ∧
    eqP2 1 = (1, 0) ∧
    eqS 1 1 = (1, 0) := by
  refine ⟨fun u ↦ by rw [critGraph_def]; ring, ?_, by simp [eqP1_def], by simp [eqP2_def],
    by simp [eqS_def]⟩
  ext <;> simp [foldPoint_def, foldU_def, foldV_def]

/-- For `a, \phi \in (0, 1)`, the equilibria `P₁` and `P₂` are always distinct from the fold
point `F`, because either equality forces `\phi = a^{-1} > 1`. -/
theorem remark_Pi_ne_foldPoint {a φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    eqP1 a ≠ foldPoint a φ ∧
    eqP2 φ ≠ foldPoint a φ ∧
    (foldU a φ = a ↔ φ = a⁻¹) ∧
    (foldU a φ = φ⁻¹ ↔ φ = a⁻¹) ∧
    1 < a⁻¹ := by
  have haF : a < foldU a φ := (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).1
  have hFφ : foldU a φ < φ⁻¹ := (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).2
  refine ⟨fun h ↦ haF.ne (by simpa using congrArg Prod.fst h),
    fun h ↦ hFφ.ne' (by simpa using congrArg Prod.fst h), ?_, ?_, (one_lt_inv₀ ha0).mpr ha1⟩
  · rw [foldU_def]
    constructor
    · intro h
      have hmul : 1 + a * φ = a * (2 * φ) := (div_eq_iff (by positivity)).mp h
      exact eq_inv_of_mul_eq_one_left (by linarith)
    · intro h
      rw [h]
      field_simp [ha0.ne']
      ring
  · rw [foldU_def]
    constructor
    · intro h
      have hmul : 1 + a * φ = 2 := by
        have := congrArg (· * (2 * φ)) h
        have h1 : (1 + a * φ) / (2 * φ) * (2 * φ) = 1 + a * φ := by field_simp [hφ0.ne']
        have h2 : φ⁻¹ * (2 * φ) = 2 := by field_simp [hφ0.ne']
        linarith
      exact eq_inv_of_mul_eq_one_right (by linarith)
    · intro h
      rw [h]
      field_simp [ha0.ne']
      ring

/-- `S` merges with `F` at the singular Hopf threshold `\phi = \phi_{\min}`. -/
theorem remark_eqS_foldPoint_iff {a φ : ℝ} (ha1 : a < 1) (hφ0 : 0 < φ) :
    eqS a φ = foldPoint a φ ↔ φ = phiMin a := by
  constructor
  · intro h
    exact (foldU_vs_one ha1 hφ0).2.2.mpr (by simpa using (congrArg Prod.fst h).symm)
  · intro h
    rw [h]
    have hu : foldU a (phiMin a) = 1 := (foldU_vs_one ha1 (by rw [h] at hφ0; exact hφ0)).2.2.mp rfl
    ext
    · simp [hu]
    · simp only [eqS_snd, foldPoint_snd, foldV_def, phiMin_def]
      have h2a : 2 - a ≠ 0 := by linarith
      field_simp [h2a]
      ring

/-- `S` merges with `P₂` at `\phi = \phi_{\max} = 1`, and for `1 < \phi < a^{-1}` the two
equilibria exchange stability (`S` leaves `\mathbb{R}_+^2` while `P₂` becomes attracting on
`S₀¹`). -/
theorem remark_eqS_eq_eqP2_iff {a φ : ℝ} (ha1 : a < 1) :
    (eqS a φ = eqP2 φ ↔ φ = phiMax) ∧
    (1 < φ → φ < a⁻¹ →
      eqS a φ ∉ nonnegQuadrant ∧ ODE.IsLocallyAsymptoticallyStable (reducedPreyFlow a φ) φ⁻¹) := by
  constructor
  · constructor
    · intro h
      have h1 : (1 : ℝ) = φ⁻¹ := by simpa using congrArg Prod.fst h
      rw [phiMax_def]
      exact (inv_eq_one.mp h1.symm)
    · intro h
      rw [h, phiMax_def]
      ext <;> simp
  · intro hφ1 hφa
    refine ⟨?_, ?_⟩
    · simp only [mem_nonnegQuadrant_iff, eqS_fst, eqS_snd, not_and]
      intro _
      nlinarith
    · have haφ : 1 - a * φ ≠ 0 := by
        have h0 : 0 < a := by
          by_contra hle; push Not at hle
          have : a⁻¹ ≤ 0 := inv_nonpos.mpr hle
          linarith
        have hmul : a * φ < 1 := by
          calc
            a * φ < a * a⁻¹ := mul_lt_mul_of_pos_left hφa h0
            _ = 1 := mul_inv_cancel₀ h0.ne'
        linarith
      have hφ_inv : φ⁻¹ - 1 < 0 := by
        rw [sub_neg, inv_lt_one_iff₀]
        exact Or.inr hφ1
      exact scalar_attracting_of_deriv_neg hφ_inv
        (by rw [reducedPreyFlow_def]; simp [mul_inv_cancel₀ (by linarith : φ ≠ 0)])
        (reducedPreyFlow_hasDerivAt_at_inv (by linarith) haφ)

private lemma slowVecField_contDiff (a φ ε : ℝ) : ContDiff ℝ 1 (slowVecField a φ ε) := by
  have hfun : slowVecField a φ ε =
      fun z : ℝ × ℝ ↦ ((z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε, z.2 * (z.1 - 1)) :=
    funext fun z ↦ slowVecField_def a φ ε z
  rw [hfun]
  have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε) :=
    (((contDiff_fst.mul (contDiff_const.sub (contDiff_const.mul contDiff_fst))).mul
      (contDiff_fst.sub contDiff_const)).sub (contDiff_fst.mul contDiff_snd)).div_const ε
  have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2 * (z.1 - 1)) :=
    contDiff_snd.mul (contDiff_fst.sub contDiff_const)
  exact h1.prodMk h2

private lemma fastVecField_contDiff (a φ ε : ℝ) : ContDiff ℝ 1 (fastVecField a φ ε) := by
  have hfun : fastVecField a φ ε =
      fun z : ℝ × ℝ ↦ (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2, ε * (z.2 * (z.1 - 1))) :=
    funext fun z ↦ fastVecField_def a φ ε z
  rw [hfun]
  have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) :=
    ((contDiff_fst.mul (contDiff_const.sub (contDiff_const.mul contDiff_fst))).mul
      (contDiff_fst.sub contDiff_const)).sub (contDiff_fst.mul contDiff_snd)
  have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ ε * (z.2 * (z.1 - 1))) :=
    contDiff_const.mul (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
  exact h1.prodMk h2

private lemma layerFastRHS_hasFDerivAt (a φ u v : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2)
      ((layerFastDerivU a φ u v) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-u) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_snd
  have hpoly : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * (1 - φ * z.1))
      ((1 - 2 * φ * u) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
    have hm := hfst.mul ((hasFDerivAt_const (1 : ℝ) (u, v)).sub (hfst.const_mul φ))
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  have h1a : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * (1 - φ * z.1) * (z.1 - a))
      (((1 - φ * u) * (u - a) + u * (1 + a * φ - 2 * φ * u)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
    have hm2 := hpoly.mul (hfst.sub_const a)
    refine hm2.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  have h1b : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * z.2)
      (v • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    refine (hfst.mul hsnd).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  refine (h1a.sub h1b).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
  simp [layerFastDerivU_def, smul_eq_mul]
  ring

private lemma slowVecField_hasFDerivAt (a φ ε u v : ℝ) :
    HasFDerivAt (slowVecField a φ ε)
      (ODE.prodMatrixCLM
        (mat2 (layerFastDerivU a φ u v / ε) (-u / ε) v (u - 1)))
      (u, v) := by
  have hfun : slowVecField a φ ε =
      fun z : ℝ × ℝ ↦ ((z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε, z.2 * (z.1 - 1)) :=
    funext fun z ↦ slowVecField_def a φ ε z
  rw [hfun, prodMatrixCLM_mat2]
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt
      (fun z : ℝ × ℝ ↦ (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε)
      ((layerFastDerivU a φ u v / ε) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-u / ε) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have hd := (layerFastRHS_hasFDerivAt a φ u v).const_mul ε⁻¹
    have hfun1 : (fun z : ℝ × ℝ ↦ ε⁻¹ * (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2)) =
        fun z : ℝ × ℝ ↦ (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε := by
      ext z; ring
    rw [hfun1] at hd
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 * (z.1 - 1))
      (v • ContinuousLinearMap.fst ℝ ℝ ℝ + (u - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    refine (hsnd.mul (hfst.sub_const 1)).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
  exact h1.prodMk h2

private lemma fastVecField_hasFDerivAt (a φ ε u v : ℝ) :
    HasFDerivAt (fastVecField a φ ε)
      (ODE.prodMatrixCLM
        (mat2 (layerFastDerivU a φ u v) (-u) (ε * v) (ε * (u - 1))))
      (u, v) := by
  have hfun : fastVecField a φ ε =
      fun z : ℝ × ℝ ↦ (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2, ε * (z.2 * (z.1 - 1))) :=
    funext fun z ↦ fastVecField_def a φ ε z
  rw [hfun, prodMatrixCLM_mat2]
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ ε * (z.2 * (z.1 - 1)))
      ((ε * v) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ε * (u - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    refine ((hsnd.mul (hfst.sub_const 1)).const_mul ε).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [smul_eq_mul]
    ring
  exact (layerFastRHS_hasFDerivAt a φ u v).prodMk h2

/-- In the 2D slow system `\eqref{eq-1}`, the extinction state `O = (0, 0)` is locally
asymptotically stable for all `a > 0` and `\varepsilon > 0`. -/
theorem slowVecField_O_locallyAsymptoticallyStable {a φ ε : ℝ} (ha0 : 0 < a) (hε : 0 < ε) :
    ODE.IsLocallyAsymptoticallyStable (slowVecField a φ ε) eqO := by
  have hM := slowVecField_hasFDerivAt a φ ε 0 0
  have h0 : slowVecField a φ ε eqO = 0 := by ext <;> simp [eqO_def]
  have htr : (mat2 (layerFastDerivU a φ 0 0 / ε) (-0 / ε) 0 (0 - 1)).trace < 0 := by
    rw [mat2_trace, layerFastDerivU_on_critManifold0]
    have h1 : (-a - 0) / ε + (0 - 1) = -(a / ε) - 1 := by ring
    rw [h1]
    linarith [div_pos ha0 hε]
  have hdet : 0 < (mat2 (layerFastDerivU a φ 0 0 / ε) (-0 / ε) 0 (0 - 1)).det := by
    rw [mat2_det, layerFastDerivU_on_critManifold0]
    have h1 : (-a - 0) / ε * (0 - 1) - -0 / ε * 0 = a / ε := by ring
    rw [h1]
    exact div_pos ha0 hε
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0
    (by simpa [eqO_def] using hM) htr hdet

/-- In the 2D slow system `\eqref{eq-1}`, when `\phi \in (\phi_{\min}, \phi_{\max})` and
`\varepsilon > 0`, the coexistence equilibrium `S` is locally asymptotically stable. -/
theorem slowVecField_S_locallyAsymptoticallyStable {a φ ε : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hφ_min : phiMin a < φ) (hφ_max : φ < phiMax) (hε : 0 < ε) :
    ODE.IsLocallyAsymptoticallyStable (slowVecField a φ ε) (eqS a φ) := by
  rw [phiMax_def] at hφ_max
  have hM := slowVecField_hasFDerivAt a φ ε 1 ((1 - φ) * (1 - a))
  have h0 : slowVecField a φ ε (eqS a φ) = 0 := by ext <;> simp [eqS_def]
  have hdu : layerFastDerivU a φ 1 ((1 - φ) * (1 - a)) = 1 - (2 - a) * φ := by
    rw [layerFastDerivU_def]; ring
  have hneg : 1 - (2 - a) * φ < 0 := by
    rw [phiMin_def, inv_lt_iff_one_lt_mul₀ (by linarith)] at hφ_min
    linarith
  have htr : (mat2 (layerFastDerivU a φ 1 ((1 - φ) * (1 - a)) / ε) (-1 / ε)
      ((1 - φ) * (1 - a)) (1 - 1)).trace < 0 := by
    rw [mat2_trace, hdu]
    simpa using div_neg_of_neg_of_pos hneg hε
  have hdet : 0 < (mat2 (layerFastDerivU a φ 1 ((1 - φ) * (1 - a)) / ε) (-1 / ε)
      ((1 - φ) * (1 - a)) (1 - 1)).det := by
    rw [mat2_det]
    have h1 : layerFastDerivU a φ 1 ((1 - φ) * (1 - a)) / ε * (1 - 1) -
        -1 / ε * ((1 - φ) * (1 - a)) = (1 - φ) * (1 - a) / ε := by ring
    rw [h1]
    exact div_pos (mul_pos (by linarith) (by linarith)) hε
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0
    (by simpa [eqS_def] using hM) htr hdet

/-- **Bistability of the 2D slow system**: for `a \in (0, 1)`, `\phi \in (\phi_{\min},
\phi_{\max})`, and `\varepsilon > 0`, both `O` and `S` are local attractors of
`slowVecField a \phi \varepsilon`. -/
theorem slowVecField_bistable {a φ ε : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hφ_min : phiMin a < φ) (hφ_max : φ < phiMax) (hε : 0 < ε) :
    ODE.IsLocallyAsymptoticallyStable (slowVecField a φ ε) eqO ∧
    ODE.IsLocallyAsymptoticallyStable (slowVecField a φ ε) (eqS a φ) ∧
    eqO ≠ eqS a φ :=
  ⟨slowVecField_O_locallyAsymptoticallyStable ha0 hε,
    slowVecField_S_locallyAsymptoticallyStable ha0 ha1 hφ_min hφ_max hε,
    fun h ↦ by have : (0 : ℝ) = 1 := congrArg Prod.fst h; norm_num at this⟩

/-- In the 2D slow system, `P₁` and `P₂` are saddle equilibria (not Lyapunov stable) for
`a, \phi \in (0, 1)` and `\varepsilon > 0`. -/
theorem slowVecField_Pi_unstable {a φ ε : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hε : 0 < ε) :
    ¬ ODE.IsLyapunovStable (slowVecField a φ ε) (eqP1 a) ∧
    ¬ ODE.IsLyapunovStable (slowVecField a φ ε) (eqP2 φ) := by
  have h1 : (slowVecField a φ ε) (eqP1 a) = 0 := by ext <;> simp [eqP1_def]
  have h2 : (slowVecField a φ ε) (eqP2 φ) = 0 := by ext <;> simp [eqP2_def, hφ0.ne']
  have haφ : a * φ < 1 := by nlinarith
  constructor
  · have hM := slowVecField_hasFDerivAt a φ ε a 0
    have hdu : layerFastDerivU a φ a 0 = a * (1 - a * φ) := by
      rw [layerFastDerivU_def]; ring
    have hdet : (mat2 (layerFastDerivU a φ a 0 / ε) (-a / ε) 0 (a - 1)).det < 0 := by
      rw [mat2_det, hdu]
      have hcalc : a * (1 - a * φ) / ε * (a - 1) - -a / ε * 0 =
          a * (1 - a * φ) / ε * (a - 1) := by ring
      rw [hcalc]
      exact mul_neg_of_pos_of_neg (div_pos (mul_pos ha0 (by linarith)) hε) (by linarith)
    exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg h1
      ((slowVecField_contDiff a φ ε).contDiffAt) (by simpa [eqP1_def] using hM) hdet
  · have hM := slowVecField_hasFDerivAt a φ ε φ⁻¹ 0
    have hdu : layerFastDerivU a φ φ⁻¹ 0 = -(φ⁻¹ - a) := by
      rw [layerFastDerivU_def]
      field_simp [hφ0.ne']
      ring
    have hinv_gt_1 : 1 < φ⁻¹ := (one_lt_inv₀ hφ0).mpr hφ1
    have hdet : (mat2 (layerFastDerivU a φ φ⁻¹ 0 / ε) (-φ⁻¹ / ε) 0 (φ⁻¹ - 1)).det < 0 := by
      rw [mat2_det, hdu]
      have hcalc : -(φ⁻¹ - a) / ε * (φ⁻¹ - 1) - -φ⁻¹ / ε * 0 =
          (-(φ⁻¹ - a) / ε) * (φ⁻¹ - 1) := by ring
      rw [hcalc]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hε) (by linarith)
    exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg h2
      ((slowVecField_contDiff a φ ε).contDiffAt) (by simpa [eqP2_def] using hM) hdet

/-- **Bistability of the 2D fast system** `\eqref{eq-3}` for `a \in (0, 1)`,
`\phi \in (\phi_{\min}, \phi_{\max})`, and `\varepsilon > 0`. -/
theorem fastVecField_bistable {a φ ε : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hφ_min : phiMin a < φ) (hφ_max : φ < phiMax) (hε : 0 < ε) :
    ODE.IsLocallyAsymptoticallyStable (fastVecField a φ ε) eqO ∧
    ODE.IsLocallyAsymptoticallyStable (fastVecField a φ ε) (eqS a φ) := by
  rw [phiMax_def] at hφ_max
  constructor
  · have hM := fastVecField_hasFDerivAt a φ ε 0 0
    have h0 : fastVecField a φ ε eqO = 0 := by ext <;> simp [eqO_def]
    have htr : (mat2 (layerFastDerivU a φ 0 0) (-0) (ε * 0) (ε * (0 - 1))).trace < 0 := by
      rw [mat2_trace, layerFastDerivU_on_critManifold0]; linarith
    have hdet : 0 < (mat2 (layerFastDerivU a φ 0 0) (-0) (ε * 0) (ε * (0 - 1))).det := by
      rw [mat2_det, layerFastDerivU_on_critManifold0]
      have h1 : (-a - 0) * (ε * (0 - 1)) - -0 * (ε * 0) = a * ε := by ring
      rw [h1]
      exact mul_pos ha0 hε
    exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0
      (by simpa [eqO_def] using hM) htr hdet
  · have hM := fastVecField_hasFDerivAt a φ ε 1 ((1 - φ) * (1 - a))
    have h0 : fastVecField a φ ε (eqS a φ) = 0 := by ext <;> simp [eqS_def]
    have hdu : layerFastDerivU a φ 1 ((1 - φ) * (1 - a)) = 1 - (2 - a) * φ := by
      rw [layerFastDerivU_def]; ring
    have hneg : 1 - (2 - a) * φ < 0 := by
      rw [phiMin_def, inv_lt_iff_one_lt_mul₀ (by linarith)] at hφ_min
      linarith
    have htr : (mat2 (layerFastDerivU a φ 1 ((1 - φ) * (1 - a))) (-1)
        (ε * ((1 - φ) * (1 - a))) (ε * (1 - 1))).trace < 0 := by
      rw [mat2_trace, hdu]; linarith
    have hdet : 0 < (mat2 (layerFastDerivU a φ 1 ((1 - φ) * (1 - a))) (-1)
        (ε * ((1 - φ) * (1 - a))) (ε * (1 - 1))).det := by
      rw [mat2_det]
      have h1 : layerFastDerivU a φ 1 ((1 - φ) * (1 - a)) * (ε * (1 - 1)) -
          -1 * (ε * ((1 - φ) * (1 - a))) = ε * ((1 - φ) * (1 - a)) := by ring
      rw [h1]
      exact mul_pos hε (mul_pos (by linarith) (by linarith))
    exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0
      (by simpa [eqS_def] using hM) htr hdet

end RemarksAndBistability

end Papers.arxiv_2610_12319
