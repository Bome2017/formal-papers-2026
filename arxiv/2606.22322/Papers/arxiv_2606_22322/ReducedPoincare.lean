/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22322.EnergySurface
public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Reduced $\theta$-Flow and Poincaré Return Map $P_\varepsilon(r, \alpha)$

This module constructs the reduced $2\pi$-periodic $\theta$-parameterized flow on the energy
surface $s = S_\varepsilon(\theta, r, \alpha)$ and proves the perturbative expansion of the
Poincaré return map on $\theta = 0 \pmod{2\pi}$ (`arXiv:2606.22322v2`, Section 4):
$$P_\varepsilon(r, \alpha) = (r, \alpha) + \varepsilon \Delta_\varepsilon(r, \alpha), \qquad
  \Delta_0(r, \alpha) = \bigl(f_{11}(r, \alpha),\, f_{12}(r, \alpha)\bigr).$$

## Main declarations

* `Papers.arxiv_2606_22322.exists_reduced_poincareMap_data`: full smooth reduced $\theta$-flow
  and Poincaré return map data $(S, P, \Delta, r_{\mathrm{Sol}}, \alpha_{\mathrm{Sol}})$.
* `Papers.arxiv_2606_22322.exists_reduced_poincareMap`: $C^\infty$ Poincaré return map
  $P_\varepsilon(r, \alpha) = (r, \alpha) + \varepsilon \Delta_\varepsilon(r, \alpha)$ with
  $\Delta_0 = (f_{11}, f_{12})$.

## Source correspondence

* Reduced $\theta$-ODE and Poincaré return map expansion:
  `main_JBC_.tex`, Section 4 (`\label{eq:avg-normal-form}`, lines 508–900).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff NNReal

/-! ### 1. Reduced $\theta$-flow and Poincaré map $P_\varepsilon(r, \alpha)$ -/

/-- Smooth, globally Lipschitz truncated $\theta$-flow vector field on
$(\varepsilon, u, r, \alpha)$ agreeing with the reduced energy-surface vector field on a
neighborhood of $(0, h/2, 0)$. -/
private theorem exists_truncated_theta_vectorField {γ a h ε₁ δ₁ : ℝ}
    {S : ℝ → ℝ → ℝ → ℝ → ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h)
    (hε₁ : 0 < ε₁) (hδ₁ : 0 < δ₁)
    (hS_props : ∀ ε θ r α, |ε| < ε₁ → |r - h / 2| < δ₁ → |α| < δ₁ →
      S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
      barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
      polarHamiltonian γ ε a r θ (S ε θ r α) α = h)
    (hS_smooth : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
      ({ε | |ε| < ε₁} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₁} ×ˢ {α | |α| < δ₁})))) :
    ∃ (ε₁' δ₁' rε rδ : ℝ) (V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ),
      0 < ε₁' ∧ 0 < δ₁' ∧ ε₁' ≤ ε₁ ∧ δ₁' ≤ δ₁ ∧
      0 < rε ∧ 0 < rδ ∧ rε ≤ ε₁' ∧ rδ ≤ δ₁' ∧
      (∀ w, (V w).1 = 0 ∧ (V w).2.1 = 1) ∧
      (∀ u r α, V (0, u, r, α) = (0, 1, 0, 0)) ∧
      (∀ ε θ r α, |ε| < ε₁' → |r - h / 2| < δ₁' → |α| < δ₁' →
        Real.sqrt 2 ≤ (polarRhs γ ε a r θ (S ε θ r α) α).2.1) ∧
      (∀ ε u r α, |ε| ≤ rε / 2 → |r - h / 2| ≤ rδ / 2 → |α| ≤ rδ / 2 →
        V (ε, u, r, α) = (0, 1,
          2 * Real.pi * (polarRhs γ ε a r (2 * Real.pi * u) (S ε (2 * Real.pi * u) r α) α).1 /
            (polarRhs γ ε a r (2 * Real.pi * u) (S ε (2 * Real.pi * u) r α) α).2.1,
          2 * Real.pi *
            (polarRhs γ ε a r (2 * Real.pi * u) (S ε (2 * Real.pi * u) r α) α).2.2.2 /
            (polarRhs γ ε a r (2 * Real.pi * u) (S ε (2 * Real.pi * u) r α) α).2.1)) ∧
      ContDiff ℝ (⊤ : ℕ∞) V ∧
      ∃ Kv : ℝ≥0, LipschitzWith Kv V := by
  set c := barrierScale γ
  have hc : 0 < c := barrierScale_pos hγ
  have hc_lt : c < h / 2 := by dsimp [c]; rw [barrierScale_def]; linarith
  set δ₁' := min δ₁ ((h / 2 - c) / 4)
  have hδ₁' : 0 < δ₁' := lt_min hδ₁ (by positivity)
  have hh0 : 0 < h := by linarith
  set Rmin := Real.sqrt (c * δ₁')
  have hRmin : 0 < Rmin := Real.sqrt_pos.2 (mul_pos hc hδ₁')
  set Mθ := 1 + h / (2 * Rmin)
  have hMθ : 0 < Mθ := by positivity
  set ε₁' := min ε₁ (Real.sqrt 2 / (Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1))
  have hε₁' : 0 < ε₁' := by positivity
  have hθDot_ge : ∀ ε θ r α, |ε| < ε₁' → |r - h / 2| < δ₁' → |α| < δ₁' →
      Real.sqrt 2 ≤ (polarRhs γ ε a r θ (S ε θ r α) α).2.1 := by
    intro ε θ r α hε hr hα
    have hε' : |ε| < ε₁ := hε.trans_le (min_le_left _ _)
    have hr' : |r - h / 2| < δ₁ := hr.trans_le (min_le_left _ _)
    have hα' : |α| < δ₁ := hα.trans_le (min_le_left _ _)
    obtain ⟨_, hrc, hsc, hH⟩ := hS_props ε θ r α hε' hr' hα'
    have hr_shift : c + 2 * δ₁' ≤ r := by
      have h1 : |r - h / 2| < (h / 2 - c) / 4 := hr.trans_le (min_le_right _ _)
      have h2 : δ₁' ≤ (h / 2 - c) / 4 := min_le_right _ _
      rw [abs_sub_lt_iff] at h1; linarith
    have hrh : r ≤ h := by
      have : |r - h / 2| < (h / 2 - c) / 4 := hr.trans_le (min_le_right _ _)
      rw [abs_sub_lt_iff] at this; linarith
    have hRr_ge : Rmin ≤ polarRadius γ r := polarRadius_ge_of_shift hγ hδ₁' hr_shift
    have hAr0 : 0 ≤ r / 2 + polarRadius γ r * Real.cos θ :=
      (polarRadialFactor_pos hγ hrc θ).le
    have hAs0 : 0 ≤ S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α) :=
      (polarRadialFactor_pos hγ hsc (θ + α)).le
    have hAsh : S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α) ≤ 2 * h := by
      have h1 := polarRadialFactor_le hγ hsc (θ + α)
      have h2 : S ε θ r α ≤ 2 * h := by
        rw [polarHamiltonian_def] at hH
        by_cases hp : 0 ≤ ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
            (S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α))
        · linarith
        · push Not at hp
          have hArh : r / 2 + polarRadius γ r * Real.cos θ ≤ h :=
            (polarRadialFactor_le hγ hrc θ).trans hrh
          have hεb : |ε| * ((|a| + 1) * h) ≤ 1 / 2 := by
            have h1'' : |ε| ≤ Real.sqrt 2 / (Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1) :=
              hε.le.trans (min_le_right _ _)
            have hden : 0 < Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1 := by positivity
            rw [le_div_iff₀ hden] at h1''
            have hrt2 : 1 ≤ Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
            have hM1 : 1 ≤ Mθ := by dsimp [Mθ]; linarith [show 0 ≤ h / (2 * Rmin) by positivity]
            have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            have hrtM : 1 ≤ Real.sqrt 2 * Mθ := by nlinarith
            have h4 : 4 * ((|a| + 1) * h) ≤ Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1 := by
              calc 4 * ((|a| + 1) * h) = 1 * (4 * ((|a| + 1) * h)) := (one_mul _).symm
                _ ≤ (Real.sqrt 2 * Mθ) * (4 * ((|a| + 1) * h)) :=
                    mul_le_mul_of_nonneg_right hrtM (by positivity)
                _ ≤ Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1 := by linarith
            have h4mul : |ε| * (4 * ((|a| + 1) * h)) ≤ Real.sqrt 2 :=
              (mul_le_mul_of_nonneg_left h4 (abs_nonneg ε)).trans h1''
            linarith
          have hprod : |ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
              (S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α))| ≤
              (1 / 2) * S ε θ r α := by
            calc _ = |ε| * |a| * |r / 2 + polarRadius γ r * Real.cos θ| *
                    |S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α)| := by
                  simp only [abs_mul]
              _ ≤ |ε| * (|a| + 1) * h * S ε θ r α := by
                  rw [abs_of_nonneg hAr0, abs_of_nonneg hAs0]
                  have : |a| ≤ |a| + 1 := by linarith
                  gcongr
              _ = (|ε| * ((|a| + 1) * h)) * S ε θ r α := by ring
              _ ≤ (1 / 2) * S ε θ r α :=
                  mul_le_mul_of_nonneg_right hεb (hc.le.trans hsc.le)
          linarith [(abs_le.mp hprod).1]
      linarith
    have hfac : |1 + r / (2 * polarRadius γ r) * Real.cos θ| ≤ Mθ := by
      have hr0 : 0 ≤ r := hc.le.trans hrc.le
      have hdiv : r / (2 * polarRadius γ r) ≤ h / (2 * Rmin) := by gcongr
      calc |1 + r / (2 * polarRadius γ r) * Real.cos θ|
          ≤ |1| + |r / (2 * polarRadius γ r) * Real.cos θ| := abs_add_le _ _
        _ = 1 + (r / (2 * polarRadius γ r)) * |Real.cos θ| := by
            rw [abs_one, abs_mul,
              abs_of_nonneg (div_nonneg hr0 (mul_nonneg (by norm_num) (polarRadius_pos hγ hrc).le))]
        _ ≤ 1 + (h / (2 * Rmin)) * 1 := by gcongr; exact Real.abs_cos_le_one θ
        _ = Mθ := by ring
    have hpert : |Real.sqrt 2 * ε * a *
        (S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α)) *
        (1 + r / (2 * polarRadius γ r) * Real.cos θ)| ≤ Real.sqrt 2 := by
      have hεb : |ε| * (Real.sqrt 2 * (|a| + 1) * (2 * h) * Mθ) ≤ Real.sqrt 2 := by
        have h1'' : |ε| ≤ Real.sqrt 2 / (Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1) :=
          hε.le.trans (min_le_right _ _)
        have hden : 0 < Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1 := by positivity
        rw [le_div_iff₀ hden] at h1''
        have h24 : Real.sqrt 2 * (|a| + 1) * (2 * h) * Mθ ≤
            Real.sqrt 2 * (|a| + 1) * (4 * h) * Mθ + 1 := by
          have : 0 ≤ Real.sqrt 2 * (|a| + 1) * h * Mθ := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_left h24 (abs_nonneg ε)).trans h1''
      calc _ = Real.sqrt 2 * |ε| * |a| *
              |S ε θ r α / 2 + polarRadius γ (S ε θ r α) * Real.cos (θ + α)| *
              |1 + r / (2 * polarRadius γ r) * Real.cos θ| := by
            simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        _ ≤ Real.sqrt 2 * |ε| * (|a| + 1) * (2 * h) * Mθ := by
            rw [abs_of_nonneg hAs0]
            have : |a| ≤ |a| + 1 := by linarith
            gcongr
        _ = |ε| * (Real.sqrt 2 * (|a| + 1) * (2 * h) * Mθ) := by ring
        _ ≤ Real.sqrt 2 := hεb
    rw [polarRhs_def]
    linarith [(abs_le.mp hpert).1]
  -- Smooth cutoff in (ε, r, α) supported inside {|ε| < ε₁', |r - h/2| < δ₁', |α| < δ₁'}
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set rε := ε₁' / 3
  set rδ := δ₁' / 3
  have hrε : 0 < rε := by positivity
  have hrδ : 0 < rδ := by positivity
  let χ : ℝ × ℝ × ℝ → ℝ := fun q ↦
    b ((q.1 / rε) ^ 2 + ((q.2.1 - h / 2) / rδ) ^ 2 + (q.2.2 / rδ) ^ 2)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (b.contDiff (n := (⊤ : ℕ∞))).comp ((((contDiff_fst.div_const rε).pow 2).add
      (((contDiff_snd.fst.sub contDiff_const).div_const rδ).pow 2)).add
      ((contDiff_snd.snd.div_const rδ).pow 2))
  have hχ_one : ∀ ε r α, |ε| ≤ rε / 2 → |r - h / 2| ≤ rδ / 2 → |α| ≤ rδ / 2 →
      χ (ε, r, α) = 1 := by
    intro ε r α hε hr hα
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have h1 : (ε / rε) ^ 2 ≤ 1 / 4 := by
      have : |ε / rε| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hrε, div_le_iff₀ hrε]; linarith
      nlinarith [sq_abs (ε / rε), abs_nonneg (ε / rε)]
    have h2 : ((r - h / 2) / rδ) ^ 2 ≤ 1 / 4 := by
      have : |(r - h / 2) / rδ| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hrδ, div_le_iff₀ hrδ]; linarith
      nlinarith [sq_abs ((r - h / 2) / rδ), abs_nonneg ((r - h / 2) / rδ)]
    have h3 : (α / rδ) ^ 2 ≤ 1 / 4 := by
      have : |α / rδ| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hrδ, div_le_iff₀ hrδ]; linarith
      nlinarith [sq_abs (α / rδ), abs_nonneg (α / rδ)]
    have hnn : 0 ≤ (ε / rε) ^ 2 + ((r - h / 2) / rδ) ^ 2 + (α / rδ) ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    change _ ≤ (1 : ℝ)
    linarith
  have hχ_zero : ∀ ε r α,
      ¬ (|ε| ≤ 2 * rε ∧ |r - h / 2| ≤ 2 * rδ ∧ |α| ≤ 2 * rδ) → χ (ε, r, α) = 0 := by
    intro ε r α hout
    have hge : 2 ≤ (ε / rε) ^ 2 + ((r - h / 2) / rδ) ^ 2 + (α / rδ) ^ 2 := by
      by_cases h1 : |ε| ≤ 2 * rε
      · by_cases h2 : |r - h / 2| ≤ 2 * rδ
        · have h3 : 2 * rδ < |α| := lt_of_not_ge fun h3 ↦ hout ⟨h1, h2, h3⟩
          have : 2 < |α / rδ| := by rw [abs_div, abs_of_pos hrδ, lt_div_iff₀ hrδ]; linarith
          have : 4 < (α / rδ) ^ 2 := by nlinarith [sq_abs (α / rδ)]
          nlinarith [sq_nonneg (ε / rε), sq_nonneg ((r - h / 2) / rδ)]
        · push Not at h2
          have : 2 < |(r - h / 2) / rδ| := by
            rw [abs_div, abs_of_pos hrδ, lt_div_iff₀ hrδ]; linarith
          have : 4 < ((r - h / 2) / rδ) ^ 2 := by nlinarith [sq_abs ((r - h / 2) / rδ)]
          nlinarith [sq_nonneg (ε / rε), sq_nonneg (α / rδ)]
      · push Not at h1
        have : 2 < |ε / rε| := by rw [abs_div, abs_of_pos hrε, lt_div_iff₀ hrε]; linarith
        have : 4 < (ε / rε) ^ 2 := by nlinarith [sq_abs (ε / rε)]
        nlinarith [sq_nonneg ((r - h / 2) / rδ), sq_nonneg (α / rδ)]
    dsimp only [χ]
    rw [← Function.notMem_support, b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity), not_lt]
    exact hge
  -- Truncated global vector field V on (ε, u, r, α)
  let V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun w ↦
    let ε := w.1; let u := w.2.1; let r := w.2.2.1; let α := w.2.2.2
    let θ := 2 * Real.pi * u
    let s := S ε θ r α
    let rhs := polarRhs γ ε a r θ s α
    (0, 1, χ (ε, r, α) * (2 * Real.pi * rhs.1 / rhs.2.1),
      χ (ε, r, α) * (2 * Real.pi * rhs.2.2.2 / rhs.2.1))
  have hV_per : ∀ ε u r α, V (ε, u + 1, r, α) = V (ε, u, r, α) := by
    intro ε u r α
    by_cases hbox : |ε| ≤ 2 * rε ∧ |r - h / 2| ≤ 2 * rδ ∧ |α| ≤ 2 * rδ
    · dsimp only [V]
      have hθ : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
      have hε₁' : |ε| < ε₁' := by linarith [hbox.1, show rε = ε₁' / 3 from rfl]
      have hr₁' : |r - h / 2| < δ₁' := by linarith [hbox.2.1, show rδ = δ₁' / 3 from rfl]
      have hα₁' : |α| < δ₁' := by linarith [hbox.2.2, show rδ = δ₁' / 3 from rfl]
      have hS_p : S ε (2 * Real.pi * (u + 1)) r α = S ε (2 * Real.pi * u) r α := by
        rw [hθ]
        exact (hS_props ε (2 * Real.pi * u) r α (hε₁'.trans_le (min_le_left _ _))
          (hr₁'.trans_le (min_le_left _ _)) (hα₁'.trans_le (min_le_left _ _))).1
      have hrhs_p : polarRhs γ ε a r (2 * Real.pi * (u + 1))
          (S ε (2 * Real.pi * (u + 1)) r α) α =
          polarRhs γ ε a r (2 * Real.pi * u) (S ε (2 * Real.pi * u) r α) α := by
        rw [hS_p, hθ]
        simp only [polarRhs_def, Real.sin_add_two_pi, Real.cos_add_two_pi,
          show 2 * Real.pi * u + 2 * Real.pi + α = (2 * Real.pi * u + α) + 2 * Real.pi by ring]
      rw [hrhs_p]
    · have hχ0 : χ (ε, r, α) = 0 := hχ_zero ε r α hbox
      dsimp only [V]
      simp [hχ0]
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨ε₀, u₀, r₀, α₀⟩
    by_cases hbox : |ε₀| ≤ 2 * rε ∧ |r₀ - h / 2| ≤ 2 * rδ ∧ |α₀| ≤ 2 * rδ
    · have hε₀ : |ε₀| < ε₁' := by linarith [hbox.1, show rε = ε₁' / 3 from rfl]
      have hr₀ : |r₀ - h / 2| < δ₁' := by linarith [hbox.2.1, show rδ = δ₁' / 3 from rfl]
      have hα₀ : |α₀| < δ₁' := by linarith [hbox.2.2, show rδ = δ₁' / 3 from rfl]
      have hε₀₁ : |ε₀| < ε₁ := hε₀.trans_le (min_le_left _ _)
      have hr₀₁ : |r₀ - h / 2| < δ₁ := hr₀.trans_le (min_le_left _ _)
      have hα₀₁ : |α₀| < δ₁ := hα₀.trans_le (min_le_left _ _)
      have hU_open : IsOpen ({ε : ℝ | |ε| < ε₁} ×ˢ
          ((Set.univ : Set ℝ) ×ˢ ({r : ℝ | |r - h / 2| < δ₁} ×ˢ {α : ℝ | |α| < δ₁}))) :=
        (isOpen_lt continuous_abs continuous_const).prod
          (isOpen_univ.prod ((isOpen_lt continuous_abs continuous_const).preimage
            (continuous_id.sub continuous_const) |>.prod
            (isOpen_lt continuous_abs continuous_const)))
      have hS_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2) (ε₀, u₀, r₀, α₀) := by
        have hmap : ContDiff ℝ ⊤ (fun w : ℝ × ℝ × ℝ × ℝ ↦
            (w.1, 2 * Real.pi * w.2.1, w.2.2.1, w.2.2.2)) :=
          contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd.fst).prodMk
            (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd))
        exact ((hS_smooth.contDiffAt (hU_open.mem_nhds ⟨hε₀₁, trivial, hr₀₁, hα₀₁⟩)).comp
          (ε₀, u₀, r₀, α₀) hmap.contDiffAt).of_le le_top
      obtain ⟨_, hrc₀, hsc₀, _⟩ := hS_props ε₀ (2 * Real.pi * u₀) r₀ α₀ hε₀₁ hr₀₁ hα₀₁
      have hRr_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦ polarRadius γ w.2.2.1)
          (ε₀, u₀, r₀, α₀) :=
        ((contDiffAt_polarRadius hγ hrc₀).of_le le_top).comp
          (ε₀, u₀, r₀, α₀) contDiff_snd.snd.fst.contDiffAt
      have hRs_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          polarRadius γ (S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2)) (ε₀, u₀, r₀, α₀) :=
        ((contDiffAt_polarRadius hγ hsc₀).of_le le_top).comp (g := polarRadius γ)
          (ε₀, u₀, r₀, α₀) hS_at
      have hθ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦ 2 * Real.pi * w.2.1)
          (ε₀, u₀, r₀, α₀) := (contDiff_const.mul contDiff_snd.fst).contDiffAt
      have hα_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2) (ε₀, u₀, r₀, α₀) :=
        contDiff_snd.snd.snd.contDiffAt
      have hr_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1) (ε₀, u₀, r₀, α₀) :=
        contDiff_snd.snd.fst.contDiffAt
      have hε_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.1) (ε₀, u₀, r₀, α₀) :=
        contDiff_fst.contDiffAt
      have hRr_ne : polarRadius γ r₀ ≠ 0 := (polarRadius_pos hγ hrc₀).ne'
      have hRs_ne : polarRadius γ (S ε₀ (2 * Real.pi * u₀) r₀ α₀) ≠ 0 :=
        (polarRadius_pos hγ hsc₀).ne'
      have hθDot_ne : (polarRhs γ ε₀ a r₀ (2 * Real.pi * u₀)
          (S ε₀ (2 * Real.pi * u₀) r₀ α₀) α₀).2.1 ≠ 0 :=
        (lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num))
          (hθDot_ge ε₀ (2 * Real.pi * u₀) r₀ α₀ hε₀ hr₀ hα₀)).ne'
      have hAs_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2 / 2 +
            polarRadius γ (S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2) *
              Real.cos (2 * Real.pi * w.2.1 + w.2.2.2)) (ε₀, u₀, r₀, α₀) :=
        (hS_at.div_const 2).add
          (hRs_at.mul ((Real.contDiff_cos (n := (⊤ : ℕ∞))).contDiffAt.comp _ (hθ_at.add hα_at)))
      have hAr_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          w.2.2.1 / 2 + polarRadius γ w.2.2.1 * Real.cos (2 * Real.pi * w.2.1))
          (ε₀, u₀, r₀, α₀) :=
        (hr_at.div_const 2).add
          (hRr_at.mul ((Real.contDiff_cos (n := (⊤ : ℕ∞))).contDiffAt.comp _ hθ_at))
      have hBr_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          1 + w.2.2.1 / (2 * polarRadius γ w.2.2.1) * Real.cos (2 * Real.pi * w.2.1))
          (ε₀, u₀, r₀, α₀) :=
        contDiffAt_const.add
          ((hr_at.div (contDiffAt_const.mul hRr_at) (mul_ne_zero two_ne_zero hRr_ne)).mul
            ((Real.contDiff_cos (n := (⊤ : ℕ∞))).contDiffAt.comp _ hθ_at))
      have hBs_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          1 + S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2 /
            (2 * polarRadius γ (S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2)) *
            Real.cos (2 * Real.pi * w.2.1 + w.2.2.2)) (ε₀, u₀, r₀, α₀) :=
        contDiffAt_const.add
          ((hS_at.div (contDiffAt_const.mul hRs_at) (mul_ne_zero two_ne_zero hRs_ne)).mul
            ((Real.contDiff_cos (n := (⊤ : ℕ∞))).contDiffAt.comp _ (hθ_at.add hα_at)))
      have hrhs1_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          (polarRhs γ w.1 a w.2.2.1 (2 * Real.pi * w.2.1)
            (S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2) w.2.2.2).1) (ε₀, u₀, r₀, α₀) := by
        simp only [polarRhs_def]
        exact (((((contDiffAt_const.mul hε_at).mul contDiffAt_const).mul hRr_at).mul
          ((Real.contDiff_sin (n := (⊤ : ℕ∞))).contDiffAt.comp _ hθ_at)).mul hAs_at)
      have hrhs2_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          (polarRhs γ w.1 a w.2.2.1 (2 * Real.pi * w.2.1)
            (S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2) w.2.2.2).2.1) (ε₀, u₀, r₀, α₀) := by
        simp only [polarRhs_def]
        exact contDiffAt_const.add
          (((((contDiffAt_const.mul hε_at).mul contDiffAt_const).mul hAs_at).mul hBr_at))
      have hrhs4_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦
          (polarRhs γ w.1 a w.2.2.1 (2 * Real.pi * w.2.1)
            (S w.1 (2 * Real.pi * w.2.1) w.2.2.1 w.2.2.2) w.2.2.2).2.2.2) (ε₀, u₀, r₀, α₀) := by
        simp only [polarRhs_def]
        exact ((contDiffAt_const.mul hε_at).mul contDiffAt_const).mul
          ((hAr_at.mul hBs_at).sub (hAs_at.mul hBr_at))
      have hχ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ × ℝ ↦ χ (w.1, w.2.2.1, w.2.2.2))
          (ε₀, u₀, r₀, α₀) :=
        hχ_smooth.contDiffAt.comp _ (hε_at.prodMk (hr_at.prodMk hα_at))
      exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
        ((hχ_at.mul ((contDiffAt_const.mul hrhs1_at).div hrhs2_at hθDot_ne)).prodMk
          (hχ_at.mul ((contDiffAt_const.mul hrhs4_at).div hrhs2_at hθDot_ne))))
    · have hout_open : IsOpen {w : ℝ × ℝ × ℝ × ℝ |
          ¬ (|w.1| ≤ 2 * rε ∧ |w.2.2.1 - h / 2| ≤ 2 * rδ ∧ |w.2.2.2| ≤ 2 * rδ)} :=
        ((isClosed_le continuous_abs continuous_const).preimage continuous_fst |>.inter
          ((isClosed_le continuous_abs continuous_const).preimage
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
            |>.inter ((isClosed_le continuous_abs continuous_const).preimage
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))).isOpen_compl
      have hev_const : V =ᶠ[nhds (ε₀, u₀, r₀, α₀)]
          fun _ : ℝ × ℝ × ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        filter_upwards [hout_open.mem_nhds hbox] with w hw
        simp only [V, hχ_zero w.1 w.2.2.1 w.2.2.2 hw, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev_const
  -- Global Lipschitz bound via periodicity in u and compactness
  have hV_lip : ∃ K : ℝ≥0, LipschitzWith K V := by
    let K_comp : Set (ℝ × ℝ × ℝ × ℝ) :=
      Set.Icc (-2 * rε) (2 * rε) ×ˢ
        (Set.Icc (0 : ℝ) 1 ×ˢ
          (Set.Icc (h / 2 - 2 * rδ) (h / 2 + 2 * rδ) ×ˢ Set.Icc (-2 * rδ) (2 * rδ)))
    have hK_comp : IsCompact K_comp :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((hV_smooth.fderiv_right (m := 0) (by decide)).continuous.norm.continuousOn)
    have hfderiv_per : ∀ ε u r α,
        fderiv ℝ V (ε, u + 1, r, α) = fderiv ℝ V (ε, u, r, α) := by
      intro ε u r α
      let shift : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
        ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ × ℝ)
      have hshift_fn : (fun w : ℝ × ℝ × ℝ × ℝ ↦ (w.1, w.2.1 + 1, w.2.2.1, w.2.2.2)) =
          fun w ↦ shift w + ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        ext ⟨_, _, _, _⟩ <;> simp [shift]
      have hsh : HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ (w.1, w.2.1 + 1, w.2.2.1, w.2.2.2))
          shift (ε, u, r, α) := by
        rw [hshift_fn]
        exact shift.hasFDerivAt.add_const ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ))
      have hcomp : V ∘ (fun w : ℝ × ℝ × ℝ × ℝ ↦ (w.1, w.2.1 + 1, w.2.2.1, w.2.2.2)) = V :=
        funext fun ⟨e, u', r', a'⟩ ↦ hV_per e u' r' a'
      have hd1 := ((hV_smooth.differentiable (by simp) (ε, u + 1, r, α)).hasFDerivAt.comp
        (ε, u, r, α) hsh)
      rw [hcomp] at hd1
      simpa [shift] using hd1.unique
        (hV_smooth.differentiable (by simp) (ε, u, r, α)).hasFDerivAt
    have hfderiv_shift_int : ∀ (n : ℤ) (ε u r α : ℝ),
        fderiv ℝ V (ε, u + (n : ℝ), r, α) = fderiv ℝ V (ε, u, r, α) := by
      intro n
      induction n using Int.induction_on with
      | zero => intro ε u r α; simp
      | succ k ih =>
        intro ε u r α
        rw [Int.cast_add, Int.cast_one, ← add_assoc, hfderiv_per, ih]
      | pred k ih =>
        intro ε u r α
        have h1 := hfderiv_per ε (u - (k : ℝ) - 1) r α
        rw [show u - (k : ℝ) - 1 + 1 = u - (k : ℝ) by ring] at h1
        have h2 : u + (((- (k : ℤ) - 1 : ℤ) : ℝ)) = u - (k : ℝ) - 1 := by
          push_cast; ring
        have h3 : u + (((- (k : ℤ) : ℤ) : ℝ)) = u - (k : ℝ) := by
          push_cast; ring
        rw [h2, ← h1, ← h3, ih]
    refine ⟨Real.toNNReal M,
      lipschitzWith_of_nnNorm_fderiv_le (hV_smooth.differentiable (by simp))
        fun ⟨ε, u, r, α⟩ ↦ ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0, h / 2, 0)
      ⟨by simp [hrε.le], by simp, by simp [hrδ.le], by simp [hrδ.le]⟩)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM0]
    by_cases hbox : |ε| ≤ 2 * rε ∧ |r - h / 2| ≤ 2 * rδ ∧ |α| ≤ 2 * rδ
    · obtain ⟨hb1, hb2, hb3⟩ := hbox
      set u' := Int.fract u
      have hu'_mem : (ε, u', r, α) ∈ K_comp := by
        refine ⟨?_, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_, ?_⟩
        · rw [abs_le] at hb1; exact ⟨by linarith [hb1.1], by linarith [hb1.2]⟩
        · rw [abs_le] at hb2; exact ⟨by linarith [hb2.1], by linarith [hb2.2]⟩
        · rw [abs_le] at hb3; exact ⟨by linarith [hb3.1], by linarith [hb3.2]⟩
      have hu_eq : (ε, u, r, α) = (ε, u' + (⌊u⌋ : ℝ), r, α) := by
        ext <;> simp [u', Int.fract_add_floor]
      rw [hu_eq, hfderiv_shift_int]
      simpa only [Real.norm_eq_abs, abs_norm] using hM (ε, u', r, α) hu'_mem
    · have hout_open : IsOpen {w : ℝ × ℝ × ℝ × ℝ |
          ¬ (|w.1| ≤ 2 * rε ∧ |w.2.2.1 - h / 2| ≤ 2 * rδ ∧ |w.2.2.2| ≤ 2 * rδ)} :=
        ((isClosed_le continuous_abs continuous_const).preimage continuous_fst |>.inter
          ((isClosed_le continuous_abs continuous_const).preimage
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
            |>.inter ((isClosed_le continuous_abs continuous_const).preimage
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))).isOpen_compl
      have hev_const : V =ᶠ[nhds (ε, u, r, α)]
          fun _ : ℝ × ℝ × ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        filter_upwards [hout_open.mem_nhds hbox] with w hw
        simp only [V, hχ_zero w.1 w.2.2.1 w.2.2.2 hw, zero_mul]
      rw [hev_const.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hM0
  refine ⟨ε₁', δ₁', rε, rδ, V, hε₁', hδ₁', min_le_left _ _, min_le_left _ _, hrε, hrδ,
    by dsimp only [rε]; linarith, by dsimp only [rδ]; linarith,
    fun _ ↦ ⟨rfl, rfl⟩, fun u r α ↦ by dsimp only [V]; simp [polarRhs_def],
    hθDot_ge, ?_, hV_smooth, hV_lip⟩
  intro ε u r α hε hr hα
  dsimp only [V]
  rw [hχ_one ε r α hε hr hα, one_mul, one_mul]

/-- Local trajectory flow, Poincaré return map, and Hadamard remainder for a smooth, globally
Lipschitz vector field on $(\varepsilon, u, r, \alpha)$ with $\dot{\varepsilon} = 0$,
$\dot{u} = 1$, and vanishing $(r, \alpha)$-velocity at $\varepsilon = 0$. -/
private theorem exists_theta_flow_on_box {h rε rδ : ℝ} (hrε : 0 < rε) (hrδ : 0 < rδ)
    (V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ)
    (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V) {Kv : ℝ≥0} (hv : LipschitzWith Kv V)
    (hV_fst_snd : ∀ w, (V w).1 = 0 ∧ (V w).2.1 = 1)
    (hV_zero : ∀ u r α, V (0, u, r, α) = (0, 1, 0, 0)) :
    ∃ (ε₂ δ₂ : ℝ) (P Δ : ℝ → ℝ × ℝ → ℝ × ℝ) (rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ),
      0 < ε₂ ∧ 0 < δ₂ ∧ ε₂ ≤ rε / 2 ∧ δ₂ ≤ rδ / 2 ∧
      Δ = hadamardQuot (fun q : ℝ × (ℝ × ℝ) ↦ P q.1 q.2 - q.2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ P q.1 q.2)
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂})) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ Δ q.1 q.2)
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂})) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ (rSol q.1 q.2.1 q.2.2.1 q.2.2.2,
          αSol q.1 q.2.1 q.2.2.1 q.2.2.2))
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ ({α | |α| < δ₂} ×ˢ Set.univ))) ∧
      Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        (rSol q.1.1 q.1.2.1 q.1.2.2 q.2, αSol q.1.1 q.1.2.1 q.1.2.2 q.2)) ∧
      (∀ u : ℝ, rSol 0 (h / 2) 0 u = h / 2 ∧ αSol 0 (h / 2) 0 u = 0) ∧
      (∀ r α u : ℝ, rSol 0 r α u = r ∧ αSol 0 r α u = α) ∧
      (∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
        rSol ε r α 0 = r ∧ αSol ε r α 0 = α ∧
        P ε (r, α) = (rSol ε r α 1, αSol ε r α 1) ∧
        P ε (r, α) = (r, α) + ε • Δ ε (r, α) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          |rSol ε r α u - h / 2| < rδ / 2 ∧ |αSol ε r α u| < rδ / 2 ∧
          HasDerivAt (rSol ε r α) (V (ε, u, rSol ε r α u, αSol ε r α u)).2.2.1 u ∧
          HasDerivAt (αSol ε r α) (V (ε, u, rSol ε r α u, αSol ε r α u)).2.2.2 u) := by
  obtain ⟨Φ, hΦ0, hΦ_deriv, hΦ_eq, hΦ_smooth⟩ :
      ∃ Φ : ℝ → (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ),
        (∀ x, Φ 0 x = x) ∧
        (∀ x t, HasDerivAt (fun s ↦ Φ s x) (V (Φ t x)) t) ∧
        (∀ {c : ℝ → ℝ × ℝ × ℝ × ℝ}, (∀ t, HasDerivAt c (V (c t)) t) → ∀ t, Φ t (c 0) = c t) ∧
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Φ) := by
    refine ⟨flowOfLipschitz V hv, fun x ↦ by simp,
      fun x t ↦ hasDerivAt_flowOfLipschitz hv x t,
      fun hc t ↦ (eq_flowOfLipschitz hv hc t).symm, ?_⟩
    rw [contDiff_infty]
    intro n
    exact (contDiff_flowOfLipschitz n V hv
      (hV_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).of_le (by simp)
  have hΦ_fst_snd : ∀ ε r α u, (Φ u (ε, 0, r, α)).1 = ε ∧ (Φ u (ε, 0, r, α)).2.1 = u := by
    intro ε r α u
    let V₃ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun q ↦ (1, (V (ε, q.1, q.2.1, q.2.2)).2.2.1, (V (ε, q.1, q.2.1, q.2.2)).2.2.2)
    have hv₃ : LipschitzWith Kv V₃ := by
      refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
      have hV_dist := hv.dist_le_mul (ε, q₁.1, q₁.2.1, q₁.2.2) (ε, q₂.1, q₂.2.1, q₂.2.2)
      have harg_dist : dist (ε, q₁.1, q₁.2.1, q₁.2.2) (ε, q₂.1, q₂.2.1, q₂.2.2) ≤ dist q₁ q₂ := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self]
        exact (max_eq_right (dist_nonneg : 0 ≤ dist q₁ q₂)).le
      have hd3 : dist (V₃ q₁).2.1 (V₃ q₂).2.1 ≤
          dist (V (ε, q₁.1, q₁.2.1, q₁.2.2)) (V (ε, q₂.1, q₂.2.1, q₂.2.2)) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hd4 : dist (V₃ q₁).2.2 (V₃ q₂).2.2 ≤
          dist (V (ε, q₁.1, q₁.2.1, q₁.2.2)) (V (ε, q₂.1, q₂.2.1, q₂.2.2)) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hd1 : dist (V₃ q₁).1 (V₃ q₂).1 ≤ (Kv : ℝ) * dist q₁ q₂ := by
        simp only [V₃, dist_self]; positivity
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le hd1 (max_le
        (hd3.trans (hV_dist.trans (mul_le_mul_of_nonneg_left harg_dist Kv.coe_nonneg)))
        (hd4.trans (hV_dist.trans (mul_le_mul_of_nonneg_left harg_dist Kv.coe_nonneg))))
    let Ψ := flowOfLipschitz V₃ hv₃
    have hΨ_fst : ∀ t, (Ψ t (0, r, α)).1 = t := by
      intro t
      have hd : ∀ s, HasDerivAt (fun τ ↦ (Ψ τ (0, r, α)).1 - τ) 0 s := fun s ↦ by
        have h1 : HasDerivAt (fun τ ↦ (Ψ τ (0, r, α)).1) 1 s := by
          have h := (hasDerivAt_flowOfLipschitz hv₃ (0, r, α) s).fst
          dsimp only [V₃] at h
          exact h
        have h2 : HasDerivAt (fun τ ↦ (Ψ τ (0, r, α)).1 - τ) (1 - 1) s :=
          HasDerivAt.sub h1 (hasDerivAt_id s)
        rwa [sub_self] at h2
      have h0 : (Ψ 0 (0, r, α)).1 - 0 = 0 := by simp [Ψ]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (a := t) (b := 0)
          (fun τ ↦ (Ψ τ (0, r, α)).1 - τ) (fun _ ↦ 0) ht
          (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
        rw [h0, eq_comm, div_eq_zero_iff] at hξ
        rcases hξ with hnum | hden
        · linarith
        · linarith
      · simp [Ψ]
      · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (a := 0) (b := t)
          (fun τ ↦ (Ψ τ (0, r, α)).1 - τ) (fun _ ↦ 0) ht
          (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
        rw [h0, eq_comm, div_eq_zero_iff] at hξ
        rcases hξ with hnum | hden
        · linarith
        · linarith
    let curve : ℝ → ℝ × ℝ × ℝ × ℝ :=
      fun t ↦ (ε, (Ψ t (0, r, α)).1, (Ψ t (0, r, α)).2.1, (Ψ t (0, r, α)).2.2)
    have hcurve_deriv : ∀ t, HasDerivAt curve (V (curve t)) t := by
      intro t
      have hd := hasDerivAt_flowOfLipschitz hv₃ (0, r, α) t
      have hraw : HasDerivAt curve
          ((0 : ℝ), (1 : ℝ), (V₃ (Ψ t (0, r, α))).2.1, (V₃ (Ψ t (0, r, α))).2.2) t :=
        (hasDerivAt_const t ε).prodMk (hd.fst.prodMk (hd.snd.fst.prodMk hd.snd.snd))
      refine hraw.congr_deriv ?_
      ext <;> simp [V₃, curve, (hV_fst_snd _).1, (hV_fst_snd _).2]
    have heq := hΦ_eq hcurve_deriv u
    have h0 : curve 0 = (ε, 0, r, α) := by simp [curve, Ψ]
    rw [h0] at heq
    exact ⟨congrArg Prod.fst heq, (congrArg (fun x ↦ x.2.1) heq).trans (hΨ_fst u)⟩
  let rSol : ℝ → ℝ → ℝ → ℝ → ℝ := fun ε r α u ↦ (Φ u (ε, 0, r, α)).2.2.1
  let αSol : ℝ → ℝ → ℝ → ℝ → ℝ := fun ε r α u ↦ (Φ u (ε, 0, r, α)).2.2.2
  let P : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p ↦ (rSol ε p.1 p.2 1, αSol ε p.1 p.2 1)
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ P q.1 q.2) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (q.1, (0 : ℝ), q.2.1, q.2.2))) :=
      contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd)))
    have hcomp := hΦ_smooth.comp hmap
    exact hcomp.snd.snd.fst.prodMk hcomp.snd.snd.snd
  have hSol_zero : ∀ r α u, rSol 0 r α u = r ∧ αSol 0 r α u = α := by
    intro r α u
    let curve : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ (0, t, r, α)
    have hcurve_deriv : ∀ t, HasDerivAt curve (V (curve t)) t := by
      intro t
      have hraw : HasDerivAt curve ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id t).prodMk
          ((hasDerivAt_const t r).prodMk (hasDerivAt_const t α)))
      refine hraw.congr_deriv ?_
      simp [hV_zero, curve]
    have heq := hΦ_eq hcurve_deriv u
    have h0 : curve 0 = (0, 0, r, α) := rfl
    rw [h0] at heq
    exact ⟨congrArg (fun x ↦ x.2.2.1) heq, congrArg (fun x ↦ x.2.2.2) heq⟩
  have hP_zero : ∀ p : ℝ × ℝ, P 0 p = p := fun ⟨r, α⟩ ↦ by
    simp [P, (hSol_zero r α 1).1, (hSol_zero r α 1).2]
  let Δ : ℝ → ℝ × ℝ → ℝ × ℝ := hadamardQuot (fun q : ℝ × (ℝ × ℝ) ↦ P q.1 q.2 - q.2)
  have hΔ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ Δ q.1 q.2) :=
    contDiff_hadamardQuot (hP_smooth.sub contDiff_snd)
  have hSol_cont : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      (rSol q.1.1 q.1.2.1 q.1.2.2 q.2, αSol q.1.1 q.1.2.1 q.1.2.2 q.2)) := by
    have hmap : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        (q.2, (q.1.1, (0 : ℝ), q.1.2.1, q.1.2.2))) :=
      continuous_snd.prodMk (continuous_fst.fst.prodMk (continuous_const.prodMk
        (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd)))
    exact ((hΦ_smooth.continuous.comp hmap).snd.snd.fst.prodMk
      (hΦ_smooth.continuous.comp hmap).snd.snd.snd)
  let W_in : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - h / 2| < rδ / 2 ∧ |p.2| < rδ / 2}
  have hW_in : IsOpen W_in :=
    ((isOpen_lt continuous_abs continuous_const).preimage
      (continuous_fst.sub continuous_const)).inter
      ((isOpen_lt continuous_abs continuous_const).preimage continuous_snd)
  obtain ⟨U_par, V_int, hU_par, _, h0_mem, hIcc_sub, hmaps⟩ :=
    generalized_tube_lemma (s := {(0, h / 2, 0)}) (t := Set.Icc (0 : ℝ) 1)
      isCompact_singleton isCompact_Icc (hW_in.preimage hSol_cont)
      (by
        rintro ⟨q, u⟩ ⟨hq, _⟩
        rw [Set.mem_singleton_iff] at hq; subst hq
        simp only [Set.mem_preimage, W_in, Set.mem_ofPred_eq]
        rw [(hSol_zero (h / 2) 0 u).1, (hSol_zero (h / 2) 0 u).2, sub_self, abs_zero]
        exact ⟨half_pos hrδ, half_pos hrδ⟩)
  have hmaps_mem : ∀ ε r α u, (ε, r, α) ∈ U_par → u ∈ V_int →
      |rSol ε r α u - h / 2| < rδ / 2 ∧ |αSol ε r α u| < rδ / 2 := by
    intro ε r α u hp hu
    have hm := hmaps (Set.mk_mem_prod hp hu)
    simp only [Set.mem_preimage, W_in, Set.mem_ofPred_eq] at hm
    exact hm
  obtain ⟨ρ_tube, hρ_tube, hball_sub⟩ := Metric.isOpen_iff.mp hU_par (0, h / 2, 0)
    (h0_mem rfl)
  set ε₂ := min (rε / 2) (ρ_tube / 4)
  set δ₂ := min (rδ / 2) (ρ_tube / 4)
  have hε₂ : 0 < ε₂ := lt_min (half_pos hrε) (div_pos hρ_tube (by norm_num))
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hrδ) (div_pos hρ_tube (by norm_num))
  have hsub_tube : ∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      (ε, r, α) ∈ U_par := by
    intro ε r α hε hr hα
    apply hball_sub
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero]
    have hε' : |ε| < ρ_tube :=
      hε.trans_le ((min_le_right (rε / 2) (ρ_tube / 4)).trans (by linarith))
    have hr' : |r - h / 2| < ρ_tube :=
      hr.trans_le ((min_le_right (rδ / 2) (ρ_tube / 4)).trans (by linarith))
    have hα' : |α| < ρ_tube :=
      hα.trans_le ((min_le_right (rδ / 2) (ρ_tube / 4)).trans (by linarith))
    exact max_lt hε' (max_lt hr' hα')
  refine ⟨ε₂, δ₂, P, Δ, rSol, αSol, hε₂, hδ₂,
    min_le_left _ _, min_le_left _ _, rfl,
    hP_smooth.contDiffOn, hΔ_smooth.contDiffOn, ?_, hSol_cont,
    fun u ↦ hSol_zero (h / 2) 0 u, hSol_zero, ?_⟩
  · have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦
        (q.2.2.2, (q.1, (0 : ℝ), q.2.1, q.2.2.1))) :=
      contDiff_snd.snd.snd.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)))
    have hcomp := hΦ_smooth.comp hmap
    exact (hcomp.snd.snd.fst.prodMk hcomp.snd.snd.snd).contDiffOn
  · intro ε r α hε hr hα
    refine ⟨by simp [rSol, hΦ0], by simp [αSol, hΦ0], rfl, ?_, ?_⟩
    · have h := smul_hadamardQuot (hP_smooth.sub contDiff_snd)
        (fun p ↦ sub_eq_zero.mpr (hP_zero p)) ε (r, α)
      dsimp only [Δ] at h ⊢
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h1 h2
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        linarith
    · intro u hu
      obtain ⟨hr_box, hα_box⟩ := hmaps_mem ε r α u (hsub_tube ε r α hε hr hα) (hIcc_sub hu)
      have hd := hΦ_deriv (ε, 0, r, α) u
      have h1 := (hΦ_fst_snd ε r α u).1
      have h2 := (hΦ_fst_snd ε r α u).2
      have hΦ_eq_t : Φ u (ε, 0, r, α) =
          (ε, u, (Φ u (ε, 0, r, α)).2.2.1, (Φ u (ε, 0, r, α)).2.2.2) := by
        ext <;> simp [h1, h2]
      have hdr_raw : HasDerivAt (rSol ε r α) (V (Φ u (ε, 0, r, α))).2.2.1 u := hd.snd.snd.fst
      have hdα_raw : HasDerivAt (αSol ε r α) (V (Φ u (ε, 0, r, α))).2.2.2 u := hd.snd.snd.snd
      refine ⟨hr_box, hα_box, ?_, ?_⟩
      · refine hdr_raw.congr_deriv ?_
        dsimp only [rSol, αSol]
        rw [hΦ_eq_t]
      · refine hdα_raw.congr_deriv ?_
        dsimp only [rSol, αSol]
        rw [hΦ_eq_t]

/-- Full reduced $\theta$-flow data on $u \in [0, 1]$ ($\theta = 2\pi u$) restricted to the
energy surface $s = S_\varepsilon(\theta, r, \alpha)$, bundling the trajectories
$(r_{\mathrm{sol}}(\varepsilon, r_0, \alpha_0, u),
\alpha_{\mathrm{sol}}(\varepsilon, r_0, \alpha_0, u))$ and the Poincaré return map
$P_\varepsilon(r_0, \alpha_0) = (r_0, \alpha_0) + \varepsilon \Delta_\varepsilon(r_0, \alpha_0)$. -/
theorem exists_reduced_poincareMap_data {γ a h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    ∃ (ε₂ δ₂ : ℝ) (S : ℝ → ℝ → ℝ → ℝ → ℝ)
      (P Δ : ℝ → ℝ × ℝ → ℝ × ℝ) (rSol αSol : ℝ → ℝ → ℝ → ℝ → ℝ),
      0 < ε₂ ∧ 0 < δ₂ ∧
      (∀ ε θ r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
        S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
        barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
        polarHamiltonian γ ε a r θ (S ε θ r α) α = h ∧
        0 < (polarRhs γ ε a r θ (S ε θ r α) α).2.1) ∧
      (∀ θ r α, |r - h / 2| < δ₂ → |α| < δ₂ → S 0 θ r α = h - r) ∧
      ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
        ({ε | |ε| < ε₂} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂}))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ P q.1 q.2)
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂})) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ Δ q.1 q.2)
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂})) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ (rSol q.1 q.2.1 q.2.2.1 q.2.2.2,
          αSol q.1 q.2.1 q.2.2.1 q.2.2.2))
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ ({α | |α| < δ₂} ×ˢ Set.univ))) ∧
      (∀ u : ℝ, rSol 0 (h / 2) 0 u = h / 2 ∧ αSol 0 (h / 2) 0 u = 0) ∧
      (∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
        rSol ε r α 0 = r ∧ αSol ε r α 0 = α ∧
        P ε (r, α) = (rSol ε r α 1, αSol ε r α 1) ∧
        P ε (r, α) = (r, α) + ε • Δ ε (r, α) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (rSol ε r α)
            (2 * Real.pi * (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
              (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).1 /
              (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
                (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).2.1) u ∧
          HasDerivAt (αSol ε r α)
            (2 * Real.pi * (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
              (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).2.2.2 /
              (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
                (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).2.1) u) ∧
      (∀ r α, |r - h / 2| < δ₂ → |α| < δ₂ →
        Δ 0 (r, α) = (avgF11 γ a h r α, avgF12 γ a h r α)) := by
  obtain ⟨ε₁, δ₁, S, hε₁, hδ₁, hS_props, hS_zero, hS_smooth, _⟩ :=
    exists_energySurface_param (a := a) hγ hh
  obtain ⟨ε₁', δ₁', rε, rδ, V, hε₁', hδ₁', hε₁'_le, hδ₁'_le, hrε, hrδ,
    hrε_le, hrδ_le, hV_fst_snd, hV_zero, hθDot_ge, hV_box, hV_smooth, Kv, hv⟩ :=
    exists_truncated_theta_vectorField (a := a) hγ hh hε₁ hδ₁ hS_props hS_smooth
  obtain ⟨ε₂, δ₂, P, Δ, rSol, αSol, hε₂, hδ₂, hε₂_rε, hδ₂_rδ, hΔ_eq,
    hP_smooth, hΔ_smooth, hSol_smooth, hSol_cont, hSol_zero_base, hSol_zero, hflow_box⟩ :=
    exists_theta_flow_on_box hrε hrδ V hV_smooth hv hV_fst_snd hV_zero
  have hε₂_le : ε₂ ≤ ε₁' := hε₂_rε.trans (by linarith)
  have hδ₂_le : δ₂ ≤ δ₁' := hδ₂_rδ.trans (by linarith)
  have hSol_ode : ∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |rSol ε r α u - h / 2| < rδ / 2 ∧ |αSol ε r α u| < rδ / 2 ∧
        HasDerivAt (rSol ε r α)
          (2 * Real.pi * (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
            (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).1 /
            (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
              (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).2.1) u ∧
        HasDerivAt (αSol ε r α)
          (2 * Real.pi * (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
            (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).2.2.2 /
            (polarRhs γ ε a (rSol ε r α u) (2 * Real.pi * u)
              (S ε (2 * Real.pi * u) (rSol ε r α u) (αSol ε r α u)) (αSol ε r α u)).2.1) u := by
    intro ε r α hε hr hα u hu
    obtain ⟨hr_box, hα_box, hdr, hdα⟩ :=
      (hflow_box ε r α hε hr hα).2.2.2.2 u hu
    have hV_eq := hV_box ε u (rSol ε r α u) (αSol ε r α u)
      (hε.le.trans hε₂_rε) hr_box.le hα_box.le
    refine ⟨hr_box, hα_box, ?_, ?_⟩
    · rw [hV_eq] at hdr; exact hdr
    · rw [hV_eq] at hdα; exact hdα
  refine ⟨ε₂, δ₂, S, P, Δ, rSol, αSol, hε₂, hδ₂, ?_, ?_, ?_, hP_smooth, hΔ_smooth,
    hSol_smooth, hSol_zero_base, ?_, ?_⟩
  · intro ε θ r α hε hr hα
    have hε' : |ε| < ε₁' := hε.trans_le hε₂_le
    have hr' : |r - h / 2| < δ₁' := hr.trans_le hδ₂_le
    have hα' : |α| < δ₁' := hα.trans_le hδ₂_le
    obtain ⟨h1, h2, h3, h4⟩ := hS_props ε θ r α
      (hε'.trans_le hε₁'_le) (hr'.trans_le hδ₁'_le) (hα'.trans_le hδ₁'_le)
    exact ⟨h1, h2, h3, h4,
      lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) (hθDot_ge ε θ r α hε' hr' hα')⟩
  · intro θ r α hr hα
    exact hS_zero θ r α
      ((hr.trans_le hδ₂_le).trans_le hδ₁'_le) ((hα.trans_le hδ₂_le).trans_le hδ₁'_le)
  · exact hS_smooth.mono (Set.prod_mono
      (fun ε hε ↦ ((show |ε| < ε₂ from hε).trans_le hε₂_le).trans_le hε₁'_le)
      (Set.prod_mono Set.Subset.rfl (Set.prod_mono
        (fun r hr ↦ ((show |r - h / 2| < δ₂ from hr).trans_le hδ₂_le).trans_le hδ₁'_le)
        (fun α hα ↦ ((show |α| < δ₂ from hα).trans_le hδ₂_le).trans_le hδ₁'_le))))
  · intro ε r α hε hr hα
    obtain ⟨h0r, h0α, hP1, hP2, _⟩ := hflow_box ε r α hε hr hα
    exact ⟨h0r, h0α, hP1, hP2, fun u hu ↦
      ⟨(hSol_ode ε r α hε hr hα u hu).2.2.1, (hSol_ode ε r α hε hr hα u hu).2.2.2⟩⟩
  · intro r α hr0 hα0
    -- Δ 0 (r, α) = fderiv ℝ (fun e ↦ P e (r, α) - (r, α)) 0 1
    have hΔ0_eq : Δ 0 (r, α) = fderiv ℝ (fun e ↦ P e (r, α) - (r, α)) 0 (1 : ℝ) := by
      rw [hΔ_eq]
      exact hadamardQuot_zero (fun q : ℝ × (ℝ × ℝ) ↦ P q.1 q.2 - q.2) (r, α)
    rw [hΔ0_eq]
    -- Compute derivative of e ↦ P e (r, α) - (r, α) at e = 0 as ∫ u in 0..1, G 0 u r α
    let G : ℝ → ℝ → ℝ × ℝ := fun e u ↦
      let ru := rSol e r α u; let αu := αSol e r α u; let θu := 2 * Real.pi * u
      let su := S e θu ru αu
      (2 * Real.pi * (2 * Real.sqrt 2 * a * polarRadius γ ru * Real.sin θu *
          (su / 2 + polarRadius γ su * Real.cos (θu + αu))) /
          (polarRhs γ e a ru θu su αu).2.1,
        2 * Real.pi * (Real.sqrt 2 * a *
          ((ru / 2 + polarRadius γ ru * Real.cos θu) *
              (1 + su / (2 * polarRadius γ su) * Real.cos (θu + αu)) -
            (su / 2 + polarRadius γ su * Real.cos (θu + αu)) *
              (1 + ru / (2 * polarRadius γ ru) * Real.cos θu))) /
          (polarRhs γ e a ru θu su αu).2.1)
    have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
        (Metric.closedBall (0 : ℝ) (ε₂ / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
      rintro ⟨e₀, u₀⟩ ⟨he₀, hu₀⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at he₀
      have he₀' : |e₀| < ε₂ := by linarith
      obtain ⟨hru, hαu, _, _⟩ := hSol_ode e₀ r α he₀' hr0 hα0 u₀ hu₀
      have he₁' : |e₀| < ε₁' := he₀'.trans_le hε₂_le
      have hru₁ : |rSol e₀ r α u₀ - h / 2| < δ₁' := by linarith
      have hαu₁ : |αSol e₀ r α u₀| < δ₁' := by linarith
      have he₁ : |e₀| < ε₁ := he₁'.trans_le hε₁'_le
      have hru₁' : |rSol e₀ r α u₀ - h / 2| < δ₁ := hru₁.trans_le hδ₁'_le
      have hαu₁' : |αSol e₀ r α u₀| < δ₁ := hαu₁.trans_le hδ₁'_le
      obtain ⟨_, hrc, hsc, _⟩ := hS_props e₀ (2 * Real.pi * u₀)
        (rSol e₀ r α u₀) (αSol e₀ r α u₀) he₁ hru₁' hαu₁'
      have hθDot_ne : (polarRhs γ e₀ a (rSol e₀ r α u₀) (2 * Real.pi * u₀)
          (S e₀ (2 * Real.pi * u₀) (rSol e₀ r α u₀) (αSol e₀ r α u₀))
          (αSol e₀ r α u₀)).2.1 ≠ 0 :=
        (lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num))
          (hθDot_ge e₀ (2 * Real.pi * u₀) (rSol e₀ r α u₀) (αSol e₀ r α u₀)
            he₁' hru₁ hαu₁)).ne'
      have hRr_ne : polarRadius γ (rSol e₀ r α u₀) ≠ 0 := (polarRadius_pos hγ hrc).ne'
      have hRs_ne : polarRadius γ (S e₀ (2 * Real.pi * u₀) (rSol e₀ r α u₀) (αSol e₀ r α u₀)) ≠ 0 :=
        (polarRadius_pos hγ hsc).ne'
      have hr_c : ContinuousAt (fun p : ℝ × ℝ ↦ rSol p.1 r α p.2) (e₀, u₀) :=
        Continuous.continuousAt (hSol_cont.fst.comp
          ((continuous_fst.prodMk ((continuous_const (y := r)).prodMk
            (continuous_const (y := α)))).prodMk continuous_snd))
      have hα_c : ContinuousAt (fun p : ℝ × ℝ ↦ αSol p.1 r α p.2) (e₀, u₀) :=
        Continuous.continuousAt (hSol_cont.snd.comp
          ((continuous_fst.prodMk ((continuous_const (y := r)).prodMk
            (continuous_const (y := α)))).prodMk continuous_snd))
      have hU_open : IsOpen ({ε : ℝ | |ε| < ε₁} ×ˢ
          ((Set.univ : Set ℝ) ×ˢ ({r : ℝ | |r - h / 2| < δ₁} ×ˢ {α : ℝ | |α| < δ₁}))) :=
        (isOpen_lt continuous_abs continuous_const).prod
          (isOpen_univ.prod ((isOpen_lt continuous_abs continuous_const).preimage
            (continuous_id.sub continuous_const) |>.prod
            (isOpen_lt continuous_abs continuous_const)))
      have hS_c : ContinuousAt (fun p : ℝ × ℝ ↦
          S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2)) (e₀, u₀) :=
        (hS_smooth.continuousOn.continuousAt
          (hU_open.mem_nhds ⟨he₁, trivial, hru₁', hαu₁'⟩)).comp
          (continuousAt_fst.prodMk ((continuousAt_const.mul continuousAt_snd).prodMk
            (hr_c.prodMk hα_c)))
      have hRr_c : ContinuousAt (fun p : ℝ × ℝ ↦ polarRadius γ (rSol p.1 r α p.2)) (e₀, u₀) :=
        ContinuousAt.comp' (f := fun p : ℝ × ℝ ↦ rSol p.1 r α p.2)
          (contDiffAt_polarRadius hγ hrc).continuousAt hr_c
      have hRs_c : ContinuousAt (fun p : ℝ × ℝ ↦
          polarRadius γ (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2)))
          (e₀, u₀) :=
        ContinuousAt.comp'
          (f := fun p : ℝ × ℝ ↦ S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2))
          (contDiffAt_polarRadius hγ hsc).continuousAt hS_c
      have hθ_c : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.2) (e₀, u₀) :=
        continuousAt_const.mul continuousAt_snd
      have hθα_c : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.2 + αSol p.1 r α p.2)
          (e₀, u₀) := hθ_c.add hα_c
      have hBr_c : ContinuousAt (fun p : ℝ × ℝ ↦
          rSol p.1 r α p.2 / 2 + polarRadius γ (rSol p.1 r α p.2) * Real.cos (2 * Real.pi * p.2))
          (e₀, u₀) :=
        (hr_c.div_const 2).add (hRr_c.mul (Real.continuous_cos.continuousAt.comp hθ_c))
      have hBs_c : ContinuousAt (fun p : ℝ × ℝ ↦
          S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2) / 2 +
            polarRadius γ (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2)) *
              Real.cos (2 * Real.pi * p.2 + αSol p.1 r α p.2)) (e₀, u₀) :=
        (hS_c.div_const 2).add (hRs_c.mul (Real.continuous_cos.continuousAt.comp hθα_c))
      have hCr_c : ContinuousAt (fun p : ℝ × ℝ ↦
          1 + rSol p.1 r α p.2 / (2 * polarRadius γ (rSol p.1 r α p.2)) *
            Real.cos (2 * Real.pi * p.2)) (e₀, u₀) :=
        continuousAt_const.add ((hr_c.div (continuousAt_const.mul hRr_c)
          (mul_ne_zero two_ne_zero hRr_ne)).mul (Real.continuous_cos.continuousAt.comp hθ_c))
      have hCs_c : ContinuousAt (fun p : ℝ × ℝ ↦
          1 + S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2) /
            (2 * polarRadius γ (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2))) *
              Real.cos (2 * Real.pi * p.2 + αSol p.1 r α p.2)) (e₀, u₀) :=
        continuousAt_const.add ((hS_c.div (continuousAt_const.mul hRs_c)
          (mul_ne_zero two_ne_zero hRs_ne)).mul (Real.continuous_cos.continuousAt.comp hθα_c))
      have hθDot_c : ContinuousAt (fun p : ℝ × ℝ ↦
          (polarRhs γ p.1 a (rSol p.1 r α p.2) (2 * Real.pi * p.2)
            (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2))
            (αSol p.1 r α p.2)).2.1) (e₀, u₀) :=
        continuousAt_const.add
          ((((continuousAt_const.mul continuousAt_fst).mul continuousAt_const).mul hBs_c).mul
            hCr_c)
      refine ContinuousAt.continuousWithinAt ?_
      have hnum1 : ContinuousAt (fun p : ℝ × ℝ ↦
          2 * Real.pi * (2 * Real.sqrt 2 * a * polarRadius γ (rSol p.1 r α p.2) *
            Real.sin (2 * Real.pi * p.2) *
              (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2) / 2 +
                polarRadius γ (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2)) *
                  Real.cos (2 * Real.pi * p.2 + αSol p.1 r α p.2)))) (e₀, u₀) :=
        continuousAt_const.mul
          ((((continuousAt_const.mul hRr_c).mul (Real.continuous_sin.continuousAt.comp hθ_c)).mul
            hBs_c))
      have hnum2 : ContinuousAt (fun p : ℝ × ℝ ↦
          2 * Real.pi * (Real.sqrt 2 * a *
            ((rSol p.1 r α p.2 / 2 + polarRadius γ (rSol p.1 r α p.2) *
                Real.cos (2 * Real.pi * p.2)) *
                (1 + S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2) /
                  (2 * polarRadius γ (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2)
                    (αSol p.1 r α p.2))) *
                  Real.cos (2 * Real.pi * p.2 + αSol p.1 r α p.2)) -
              (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2) / 2 +
                polarRadius γ (S p.1 (2 * Real.pi * p.2) (rSol p.1 r α p.2) (αSol p.1 r α p.2)) *
                  Real.cos (2 * Real.pi * p.2 + αSol p.1 r α p.2)) *
                (1 + rSol p.1 r α p.2 / (2 * polarRadius γ (rSol p.1 r α p.2)) *
                  Real.cos (2 * Real.pi * p.2))))) (e₀, u₀) :=
        continuousAt_const.mul (continuousAt_const.mul ((hBr_c.mul hCs_c).sub (hBs_c.mul hCr_c)))
      exact (hnum1.div hθDot_c hθDot_ne).prodMk (hnum2.div hθDot_c hθDot_ne)
    have hG_ucont : UniformContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
        (Metric.closedBall (0 : ℝ) (ε₂ / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((isCompact_closedBall (x := (0 : ℝ)) (r := ε₂ / 2)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hG_cont
    have hP_int : ∀ e, |e| < ε₂ / 2 →
        P e (r, α) - (r, α) = e • ∫ u in (0 : ℝ)..1, G e u := by
      intro e he
      have he_mem : e ∈ Metric.closedBall (0 : ℝ) (ε₂ / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact he.le
      rw [← intervalIntegral.integral_smul]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t ↦ (rSol e r α t, αSol e r α t)) (e • G e u) u := by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        obtain ⟨_, _, hdr, hdα⟩ := hSol_ode e r α (by linarith) hr0 hα0 u hu
        have hpair : HasDerivAt (fun t ↦ (rSol e r α t, αSol e r α t))
            ((2 * Real.pi * (polarRhs γ e a (rSol e r α u) (2 * Real.pi * u)
              (S e (2 * Real.pi * u) (rSol e r α u) (αSol e r α u)) (αSol e r α u)).1 /
              (polarRhs γ e a (rSol e r α u) (2 * Real.pi * u)
                (S e (2 * Real.pi * u) (rSol e r α u) (αSol e r α u)) (αSol e r α u)).2.1),
              (2 * Real.pi * (polarRhs γ e a (rSol e r α u) (2 * Real.pi * u)
                (S e (2 * Real.pi * u) (rSol e r α u) (αSol e r α u)) (αSol e r α u)).2.2.2 /
                (polarRhs γ e a (rSol e r α u) (2 * Real.pi * u)
                  (S e (2 * Real.pi * u) (rSol e r α u) (αSol e r α u)) (αSol e r α u)).2.1))
            u := hdr.prodMk hdα
        refine hpair.congr_deriv ?_
        ext <;>
          simp only [G, polarRhs_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      have hcont_u : ContinuousOn (fun u ↦ e • G e u) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (continuousOn_const (c := e)).smul (hG_cont.comp (f := fun u : ℝ ↦ (e, u))
          (continuous_const.prodMk continuous_id).continuousOn (fun u hu ↦ ⟨he_mem, hu⟩))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_u.intervalIntegrable]
      obtain ⟨h0r, h0α, hP1, _, _⟩ := hflow_box e r α (by linarith) hr0 hα0
      rw [hP1, h0r, h0α]
    have hP_zero : P 0 (r, α) = (r, α) := by
      obtain ⟨_, _, hP1, _, _⟩ := hflow_box 0 r α (by simp [hε₂]) hr0 hα0
      rw [hP1, (hSol_zero r α 1).1, (hSol_zero r α 1).2]
    have hG_int : ∀ e, |e| ≤ ε₂ / 2 → IntervalIntegrable (G e) volume 0 1 := by
      intro e he
      have he_mem : e ∈ Metric.closedBall (0 : ℝ) (ε₂ / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact he
      have hc : ContinuousOn (G e) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hG_cont.comp (f := fun u : ℝ ↦ (e, u))
          (continuous_const.prodMk continuous_id).continuousOn (fun u hu ↦ ⟨he_mem, hu⟩)
      exact hc.intervalIntegrable
    let I : ℝ → ℝ × ℝ := fun e ↦ ∫ u in (0 : ℝ)..1, G e u
    have hI_cont : Tendsto I (nhds 0) (nhds (I 0)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hG_ucont (η / 2) (half_pos hη)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos hε₂) hδ)] with e he
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at he
      have he_le : |e| ≤ ε₂ / 2 := (he.trans_le (min_le_left _ _)).le
      have he_mem : e ∈ Metric.closedBall (0 : ℝ) (ε₂ / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact he_le
      have h0_mem' : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (ε₂ / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_zero]; positivity
      have hint_e : IntervalIntegrable (G e) volume 0 1 := hG_int e he_le
      have hint_0 : IntervalIntegrable (G 0) volume 0 1 :=
        hG_int 0 (by simp only [abs_zero]; positivity)
      rw [dist_eq_norm]
      dsimp only [I]
      rw [← intervalIntegral.integral_sub hint_e hint_0]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / 2) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
        have hd_pair : dist (e, u) (0, u) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
            max_eq_left (abs_nonneg e)]
          exact he.trans_le (min_le_right _ _)
        simpa [dist_eq_norm] using (hdist (e, u) ⟨he_mem, hu'⟩ (0, u) ⟨h0_mem', hu'⟩ hd_pair).le
      simp only [sub_zero, abs_one, mul_one] at hle
      linarith
    have hderiv0 : HasDerivAt (fun e ↦ P e (r, α) - (r, α)) (I 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun e : ℝ ↦ e⁻¹ • ((P e (r, α) - (r, α)) - (P 0 (r, α) - (r, α)))) =ᶠ[
          nhdsWithin 0 {0}ᶜ] I := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε₂)),
          self_mem_nhdsWithin] with e he hne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at he
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
        rw [hP_zero, sub_self, sub_zero, hP_int e he, inv_smul_smul₀ hne]
      simpa only [zero_add] using Tendsto.congr' hev.symm (hI_cont.mono_left nhdsWithin_le_nhds)
    have hfd_eq : fderiv ℝ (fun e ↦ P e (r, α) - (r, α)) 0 (1 : ℝ) = I 0 := by
      have h1 : HasDerivAt (fun e ↦ P e (r, α) - (r, α))
          (fderiv ℝ (fun e ↦ P e (r, α) - (r, α)) 0 (1 : ℝ)) 0 :=
        hderiv0.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
      exact h1.unique hderiv0
    rw [hfd_eq]
    have hG0 : ∀ u, G 0 u =
        (2 * Real.pi * firstOrderF11 γ a h (2 * Real.pi * u) r α,
          2 * Real.pi * firstOrderF12 γ a h (2 * Real.pi * u) r α) := by
      intro u
      have hS0 : S 0 (2 * Real.pi * u) r α = h - r := hS_zero (2 * Real.pi * u) r α
        ((hr0.trans_le hδ₂_le).trans_le hδ₁'_le)
        ((hα0.trans_le hδ₂_le).trans_le hδ₁'_le)
      dsimp only [G]
      rw [(hSol_zero r α u).1, (hSol_zero r α u).2, hS0]
      simp only [polarRhs_def, firstOrderF11_def, firstOrderF12_def, zero_mul, mul_zero, add_zero]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hrt2 : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      ext <;> field_simp [hpi, hrt2]
    have hint_0 : IntervalIntegrable (G 0) volume 0 1 :=
      hG_int 0 (by simp only [abs_zero]; positivity)
    ext
    · have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint_0
      simp only [ContinuousLinearMap.coe_fst'] at h1
      rw [← h1]
      simp_rw [hG0]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun θ ↦ firstOrderF11 γ a h θ r α)
          (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      simp only [mul_zero, mul_one, smul_eq_mul,
        mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      exact integral_firstOrderF11 γ a h r α
    · have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint_0
      simp only [ContinuousLinearMap.coe_snd'] at h2
      rw [← h2]
      simp_rw [hG0]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun θ ↦ firstOrderF12 γ a h θ r α)
          (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      simp only [mul_zero, mul_one, smul_eq_mul,
        mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      exact integral_firstOrderF12 γ a h r α

/-- Reduced $2\pi$-periodic $\theta$-parameterized system and Poincaré return map
$P_\varepsilon(r, \alpha) = (r, \alpha) + \varepsilon \Delta_\varepsilon(r, \alpha)$ on the
section $\theta = 0 \pmod{2\pi}$ restricted to $\mathcal{H} = h$. -/
theorem exists_reduced_poincareMap {γ a h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    ∃ (ε₂ δ₂ : ℝ) (P Δ : ℝ → ℝ × ℝ → ℝ × ℝ),
      0 < ε₂ ∧ 0 < δ₂ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ P q.1 q.2)
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂})) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ Δ q.1 q.2)
        ({ε | |ε| < ε₂} ×ˢ ({r | |r - h / 2| < δ₂} ×ˢ {α | |α| < δ₂})) ∧
      (∀ ε r α, |ε| < ε₂ → |r - h / 2| < δ₂ → |α| < δ₂ →
        P ε (r, α) = (r, α) + ε • Δ ε (r, α)) ∧
      (∀ r α, |r - h / 2| < δ₂ → |α| < δ₂ →
        Δ 0 (r, α) = (avgF11 γ a h r α, avgF12 γ a h r α)) := by
  obtain ⟨ε₂, δ₂, _, P, Δ, _, _, hε₂, hδ₂, _, _, _, hP, hΔ, _, _, hflow, hΔ0⟩ :=
    exists_reduced_poincareMap_data (a := a) hγ hh
  exact ⟨ε₂, δ₂, P, Δ, hε₂, hδ₂, hP, hΔ,
    fun ε r α hε hr hα ↦ (hflow ε r α hε hr hα).2.2.2.1, hΔ0⟩

end Papers.arxiv_2606_22322
