module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.SlowInnerODE
public import Papers.arxiv_2601_20762.RadialH2Bridge

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Radial-Mode Regularity, Hadamard Smoothness, Rayleigh Bound, and Sobolev Non-Vanishing

This module provides the radial regularity and spectral auxiliary lemmas used in
`EfimovAsymptotics.lean` for G. Basti, D. Ferretti, and A. Teta, *A Zero-Range Model for the
Efimov Effect in the Born-Oppenheimer Approximation* (`arXiv:2601.20762v1`):

1. **Hadamard $s$-wave smoothness at the origin**: definition of `innerSWaveMode`
   ($\zeta_\lambda(r) = w_\lambda(r)/r$ for $r > 0$, extended by $1$ for $r \le 0$), existence of
   a global $C^2(\mathbb{R})$ extension matching $[0, r_0]$ with $\zeta_\lambda'(0^+) = 0$ and
   $\zeta_\lambda''(0^+) = (v(0) + \lambda^2)/3$ (`exists_contDiff_two_extension_innerSWaveMode`),
   and $C^2([0, r_0])$ regularity (`contDiffOn_two_innerSWaveMode`).
2. **Piecewise $C^2$ gluing**: `contDiffOn_two_of_piecewise_hasDerivAt` glues a $C^1(\mathbb{R})$
   function whose derivative satisfies an ODE away from $r_0$ and matches one-sided derivatives at
   $r_0$ into a $C^2((0, \infty))$ solution.
3. **Rayleigh lower bound**: `sInf_le_of_radial_ode` establishes
   $\inf_{[0,\infty)} V \le E_{\mathrm{BO}}$ for any nonzero decaying
   $C^1(\mathbb{R}) \cap C^2(0,\infty)$ solution of $u'' = (\mu V + \lambda^2) u$ with
   $u(0) = 0$.
4. **Sobolev non-vanishing**: `wkp_ne_zero_of_continuous_ne_zero` upgrades a continuous nonzero
   witness to non-vanishing in $H^2(\mathbb{R}_+)$.

## Main declarations

* `innerSWaveMode`, `innerSWaveMode_zero`, `innerSWaveMode_of_pos`,
  `exists_contDiff_two_extension_innerSWaveMode`, `contDiffOn_two_innerSWaveMode`,
  `derivWithin_innerSWaveMode_zero`, `derivWithin_derivWithin_innerSWaveMode_zero`.
* `contDiffOn_two_of_piecewise_hasDerivAt`.
* `sInf_le_of_radial_ode`.
* `wkp_ne_zero_of_continuous_ne_zero`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Real Topology

public section

namespace Papers.arxiv_2601_20762

/-! ### Hadamard Smoothness of the Regular Inner $s$-Wave Mode $w_\lambda(r)/r$ -/

/-- Regular inner radial $s$-wave mode $\zeta_\lambda(r) = w_\lambda(r)/r$ for $r > 0$,
extended by $\zeta_\lambda(r) = 1$ for $r \le 0$. -/
@[expose] def innerSWaveMode (v : ℝ → ℝ) (r₀ lam r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else innerSolution v r₀ lam r / r

/-- Value of `innerSWaveMode` at the origin: $\zeta_\lambda(0) = 1$. -/
@[simp]
theorem innerSWaveMode_zero (v : ℝ → ℝ) (r₀ lam : ℝ) :
    innerSWaveMode v r₀ lam 0 = 1 := by
  simp [innerSWaveMode]

/-- Unfolding formula for `innerSWaveMode` at $r > 0$. -/
theorem innerSWaveMode_of_pos (v : ℝ → ℝ) (r₀ lam : ℝ) {r : ℝ} (hr : 0 < r) :
    innerSWaveMode v r₀ lam r = innerSolution v r₀ lam r / r := by
  simp [innerSWaveMode, not_le.mpr hr]

private lemma hasDerivAt_piecewise_Icc {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F F' fL fL' fM fM' fR fR' : ℝ → ℝ}
    (hFL : EqOn F fL (Iic 0)) (hFM : EqOn F fM (Icc 0 r₀)) (hFR : EqOn F fR (Ici r₀))
    (hF'L : EqOn F' fL' (Iic 0)) (hF'M : EqOn F' fM' (Icc 0 r₀)) (hF'R : EqOn F' fR' (Ici r₀))
    (hfL : ∀ s, HasDerivAt fL (fL' s) s) (hfL'0 : fL' 0 = F' 0)
    (hfM : ∀ s ∈ Icc 0 r₀, HasDerivWithinAt fM (fM' s) (Icc 0 r₀) s)
    (hfM'0 : fM' 0 = F' 0) (hfM'r₀ : fM' r₀ = F' r₀)
    (hfR : ∀ s, HasDerivAt fR (fR' s) s) (hfR'r₀ : fR' r₀ = F' r₀) :
    ∀ s, HasDerivAt F (F' s) s := by
  have h_left_nhd : (Iic (0 : ℝ) ∪ Icc 0 r₀) ∈ 𝓝 (0 : ℝ) :=
    mem_of_superset (gt_mem_nhds hr₀) fun t ht ↦ by
      rcases le_or_gt t 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, ht.le⟩
  have h_right_nhd : (Icc (0 : ℝ) r₀ ∪ Ici r₀) ∈ 𝓝 r₀ :=
    mem_of_superset (lt_mem_nhds hr₀) fun t ht ↦ by
      rcases le_or_gt t r₀ with h | h
      · exact Or.inl ⟨ht.le, h⟩
      · exact Or.inr h.le
  intro s
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · exact ((hfL s).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (gt_mem_nhds hs0) fun _ ht ↦ hFL ht.le)).congr_deriv
      (hF'L hs0.le).symm
  · have hL : HasDerivWithinAt F (F' 0) (Iic 0) 0 :=
      ((hfL 0).hasDerivWithinAt.congr hFL (hFL le_rfl)).congr_deriv hfL'0
    have hR : HasDerivWithinAt F (F' 0) (Icc 0 r₀) 0 :=
      ((hfM 0 ⟨le_rfl, hr₀.le⟩).congr hFM (hFM ⟨le_rfl, hr₀.le⟩)).congr_deriv hfM'0
    exact (hL.union hR).hasDerivAt h_left_nhd
  · rcases lt_trichotomy s r₀ with hsr | hs_eq | hsr
    · have hd := (hfM s ⟨hs0.le, hsr.le⟩).hasDerivAt (Icc_mem_nhds hs0 hsr)
      exact (hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs0 hsr)
          fun _ ht ↦ hFM ⟨ht.1.le, ht.2.le⟩)).congr_deriv
        (hF'M ⟨hs0.le, hsr.le⟩).symm
    · rw [hs_eq]
      have hL : HasDerivWithinAt F (F' r₀) (Icc 0 r₀) r₀ :=
        ((hfM r₀ ⟨hr₀.le, le_rfl⟩).congr hFM (hFM ⟨hr₀.le, le_rfl⟩)).congr_deriv hfM'r₀
      have hR : HasDerivWithinAt F (F' r₀) (Ici r₀) r₀ :=
        ((hfR r₀).hasDerivWithinAt.congr hFR (hFR le_rfl)).congr_deriv hfR'r₀
      exact (hL.union hR).hasDerivAt h_right_nhd
    · exact ((hfR s).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (lt_mem_nhds hsr) fun _ ht ↦ hFR ht.le)).congr_deriv
        (hF'R hsr.le).symm

private lemma exists_contDiff_two_extension_Icc {r₀ : ℝ} (hr₀ : 0 < r₀) {g g₁ g₂ : ℝ → ℝ}
    (hg₂ : ContinuousOn g₂ (Icc 0 r₀))
    (hg : ∀ r ∈ Icc 0 r₀, HasDerivWithinAt g (g₁ r) (Icc 0 r₀) r)
    (hg₁ : ∀ r ∈ Icc 0 r₀, HasDerivWithinAt g₁ (g₂ r) (Icc 0 r₀) r) :
    ∃ G G' G'' : ℝ → ℝ,
      EqOn G g (Icc 0 r₀) ∧
      EqOn G' g₁ (Icc 0 r₀) ∧
      EqOn G'' g₂ (Icc 0 r₀) ∧
      (∀ s, HasDerivAt G (G' s) s) ∧
      (∀ s, HasDerivAt G' (G'' s) s) ∧
      Continuous G'' := by
  let G : ℝ → ℝ := fun s ↦
    if s < 0 then g 0 + g₁ 0 * s + (g₂ 0 / 2) * s ^ 2
    else if s ≤ r₀ then g s
    else g r₀ + g₁ r₀ * (s - r₀) + (g₂ r₀ / 2) * (s - r₀) ^ 2
  let G' : ℝ → ℝ := fun s ↦
    if s < 0 then g₁ 0 + g₂ 0 * s
    else if s ≤ r₀ then g₁ s
    else g₁ r₀ + g₂ r₀ * (s - r₀)
  let G'' : ℝ → ℝ := fun s ↦
    if s < 0 then g₂ 0
    else if s ≤ r₀ then g₂ s
    else g₂ r₀
  have hG_left : EqOn G (fun s ↦ g 0 + g₁ 0 * s + (g₂ 0 / 2) * s ^ 2) (Iic 0) := by
    intro s hs
    rcases lt_or_eq_of_le (mem_Iic.mp hs) with hlt | rfl
    · simp [G, hlt]
    · simp [G, hr₀.le]
  have hG_mid : EqOn G g (Icc 0 r₀) := fun s hs ↦ by simp [G, not_lt.mpr hs.1, hs.2]
  have hG_right :
      EqOn G (fun s ↦ g r₀ + g₁ r₀ * (s - r₀) + (g₂ r₀ / 2) * (s - r₀) ^ 2) (Ici r₀) := by
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
    · simp [G, not_lt.mpr hr₀.le]
    · simp [G, not_lt.mpr (lt_trans hr₀ hgt).le, not_le.mpr hgt]
  have hG'_left : EqOn G' (fun s ↦ g₁ 0 + g₂ 0 * s) (Iic 0) := by
    intro s hs
    rcases lt_or_eq_of_le (mem_Iic.mp hs) with hlt | rfl
    · simp [G', hlt]
    · simp [G', hr₀.le]
  have hG'_mid : EqOn G' g₁ (Icc 0 r₀) := fun s hs ↦ by simp [G', not_lt.mpr hs.1, hs.2]
  have hG'_right : EqOn G' (fun s ↦ g₁ r₀ + g₂ r₀ * (s - r₀)) (Ici r₀) := by
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
    · simp [G', not_lt.mpr hr₀.le]
    · simp [G', not_lt.mpr (lt_trans hr₀ hgt).le, not_le.mpr hgt]
  have hG''_left : EqOn G'' (fun _ ↦ g₂ 0) (Iic 0) := by
    intro s hs
    rcases lt_or_eq_of_le (mem_Iic.mp hs) with hlt | rfl
    · simp [G'', hlt]
    · simp [G'', hr₀.le]
  have hG''_mid : EqOn G'' g₂ (Icc 0 r₀) := fun s hs ↦ by simp [G'', not_lt.mpr hs.1, hs.2]
  have hG''_right : EqOn G'' (fun _ ↦ g₂ r₀) (Ici r₀) := by
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
    · simp [G'', not_lt.mpr hr₀.le]
    · simp [G'', not_lt.mpr (lt_trans hr₀ hgt).le, not_le.mpr hgt]
  have hpoly_left : ∀ s, HasDerivAt (fun t ↦ g 0 + g₁ 0 * t + (g₂ 0 / 2) * t ^ 2)
      (g₁ 0 + g₂ 0 * s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t ↦ g 0 + g₁ 0 * t) (g₁ 0) s := by
      simpa using ((hasDerivAt_id s).const_mul (g₁ 0)).const_add (g 0)
    have h2 : HasDerivAt (fun t ↦ (g₂ 0 / 2) * t ^ 2) (g₂ 0 * s) s := by
      refine ((hasDerivAt_pow 2 s).const_mul (g₂ 0 / 2)).congr_deriv ?_
      simp; ring
    exact h1.add h2
  have hpoly_right : ∀ s,
      HasDerivAt (fun t ↦ g r₀ + g₁ r₀ * (t - r₀) + (g₂ r₀ / 2) * (t - r₀) ^ 2)
        (g₁ r₀ + g₂ r₀ * (s - r₀)) s := fun s ↦ by
    have hsub : HasDerivAt (fun t ↦ t - r₀) 1 s := by
      simpa using (hasDerivAt_id s).sub_const r₀
    have h1 : HasDerivAt (fun t ↦ g r₀ + g₁ r₀ * (t - r₀)) (g₁ r₀) s := by
      simpa using (hsub.const_mul (g₁ r₀)).const_add (g r₀)
    have h2 : HasDerivAt (fun t ↦ (g₂ r₀ / 2) * (t - r₀) ^ 2) (g₂ r₀ * (s - r₀)) s := by
      refine (((hasDerivAt_pow 2 (s - r₀)).comp s hsub).const_mul (g₂ r₀ / 2)).congr_deriv ?_
      simp; ring
    exact h1.add h2
  have hlin_left : ∀ s, HasDerivAt (fun t ↦ g₁ 0 + g₂ 0 * t) (g₂ 0) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul (g₂ 0)).const_add (g₁ 0)
  have hlin_right : ∀ s, HasDerivAt (fun t ↦ g₁ r₀ + g₂ r₀ * (t - r₀)) (g₂ r₀) s := fun s ↦ by
    simpa using (((hasDerivAt_id s).sub_const r₀).const_mul (g₂ r₀)).const_add (g₁ r₀)
  have hG_deriv : ∀ s, HasDerivAt G (G' s) s :=
    hasDerivAt_piecewise_Icc hr₀ hG_left hG_mid hG_right hG'_left hG'_mid hG'_right
      hpoly_left (by simp [G', hr₀.le]) hg (by simp [G', hr₀.le])
      (by simp [G', not_lt.mpr hr₀.le]) hpoly_right (by simp [G', not_lt.mpr hr₀.le])
  have hG'_deriv : ∀ s, HasDerivAt G' (G'' s) s :=
    hasDerivAt_piecewise_Icc hr₀ hG'_left hG'_mid hG'_right hG''_left hG''_mid hG''_right
      hlin_left (by simp [G'', hr₀.le]) hg₁ (by simp [G'', hr₀.le])
      (by simp [G'', not_lt.mpr hr₀.le]) hlin_right (by simp [G'', not_lt.mpr hr₀.le])
  have hG''_cont : Continuous G'' := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · exact continuousAt_const.congr
        (Filter.eventuallyEq_of_mem (gt_mem_nhds hs0) fun _ ht ↦ (hG''_left ht.le).symm)
    · have h_left_nhd : (Iic (0 : ℝ) ∪ Icc 0 r₀) ∈ 𝓝 (0 : ℝ) :=
        mem_of_superset (gt_mem_nhds hr₀) fun t ht ↦ by
          rcases le_or_gt t 0 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.le, ht.le⟩
      have hL : ContinuousWithinAt G'' (Iic 0) 0 :=
        continuousWithinAt_const.congr (fun _ ht ↦ hG''_left ht) (hG''_left le_rfl)
      have hR : ContinuousWithinAt G'' (Icc 0 r₀) 0 :=
        (hg₂ 0 ⟨le_rfl, hr₀.le⟩).congr (fun _ ht ↦ hG''_mid ht) (hG''_mid ⟨le_rfl, hr₀.le⟩)
      exact (hL.union hR).continuousAt h_left_nhd
    · rcases lt_trichotomy s r₀ with hsr | hs_eq | hsr
      · exact (hg₂.continuousAt (Icc_mem_nhds hs0 hsr)).congr
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs0 hsr)
            fun _ ht ↦ (hG''_mid ⟨ht.1.le, ht.2.le⟩).symm)
      · rw [hs_eq]
        have h_right_nhd : (Icc (0 : ℝ) r₀ ∪ Ici r₀) ∈ 𝓝 r₀ :=
          mem_of_superset (lt_mem_nhds hr₀) fun t ht ↦ by
            rcases le_or_gt t r₀ with h | h
            · exact Or.inl ⟨ht.le, h⟩
            · exact Or.inr h.le
        have hL : ContinuousWithinAt G'' (Icc 0 r₀) r₀ :=
          (hg₂ r₀ ⟨hr₀.le, le_rfl⟩).congr (fun _ ht ↦ hG''_mid ht) (hG''_mid ⟨hr₀.le, le_rfl⟩)
        have hR : ContinuousWithinAt G'' (Ici r₀) r₀ :=
          continuousWithinAt_const.congr (fun _ ht ↦ hG''_right ht) (hG''_right le_rfl)
        exact (hL.union hR).continuousAt h_right_nhd
      · exact continuousAt_const.congr
          (Filter.eventuallyEq_of_mem (lt_mem_nhds hsr) fun _ ht ↦ (hG''_right ht.le).symm)
  exact ⟨G, G', G'', hG_mid, hG'_mid, hG''_mid, hG_deriv, hG'_deriv, hG''_cont⟩

private lemma hasDerivAt_intervalIntegral_mul (w : ℝ → ℝ) (hw : Continuous w) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : Continuous φ') (x₀ : ℝ) :
    HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..1, w t * φ (t * r))
      (∫ t in (0 : ℝ)..1, (w t * t) * φ' (t * x₀)) x₀ := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ s).continuousAt
  let F : ℝ → ℝ → ℝ := fun r t ↦ w t * φ (t * r)
  let F' : ℝ → ℝ → ℝ := fun r t ↦ (w t * t) * φ' (t * r)
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) :=
    ((hw.comp continuous_snd).mul continuous_snd).mul
      (hφ'.comp (continuous_snd.mul continuous_fst))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (0 : ℝ) 1) hF'_cont.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℝ) (μ := volume) (F := F) (F' := F') (bound := fun _ ↦ M)
    (s := Icc (x₀ - 1) (x₀ + 1)) (Icc_mem_nhds (sub_one_lt x₀) (lt_add_one x₀)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · refine Filter.Eventually.of_forall fun r ↦ ?_
    exact (hw.mul (hφ_cont.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
  · exact (hw.mul (hφ_cont.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  · exact (((hw.mul continuous_id).mul
      (hφ'.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht r hr ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hM (r, t) ⟨hr, ⟨ht.1.le, ht.2⟩⟩
  · refine Filter.Eventually.of_forall fun t _ r _ ↦ ?_
    have hmul : HasDerivAt (fun y : ℝ ↦ t * y) t r := by
      simpa using (hasDerivAt_id r).const_mul t
    exact (((hφ (t * r)).comp r hmul).const_mul (w t)).congr_deriv (by ring)

/-- Hadamard smooth extension of `innerSWaveMode v r₀ lam` from $[0, r_0]$ to a globally
$C^2(\mathbb{R})$ function $F$ satisfying $F(0) = 1$, $F'(0) = 0$, and
$F''(0) = \frac{v(0) + \lambda^2}{3}$. -/
theorem exists_contDiff_two_extension_innerSWaveMode {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContDiffOn ℝ 1 v (Icc 0 r₀)) (lam : ℝ) :
    ∃ F : ℝ → ℝ,
      ContDiff ℝ 2 F ∧
      EqOn (innerSWaveMode v r₀ lam) F (Icc 0 r₀) ∧
      F 0 = 1 ∧
      deriv F 0 = 0 ∧
      deriv (deriv F) 0 = (v 0 + lam ^ 2) / 3 := by
  have hv_cont : ContinuousOn v (Icc 0 r₀) := hv.continuousOn
  have hud : UniqueDiffOn ℝ (Icc 0 r₀) := uniqueDiffOn_Icc hr₀
  obtain ⟨hv_diff, hv'_cont⟩ := (contDiffOn_one_iff_derivWithin hud).mp hv
  let g : ℝ → ℝ := innerSolutionDeriv v r₀ lam
  let g₁ : ℝ → ℝ := fun r ↦ (v r + lam ^ 2) * innerSolution v r₀ lam r
  let g₂ : ℝ → ℝ :=
    fun r ↦ derivWithin v (Icc 0 r₀) r * innerSolution v r₀ lam r + (v r + lam ^ 2) * g r
  have hw_cont : ContinuousOn (innerSolution v r₀ lam) (Icc 0 r₀) := fun r hr ↦
    (hasDerivAt_innerSolution hr₀ hv_cont lam hr).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 r₀) := fun r hr ↦
    (hasDerivAt_innerSolutionDeriv hr₀ hv_cont lam hr).continuousAt.continuousWithinAt
  have hg₂_cont : ContinuousOn g₂ (Icc 0 r₀) :=
    (hv'_cont.mul hw_cont).add ((hv_cont.add continuousOn_const).mul hg_cont)
  have hg_deriv : ∀ r ∈ Icc 0 r₀, HasDerivWithinAt g (g₁ r) (Icc 0 r₀) r := fun r hr ↦
    (hasDerivAt_innerSolutionDeriv hr₀ hv_cont lam hr).hasDerivWithinAt
  have hg₁_deriv : ∀ r ∈ Icc 0 r₀, HasDerivWithinAt g₁ (g₂ r) (Icc 0 r₀) r := by
    intro r hr
    have h1 : HasDerivWithinAt (fun t ↦ v t + lam ^ 2) (derivWithin v (Icc 0 r₀) r)
        (Icc 0 r₀) r :=
      (hv_diff r hr).hasDerivWithinAt.add_const (lam ^ 2)
    have h2 : HasDerivWithinAt (innerSolution v r₀ lam) (g r) (Icc 0 r₀) r :=
      (hasDerivAt_innerSolution hr₀ hv_cont lam hr).hasDerivWithinAt
    exact h1.mul h2
  obtain ⟨G, G', G'', hG_mid, hG'_mid, hG''_mid, hG_deriv, hG'_deriv, hG''_cont⟩ :=
    exists_contDiff_two_extension_Icc hr₀ hg₂_cont hg_deriv hg₁_deriv
  have hG'_cont : Continuous G' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hG'_deriv s).continuousAt
  let F : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..1, G (t * r)
  let F₁ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..1, (1 * t) * G' (t * r)
  let F₂ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..1, ((1 * t) * t) * G'' (t * r)
  have hF_deriv : ∀ r, HasDerivAt F (F₁ r) r := fun r ↦ by
    simpa [F, F₁] using hasDerivAt_intervalIntegral_mul (fun _ ↦ 1) continuous_const hG_deriv
      hG'_cont r
  have hF₁_deriv : ∀ r, HasDerivAt F₁ (F₂ r) r :=
    hasDerivAt_intervalIntegral_mul (fun t ↦ 1 * t) (continuous_const.mul continuous_id)
      hG'_deriv hG''_cont
  have hG'_cd : ContDiff ℝ 1 G' := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hG'_deriv s).differentiableAt, ?_⟩
    rwa [show deriv G' = G'' from funext fun s ↦ (hG'_deriv s).deriv]
  have hG_cd : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hG_deriv s).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rwa [show deriv G = G' from funext fun s ↦ (hG_deriv s).deriv]
  have hF_cd : ContDiff ℝ 2 F :=
    (hG_cd.comp (contDiff_snd.mul contDiff_fst)).parametric_intervalIntegral
  have hF0 : F 0 = 1 := by
    have hG0 : G 0 = 1 := by
      rw [hG_mid ⟨le_rfl, hr₀.le⟩]
      exact innerSolutionDeriv_zero v r₀ lam
    simp [F, hG0]
  have hF'0 : deriv F 0 = 0 := by
    have hG'0 : G' 0 = 0 := by
      rw [hG'_mid ⟨le_rfl, hr₀.le⟩]
      simp [g₁]
    rw [(hF_deriv 0).deriv]
    simp [F₁, hG'0]
  have hF''0 : deriv (deriv F) 0 = (v 0 + lam ^ 2) / 3 := by
    have hF'_eq : deriv F = F₁ := funext fun r ↦ (hF_deriv r).deriv
    have hG''0 : G'' 0 = v 0 + lam ^ 2 := by
      rw [hG''_mid ⟨le_rfl, hr₀.le⟩]
      simp [g₂, g]
    rw [hF'_eq, (hF₁_deriv 0).deriv]
    have hsimp : F₂ 0 = (∫ t in (0 : ℝ)..1, t ^ 2) * (v 0 + lam ^ 2) := by
      simp only [F₂, mul_zero, hG''0, one_mul, ← sq]
      exact intervalIntegral.integral_mul_const _ _
    rw [hsimp, integral_pow]
    norm_num
    ring
  have hEq : EqOn (innerSWaveMode v r₀ lam) F (Icc 0 r₀) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [innerSWaveMode_zero, hF0]
    · rw [innerSWaveMode_of_pos v r₀ lam hr_pos, div_eq_iff hr_pos.ne']
      have hG_cont : Continuous G :=
        continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
      have hint : IntervalIntegrable (fun t ↦ G (t * r) * r) volume 0 1 := by
        have hcont : Continuous (fun t ↦ G (t * r) * r) :=
          (hG_cont.comp (continuous_id.mul continuous_const)).mul continuous_const
        exact hcont.intervalIntegrable 0 1
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ innerSolution v r₀ lam (s * r)) (G (t * r) * r) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have htr : t * r ∈ Icc 0 r₀ :=
          ⟨mul_nonneg ht.1 hr_pos.le,
            (mul_le_of_le_one_left hr_pos.le ht.2).trans hr.2⟩
        have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t := by
          simpa using (hasDerivAt_id t).mul_const r
        have hd := (hasDerivAt_innerSolution hr₀ hv_cont lam htr).comp t hmul
        refine hd.congr_deriv ?_
        change g (t * r) * r = G (t * r) * r
        rw [hG_mid htr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [one_mul, zero_mul, innerSolution_zero, sub_zero] at hftc
      calc innerSolution v r₀ lam r
          = ∫ t in (0 : ℝ)..1, G (t * r) * r := hftc.symm
        _ = (∫ t in (0 : ℝ)..1, G (t * r)) * r := intervalIntegral.integral_mul_const _ _
        _ = F r * r := rfl
  exact ⟨F, hF_cd, hEq, hF0, hF'0, hF''0⟩

/-- Twice continuous differentiability of `innerSWaveMode v r₀ lam` on $[0, r_0]$. -/
theorem contDiffOn_two_innerSWaveMode {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContDiffOn ℝ 1 v (Icc 0 r₀)) (lam : ℝ) :
    ContDiffOn ℝ 2 (innerSWaveMode v r₀ lam) (Icc 0 r₀) := by
  obtain ⟨F, hF_cd, hEq, _, _, _⟩ := exists_contDiff_two_extension_innerSWaveMode hr₀ hv lam
  exact hF_cd.contDiffOn.congr fun _ hr ↦ hEq hr

/-- Vanishing right derivative at the origin: $\zeta_\lambda'(0^+) = 0$. -/
theorem derivWithin_innerSWaveMode_zero {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContDiffOn ℝ 1 v (Icc 0 r₀)) (lam : ℝ) :
    derivWithin (innerSWaveMode v r₀ lam) (Ici 0) 0 = 0 := by
  obtain ⟨F, hF_cd, hEq, _, hF'0, _⟩ := exists_contDiff_two_extension_innerSWaveMode hr₀ hv lam
  have hev : innerSWaveMode v r₀ lam =ᶠ[𝓝[Ici 0] 0] F :=
    Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici 0) (gt_mem_nhds hr₀))
      fun _ ht ↦ hEq ⟨ht.1, ht.2.le⟩
  have hF0 : HasDerivWithinAt F 0 (Ici 0) 0 := by
    have hd := (hF_cd.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)
    rwa [hF'0] at hd
  exact (hF0.congr_of_eventuallyEq hev (hEq ⟨le_rfl, hr₀.le⟩)).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- Right second derivative at the origin: $\zeta_\lambda''(0^+) = \frac{v(0) + \lambda^2}{3}$. -/
theorem derivWithin_derivWithin_innerSWaveMode_zero {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContDiffOn ℝ 1 v (Icc 0 r₀)) (lam : ℝ) :
    derivWithin (fun t ↦ derivWithin (innerSWaveMode v r₀ lam) (Ici 0) t) (Ici 0) 0 =
      (v 0 + lam ^ 2) / 3 := by
  obtain ⟨F, hF_cd, hEq, _, _, hF''0⟩ := exists_contDiff_two_extension_innerSWaveMode hr₀ hv lam
  have hd_eq : EqOn (fun t ↦ derivWithin (innerSWaveMode v r₀ lam) (Ici 0) t) (deriv F)
      (Ico 0 r₀) := by
    intro t ht
    have hev : innerSWaveMode v r₀ lam =ᶠ[𝓝[Ici 0] t] F :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici 0) (gt_mem_nhds ht.2))
        fun _ hs ↦ hEq ⟨hs.1, hs.2.le⟩
    have hFt : HasDerivWithinAt F (deriv F t) (Ici 0) t :=
      (hF_cd.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt
    exact (hFt.congr_of_eventuallyEq hev (hEq ⟨ht.1, ht.2.le⟩)).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)
  have hev_d : (fun t ↦ derivWithin (innerSWaveMode v r₀ lam) (Ici 0) t) =ᶠ[𝓝[Ici 0] 0] deriv F :=
    Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici 0) (gt_mem_nhds hr₀))
      fun _ ht ↦ hd_eq ht
  have hF'_cd : ContDiff ℝ 1 (deriv F) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv] at hF_cd
    exact hF_cd.2.2
  have hF''_at : HasDerivWithinAt (deriv F) ((v 0 + lam ^ 2) / 3) (Ici 0) 0 := by
    have hd := (hF'_cd.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)
    rwa [hF''0] at hd
  exact (hF''_at.congr_of_eventuallyEq hev_d (hd_eq ⟨le_rfl, hr₀⟩)).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-! ### Piecewise $C^2$ Gluing Across $r = r_0$ -/

/-- Glues a globally $C^1(\mathbb{R})$ function $f$ whose derivative satisfies
`HasDerivAt (deriv f) (g r) r` away from $r_0$ and matching one-sided derivatives at $r_0$
into a $C^2((0, \infty))$ function with $f''(r) = g(r)$ for all $r > 0$. -/
theorem contDiffOn_two_of_piecewise_hasDerivAt {f g : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hf : ContDiff ℝ 1 f) (hg_cont : ContinuousOn g (Ioi 0))
    (h_lt : ∀ r ∈ Ioi (0 : ℝ), r < r₀ → HasDerivAt (deriv f) (g r) r)
    (h_gt : ∀ r ∈ Ioi (0 : ℝ), r₀ < r → HasDerivAt (deriv f) (g r) r)
    (h_left : HasDerivWithinAt (deriv f) (g r₀) (Iic r₀) r₀)
    (h_right : HasDerivWithinAt (deriv f) (g r₀) (Ici r₀) r₀) :
    ContDiffOn ℝ 2 f (Ioi 0) ∧ ∀ r ∈ Ioi (0 : ℝ), deriv (deriv f) r = g r := by
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (deriv f) (g r) r := by
    intro r hr
    rcases lt_trichotomy r r₀ with hlt | hr_eq | hgt
    · exact h_lt r hr hlt
    · subst hr_eq
      have hunion := h_left.union h_right
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact h_gt r hr hgt
  have hderiv_eq : ∀ r ∈ Ioi (0 : ℝ), deriv (deriv f) r = g r := fun r hr ↦
    (hderiv r hr).deriv
  have hd_cd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr (hg_cont.congr hderiv_eq)⟩
  have hf_cd : ContDiffOn ℝ 2 f (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨(hf.differentiable one_ne_zero).differentiableOn, fun h ↦ by simp at h, hd_cd⟩
  exact ⟨hf_cd, hderiv_eq⟩

/-! ### Rayleigh Lower Bound via Monotonicity of $u u'$ and $u^2$ -/

/-- Rayleigh lower bound $\inf_{[0,\infty)} V \le E_{\mathrm{BO}} = -\lambda^2 / \mu$ for any
nonzero $C^1(\mathbb{R})$ function $u$ vanishing at $0$ and at $\infty$ that solves
$u''(r) = (\mu V(r) + \lambda^2) u(r)$ for all $r > 0$. -/
theorem sInf_le_of_radial_ode {V : ℝ → ℝ} {μ lam E_BO : ℝ}
    (hμ : 0 < μ) (_hlam : 0 < lam) (hE : E_BO = -lam ^ 2 / μ)
    (hV_bdd : BddBelow (V '' Ici 0)) {u : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_cd : ContDiff ℝ 1 u)
    (hu_ode : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (deriv u) ((μ * V r + lam ^ 2) * u r) r)
    (hu_ne : ∃ r ∈ Ioi (0 : ℝ), u r ≠ 0) (hu_tendsto : Tendsto u atTop (𝓝 0)) :
    sInf (V '' Ici 0) ≤ E_BO := by
  by_contra hlt
  push Not at hlt
  have hpot_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < μ * V r + lam ^ 2 := by
    intro r hr
    have hle : sInf (V '' Ici 0) ≤ V r := csInf_le hV_bdd (mem_image_of_mem V hr.le)
    have hV_gt : -lam ^ 2 / μ < V r := lt_of_lt_of_le (hE ▸ hlt) hle
    have hmul : -lam ^ 2 < μ * V r := by
      have h := mul_lt_mul_of_pos_left hV_gt hμ
      rwa [mul_div_cancel₀ _ hμ.ne'] at h
    linarith
  have hu_diff : ∀ r : ℝ, HasDerivAt u (deriv u r) r := fun r ↦
    (hu_cd.differentiable one_ne_zero r).hasDerivAt
  let φ : ℝ → ℝ := fun r ↦ u r * deriv u r
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (hu_cd.continuous.mul (hu_cd.continuous_deriv le_rfl)).continuousOn
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt φ ((deriv u r) ^ 2 + (μ * V r + lam ^ 2) * (u r) ^ 2) r := fun r hr ↦ by
    refine ((hu_diff r).mul (hu_ode r hr)).congr_deriv ?_
    ring
  have hφ_mono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont ?_ ?_
    · rw [interior_Ici]
      exact fun r hr ↦ (hφ_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(hφ_deriv r hr).deriv]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (hpot_pos r hr).le (sq_nonneg _))
  have hφ_nonneg : ∀ r ∈ Ici (0 : ℝ), 0 ≤ u r * deriv u r := by
    intro r hr
    have h0 : φ 0 = 0 := by simp [φ, hu0]
    simpa [h0] using hφ_mono le_rfl hr hr
  let ψ : ℝ → ℝ := fun r ↦ u r ^ 2
  have hψ_cont : ContinuousOn ψ (Ici 0) := (hu_cd.continuous.pow 2).continuousOn
  have hψ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt ψ (2 * (u r * deriv u r)) r := fun r _ ↦ by
    refine ((hu_diff r).pow 2).congr_deriv ?_
    simp; ring
  have hψ_mono : MonotoneOn ψ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_cont ?_ ?_
    · rw [interior_Ici]
      exact fun r hr ↦ (hψ_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(hψ_deriv r hr).deriv]
      exact mul_nonneg zero_le_two (hφ_nonneg r hr.le)
  obtain ⟨r₁, hr₁_pos, hr₁_ne⟩ := hu_ne
  have hψ_pos : 0 < ψ r₁ := sq_pos_of_ne_zero hr₁_ne
  have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := by
    simpa using hu_tendsto.pow 2
  obtain ⟨r₂, hr₂_ge, hr₂_lt⟩ :=
    ((eventually_ge_atTop r₁).and (hψ_tendsto.eventually (gt_mem_nhds hψ_pos))).exists
  have hle : ψ r₁ ≤ ψ r₂ := hψ_mono hr₁_pos.le (hr₁_pos.le.trans hr₂_ge) hr₂_ge
  exact not_lt_of_ge hle hr₂_lt

/-! ### Sobolev $H^2(\mathbb{R}_+)$ Non-Vanishing from Continuous Nonzero Witness -/

/-- Any Sobolev function `uSob : TauCeti.Wkp volume halfLineOpens 2 2` whose value representative
agrees a.e. on $(0, \infty)$ with a continuous function $u$ that is nonzero at some $r > 0$
must satisfy `uSob ≠ 0`. -/
theorem wkp_ne_zero_of_continuous_ne_zero {uSob : TauCeti.Wkp volume halfLineOpens 2 2}
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hval : (TauCeti.Wkp.value 2 uSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u)
    (hne : ∃ r ∈ Ioi (0 : ℝ), u r ≠ 0) :
    uSob ≠ 0 := by
  intro h0
  subst h0
  have hval0 : TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume halfLineOpens 2 2) = 0 := by
    rw [← TauCeti.Wkp.valueL_apply, map_zero]
  have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Ioi 0)] u := by
    have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ)))
    rw [hval0] at hval
    exact hz.symm.trans hval
  obtain ⟨r₁, hr₁_pos, hr₁_ne⟩ := hne
  have hU_open : IsOpen (Ioi (0 : ℝ) ∩ {r : ℝ | u r ≠ 0}) :=
    isOpen_Ioi.inter (isOpen_ne.preimage hu_cont)
  have hU_pos : 0 < volume (Ioi (0 : ℝ) ∩ {r : ℝ | u r ≠ 0}) :=
    hU_open.measure_pos volume ⟨r₁, hr₁_pos, hr₁_ne⟩
  have hnull : volume {r : ℝ | r ∈ Ioi (0 : ℝ) ∧ ¬((0 : ℝ) = u r)} = 0 := by
    have hae := (ae_restrict_iff' measurableSet_Ioi).mp hzero
    simpa [ae_iff, not_imp] using hae
  have hsub : Ioi (0 : ℝ) ∩ {r : ℝ | u r ≠ 0} ⊆ {r : ℝ | r ∈ Ioi (0 : ℝ) ∧ ¬((0 : ℝ) = u r)} :=
    fun _ hr ↦ ⟨hr.1, fun h ↦ hr.2 h.symm⟩
  exact hU_pos.ne' (measure_mono_null hsub hnull)

end Papers.arxiv_2601_20762

end
