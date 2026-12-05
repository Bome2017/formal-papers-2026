module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.Feasibility
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Positivity Invariance for Atangana–Baleanu Volterra Monkeypox Solutions

Establishes Theorem 1 forward positivity invariance for continuous Atangana–Baleanu (AB)
Volterra integral solutions of the eight-compartment monkeypox model starting on the physical
nonnegative initial branch $x(0) \in \Omega$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.13208».nonnegRegion_invariant_of_abVolterraSolution`:
  forward invariance of `nonnegRegion` together with strict positivity of $S_h$, $S_r$, $N_h$,
  and $N_r$ for continuous AB Volterra solutions with $x_0 \in \Omega$, $x(0) \in \Omega$, and
  contractive human and rodent loop-gain bounds.
- `Papers.«arxiv-2602.13208».nonnegRegion_invariant_of_abVolterraSolution_of_R0_le_one`:
  corollary showing that $R_0(p, \alpha, 0) \le 1$ and $R_{0,r}(p, \alpha) \le 1$ imply the
  contractive loop-gain bounds for all $\alpha \in (0, 1)$ and $B > 0$.
- `Papers.«arxiv-2602.13208».positiveInteriorRegion_invariant_of_abVolterraSolution`:
  strict interior orthant invariance for trajectories starting in `positiveInteriorRegion`.
- `Papers.«arxiv-2602.13208».section7_volterra_nonneg_invariant`:
  joint non-vacuity verification on `section7Rates` and `section7InitialPoint`.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 4.1 (`\label{sec:4}`, Theorem 1 `\label{Theorem1}`, lines 391–430).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

private lemma continuousOn_sh_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ sh (x t)) s := by
  simpa only [Function.comp_def, shCLM_apply] using shCLM.continuous.comp_continuousOn hx
private lemma continuousOn_eh_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ eh (x t)) s := by
  simpa only [Function.comp_def, ehCLM_apply] using ehCLM.continuous.comp_continuousOn hx
private lemma continuousOn_ih_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ ih (x t)) s := by
  simpa only [Function.comp_def, ihCLM_apply] using ihCLM.continuous.comp_continuousOn hx
private lemma continuousOn_qh_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ qh (x t)) s := by
  simpa only [Function.comp_def, qhCLM_apply] using qhCLM.continuous.comp_continuousOn hx
private lemma continuousOn_rh_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ rh (x t)) s := by
  simpa only [Function.comp_def, rhCLM_apply] using rhCLM.continuous.comp_continuousOn hx
private lemma continuousOn_sr_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ sr (x t)) s := by
  simpa only [Function.comp_def, srCLM_apply] using srCLM.continuous.comp_continuousOn hx
private lemma continuousOn_er_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ er (x t)) s := by
  simpa only [Function.comp_def, erCLM_apply] using erCLM.continuous.comp_continuousOn hx
private lemma continuousOn_ir_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ ir (x t)) s := by
  simpa only [Function.comp_def, irCLM_apply] using irCLM.continuous.comp_continuousOn hx
private lemma continuousOn_totalHuman_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ totalHuman (x t)) s := by
  simpa only [Function.comp_def, totalHumanCLM_apply] using
    totalHumanCLM.continuous.comp_continuousOn hx
private lemma continuousOn_totalRodent_comp {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ totalRodent (x t)) s := by
  simpa only [Function.comp_def, totalRodentCLM_apply] using
    totalRodentCLM.continuous.comp_continuousOn hx

private lemma proj_abVolterra_eq {p : MonkeypoxRates} {α B T₁ : ℝ} {u : ℝ → Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)
    (heq : ∀ t ∈ Icc 0 T₁, x t = x₀ +
      MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t)
    (hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T₁)) :
    ∀ t ∈ Icc 0 T₁, L (x t) = L x₀ +
      MeasureTheory.abIntegral α B 0 (fun s ↦ L (controlledDrift p α (u s) (x s))) t :=
  fun t ht ↦ by
  have hx := congrArg L (heq t ht)
  rw [map_add, ← clm_comp_abIntegral_of_continuousOn L hα0
    (hg_cont.mono (Icc_subset_Icc_right ht.2))] at hx
  exact hx

/-- Resolvent lower bound for a scalar linear AB Volterra equation whose forcing satisfies
$c \le f(s)$ on $[0, T_1]$ with nonnegative initial data $z_0 \ge 0$, returning both the
forcing-term lower bound and strict positivity whenever $0 < z_0$. -/
private lemma abVolterra_lower_of_forcing_ge {α B μ c T₁ z₀ : ℝ} {z f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hz_cont : ContinuousOn z (Icc 0 T₁)) (hf_cont : ContinuousOn f (Icc 0 T₁))
    (heq : ∀ s ∈ Icc 0 T₁, z s = z₀ + MeasureTheory.abIntegral α B 0 (fun y ↦ f y - μ * z y) s)
    (hz₀ : 0 ≤ z₀) (hf_ge : ∀ s ∈ Icc 0 T₁, c ≤ f s) {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    ((1 - α) / ((1 - α) * μ + B)) * c ≤ z t ∧
      (0 < z₀ → 0 < z t) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let D : ℝ := (1 - α) * μ + B
  let lam : ℝ := α * μ / D
  have hD : 0 < D := add_pos (mul_pos h1α hμ) hB
  have hlam : 0 < lam := div_pos (mul_pos hα0 hμ) hD
  have hres := Real.abVolterra_linear_resolvent hα0 hα1 hB hμ hz_cont hf_cont heq t ht
  have hml1_pos : 0 < Real.mittagLefflerOne α (-lam * (t - 0) ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos (β := 1) hα0 hα1.le hα1.le
      (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr ht.1) α))
  have hterm1 : 0 ≤ (B / D) * z₀ * Real.mittagLefflerOne α (-lam * (t - 0) ^ α) :=
    mul_nonneg (mul_nonneg (div_nonneg hB.le hD.le) hz₀) hml1_pos.le
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) * f s := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have h1 : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
    have h2 : 0 ≤ Real.mittagLeffler α α (-lam * (t - s) ^ α) := by
      rw [neg_mul]
      exact (Real.mittagLeffler_neg_pos (β := α) hα0 hα1.le le_rfl
        (mul_nonneg hlam.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le α))).le
    have h3 : 0 ≤ f s := hc.trans (hf_ge s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    positivity
  have hterm3 : 0 ≤ (α * B / D ^ 2) * ∫ s in (0 : ℝ)..t,
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) * f s :=
    mul_nonneg (div_nonneg (mul_nonneg hα0.le hB.le) (sq_nonneg D)) hint_nn
  have hterm2_ge : ((1 - α) / D) * c ≤ ((1 - α) / D) * f t :=
    mul_le_mul_of_nonneg_left (hf_ge t ht) (div_nonneg h1α.le hD.le)
  have hterm2_nn : 0 ≤ ((1 - α) / D) * f t :=
    (mul_nonneg (div_nonneg h1α.le hD.le) hc).trans hterm2_ge
  refine ⟨?_, fun hz₀_pos ↦ ?_⟩
  · have hsum : ((1 - α) / D) * c ≤
        (B / D) * z₀ * Real.mittagLefflerOne α (-lam * (t - 0) ^ α) +
          ((1 - α) / D) * f t +
          (α * B / D ^ 2) * ∫ s in (0 : ℝ)..t,
            (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α) * f s := by
      linarith
    exact hsum.trans_eq hres.symm
  · have hterm1_pos : 0 < (B / D) * z₀ * Real.mittagLefflerOne α (-lam * (t - 0) ^ α) :=
      mul_pos (mul_pos (div_pos hB hD) hz₀_pos) hml1_pos
    linarith

/-- Unified Mittag-Leffler resolvent negative-part estimate on `[tStar, T₁]` for a scalar
component satisfying $z(t) = z_0 + {}^{AB}I_{0+}^\alpha(f - \mu z)(t)$ on `[0, T₁]`, given
nonnegativity of both $z$ and $f$ up to `tStar` and `0 < μMin ≤ μ ≤ M`. -/
private lemma abVolterra_negPart_le {α B tStar T₁ μMin M z₀ Fmax Zmax : ℝ}
    {z f μ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hμ_pos : 0 < μMin)
    (hμMin_le_M : μMin ≤ M) (htStar : tStar ∈ Icc 0 T₁)
    (hz_cont : ContinuousOn z (Icc 0 T₁)) (hf_cont : ContinuousOn f (Icc 0 T₁))
    (hμ_cont : ContinuousOn μ (Icc 0 T₁))
    (hμ_bd : ∀ s ∈ Icc 0 T₁, μMin ≤ μ s ∧ μ s ≤ M)
    (heq : ∀ t ∈ Icc 0 T₁, z t = z₀ + MeasureTheory.abIntegral α B 0 (fun s ↦ f s - μ s * z s) t)
    (hz₀ : 0 ≤ z₀)
    (hf_before : ∀ s ∈ Icc 0 tStar, 0 ≤ f s)
    (hz_before : ∀ s ∈ Icc 0 tStar, 0 ≤ z s)
    (hFmax0 : 0 ≤ Fmax) (hZmax0 : 0 ≤ Zmax)
    (hFmax : ∀ s ∈ Icc tStar T₁, -f s ≤ Fmax)
    (hZmax : ∀ s ∈ Icc tStar T₁, -z s ≤ Zmax) :
    ∀ t ∈ Icc tStar T₁,
      max 0 (-z t) ≤ ((1 - α) / ((1 - α) * μMin + B)) * max 0 (-f t) +
        (α * B / (((1 - α) * M + B) * ((1 - α) * μMin + B) * Real.Gamma (α + 1))) *
          (T₁ - tStar) ^ α * (Fmax + (M - μMin) * Zmax) := by
  let g : ℝ → ℝ := fun s ↦ f s + (M - μ s) * z s
  have hg_cont : ContinuousOn g (Icc 0 T₁) :=
    hf_cont.add ((continuousOn_const.sub hμ_cont).mul hz_cont)
  have hM_pos : 0 < M := hμ_pos.trans_le hμMin_le_M
  have heq_M : ∀ t ∈ Icc 0 T₁,
      z t = z₀ + MeasureTheory.abIntegral α B 0 (fun s ↦ g s - M * z s) t := fun t ht ↦ by
    rw [heq t ht]
    congr 1
    refine MeasureTheory.abIntegral_congr (by dsimp only [g]; ring) fun s _ ↦ ?_
    dsimp only [g]; ring
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let D_M : ℝ := (1 - α) * M + B
  let D_min : ℝ := (1 - α) * μMin + B
  let lam : ℝ := α * M / D_M
  have hDM : 0 < D_M := add_pos (mul_pos h1α hM_pos) hB
  have hDmin : 0 < D_min := add_pos (mul_pos h1α hμ_pos) hB
  have hlam : 0 < lam := div_pos (mul_pos hα0 hM_pos) hDM
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  intro t ht
  have ht0T : t ∈ Icc 0 T₁ := ⟨htStar.1.trans ht.1, ht.2⟩
  have hres := Real.abVolterra_linear_resolvent hα0 hα1 hB hM_pos hz_cont hg_cont heq_M t ht0T
  let w : ℝ → ℝ := fun s ↦ (t - s) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - s) ^ α)
  have hw_nn : ∀ s ∈ Icc 0 t, 0 ≤ w s := fun s hs ↦ by
    dsimp only [w]
    refine mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ?_
    rw [neg_mul]
    exact (Real.mittagLeffler_neg_pos (β := α) hα0 hα1.le le_rfl
      (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))).le
  have hw_le : ∀ s ∈ Icc 0 t, w s ≤ (Real.Gamma α)⁻¹ * (t - s) ^ (α - 1) := fun s hs ↦ by
    dsimp only [w]
    have hml : Real.mittagLeffler α α (-lam * (t - s) ^ α) ≤ (Real.Gamma α)⁻¹ := by
      rw [neg_mul]
      exact Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl
        (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hml (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hw_int_base : IntervalIntegrable w volume 0 t := by
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1)) volume 0 t := by
      simpa [sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := α - 1)
          (by linarith)).comp_sub_left t).symm
    have hml : ContinuousOn (fun s ↦ Real.mittagLeffler α α (-lam * (t - s) ^ α)) (Icc 0 t) :=
      (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
          Or.inr hα0.le))
    exact hpow.mul_continuousOn (uIcc_of_le ht0T.1 ▸ hml)
  have hwg_int : IntervalIntegrable (fun s ↦ w s * g s) volume 0 t :=
    hw_int_base.mul_continuousOn (uIcc_of_le ht0T.1 ▸ hg_cont.mono (Icc_subset_Icc_right ht.2))
  have hsub0 : uIcc 0 tStar ⊆ uIcc 0 t := by
    rw [uIcc_of_le htStar.1, uIcc_of_le ht0T.1]; exact Icc_subset_Icc_right ht.1
  have hsub1 : uIcc tStar t ⊆ uIcc 0 t := by
    rw [uIcc_of_le ht.1, uIcc_of_le ht0T.1]; exact Icc_subset_Icc_left htStar.1
  have hwg_0tStar : IntervalIntegrable (fun s ↦ w s * g s) volume 0 tStar :=
    hwg_int.mono_set hsub0
  have hwg_tStart : IntervalIntegrable (fun s ↦ w s * g s) volume tStar t :=
    hwg_int.mono_set hsub1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hwg_0tStar hwg_tStart
  have hpart1_nn : 0 ≤ ∫ s in (0 : ℝ)..tStar, w s * g s := by
    refine intervalIntegral.integral_nonneg htStar.1 fun s hs ↦ ?_
    have hs0T : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.trans htStar.2⟩
    have hg_s : 0 ≤ g s := add_nonneg (hf_before s hs)
      (mul_nonneg (sub_nonneg.mpr (hμ_bd s hs0T).2) (hz_before s hs))
    exact mul_nonneg (hw_nn s ⟨hs.1, hs.2.trans ht.1⟩) hg_s
  let Bnd : ℝ := Fmax + (M - μMin) * Zmax
  have hBnd_nn : 0 ≤ Bnd := add_nonneg hFmax0 (mul_nonneg (sub_nonneg.mpr hμMin_le_M) hZmax0)
  have hg_lower : ∀ s ∈ Icc tStar t, -Bnd ≤ g s := fun s hs ↦ by
    have hs0T : s ∈ Icc 0 T₁ := ⟨htStar.1.trans hs.1, hs.2.trans ht.2⟩
    have hs_tStarT : s ∈ Icc tStar T₁ := ⟨hs.1, hs.2.trans ht.2⟩
    have hf_s : -Fmax ≤ f s := by linarith [hFmax s hs_tStarT]
    have hz_s : -Zmax ≤ z s := by linarith [hZmax s hs_tStarT]
    have hMμ0 : 0 ≤ M - μ s := sub_nonneg.mpr (hμ_bd s hs0T).2
    have hMμ_le : M - μ s ≤ M - μMin := sub_le_sub_left (hμ_bd s hs0T).1 M
    have h1 : -(M - μ s) * Zmax ≤ (M - μ s) * z s := by
      have := mul_le_mul_of_nonneg_left hz_s hMμ0; linarith
    have h2 : -(M - μMin) * Zmax ≤ -(M - μ s) * Zmax := by
      have := mul_le_mul_of_nonneg_right hMμ_le hZmax0; linarith
    dsimp only [g, Bnd]
    linarith
  have hw_tStart : IntervalIntegrable w volume tStar t := hw_int_base.mono_set hsub1
  have hint_mono : (∫ s in tStar..t, w s * (-Bnd)) ≤ ∫ s in tStar..t, w s * g s :=
    intervalIntegral.integral_mono_on ht.1 (hw_tStart.mul_const (-Bnd)) hwg_tStart
      fun s hs ↦ mul_le_mul_of_nonneg_left (hg_lower s hs) (hw_nn s ⟨htStar.1.trans hs.1, hs.2⟩)
  have hw_int_upper : (∫ s in tStar..t, w s) ≤ (T₁ - tStar) ^ α / Real.Gamma (α + 1) := by
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (Real.Gamma α)⁻¹ * (t - s) ^ (α - 1))
        volume tStar t := by
      have hpow0 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1)) volume tStar t := by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - tStar) (r := α - 1)
            (by linarith)).comp_sub_left t).symm
      exact hpow0.const_mul (Real.Gamma α)⁻¹
    have hmono := intervalIntegral.integral_mono_on ht.1 hw_tStart hpow fun s hs ↦
      hw_le s ⟨htStar.1.trans hs.1, hs.2⟩
    have heval : (∫ s in tStar..t, (Real.Gamma α)⁻¹ * (t - s) ^ (α - 1)) =
        (t - tStar) ^ α / Real.Gamma (α + 1) := by
      rw [intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u ^ (α - 1)) t (a := tStar) (b := t)
      rw [sub_self] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hα0.ne', sub_zero, Real.Gamma_add_one hα0.ne']
      field_simp [hα0.ne', hGα.ne']
    have hpow_le : (t - tStar) ^ α ≤ (T₁ - tStar) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 tStar) hα0.le
    exact hmono.trans (heval.le.trans (div_le_div_of_nonneg_right hpow_le hG1.le))
  have hpart2 : -Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1)) ≤ ∫ s in tStar..t, w s * g s := by
    have hmul_eq : (∫ s in tStar..t, w s * (-Bnd)) = -Bnd * ∫ s in tStar..t, w s := by
      rw [intervalIntegral.integral_mul_const]; ring
    rw [hmul_eq] at hint_mono
    have h1 : -Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1)) ≤ -Bnd * ∫ s in tStar..t, w s := by
      have := mul_le_mul_of_nonneg_left hw_int_upper hBnd_nn; linarith
    exact h1.trans hint_mono
  have hint_total : -Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1)) ≤
      ∫ s in (0 : ℝ)..t, w s * g s := by
    rw [← hsplit]; linarith
  have hE1 : 0 ≤ Real.mittagLefflerOne α (-lam * (t - 0) ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact (Real.mittagLeffler_neg_pos (β := 1) hα0 hα1.le hα1.le
      (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr ht0T.1) α))).le
  have hz_init_nn : 0 ≤ (B / D_M) * z₀ * Real.mittagLefflerOne α (-lam * (t - 0) ^ α) :=
    mul_nonneg (mul_nonneg (div_nonneg hB.le hDM.le) hz₀) hE1
  have hz_lower : ((1 - α) / D_M) * g t -
      (α * B / D_M ^ 2) * (Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1))) ≤ z t := by
    have hcoeff : 0 ≤ α * B / D_M ^ 2 := div_nonneg (mul_nonneg hα0.le hB.le) (sq_nonneg D_M)
    have hmul : (α * B / D_M ^ 2) * (-Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1))) ≤
        (α * B / D_M ^ 2) * ∫ s in (0 : ℝ)..t, w s * g s :=
      mul_le_mul_of_nonneg_left hint_total hcoeff
    dsimp only [lam, D_M] at hres hz_init_nn hmul ⊢
    linarith [hres]
  have hrhs_nn : 0 ≤ ((1 - α) / D_min) * max 0 (-f t) +
      (α * B / (D_M * D_min * Real.Gamma (α + 1))) * (T₁ - tStar) ^ α * Bnd := by
    have hT_pow : 0 ≤ (T₁ - tStar) ^ α := Real.rpow_nonneg (sub_nonneg.mpr htStar.2) α
    positivity
  rcases le_or_gt 0 (z t) with hzt | hzt
  · rw [max_eq_left (neg_nonpos.mpr hzt)]; exact hrhs_nn
  · rw [max_eq_right (neg_pos.mpr hzt).le]
    have hμ_t := hμ_bd t ht0T
    have hLHS_id : ((1 - α) * μ t + B) / D_M * (-z t) =
        (-z t) + ((1 - α) / D_M) * ((M - μ t) * z t) := by
      dsimp only [D_M]; field_simp [hDM.ne']; ring
    have h1 : ((1 - α) * μ t + B) / D_M * (-z t) ≤ ((1 - α) / D_M) * (-f t) +
        (α * B / D_M ^ 2) * (Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1))) := by
      dsimp only [g] at hz_lower
      rw [hLHS_id]
      linarith
    have h2 : (D_min / D_M) * (-z t) ≤ ((1 - α) * μ t + B) / D_M * (-z t) := by
      refine mul_le_mul_of_nonneg_right ?_ (neg_pos.mpr hzt).le
      exact div_le_div_of_nonneg_right (by dsimp only [D_min]; nlinarith [hμ_t.1]) hDM.le
    have h3 : (D_min / D_M) * (-z t) ≤ ((1 - α) / D_M) * max 0 (-f t) +
        (α * B / D_M ^ 2) * (Bnd * ((T₁ - tStar) ^ α / Real.Gamma (α + 1))) := by
      have hmax : ((1 - α) / D_M) * (-f t) ≤ ((1 - α) / D_M) * max 0 (-f t) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg h1α.le hDM.le)
      linarith
    have hdiv : 0 < D_min / D_M := div_pos hDmin hDM
    have h4 := (le_div_iff₀' hdiv).mpr h3
    refine h4.trans_eq ?_
    dsimp only [D_min, D_M, Bnd]
    field_simp [hDM.ne', hDmin.ne', hG1.ne']

/-- Resolvent lower bounds along `[0, tB]` when `x s ∈ nonnegRegion` and totals are bounded below
by `cH`, `cR` on `[0, tB]`. -/
private lemma abVolterra_safe_pos_bounds {p : MonkeypoxRates} {α B T tB cH cR : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx₀ : x₀ ∈ nonnegRegion)
    (hcH : 0 < cH) (hcR : 0 < cR)
    (hcH_def : 2 * cH = ((1 - α) / ((1 - α) * (p.μh ^ α + p.δh ^ α) + B)) * p.θh ^ α)
    (hcR_def : 2 * cR = ((1 - α) / ((1 - α) * (p.μr ^ α + p.δr ^ α) + B)) * p.θr ^ α)
    (heq : ∀ t ∈ Icc 0 T,
      x t = x₀ + MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t)
    (htB : tB ∈ Icc 0 T)
    (hsafe : ∀ s ∈ Icc 0 tB, x s ∈ nonnegRegion ∧ cH ≤ totalHuman (x s) ∧ cR ≤ totalRodent (x s)) :
    2 * cH ≤ totalHuman (x tB) ∧ 2 * cR ≤ totalRodent (x tB) ∧
      0 < sh (x tB) ∧ 0 < sr (x tB) := by
  have hx₀' := mem_nonnegRegion_iff.mp hx₀
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hNh_ne : ∀ s ∈ Icc 0 tB, totalHuman (x s) ≠ 0 := fun s hs ↦
    (hcH.trans_le (hsafe s hs).2.1).ne'
  have hNr_ne : ∀ s ∈ Icc 0 tB, totalRodent (x s) ≠ 0 := fun s hs ↦
    (hcR.trans_le (hsafe s hs).2.2).ne'
  have hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 tB) :=
    continuousOn_controlledDrift_comp (hu_cont.mono (Icc_subset_Icc_right htB.2))
      (hx_cont.mono (Icc_subset_Icc_right htB.2)) hNh_ne hNr_ne
  have heq_sub : ∀ s ∈ Icc 0 tB, x s = x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ controlledDrift p α (u y) (x y)) s :=
    fun s hs ↦ heq s ⟨hs.1, hs.2.trans htB.2⟩
  have hx_sub_cont : ContinuousOn x (Icc 0 tB) := hx_cont.mono (Icc_subset_Icc_right htB.2)
  have htB_end : tB ∈ Icc 0 tB := ⟨htB.1, le_rfl⟩
  let μ_h := p.μh ^ α + p.δh ^ α
  let μ_r := p.μr ^ α + p.δr ^ α
  have hμ_h_pos : 0 < μ_h := add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)
  have hμ_r_pos : 0 < μ_r := add_pos (hp.μr_rpow_pos α) (hp.δr_rpow_pos α)
  have hNh_resolvent : 2 * cH ≤ totalHuman (x tB) := by
    let fH : ℝ → ℝ := fun s ↦ p.θh ^ α + p.δh ^ α * (sh (x s) + eh (x s) + rh (x s))
    have hfH_cont : ContinuousOn fH (Icc 0 tB) :=
      continuousOn_const.add (continuousOn_const.mul
        (((continuousOn_sh_comp hx_sub_cont).add (continuousOn_eh_comp hx_sub_cont)).add
          (continuousOn_rh_comp hx_sub_cont)))
    have hNH_eq : ∀ s ∈ Icc 0 tB, totalHuman (x s) = totalHuman x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ fH y - μ_h * totalHuman (x y)) s :=
      fun s hs ↦ by
      have hp_eq := proj_abVolterra_eq hα0 totalHumanCLM heq_sub hg_cont s hs
      simp only [totalHumanCLM_apply] at hp_eq
      rw [hp_eq]
      congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [fH, μ_h]; rw [totalHuman_controlledDrift, totalHuman_apply]; ring)
        fun y _ ↦ ?_
      dsimp only [fH, μ_h]; rw [totalHuman_controlledDrift, totalHuman_apply]; ring
    have hfH_ge : ∀ s ∈ Icc 0 tB, p.θh ^ α ≤ fH s := fun s hs ↦ by
      dsimp only [fH]
      have hx_s := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hsafe s hs).1).1
      have hδh : 0 ≤ p.δh ^ α := (hp.δh_rpow_pos α).le
      have hsum : 0 ≤ sh (x s) + eh (x s) + rh (x s) := by linarith [hx_s.1, hx_s.2.1, hx_s.2.2.2.2]
      nlinarith [mul_nonneg hδh hsum]
    have hbd := (abVolterra_lower_of_forcing_ge hα0 hα1 hB hμ_h_pos (hp.θh_rpow_pos α).le
      (continuousOn_totalHuman_comp hx_sub_cont) hfH_cont hNH_eq
      (totalHuman_nonneg_of_mem_humanNonnegRegion hx₀'.1) hfH_ge htB_end).1
    exact hcH_def.symm ▸ hbd
  have hNr_resolvent : 2 * cR ≤ totalRodent (x tB) := by
    let fR : ℝ → ℝ := fun s ↦ p.θr ^ α + p.δr ^ α * (sr (x s) + er (x s))
    have hfR_cont : ContinuousOn fR (Icc 0 tB) :=
      continuousOn_const.add (continuousOn_const.mul
        ((continuousOn_sr_comp hx_sub_cont).add (continuousOn_er_comp hx_sub_cont)))
    have hNR_eq : ∀ s ∈ Icc 0 tB, totalRodent (x s) = totalRodent x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ fR y - μ_r * totalRodent (x y)) s :=
      fun s hs ↦ by
      have hp_eq := proj_abVolterra_eq hα0 totalRodentCLM heq_sub hg_cont s hs
      simp only [totalRodentCLM_apply] at hp_eq
      rw [hp_eq]
      congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [fR, μ_r]; rw [totalRodent_controlledDrift, totalRodent_apply]; ring)
        fun y _ ↦ ?_
      dsimp only [fR, μ_r]; rw [totalRodent_controlledDrift, totalRodent_apply]; ring
    have hfR_ge : ∀ s ∈ Icc 0 tB, p.θr ^ α ≤ fR s := fun s hs ↦ by
      dsimp only [fR]
      have hx_s := mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hsafe s hs).1).2
      have hδr : 0 ≤ p.δr ^ α := (hp.δr_rpow_pos α).le
      have hsum : 0 ≤ sr (x s) + er (x s) := by linarith [hx_s.1, hx_s.2.1]
      nlinarith [mul_nonneg hδr hsum]
    have hbd := (abVolterra_lower_of_forcing_ge hα0 hα1 hB hμ_r_pos (hp.θr_rpow_pos α).le
      (continuousOn_totalRodent_comp hx_sub_cont) hfR_cont hNR_eq
      (totalRodent_nonneg_of_mem_rodentNonnegRegion hx₀'.2) hfR_ge htB_end).1
    exact hcR_def.symm ▸ hbd
  let lam_h : ℝ → ℝ := fun s ↦
    (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) / totalHuman (x s) + p.μh ^ α + u s 0
  have hlam_h_cont : ContinuousOn lam_h (Icc 0 tB) :=
    ((((continuousOn_const.mul (continuousOn_ir_comp hx_sub_cont)).add
      (continuousOn_const.mul (continuousOn_ih_comp hx_sub_cont))).div
      (continuousOn_totalHuman_comp hx_sub_cont) hNh_ne).add continuousOn_const).add
      ((continuous_apply 0).comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right htB.2)))
  obtain ⟨Mh0, hMh0⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_h_cont
  let Mh : ℝ := max Mh0 1
  have hMh_pos : 0 < Mh := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsh_pos : 0 < sh (x tB) := by
    let fsh : ℝ → ℝ := fun s ↦ p.θh ^ α + p.φ ^ α * qh (x s) + (Mh - lam_h s) * sh (x s)
    have hfsh_cont : ContinuousOn fsh (Icc 0 tB) :=
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_qh_comp hx_sub_cont))).add
        ((continuousOn_const.sub hlam_h_cont).mul (continuousOn_sh_comp hx_sub_cont))
    have hsh_eq : ∀ s ∈ Icc 0 tB, sh (x s) = sh x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ fsh y - Mh * sh (x y)) s := fun s hs ↦ by
      have hp_eq := proj_abVolterra_eq hα0 shCLM heq_sub hg_cont s hs
      simp only [shCLM_apply] at hp_eq
      rw [hp_eq]
      congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [fsh, lam_h]; rw [sh_controlledDrift]; ring) fun y _ ↦ ?_
      dsimp only [fsh, lam_h]; rw [sh_controlledDrift]; ring
    have hfsh_lb : ∀ s ∈ Icc 0 tB, p.θh ^ α ≤ fsh s := fun s hs ↦ by
      dsimp only [fsh]
      have hxs := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hsafe s hs).1).1
      have hM_ge : lam_h s ≤ Mh :=
        (Real.le_norm_self _).trans ((hMh0 s hs).trans (le_max_left _ _))
      have hφ : 0 ≤ p.φ ^ α := (hp.φ_rpow_pos α).le
      nlinarith [mul_nonneg hφ hxs.2.2.2.1, mul_nonneg (sub_nonneg.mpr hM_ge) hxs.1]
    have hbd := (abVolterra_lower_of_forcing_ge hα0 hα1 hB hMh_pos (hp.θh_rpow_pos α).le
      (continuousOn_sh_comp hx_sub_cont) hfsh_cont hsh_eq
      (mem_humanNonnegRegion_iff.mp hx₀'.1).1 hfsh_lb htB_end).1
    have hc_pos : 0 < ((1 - α) / ((1 - α) * Mh + B)) * p.θh ^ α :=
      mul_pos (div_pos h1α (add_pos (mul_pos h1α hMh_pos) hB)) (hp.θh_rpow_pos α)
    exact hc_pos.trans_le hbd
  let lam_r : ℝ → ℝ := fun s ↦ p.β3 ^ α * ir (x s) / totalRodent (x s) + p.μr ^ α
  have hlam_r_cont : ContinuousOn lam_r (Icc 0 tB) :=
    ((continuousOn_const.mul (continuousOn_ir_comp hx_sub_cont)).div
      (continuousOn_totalRodent_comp hx_sub_cont) hNr_ne).add continuousOn_const
  obtain ⟨Mr0, hMr0⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_r_cont
  let Mr : ℝ := max Mr0 1
  have hMr_pos : 0 < Mr := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsr_pos : 0 < sr (x tB) := by
    let fsr : ℝ → ℝ := fun s ↦ p.θr ^ α + (Mr - lam_r s) * sr (x s)
    have hfsr_cont : ContinuousOn fsr (Icc 0 tB) :=
      continuousOn_const.add ((continuousOn_const.sub hlam_r_cont).mul
        (continuousOn_sr_comp hx_sub_cont))
    have hsr_eq : ∀ s ∈ Icc 0 tB, sr (x s) = sr x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ fsr y - Mr * sr (x y)) s := fun s hs ↦ by
      have hp_eq := proj_abVolterra_eq hα0 srCLM heq_sub hg_cont s hs
      simp only [srCLM_apply] at hp_eq
      rw [hp_eq]
      congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [fsr, lam_r]; rw [sr_controlledDrift]; ring) fun y _ ↦ ?_
      dsimp only [fsr, lam_r]; rw [sr_controlledDrift]; ring
    have hfsr_lb : ∀ s ∈ Icc 0 tB, p.θr ^ α ≤ fsr s := fun s hs ↦ by
      dsimp only [fsr]
      have hxs := mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hsafe s hs).1).2
      have hM_ge : lam_r s ≤ Mr :=
        (Real.le_norm_self _).trans ((hMr0 s hs).trans (le_max_left _ _))
      nlinarith [mul_nonneg (sub_nonneg.mpr hM_ge) hxs.1]
    have hbd := (abVolterra_lower_of_forcing_ge hα0 hα1 hB hMr_pos (hp.θr_rpow_pos α).le
      (continuousOn_sr_comp hx_sub_cont) hfsr_cont hsr_eq
      (mem_rodentNonnegRegion_iff.mp hx₀'.2).1 hfsr_lb htB_end).1
    have hc_pos : 0 < ((1 - α) / ((1 - α) * Mr + B)) * p.θr ^ α :=
      mul_pos (div_pos h1α (add_pos (mul_pos h1α hMr_pos) hB)) (hp.θr_rpow_pos α)
    exact hc_pos.trans_le hbd
  exact ⟨hNh_resolvent, hNr_resolvent, hsh_pos, hsr_pos⟩

/-- Negative-part contraction step past `tStar` for the rodent (`er`, `ir`) compartments. -/
private lemma abVolterra_extend_rodent_nonneg {p : MonkeypoxRates} {α B T₁ tStar eps δ : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (htStar : tStar ∈ Icc 0 T₁) (hδ : 0 ≤ δ) (hT₁_sub : T₁ - tStar = δ)
    (heps : 0 ≤ eps) (hx_sub : ContinuousOn x (Icc 0 T₁))
    (hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T₁))
    (heq : ∀ s ∈ Icc 0 T₁, x s = x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ controlledDrift p α (u y) (x y)) s)
    (hx₀_er : 0 ≤ er x₀) (hx₀_ir : 0 ≤ ir x₀)
    (hIcc_safe : ∀ s ∈ Icc 0 tStar, x s ∈ nonnegRegion ∧ 0 < totalRodent (x s))
    (h_nbhd : ∀ s ∈ Icc tStar T₁, 0 ≤ sr (x s) ∧ 0 < totalRodent (x s) ∧
      sr (x s) / totalRodent (x s) ≤ 1 + eps)
    (hcontr :
      (((1 - α) / ((1 - α) * k5 p α + B)) * p.α3 ^ α +
        ((α * B / (((1 - α) * k5 p α + B) ^ 2 * Real.Gamma (α + 1))) * p.α3 ^ α) * δ ^ α) *
      (((1 - α) / ((1 - α) * k4 p α + B)) * (p.β3 ^ α * (1 + eps)) +
        ((α * B / (((1 - α) * k4 p α + B) ^ 2 * Real.Gamma (α + 1))) *
          (p.β3 ^ α * (1 + eps))) * δ ^ α) < 1) :
    ∀ s ∈ Icc 0 T₁, 0 ≤ er (x s) ∧ 0 ≤ ir (x s) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hD4 : 0 < (1 - α) * k4 p α + B := add_pos (mul_pos h1α hk4) hB
  have hD5 : 0 < (1 - α) * k5 p α + B := add_pos (mul_pos h1α hk5) hB
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hNr_ne : ∀ s ∈ Icc 0 T₁, totalRodent (x s) ≠ 0 := fun s hs ↦ by
    rcases le_or_gt s tStar with h | h
    · exact (hIcc_safe s ⟨hs.1, h⟩).2.ne'
    · exact (h_nbhd s ⟨h.le, hs.2⟩).2.1.ne'
  have hx_tStar : ContinuousOn x (Icc tStar T₁) := hx_sub.mono (Icc_subset_Icc_left htStar.1)
  have hne : (Icc tStar T₁).Nonempty := ⟨tStar, le_rfl, htStar.2⟩
  obtain ⟨t_er, ht_er, hmax_er⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_const (c := (0 : ℝ))).sup (continuousOn_er_comp hx_tStar).neg)
  obtain ⟨t_ir, ht_ir, hmax_ir⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_const (c := (0 : ℝ))).sup (continuousOn_ir_comp hx_tStar).neg)
  let m_er := max 0 (-er (x t_er)); let m_ir := max 0 (-ir (x t_ir))
  have hm_er0 : 0 ≤ m_er := le_max_left _ _; have hm_ir0 : 0 ≤ m_ir := le_max_left _ _
  have hm_er_bd : ∀ s ∈ Icc tStar T₁, max 0 (-er (x s)) ≤ m_er := fun s hs ↦ hmax_er hs
  have hm_ir_bd : ∀ s ∈ Icc tStar T₁, max 0 (-ir (x s)) ≤ m_ir := fun s hs ↦ hmax_ir hs
  let Aer := ((1 - α) / ((1 - α) * k4 p α + B)) * (p.β3 ^ α * (1 + eps))
  let Ber := (α * B / (((1 - α) * k4 p α + B) ^ 2 * Real.Gamma (α + 1))) *
    (p.β3 ^ α * (1 + eps))
  let Air := ((1 - α) / ((1 - α) * k5 p α + B)) * p.α3 ^ α
  let Bir := (α * B / (((1 - α) * k5 p α + B) ^ 2 * Real.Gamma (α + 1))) * p.α3 ^ α
  let f_er : ℝ → ℝ := fun s ↦ p.β3 ^ α * sr (x s) * ir (x s) / totalRodent (x s)
  have hf_er_c : ContinuousOn f_er (Icc 0 T₁) :=
    ((continuousOn_const.mul (continuousOn_sr_comp hx_sub)).mul
      (continuousOn_ir_comp hx_sub)).div (continuousOn_totalRodent_comp hx_sub) hNr_ne
  have her_eq : ∀ s ∈ Icc 0 T₁, er (x s) = er x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ f_er y - k4 p α * er (x y)) s := fun s hs ↦ by
    have hp_eq := proj_abVolterra_eq hα0 erCLM heq hg_cont s hs
    simp only [erCLM_apply] at hp_eq; rw [hp_eq]; congr 1
    refine MeasureTheory.abIntegral_congr
      (by dsimp only [f_er]; rw [er_controlledDrift, k4_apply]) fun y _ ↦ ?_
    dsimp only [f_er]; rw [er_controlledDrift, k4_apply]
  have hf_er_bef : ∀ s ∈ Icc 0 tStar, 0 ≤ f_er s := fun s hs ↦ by
    dsimp only [f_er]; have hs0 := hIcc_safe s hs
    have hr := (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp hs0.1).2)
    exact div_nonneg (mul_nonneg (mul_nonneg (hp.β3_rpow_pos α).le hr.1) hr.2.2) hs0.2.le
  have hf_er_neg : ∀ s ∈ Icc tStar T₁, max 0 (-f_er s) ≤ p.β3 ^ α * (1 + eps) * m_ir :=
    fun s hs ↦ by
    have hnb := h_nbhd s hs
    have hir_n : -ir (x s) ≤ m_ir := (le_max_right 0 (-ir (x s))).trans (hm_ir_bd s hs)
    have hsr_nn : 0 ≤ sr (x s) / totalRodent (x s) := div_nonneg hnb.1 hnb.2.1.le
    have h1 : -(p.β3 ^ α * (sr (x s) / totalRodent (x s)) * ir (x s)) ≤
        p.β3 ^ α * (1 + eps) * m_ir := by
      have h2 := mul_le_mul_of_nonneg_left hir_n (mul_nonneg (hp.β3_rpow_pos α).le hsr_nn)
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnb.2.2 (hp.β3_rpow_pos α).le) hm_ir0
      linarith
    dsimp only [f_er]
    rw [show p.β3 ^ α * sr (x s) * ir (x s) / totalRodent (x s) =
        p.β3 ^ α * (sr (x s) / totalRodent (x s)) * ir (x s) by ring]
    exact max_le (mul_nonneg (mul_nonneg (hp.β3_rpow_pos α).le (by linarith)) hm_ir0) h1
  have her_neg_le : m_er ≤ (Aer + Ber * δ ^ α) * m_ir := by
    have hstep := abVolterra_negPart_le (M := k4 p α) (Fmax := p.β3 ^ α * (1 + eps) * m_ir)
      (Zmax := m_er) hα0 hα1 hB hk4 le_rfl htStar (continuousOn_er_comp hx_sub) hf_er_c
      continuousOn_const (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) her_eq hx₀_er hf_er_bef
      (fun s hs ↦ (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s hs).1).2).2.1)
      (mul_nonneg (mul_nonneg (hp.β3_rpow_pos α).le (by linarith)) hm_ir0) hm_er0
      (fun s hs ↦ (le_max_right _ _).trans (hf_er_neg s hs))
      (fun s hs ↦ (le_max_right _ _).trans (hm_er_bd s hs)) t_er ht_er
    rw [hT₁_sub] at hstep
    have hA := mul_le_mul_of_nonneg_left (hf_er_neg t_er ht_er) (div_nonneg h1α.le hD4.le)
    refine hstep.trans ?_; dsimp only [Aer, Ber, m_er]; rw [sub_self, zero_mul, add_zero]
    linarith [show ((1 - α) / ((1 - α) * k4 p α + B)) * (p.β3 ^ α * (1 + eps) * m_ir) +
        α * B / (((1 - α) * k4 p α + B) * ((1 - α) * k4 p α + B) * Real.Gamma (α + 1)) *
          δ ^ α * (p.β3 ^ α * (1 + eps) * m_ir) =
        (((1 - α) / ((1 - α) * k4 p α + B)) * (p.β3 ^ α * (1 + eps)) +
          ((α * B / (((1 - α) * k4 p α + B) ^ 2 * Real.Gamma (α + 1))) *
            (p.β3 ^ α * (1 + eps))) * δ ^ α) * m_ir by ring]
  let f_ir : ℝ → ℝ := fun s ↦ p.α3 ^ α * er (x s)
  have hf_ir_c : ContinuousOn f_ir (Icc 0 T₁) :=
    continuousOn_const.mul (continuousOn_er_comp hx_sub)
  have hir_eq : ∀ s ∈ Icc 0 T₁, ir (x s) = ir x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ f_ir y - k5 p α * ir (x y)) s := fun s hs ↦ by
    have hp_eq := proj_abVolterra_eq hα0 irCLM heq hg_cont s hs
    simp only [irCLM_apply] at hp_eq; rw [hp_eq]; congr 1
    refine MeasureTheory.abIntegral_congr
      (by dsimp only [f_ir]; rw [ir_controlledDrift, k5_apply]) fun y _ ↦ ?_
    dsimp only [f_ir]; rw [ir_controlledDrift, k5_apply]
  have hf_ir_bef : ∀ s ∈ Icc 0 tStar, 0 ≤ f_ir s := fun s hs ↦ mul_nonneg (hp.α3_rpow_pos α).le
    (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hIcc_safe s hs).1).2).2.1
  have hf_ir_neg : ∀ s ∈ Icc tStar T₁, max 0 (-f_ir s) ≤ p.α3 ^ α * m_er := fun s hs ↦ by
    have her_n : -er (x s) ≤ m_er := (le_max_right 0 (-er (x s))).trans (hm_er_bd s hs)
    have h1 : -(p.α3 ^ α * er (x s)) ≤ p.α3 ^ α * m_er := by
      nlinarith [mul_le_mul_of_nonneg_left her_n (hp.α3_rpow_pos α).le]
    exact max_le (mul_nonneg (hp.α3_rpow_pos α).le hm_er0) h1
  have hir_neg_le : m_ir ≤ (Air + Bir * δ ^ α) * m_er := by
    have hstep := abVolterra_negPart_le (M := k5 p α) (Fmax := p.α3 ^ α * m_er)
      (Zmax := m_ir) hα0 hα1 hB hk5 le_rfl htStar (continuousOn_ir_comp hx_sub) hf_ir_c
      continuousOn_const (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hir_eq hx₀_ir hf_ir_bef
      (fun s hs ↦ (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s hs).1).2).2.2)
      (mul_nonneg (hp.α3_rpow_pos α).le hm_er0) hm_ir0
      (fun s hs ↦ (le_max_right _ _).trans (hf_ir_neg s hs))
      (fun s hs ↦ (le_max_right _ _).trans (hm_ir_bd s hs)) t_ir ht_ir
    rw [hT₁_sub] at hstep
    have hA := mul_le_mul_of_nonneg_left (hf_ir_neg t_ir ht_ir) (div_nonneg h1α.le hD5.le)
    refine hstep.trans ?_; dsimp only [Air, Bir, m_ir]; rw [sub_self, zero_mul, add_zero]
    linarith [show ((1 - α) / ((1 - α) * k5 p α + B)) * (p.α3 ^ α * m_er) +
        α * B / (((1 - α) * k5 p α + B) * ((1 - α) * k5 p α + B) * Real.Gamma (α + 1)) *
          δ ^ α * (p.α3 ^ α * m_er) =
        (((1 - α) / ((1 - α) * k5 p α + B)) * p.α3 ^ α +
          ((α * B / (((1 - α) * k5 p α + B) ^ 2 * Real.Gamma (α + 1))) * p.α3 ^ α) * δ ^ α) *
          m_er by ring]
  have hm_ir0' : m_ir = 0 := by
    have hA_nn : 0 ≤ Air + Bir * δ ^ α := by
      have hα3 : 0 ≤ p.α3 ^ α := (hp.α3_rpow_pos α).le
      have hδp : 0 ≤ δ ^ α := Real.rpow_nonneg hδ α
      dsimp only [Air, Bir]; positivity
    have hprod : m_ir ≤ ((Air + Bir * δ ^ α) * (Aer + Ber * δ ^ α)) * m_ir :=
      hir_neg_le.trans ((mul_le_mul_of_nonneg_left her_neg_le hA_nn).trans (le_of_eq (by ring)))
    nlinarith
  have hm_er0' : m_er = 0 := le_antisymm (by simpa [hm_ir0'] using her_neg_le) hm_er0
  intro s hs
  rcases le_or_gt s tStar with hst | hst
  · have hr := mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hIcc_safe s ⟨hs.1, hst⟩).1).2
    exact ⟨hr.2.1, hr.2.2⟩
  · have he := hm_er_bd s ⟨hst.le, hs.2⟩; rw [hm_er0'] at he
    have hi := hm_ir_bd s ⟨hst.le, hs.2⟩; rw [hm_ir0'] at hi
    exact ⟨by linarith [le_max_right 0 (-er (x s))], by linarith [le_max_right 0 (-ir (x s))]⟩

/-- Negative-part contraction step past `tStar` for human (`eh`, `ih`, `qh`, `rh`) compartments. -/
private lemma abVolterra_extend_human_nonneg {p : MonkeypoxRates} {α B T T₁ tStar eps δ : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hT₁_le_T : T₁ ≤ T) (htStar : tStar ∈ Icc 0 T₁) (hδ : 0 ≤ δ) (hT₁_sub : T₁ - tStar = δ)
    (heps : 0 ≤ eps) (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx_sub : ContinuousOn x (Icc 0 T₁))
    (hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T₁))
    (heq : ∀ s ∈ Icc 0 T₁, x s = x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ controlledDrift p α (u y) (x y)) s)
    (hx₀ : x₀ ∈ humanNonnegRegion)
    (hir_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ ir (x s))
    (hIcc_safe : ∀ s ∈ Icc 0 tStar, x s ∈ nonnegRegion ∧ 0 < totalHuman (x s))
    (h_nbhd : ∀ s ∈ Icc tStar T₁, 0 ≤ sh (x s) ∧ 0 < totalHuman (x s) ∧
      sh (x s) / totalHuman (x s) ≤ 1 + eps)
    (hcontr :
      (((1 - α) / ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B)) * p.α1 ^ α +
        (α * B / (((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) + B) *
          ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B) * Real.Gamma (α + 1))) *
            p.α1 ^ α * δ ^ α) *
      (((1 - α) / ((1 - α) * k1 p α + B)) * (p.β2 ^ α * (1 + eps)) +
        ((α * B / (((1 - α) * k1 p α + B) ^ 2 * Real.Gamma (α + 1))) *
          (p.β2 ^ α * (1 + eps))) * δ ^ α) +
      ((α * B / (((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) + B) *
        ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B) * Real.Gamma (α + 1))) * 2) * δ ^ α < 1) :
    ∀ s ∈ Icc 0 T₁, 0 ≤ eh (x s) ∧ 0 ≤ ih (x s) ∧ 0 ≤ qh (x s) ∧ 0 ≤ rh (x s) := by
  have hx₀' := mem_humanNonnegRegion_iff.mp hx₀
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let k20 : ℝ := p.μh ^ α + p.δh ^ α + p.γ ^ α
  have hk1 := k1_pos hp α
  have hk20 : 0 < k20 := add_pos (add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)) (hp.γ_rpow_pos α)
  have hD1 : 0 < (1 - α) * k1 p α + B := add_pos (mul_pos h1α hk1) hB
  have hD2 : 0 < (1 - α) * k20 + B := add_pos (mul_pos h1α hk20) hB
  have hD2_2 : 0 < (1 - α) * (k20 + 2) + B := add_pos (mul_pos h1α (by linarith)) hB
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hNh_ne : ∀ s ∈ Icc 0 T₁, totalHuman (x s) ≠ 0 := fun s hs ↦ by
    rcases le_or_gt s tStar with h | h
    · exact (hIcc_safe s ⟨hs.1, h⟩).2.ne'
    · exact (h_nbhd s ⟨h.le, hs.2⟩).2.1.ne'
  have hx_tStar : ContinuousOn x (Icc tStar T₁) := hx_sub.mono (Icc_subset_Icc_left htStar.1)
  have hne : (Icc tStar T₁).Nonempty := ⟨tStar, le_rfl, htStar.2⟩
  obtain ⟨t_eh, ht_eh, hmax_eh⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_const (c := (0 : ℝ))).sup (continuousOn_eh_comp hx_tStar).neg)
  obtain ⟨t_ih, ht_ih, hmax_ih⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_const (c := (0 : ℝ))).sup (continuousOn_ih_comp hx_tStar).neg)
  let m_eh := max 0 (-eh (x t_eh)); let m_ih := max 0 (-ih (x t_ih))
  have hm_eh0 : 0 ≤ m_eh := le_max_left _ _; have hm_ih0 : 0 ≤ m_ih := le_max_left _ _
  have hm_eh_bd : ∀ s ∈ Icc tStar T₁, max 0 (-eh (x s)) ≤ m_eh := fun s hs ↦ hmax_eh hs
  have hm_ih_bd : ∀ s ∈ Icc tStar T₁, max 0 (-ih (x s)) ≤ m_ih := fun s hs ↦ hmax_ih hs
  let Aeh := ((1 - α) / ((1 - α) * k1 p α + B)) * (p.β2 ^ α * (1 + eps))
  let Beh := (α * B / (((1 - α) * k1 p α + B) ^ 2 * Real.Gamma (α + 1))) *
    (p.β2 ^ α * (1 + eps))
  let Cih := α * B / (((1 - α) * (k20 + 2) + B) * ((1 - α) * k20 + B) * Real.Gamma (α + 1))
  let Aih := ((1 - α) / ((1 - α) * k20 + B)) * p.α1 ^ α
  let Bih1 := Cih * p.α1 ^ α; let Bih2 := Cih * 2
  let f_eh : ℝ → ℝ := fun s ↦
    (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) * sh (x s) / totalHuman (x s)
  have hf_eh_c : ContinuousOn f_eh (Icc 0 T₁) :=
    (((continuousOn_const.mul (continuousOn_ir_comp hx_sub)).add
      (continuousOn_const.mul (continuousOn_ih_comp hx_sub))).mul
      (continuousOn_sh_comp hx_sub)).div (continuousOn_totalHuman_comp hx_sub) hNh_ne
  have heh_eq : ∀ s ∈ Icc 0 T₁, eh (x s) = eh x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ f_eh y - k1 p α * eh (x y)) s := fun s hs ↦ by
    have hp_eq := proj_abVolterra_eq hα0 ehCLM heq hg_cont s hs
    simp only [ehCLM_apply] at hp_eq; rw [hp_eq]; congr 1
    refine MeasureTheory.abIntegral_congr
      (by dsimp only [f_eh]; rw [eh_controlledDrift, k1_apply]) fun y _ ↦ ?_
    dsimp only [f_eh]; rw [eh_controlledDrift, k1_apply]
  have hf_eh_bef : ∀ s ∈ Icc 0 tStar, 0 ≤ f_eh s := fun s hs ↦ by
    dsimp only [f_eh]; have hs0 := hIcc_safe s hs
    have hnn := mem_nonnegRegion_iff.mp hs0.1
    have hh := mem_humanNonnegRegion_iff.mp hnn.1; have hr := mem_rodentNonnegRegion_iff.mp hnn.2
    exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (hp.β1_rpow_pos α).le hr.2.2)
      (mul_nonneg (hp.β2_rpow_pos α).le hh.2.2.1)) hh.1) hs0.2.le
  have hf_eh_neg : ∀ s ∈ Icc tStar T₁, max 0 (-f_eh s) ≤ p.β2 ^ α * (1 + eps) * m_ih :=
    fun s hs ↦ by
    have hs0T₁ : s ∈ Icc 0 T₁ := ⟨htStar.1.trans hs.1, hs.2⟩
    have hnb := h_nbhd s hs
    have hsh_nn : 0 ≤ sh (x s) / totalHuman (x s) := div_nonneg hnb.1 hnb.2.1.le
    have hir_s : 0 ≤ p.β1 ^ α * ir (x s) := mul_nonneg (hp.β1_rpow_pos α).le (hir_nn s hs0T₁)
    have hih_n : -ih (x s) ≤ m_ih := (le_max_right 0 (-ih (x s))).trans (hm_ih_bd s hs)
    have hlower : -(p.β2 ^ α * (1 + eps) * m_ih) ≤ f_eh s := by
      have h1 : p.β2 ^ α * (-m_ih) ≤ p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s) := by
        have := mul_le_mul_of_nonneg_left (show -m_ih ≤ ih (x s) by linarith)
          (hp.β2_rpow_pos α).le
        linarith
      have h2 : (sh (x s) / totalHuman (x s)) * (p.β2 ^ α * (-m_ih)) ≤ f_eh s := by
        dsimp only [f_eh]
        rw [show (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) * sh (x s) / totalHuman (x s) =
            (sh (x s) / totalHuman (x s)) * (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) by ring]
        exact mul_le_mul_of_nonneg_left h1 hsh_nn
      have h3 := mul_le_mul_of_nonneg_right hnb.2.2 (mul_nonneg (hp.β2_rpow_pos α).le hm_ih0)
      linarith
    exact max_le (mul_nonneg (mul_nonneg (hp.β2_rpow_pos α).le (by linarith)) hm_ih0) (by linarith)
  have heh_neg_le : m_eh ≤ (Aeh + Beh * δ ^ α) * m_ih := by
    have hstep := abVolterra_negPart_le (M := k1 p α) (Fmax := p.β2 ^ α * (1 + eps) * m_ih)
      (Zmax := m_eh) hα0 hα1 hB hk1 le_rfl htStar (continuousOn_eh_comp hx_sub) hf_eh_c
      continuousOn_const (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) heh_eq hx₀'.2.1 hf_eh_bef
      (fun s hs ↦ (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s hs).1).1).2.1)
      (mul_nonneg (mul_nonneg (hp.β2_rpow_pos α).le (by linarith)) hm_ih0) hm_eh0
      (fun s hs ↦ (le_max_right _ _).trans (hf_eh_neg s hs))
      (fun s hs ↦ (le_max_right _ _).trans (hm_eh_bd s hs)) t_eh ht_eh
    rw [hT₁_sub] at hstep
    have hA := mul_le_mul_of_nonneg_left (hf_eh_neg t_eh ht_eh) (div_nonneg h1α.le hD1.le)
    refine hstep.trans ?_; dsimp only [Aeh, Beh, m_eh]; rw [sub_self, zero_mul, add_zero]
    linarith [show ((1 - α) / ((1 - α) * k1 p α + B)) * (p.β2 ^ α * (1 + eps) * m_ih) +
        α * B / (((1 - α) * k1 p α + B) * ((1 - α) * k1 p α + B) * Real.Gamma (α + 1)) *
          δ ^ α * (p.β2 ^ α * (1 + eps) * m_ih) =
        (((1 - α) / ((1 - α) * k1 p α + B)) * (p.β2 ^ α * (1 + eps)) +
          ((α * B / (((1 - α) * k1 p α + B) ^ 2 * Real.Gamma (α + 1))) *
            (p.β2 ^ α * (1 + eps))) * δ ^ α) * m_ih by ring]
  let f_ih : ℝ → ℝ := fun s ↦ p.α1 ^ α * eh (x s)
  let μ_ih : ℝ → ℝ := fun s ↦ k20 + u s 1 + u s 2
  have hf_ih_c : ContinuousOn f_ih (Icc 0 T₁) :=
    continuousOn_const.mul (continuousOn_eh_comp hx_sub)
  have hμ_ih_c : ContinuousOn μ_ih (Icc 0 T₁) :=
    (continuousOn_const.add ((continuous_apply 1).comp_continuousOn
      (hu_cont.mono (Icc_subset_Icc_right hT₁_le_T)))).add
      ((continuous_apply 2).comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right hT₁_le_T)))
  have hμ_ih_bd : ∀ s ∈ Icc 0 T₁, k20 ≤ μ_ih s ∧ μ_ih s ≤ k20 + 2 := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hT₁_le_T⟩
    have hu1 := mem_admissibleControls_iff.mp hu s hsT 1
    have hu2 := mem_admissibleControls_iff.mp hu s hsT 2
    dsimp only [μ_ih]; exact ⟨by linarith [hu1.1, hu2.1], by linarith [hu1.2, hu2.2]⟩
  have hih_eq : ∀ s ∈ Icc 0 T₁, ih (x s) = ih x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ f_ih y - μ_ih y * ih (x y)) s := fun s hs ↦ by
    have hp_eq := proj_abVolterra_eq hα0 ihCLM heq hg_cont s hs
    simp only [ihCLM_apply] at hp_eq; rw [hp_eq]; congr 1
    refine MeasureTheory.abIntegral_congr
      (by dsimp only [f_ih, μ_ih, k20]; rw [ih_controlledDrift]; ring) fun y _ ↦ ?_
    dsimp only [f_ih, μ_ih, k20]; rw [ih_controlledDrift]; ring
  have hf_ih_bef : ∀ s ∈ Icc 0 tStar, 0 ≤ f_ih s := fun s hs ↦ mul_nonneg (hp.α1_rpow_pos α).le
    (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hIcc_safe s hs).1).1).2.1
  have hf_ih_neg : ∀ s ∈ Icc tStar T₁, max 0 (-f_ih s) ≤ p.α1 ^ α * m_eh := fun s hs ↦ by
    have heh_n : -eh (x s) ≤ m_eh := (le_max_right 0 (-eh (x s))).trans (hm_eh_bd s hs)
    have h1 : -(p.α1 ^ α * eh (x s)) ≤ p.α1 ^ α * m_eh := by
      nlinarith [mul_le_mul_of_nonneg_left heh_n (hp.α1_rpow_pos α).le]
    exact max_le (mul_nonneg (hp.α1_rpow_pos α).le hm_eh0) h1
  have hih_neg_le : m_ih ≤ (Aih + Bih1 * δ ^ α) * m_eh + Bih2 * δ ^ α * m_ih := by
    have hstep := abVolterra_negPart_le (M := k20 + 2) (Fmax := p.α1 ^ α * m_eh) (Zmax := m_ih)
      hα0 hα1 hB hk20 (by linarith) htStar (continuousOn_ih_comp hx_sub) hf_ih_c hμ_ih_c hμ_ih_bd
      hih_eq hx₀'.2.2.1 hf_ih_bef
      (fun s hs ↦ (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s hs).1).1).2.2.1)
      (mul_nonneg (hp.α1_rpow_pos α).le hm_eh0) hm_ih0
      (fun s hs ↦ (le_max_right _ _).trans (hf_ih_neg s hs))
      (fun s hs ↦ (le_max_right _ _).trans (hm_ih_bd s hs)) t_ih ht_ih
    rw [hT₁_sub] at hstep
    have hA := mul_le_mul_of_nonneg_left (hf_ih_neg t_ih ht_ih) (div_nonneg h1α.le hD2.le)
    refine hstep.trans ?_; dsimp only [Aih, Bih1, Bih2, Cih, m_ih]
    have hre : ((1 - α) / ((1 - α) * k20 + B)) * (p.α1 ^ α * m_eh) +
        α * B / (((1 - α) * (k20 + 2) + B) * ((1 - α) * k20 + B) * Real.Gamma (α + 1)) *
          δ ^ α * (p.α1 ^ α * m_eh + (k20 + 2 - k20) * max 0 (-ih (x t_ih))) =
        (((1 - α) / ((1 - α) * k20 + B)) * p.α1 ^ α +
          (α * B / (((1 - α) * (k20 + 2) + B) * ((1 - α) * k20 + B) * Real.Gamma (α + 1)) *
            p.α1 ^ α) * δ ^ α) * m_eh +
        (α * B / (((1 - α) * (k20 + 2) + B) * ((1 - α) * k20 + B) * Real.Gamma (α + 1)) * 2) *
          δ ^ α * max 0 (-ih (x t_ih)) := by ring
    linarith
  have hm_ih0' : m_ih = 0 := by
    have hA_nn : 0 ≤ Aih + Bih1 * δ ^ α := by
      have hα1p : 0 ≤ p.α1 ^ α := (hp.α1_rpow_pos α).le
      have hδp : 0 ≤ δ ^ α := Real.rpow_nonneg hδ α
      dsimp only [Aih, Bih1, Cih]; positivity
    have hprod : m_ih ≤ ((Aih + Bih1 * δ ^ α) * (Aeh + Beh * δ ^ α) + Bih2 * δ ^ α) * m_ih :=
      hih_neg_le.trans (add_le_add (mul_le_mul_of_nonneg_left heh_neg_le hA_nn) le_rfl |>.trans
        (le_of_eq (by ring)))
    nlinarith
  have hm_eh0' : m_eh = 0 := le_antisymm (by simpa [hm_ih0'] using heh_neg_le) hm_eh0
  have heh_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ eh (x s) := fun s hs ↦ by
    rcases le_or_gt s tStar with hst | hst
    · exact (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s ⟨hs.1, hst⟩).1).1).2.1
    · have hle := hm_eh_bd s ⟨hst.le, hs.2⟩; rw [hm_eh0'] at hle
      linarith [le_max_right 0 (-eh (x s))]
  have hih_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ ih (x s) := fun s hs ↦ by
    rcases le_or_gt s tStar with hst | hst
    · exact (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s ⟨hs.1, hst⟩).1).1).2.2.1
    · have hle := hm_ih_bd s ⟨hst.le, hs.2⟩; rw [hm_ih0'] at hle
      linarith [le_max_right 0 (-ih (x s))]
  have hsh_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ sh (x s) := fun s hs ↦ by
    rcases le_or_gt s tStar with hst | hst
    · exact (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
        (hIcc_safe s ⟨hs.1, hst⟩).1).1).1
    · exact (h_nbhd s ⟨hst.le, hs.2⟩).1
  have hqh_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ qh (x s) := by
    let f_qh : ℝ → ℝ := fun s ↦ p.α2 ^ α * eh (x s) + u s 2 * ih (x s)
    have hf_qh_c : ContinuousOn f_qh (Icc 0 T₁) :=
      (continuousOn_const.mul (continuousOn_eh_comp hx_sub)).add
        (((continuous_apply 2).comp_continuousOn
          (hu_cont.mono (Icc_subset_Icc_right hT₁_le_T))).mul (continuousOn_ih_comp hx_sub))
    have hqh_eq : ∀ s ∈ Icc 0 T₁, qh (x s) = qh x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ f_qh y - k3 p α * qh (x y)) s := fun s hs ↦ by
      have hp_eq := proj_abVolterra_eq hα0 qhCLM heq hg_cont s hs
      simp only [qhCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f_qh]; rw [qh_controlledDrift, k3_apply]; ring) fun y _ ↦ ?_
      dsimp only [f_qh]; rw [qh_controlledDrift, k3_apply]; ring
    refine Real.abVolterra_linear_nonneg hα0 hα1 hB (k3_pos hp α)
      (continuousOn_qh_comp hx_sub) hf_qh_c hqh_eq hx₀'.2.2.2.1 fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hT₁_le_T⟩
    exact add_nonneg (mul_nonneg (hp.α2_rpow_pos α).le (heh_nn s hs))
      (mul_nonneg (mem_admissibleControls_iff.mp hu s hsT 2).1 (hih_nn s hs))
  have hrh_nn : ∀ s ∈ Icc 0 T₁, 0 ≤ rh (x s) := by
    let f_rh : ℝ → ℝ := fun s ↦
      p.γ ^ α * ih (x s) + p.τ ^ α * qh (x s) + u s 0 * sh (x s) + u s 1 * ih (x s)
    have hf_rh_c : ContinuousOn f_rh (Icc 0 T₁) :=
      (((continuousOn_const.mul (continuousOn_ih_comp hx_sub)).add
        (continuousOn_const.mul (continuousOn_qh_comp hx_sub))).add
        (((continuous_apply 0).comp_continuousOn
          (hu_cont.mono (Icc_subset_Icc_right hT₁_le_T))).mul (continuousOn_sh_comp hx_sub))).add
        (((continuous_apply 1).comp_continuousOn
          (hu_cont.mono (Icc_subset_Icc_right hT₁_le_T))).mul (continuousOn_ih_comp hx_sub))
    have hrh_eq : ∀ s ∈ Icc 0 T₁, rh (x s) = rh x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ f_rh y - p.μh ^ α * rh (x y)) s :=
      fun s hs ↦ by
      have hp_eq := proj_abVolterra_eq hα0 rhCLM heq hg_cont s hs
      simp only [rhCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f_rh]; rw [rh_controlledDrift]; ring) fun y _ ↦ ?_
      dsimp only [f_rh]; rw [rh_controlledDrift]; ring
    refine Real.abVolterra_linear_nonneg hα0 hα1 hB (hp.μh_rpow_pos α)
      (continuousOn_rh_comp hx_sub) hf_rh_c hrh_eq hx₀'.2.2.2.2 fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hT₁_le_T⟩
    have hu0 := (mem_admissibleControls_iff.mp hu s hsT 0).1
    have hu1 := (mem_admissibleControls_iff.mp hu s hsT 1).1
    have := hih_nn s hs; have := hqh_nn s hs; have := hsh_nn s hs
    have := (hp.γ_rpow_pos α).le; have := (hp.τ_rpow_pos α).le; positivity
  exact fun s hs ↦ ⟨heh_nn s hs, hih_nn s hs, hqh_nn s hs, hrh_nn s hs⟩

/-- Existence of an admissible sub-step $\delta > 0$ past `tStar` satisfying both the rodent and
human negative-part contraction conditions. -/
private lemma abVolterra_exists_contraction_step {p : MonkeypoxRates} {α B δ₁ qR qH eps : ℝ}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hδ₁ : 0 < δ₁) (heps : 0 ≤ eps) (hqR_eps : qR * (1 + eps) < 1)
    (hqH_eps : qH * (1 + eps) < 1)
    (hqR_eq : qR = ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α /
      ((1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α)))
    (hqH_eq : qH = ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α /
      ((1 + ((1 - α) / B) * k1 p α) * (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧
      (((1 - α) / ((1 - α) * k5 p α + B)) * p.α3 ^ α +
        ((α * B / (((1 - α) * k5 p α + B) ^ 2 * Real.Gamma (α + 1))) * p.α3 ^ α) * δ ^ α) *
      (((1 - α) / ((1 - α) * k4 p α + B)) * (p.β3 ^ α * (1 + eps)) +
        ((α * B / (((1 - α) * k4 p α + B) ^ 2 * Real.Gamma (α + 1))) *
          (p.β3 ^ α * (1 + eps))) * δ ^ α) < 1 ∧
      (((1 - α) / ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B)) * p.α1 ^ α +
        (α * B / (((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) + B) *
          ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B) * Real.Gamma (α + 1))) *
            p.α1 ^ α * δ ^ α) *
      (((1 - α) / ((1 - α) * k1 p α + B)) * (p.β2 ^ α * (1 + eps)) +
        ((α * B / (((1 - α) * k1 p α + B) ^ 2 * Real.Gamma (α + 1))) *
          (p.β2 ^ α * (1 + eps))) * δ ^ α) +
      ((α * B / (((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) + B) *
        ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B) *
          Real.Gamma (α + 1))) * 2) * δ ^ α < 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hk1 := k1_pos hp α; have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  let k20 : ℝ := p.μh ^ α + p.δh ^ α + p.γ ^ α
  have hk20 : 0 < k20 :=
    add_pos (add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)) (hp.γ_rpow_pos α)
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hD1 : 0 < (1 - α) * k1 p α + B := add_pos (mul_pos h1α hk1) hB
  have hD2 : 0 < (1 - α) * k20 + B := add_pos (mul_pos h1α hk20) hB
  have hD2_2 : 0 < (1 - α) * (k20 + 2) + B := add_pos (mul_pos h1α (by linarith)) hB
  have hD4 : 0 < (1 - α) * k4 p α + B := add_pos (mul_pos h1α hk4) hB
  have hD5 : 0 < (1 - α) * k5 p α + B := add_pos (mul_pos h1α hk5) hB
  let Cer : ℝ := α * B / (((1 - α) * k4 p α + B) ^ 2 * Real.Gamma (α + 1))
  let Cir : ℝ := α * B / (((1 - α) * k5 p α + B) ^ 2 * Real.Gamma (α + 1))
  let Ceh : ℝ := α * B / (((1 - α) * k1 p α + B) ^ 2 * Real.Gamma (α + 1))
  let Cih : ℝ := α * B / (((1 - α) * (k20 + 2) + B) * ((1 - α) * k20 + B) * Real.Gamma (α + 1))
  let Aer : ℝ := ((1 - α) / ((1 - α) * k4 p α + B)) * (p.β3 ^ α * (1 + eps))
  let Ber : ℝ := Cer * (p.β3 ^ α * (1 + eps))
  let Air : ℝ := ((1 - α) / ((1 - α) * k5 p α + B)) * p.α3 ^ α
  let Bir : ℝ := Cir * p.α3 ^ α
  let Aeh : ℝ := ((1 - α) / ((1 - α) * k1 p α + B)) * (p.β2 ^ α * (1 + eps))
  let Beh : ℝ := Ceh * (p.β2 ^ α * (1 + eps))
  let Aih : ℝ := ((1 - α) / ((1 - α) * k20 + B)) * p.α1 ^ α
  let Bih1 : ℝ := Cih * p.α1 ^ α
  let Bih2 : ℝ := Cih * 2
  have hCer_pos : 0 < Cer := div_pos (mul_pos hα0 hB) (mul_pos (sq_pos_of_pos hD4) hG1)
  have hCir_pos : 0 < Cir := div_pos (mul_pos hα0 hB) (mul_pos (sq_pos_of_pos hD5) hG1)
  have hCeh_pos : 0 < Ceh := div_pos (mul_pos hα0 hB) (mul_pos (sq_pos_of_pos hD1) hG1)
  have hCih_pos : 0 < Cih := div_pos (mul_pos hα0 hB) (mul_pos (mul_pos hD2_2 hD2) hG1)
  have hABr : Air * Aer = qR * (1 + eps) := by
    rw [hqR_eq]; dsimp only [Air, Aer]
    rw [show (1 + ((1 - α) / B) * k4 p α) = ((1 - α) * k4 p α + B) / B by
      field_simp [hB.ne']; ring]
    rw [show (1 + ((1 - α) / B) * k5 p α) = ((1 - α) * k5 p α + B) / B by
      field_simp [hB.ne']; ring]
    field_simp [hB.ne', hD4.ne', hD5.ne']
  have hABh : Aih * Aeh = qH * (1 + eps) := by
    rw [hqH_eq]; dsimp only [Aih, Aeh, k20]
    rw [show (1 + ((1 - α) / B) * k1 p α) = ((1 - α) * k1 p α + B) / B by
      field_simp [hB.ne']; ring]
    rw [show (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)) =
        ((1 - α) * (p.μh ^ α + p.δh ^ α + p.γ ^ α) + B) / B by
      field_simp [hB.ne']; ring]
    field_simp [hB.ne', hD1.ne', hD2.ne']
  let Kr : ℝ := Air * Ber + Bir * Aer + Bir * Ber
  let Kh : ℝ := Aih * Beh + Bih1 * Aeh + Bih1 * Beh + Bih2
  have hBir0 : 0 ≤ Bir := mul_nonneg hCir_pos.le (hp.α3_rpow_pos α).le
  have hBer0 : 0 ≤ Ber := mul_nonneg hCer_pos.le (mul_nonneg (hp.β3_rpow_pos α).le (by linarith))
  have hBih10 : 0 ≤ Bih1 := mul_nonneg hCih_pos.le (hp.α1_rpow_pos α).le
  have hBeh0 : 0 ≤ Beh := mul_nonneg hCeh_pos.le (mul_nonneg (hp.β2_rpow_pos α).le (by linarith))
  have hKr_pos : 0 < Kr := by
    have h1 : 0 < Air * Ber := mul_pos (mul_pos (div_pos h1α hD5) (hp.α3_rpow_pos α))
      (mul_pos hCer_pos (mul_pos (hp.β3_rpow_pos α) (by linarith)))
    have h2 : 0 ≤ Bir * Aer := mul_nonneg hBir0 (mul_nonneg (div_nonneg h1α.le hD4.le)
      (mul_nonneg (hp.β3_rpow_pos α).le (by linarith)))
    have h3 : 0 ≤ Bir * Ber := mul_nonneg hBir0 hBer0
    change 0 < Air * Ber + Bir * Aer + Bir * Ber; linarith
  have hKh_pos : 0 < Kh := by
    have h1 : 0 < Aih * Beh := mul_pos (mul_pos (div_pos h1α hD2) (hp.α1_rpow_pos α))
      (mul_pos hCeh_pos (mul_pos (hp.β2_rpow_pos α) (by linarith)))
    have h2 : 0 ≤ Bih1 * Aeh := mul_nonneg hBih10 (mul_nonneg (div_nonneg h1α.le hD1.le)
      (mul_nonneg (hp.β2_rpow_pos α).le (by linarith)))
    have h3 : 0 ≤ Bih1 * Beh := mul_nonneg hBih10 hBeh0
    have h4 : 0 ≤ Bih2 := mul_nonneg hCih_pos.le zero_le_two
    change 0 < Aih * Beh + Bih1 * Aeh + Bih1 * Beh + Bih2; linarith
  let η := min 1 (min ((1 - qR * (1 + eps)) / (2 * Kr)) ((1 - qH * (1 + eps)) / (2 * Kh)))
  have hη_pos : 0 < η := lt_min zero_lt_one
    (lt_min (div_pos (sub_pos.mpr hqR_eps) (mul_pos zero_lt_two hKr_pos))
      (div_pos (sub_pos.mpr hqH_eps) (mul_pos zero_lt_two hKh_pos)))
  let δ := min δ₁ (η ^ (1 / α))
  have hδ_pos : 0 < δ := lt_min hδ₁ (Real.rpow_pos_of_pos hη_pos _)
  have hδ_pow_le : δ ^ α ≤ η := by
    calc δ ^ α ≤ (η ^ (1 / α)) ^ α := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα0.le
      _ = η := by rw [← Real.rpow_mul hη_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hδ_pow_sq : (δ ^ α) ^ 2 ≤ δ ^ α := pow_le_of_le_one (Real.rpow_nonneg hδ_pos.le α)
    (hδ_pow_le.trans (min_le_left _ _)) (by decide : 2 ≠ 0)
  have hrod_contr : (Air + Bir * δ ^ α) * (Aer + Ber * δ ^ α) < 1 := by
    have hsq := mul_le_mul_of_nonneg_left hδ_pow_sq (mul_nonneg hBir0 hBer0)
    have h2 : (Air + Bir * δ ^ α) * (Aer + Ber * δ ^ α) ≤ qR * (1 + eps) + Kr * δ ^ α := by
      calc (Air + Bir * δ ^ α) * (Aer + Ber * δ ^ α)
          = Air * Aer + (Air * Ber + Bir * Aer) * δ ^ α + (Bir * Ber) * (δ ^ α) ^ 2 := by ring
        _ ≤ Air * Aer + (Air * Ber + Bir * Aer) * δ ^ α + (Bir * Ber) * δ ^ α := by linarith
        _ = qR * (1 + eps) + Kr * δ ^ α := by rw [hABr]; dsimp only [Kr]; ring
    have h3 : Kr * δ ^ α ≤ (1 - qR * (1 + eps)) / 2 := calc
      Kr * δ ^ α ≤ Kr * ((1 - qR * (1 + eps)) / (2 * Kr)) :=
        mul_le_mul_of_nonneg_left (hδ_pow_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
          hKr_pos.le
      _ = (1 - qR * (1 + eps)) / 2 := by field_simp [hKr_pos.ne']
    linarith
  have hhum_contr : (Aih + Bih1 * δ ^ α) * (Aeh + Beh * δ ^ α) + Bih2 * δ ^ α < 1 := by
    have hsq := mul_le_mul_of_nonneg_left hδ_pow_sq (mul_nonneg hBih10 hBeh0)
    have h2 : (Aih + Bih1 * δ ^ α) * (Aeh + Beh * δ ^ α) + Bih2 * δ ^ α ≤
        qH * (1 + eps) + Kh * δ ^ α := by
      calc (Aih + Bih1 * δ ^ α) * (Aeh + Beh * δ ^ α) + Bih2 * δ ^ α
          = Aih * Aeh + (Aih * Beh + Bih1 * Aeh + Bih2) * δ ^ α +
              (Bih1 * Beh) * (δ ^ α) ^ 2 := by ring
        _ ≤ Aih * Aeh + (Aih * Beh + Bih1 * Aeh + Bih2) * δ ^ α + (Bih1 * Beh) * δ ^ α := by
            linarith
        _ = qH * (1 + eps) + Kh * δ ^ α := by rw [hABh]; dsimp only [Kh]; ring
    have h3 : Kh * δ ^ α ≤ (1 - qH * (1 + eps)) / 2 := calc
      Kh * δ ^ α ≤ Kh * ((1 - qH * (1 + eps)) / (2 * Kh)) :=
        mul_le_mul_of_nonneg_left (hδ_pow_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
          hKh_pos.le
      _ = (1 - qH * (1 + eps)) / 2 := by field_simp [hKh_pos.ne']
    linarith
  refine ⟨δ, hδ_pos, min_le_left _ _, hrod_contr, ?_⟩
  simpa only [k20, Aih, Cih, Aeh, Beh, Bih1, Bih2, mul_assoc] using hhum_contr

/-- Forward invariance of `nonnegRegion` (together with strict positivity of $S_h$, $S_r$, $N_h$,
and $N_r$) for continuous Atangana–Baleanu Volterra solutions starting in `nonnegRegion` on the
physical nonnegative initial branch $x(0) \in \Omega$, under the contractive loop-gain inequalities
ensuring the local algebraic positivity step has spectral radius below $1$. -/
theorem nonnegRegion_invariant_of_abVolterraSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      x t ∈ nonnegRegion ∧ 0 < sh (x t) ∧ 0 < sr (x t) ∧
        0 < totalHuman (x t) ∧ 0 < totalRodent (x t) := by
  intro t ht
  have hx₀' := mem_nonnegRegion_iff.mp hx₀
  have hinit' := mem_nonnegRegion_iff.mp hinit
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hT_nonneg : 0 ≤ T := ht.1.trans ht.2
  rw [isControlledABVolterraSolution_iff] at hsol
  rcases hsol with ⟨hx_cont, heq⟩
  let μ_h := p.μh ^ α + p.δh ^ α
  let μ_r := p.μr ^ α + p.δr ^ α
  have hμ_h_pos : 0 < μ_h := add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)
  have hμ_r_pos : 0 < μ_r := add_pos (hp.μr_rpow_pos α) (hp.δr_rpow_pos α)
  let cH : ℝ := ((1 - α) / (2 * ((1 - α) * μ_h + B))) * p.θh ^ α
  let cR : ℝ := ((1 - α) / (2 * ((1 - α) * μ_r + B))) * p.θr ^ α
  have h2H_pos : 0 < 2 * ((1 - α) * μ_h + B) := by have := mul_pos h1α hμ_h_pos; linarith
  have h2R_pos : 0 < 2 * ((1 - α) * μ_r + B) := by have := mul_pos h1α hμ_r_pos; linarith
  have hcH : 0 < cH := mul_pos (div_pos h1α h2H_pos) (hp.θh_rpow_pos α)
  have hcR : 0 < cR := mul_pos (div_pos h1α h2R_pos) (hp.θr_rpow_pos α)
  have hcH_def : 2 * cH = ((1 - α) / ((1 - α) * (p.μh ^ α + p.δh ^ α) + B)) * p.θh ^ α := by
    dsimp only [cH, μ_h]
    have hD : 0 < (1 - α) * (p.μh ^ α + p.δh ^ α) + B := by linarith
    field_simp [h2H_pos.ne', hD.ne']
  have hcR_def : 2 * cR = ((1 - α) / ((1 - α) * (p.μr ^ α + p.δr ^ α) + B)) * p.θr ^ α := by
    dsimp only [cR, μ_r]
    have hD : 0 < (1 - α) * (p.μr ^ α + p.δr ^ α) + B := by linarith
    field_simp [h2R_pos.ne', hD.ne']
  let R_safe : Set (EuclideanSpace ℝ (Fin 8)) :=
    {y | y ∈ nonnegRegion ∧ cH ≤ totalHuman y ∧ cR ≤ totalRodent y}
  have hR_closed : IsClosed R_safe := by
    have heqR : R_safe = nonnegRegion ∩
        ((totalHumanCLM ⁻¹' Ici cH) ∩ (totalRodentCLM ⁻¹' Ici cR)) := by
      ext y
      simp only [R_safe, mem_inter_iff, mem_preimage, mem_Ici, totalHumanCLM_apply,
        totalRodentCLM_apply]
      exact Iff.rfl
    rw [heqR]
    exact isClosed_nonnegRegion.inter
      ((isClosed_Ici.preimage totalHumanCLM.continuous).inter
        (isClosed_Ici.preimage totalRodentCLM.continuous))
  have hx0_Nh : 2 * cH ≤ totalHuman (x 0) := by
    have heq0 := congrArg totalHuman (heq 0 ⟨le_rfl, hT_nonneg⟩)
    rw [MeasureTheory.abIntegral_same, totalHuman_add, totalHuman_smul, totalHuman_controlledDrift]
      at heq0
    have hh0 := mem_humanNonnegRegion_iff.mp hinit'.1
    have hsum_le : ih (x 0) + qh (x 0) ≤ totalHuman (x 0) := by
      rw [totalHuman_apply]; linarith [hh0.1, hh0.2.1, hh0.2.2.2.2]
    have hθh0 : 0 ≤ totalHuman x₀ := totalHuman_nonneg_of_mem_humanNonnegRegion hx₀'.1
    have hδh : 0 ≤ p.δh ^ α := (hp.δh_rpow_pos α).le
    have hfac : 0 < 1 + ((1 - α) / B) * μ_h :=
      add_pos zero_lt_one (mul_pos (div_pos h1α hB) hμ_h_pos)
    have hineq : ((1 - α) / B) * p.θh ^ α ≤ (1 + ((1 - α) / B) * μ_h) * totalHuman (x 0) := by
      dsimp only [μ_h]
      nlinarith [mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (div_nonneg h1α.le hB.le) hδh)]
    have hdiv := (div_le_iff₀' hfac).mpr hineq
    refine (le_of_eq ?_).trans hdiv
    dsimp only [cH]; field_simp [hB.ne', h2H_pos.ne', hfac.ne']; ring
  have hx0_Nr : 2 * cR ≤ totalRodent (x 0) := by
    have heq0 := congrArg totalRodent (heq 0 ⟨le_rfl, hT_nonneg⟩)
    rw [MeasureTheory.abIntegral_same, totalRodent_add, totalRodent_smul,
      totalRodent_controlledDrift] at heq0
    have hr0 := mem_rodentNonnegRegion_iff.mp hinit'.2
    have hir_le : ir (x 0) ≤ totalRodent (x 0) := by
      rw [totalRodent_apply]; linarith [hr0.1, hr0.2.1]
    have hθr0 : 0 ≤ totalRodent x₀ := totalRodent_nonneg_of_mem_rodentNonnegRegion hx₀'.2
    have hδr : 0 ≤ p.δr ^ α := (hp.δr_rpow_pos α).le
    have hfac : 0 < 1 + ((1 - α) / B) * μ_r :=
      add_pos zero_lt_one (mul_pos (div_pos h1α hB) hμ_r_pos)
    have hineq : ((1 - α) / B) * p.θr ^ α ≤ (1 + ((1 - α) / B) * μ_r) * totalRodent (x 0) := by
      dsimp only [μ_r]
      nlinarith [mul_le_mul_of_nonneg_left hir_le (mul_nonneg (div_nonneg h1α.le hB.le) hδr)]
    have hdiv := (div_le_iff₀' hfac).mpr hineq
    refine (le_of_eq ?_).trans hdiv
    dsimp only [cR]; field_simp [hB.ne', h2R_pos.ne', hfac.ne']; ring
  have hsafe_all : ∀ s ∈ Icc 0 T, x s ∈ R_safe := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨t₁, ht₁, hxt₁⟩
    let S_exit : Set ℝ := Icc 0 T ∩ x ⁻¹' R_safeᶜ
    have hS_ne : S_exit.Nonempty := ⟨t₁, ht₁, hxt₁⟩
    have hS_bdd : BddBelow S_exit := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tStar : ℝ := sInf S_exit
    have htStar_Icc : tStar ∈ Icc 0 T :=
      ⟨le_csInf hS_ne fun s hs ↦ hs.1.1, (csInf_le hS_bdd ⟨ht₁, hxt₁⟩).trans ht₁.2⟩
    have hbefore_safe : ∀ s ∈ Ico 0 tStar, x s ∈ R_safe := fun s hs ↦ by
      by_contra hs_not
      exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htStar_Icc.2⟩, hs_not⟩)
    have hxtStar_safe : x tStar ∈ R_safe := by
      rcases eq_or_lt_of_le htStar_Icc.1 with h0 | htStar_pos
      · rw [← h0]; exact ⟨hinit, by linarith, by linarith⟩
      · have hcl : tStar ∈ closure (Ico 0 tStar) := by
          rw [closure_Ico htStar_pos.ne]; exact ⟨htStar_pos.le, le_rfl⟩
        have hne : (𝓝[Ico 0 tStar] tStar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have htend : Tendsto x (𝓝[Ico 0 tStar] tStar) (𝓝 (x tStar)) :=
          (hx_cont tStar htStar_Icc).mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right htStar_Icc.2))
        exact hR_closed.mem_of_tendsto htend (eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.of_forall hbefore_safe))
    have hIcc_safe : ∀ s ∈ Icc 0 tStar, x s ∈ R_safe := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hxtStar_safe
      · exact hbefore_safe s ⟨hs.1, hlt⟩
    obtain ⟨hNh_tStar, hNr_tStar, hsh_tStar, hsr_tStar⟩ :=
      abVolterra_safe_pos_bounds hp hα0 hα1 hB hu_cont hx_cont hx₀ hcH hcR hcH_def hcR_def heq
        htStar_Icc hIcc_safe
    have htStar_lt_T : tStar < T := by
      refine lt_of_le_of_ne htStar_Icc.2 fun hEq ↦ ?_
      rw [hEq] at hIcc_safe; exact hxt₁ (hIcc_safe t₁ ht₁)
    let c : ℝ := (1 - α) / B; let k20 : ℝ := p.μh ^ α + p.δh ^ α + p.γ ^ α
    let qH : ℝ := c ^ 2 * p.α1 ^ α * p.β2 ^ α / ((1 + c * k1 p α) * (1 + c * k20))
    let qR : ℝ := c ^ 2 * p.α3 ^ α * p.β3 ^ α / ((1 + c * k4 p α) * (1 + c * k5 p α))
    have hc_pos : 0 < c := div_pos h1α hB
    have hk1 := k1_pos hp α; have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
    have hk20 : 0 < k20 :=
      add_pos (add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)) (hp.γ_rpow_pos α)
    have h11 : 0 < 1 + c * k1 p α := by positivity
    have h12 : 0 < 1 + c * k20 := by positivity
    have h14 : 0 < 1 + c * k4 p α := by positivity
    have h15 : 0 < 1 + c * k5 p α := by positivity
    have hqH_lt : qH < 1 := (div_lt_one (mul_pos h11 h12)).mpr hloop_h
    have hqR_lt : qR < 1 := (div_lt_one (mul_pos h14 h15)).mpr hloop_r
    have hqH0 : 0 ≤ qH := by
      dsimp only [qH]; have := (hp.α1_rpow_pos α).le; have := (hp.β2_rpow_pos α).le; positivity
    have hqR0 : 0 ≤ qR := by
      dsimp only [qR]; have := (hp.α3_rpow_pos α).le; have := (hp.β3_rpow_pos α).le; positivity
    let eps : ℝ := min ((1 - qH) / (2 * (qH + 1))) ((1 - qR) / (2 * (qR + 1)))
    have heps_pos : 0 < eps :=
      lt_min (div_pos (sub_pos.mpr hqH_lt) (by linarith))
        (div_pos (sub_pos.mpr hqR_lt) (by linarith))
    have hqH_eps : qH * (1 + eps) < 1 := by
      have he1 : eps ≤ (1 - qH) / (2 * (qH + 1)) := min_le_left _ _
      have hq : qH / (2 * (qH + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
      have he2 : qH * eps ≤ (1 - qH) / 2 := calc
        qH * eps ≤ qH * ((1 - qH) / (2 * (qH + 1))) := mul_le_mul_of_nonneg_left he1 hqH0
        _ = (qH / (2 * (qH + 1))) * (1 - qH) := by ring
        _ ≤ (1 / 2) * (1 - qH) := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hqH_lt.le)
        _ = (1 - qH) / 2 := by ring
      linarith
    have hqR_eps : qR * (1 + eps) < 1 := by
      have he1 : eps ≤ (1 - qR) / (2 * (qR + 1)) := min_le_right _ _
      have hq : qR / (2 * (qR + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
      have he2 : qR * eps ≤ (1 - qR) / 2 := calc
        qR * eps ≤ qR * ((1 - qR) / (2 * (qR + 1))) := mul_le_mul_of_nonneg_left he1 hqR0
        _ = (qR / (2 * (qR + 1))) * (1 - qR) := by ring
        _ ≤ (1 / 2) * (1 - qR) := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hqR_lt.le)
        _ = (1 - qR) / 2 := by ring
      linarith
    have hsh_div_tStar : sh (x tStar) / totalHuman (x tStar) ≤ 1 := by
      refine (div_le_one (hcH.trans_le (by linarith))).mpr ?_
      have hnn := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp hxtStar_safe.1).1
      rw [totalHuman_apply]; linarith [hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2]
    have hsr_div_tStar : sr (x tStar) / totalRodent (x tStar) ≤ 1 := by
      refine (div_le_one (hcR.trans_le (by linarith))).mpr ?_
      have hnn := mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp hxtStar_safe.1).2
      rw [totalRodent_apply]; linarith [hnn.2.1, hnn.2.2]
    have hNh_cw := (continuousOn_totalHuman_comp hx_cont) tStar htStar_Icc
    have hNr_cw := (continuousOn_totalRodent_comp hx_cont) tStar htStar_Icc
    have hsh_cw := (continuousOn_sh_comp hx_cont) tStar htStar_Icc
    have hsr_cw := (continuousOn_sr_comp hx_cont) tStar htStar_Icc
    rcases Metric.continuousWithinAt_iff.mp hNh_cw cH hcH with ⟨δH, hδH, hδH_bd⟩
    rcases Metric.continuousWithinAt_iff.mp hNr_cw cR hcR with ⟨δR, hδR, hδR_bd⟩
    rcases Metric.continuousWithinAt_iff.mp hsh_cw (sh (x tStar) / 2) (half_pos hsh_tStar) with
      ⟨δsh, hδsh, hδsh_bd⟩
    rcases Metric.continuousWithinAt_iff.mp hsr_cw (sr (x tStar) / 2) (half_pos hsr_tStar) with
      ⟨δsr, hδsr, hδsr_bd⟩
    rcases Metric.continuousWithinAt_iff.mp (hsh_cw.div hNh_cw (by linarith)) eps heps_pos with
      ⟨δqH, hδqH, hδqH_bd⟩
    rcases Metric.continuousWithinAt_iff.mp (hsr_cw.div hNr_cw (by linarith)) eps heps_pos with
      ⟨δqR, hδqR, hδqR_bd⟩
    let Mδ := min (T - tStar) (min (min δH δR) (min (min δsh δsr) (min δqH δqR)))
    let δ₁ := Mδ / 2
    have hMδ_pos : 0 < Mδ := lt_min (sub_pos.mpr htStar_lt_T)
      (lt_min (lt_min hδH hδR) (lt_min (lt_min hδsh hδsr) (lt_min hδqH hδqR)))
    have hδ₁_pos : 0 < δ₁ := half_pos hMδ_pos
    have hδ₁_lt_T : tStar + δ₁ ≤ T := by
      have : δ₁ ≤ (T - tStar) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_lt_two.le
      linarith
    have h_nbhd : ∀ t ∈ Icc tStar (tStar + δ₁),
        cH ≤ totalHuman (x t) ∧ cR ≤ totalRodent (x t) ∧ 0 < sh (x t) ∧ 0 < sr (x t) ∧
          sh (x t) / totalHuman (x t) ≤ 1 + eps ∧ sr (x t) / totalRodent (x t) ≤ 1 + eps :=
      fun t ht ↦ by
      have ht_Icc : t ∈ Icc 0 T := ⟨htStar_Icc.1.trans ht.1, ht.2.trans hδ₁_lt_T⟩
      have hdt : dist t tStar < Mδ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hMδ_half : δ₁ < Mδ := half_lt_self hMδ_pos
        linarith [ht.2]
      have hd_H : dist t tStar < δH := lt_of_lt_of_le hdt ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _)))
      have hd_R : dist t tStar < δR := lt_of_lt_of_le hdt ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      have hd_sh : dist t tStar < δsh := lt_of_lt_of_le hdt ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      have hd_sr : dist t tStar < δsr := lt_of_lt_of_le hdt ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      have hd_qH : dist t tStar < δqH := lt_of_lt_of_le hdt ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hd_qR : dist t tStar < δqR := lt_of_lt_of_le hdt ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have hNh_bd := (abs_sub_le_iff.mp (Real.dist_eq _ _ ▸ (hδH_bd ht_Icc hd_H).le)).2
      have hNr_bd := (abs_sub_le_iff.mp (Real.dist_eq _ _ ▸ (hδR_bd ht_Icc hd_R).le)).2
      have hsh_bd := (abs_sub_le_iff.mp (Real.dist_eq _ _ ▸ (hδsh_bd ht_Icc hd_sh).le)).2
      have hsr_bd := (abs_sub_le_iff.mp (Real.dist_eq _ _ ▸ (hδsr_bd ht_Icc hd_sr).le)).2
      have hqH_bd : sh (x t) / totalHuman (x t) - sh (x tStar) / totalHuman (x tStar) ≤ eps :=
        (abs_sub_le_iff.mp (Real.dist_eq _ _ ▸ (hδqH_bd ht_Icc hd_qH).le)).1
      have hqR_bd : sr (x t) / totalRodent (x t) - sr (x tStar) / totalRodent (x tStar) ≤ eps :=
        (abs_sub_le_iff.mp (Real.dist_eq _ _ ▸ (hδqR_bd ht_Icc hd_qR).le)).1
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨δ, hδ_pos, hδ_le_δ₁, hrod_contr, hhum_contr⟩ :=
      abVolterra_exists_contraction_step hp hα0 hα1 hB hδ₁_pos heps_pos.le hqR_eps hqH_eps
        rfl rfl
    let T₁ := tStar + δ
    have hT₁_le_T : T₁ ≤ T := by linarith [hδ_le_δ₁, hδ₁_lt_T]
    have htStar_T₁ : tStar ∈ Icc 0 T₁ := ⟨htStar_Icc.1, by linarith [hδ_pos]⟩
    have hIcc_d : ∀ s ∈ Icc tStar T₁, s ∈ Icc tStar (tStar + δ₁) :=
      fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith [hδ_le_δ₁])⟩
    have hNh_ne : ∀ s ∈ Icc 0 T₁, totalHuman (x s) ≠ 0 := fun s hs ↦ by
      rcases le_or_gt s tStar with h | h
      · exact (hcH.trans_le (hIcc_safe s ⟨hs.1, h⟩).2.1).ne'
      · exact (hcH.trans_le (h_nbhd s (hIcc_d s ⟨h.le, hs.2⟩)).1).ne'
    have hNr_ne : ∀ s ∈ Icc 0 T₁, totalRodent (x s) ≠ 0 := fun s hs ↦ by
      rcases le_or_gt s tStar with h | h
      · exact (hcR.trans_le (hIcc_safe s ⟨hs.1, h⟩).2.2).ne'
      · exact (hcR.trans_le (h_nbhd s (hIcc_d s ⟨h.le, hs.2⟩)).2.1).ne'
    have hx_sub := hx_cont.mono (Icc_subset_Icc_right hT₁_le_T)
    have hg_T₁ := continuousOn_controlledDrift_comp (p := p) (α := α)
      (hu_cont.mono (Icc_subset_Icc_right hT₁_le_T)) hx_sub hNh_ne hNr_ne
    have heq_T₁ : ∀ s ∈ Icc 0 T₁, x s = x₀ +
        MeasureTheory.abIntegral α B 0 (fun y ↦ controlledDrift p α (u y) (x y)) s :=
      fun s hs ↦ heq s ⟨hs.1, hs.2.trans hT₁_le_T⟩
    have hrod_nn := abVolterra_extend_rodent_nonneg hp hα0 hα1 hB htStar_T₁ hδ_pos.le
      (by dsimp only [T₁]; ring) heps_pos.le hx_sub hg_T₁ heq_T₁
      (mem_rodentNonnegRegion_iff.mp hx₀'.2).2.1 (mem_rodentNonnegRegion_iff.mp hx₀'.2).2.2
      (fun s hs ↦ ⟨(hIcc_safe s hs).1, lt_of_lt_of_le hcR (hIcc_safe s hs).2.2⟩)
      (fun s hs ↦ let h := h_nbhd s (hIcc_d s hs)
        ⟨h.2.2.2.1.le, lt_of_lt_of_le hcR h.2.1, h.2.2.2.2.2⟩) hrod_contr
    have hhum_nn := abVolterra_extend_human_nonneg hp hα0 hα1 hB hT₁_le_T htStar_T₁ hδ_pos.le
      (by dsimp only [T₁]; ring) heps_pos.le hu hu_cont hx_sub hg_T₁ heq_T₁ hx₀'.1
      (fun s hs ↦ (hrod_nn s hs).2)
      (fun s hs ↦ ⟨(hIcc_safe s hs).1, lt_of_lt_of_le hcH (hIcc_safe s hs).2.1⟩)
      (fun s hs ↦ let h := h_nbhd s (hIcc_d s hs)
        ⟨h.2.2.1.le, lt_of_lt_of_le hcH h.1, h.2.2.2.2.1⟩) hhum_contr
    have hT₁_safe : ∀ s ∈ Icc 0 T₁, x s ∈ R_safe := fun s hs ↦ by
      rcases le_or_gt s tStar with hst | hst
      · exact hIcc_safe s ⟨hs.1, hst⟩
      · have hnb := h_nbhd s (hIcc_d s ⟨hst.le, hs.2⟩)
        have hh := hhum_nn s hs; have hr := hrod_nn s hs
        refine ⟨mem_nonnegRegion_iff.mpr ⟨mem_humanNonnegRegion_iff.mpr
            ⟨hnb.2.2.1.le, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩,
          mem_rodentNonnegRegion_iff.mpr ⟨hnb.2.2.2.1.le, hr.1, hr.2⟩⟩, hnb.1, hnb.2.1⟩
    obtain ⟨t₂, ht₂_mem, ht₂_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith [hδ_pos] : tStar < T₁)
    exact ht₂_mem.2 (hT₁_safe t₂ ⟨ht₂_mem.1.1, ht₂_lt.le⟩)
  have hsafe := hsafe_all t ht
  obtain ⟨hNh, hNr, hsh, hsr⟩ :=
    abVolterra_safe_pos_bounds hp hα0 hα1 hB hu_cont hx_cont hx₀ hcH hcR hcH_def hcR_def heq ht
      fun s hs ↦ hsafe_all s ⟨hs.1, hs.2.trans ht.2⟩
  exact ⟨hsafe.1, hsh, hsr, lt_of_lt_of_le (by linarith) hNh, lt_of_lt_of_le (by linarith) hNr⟩

/-- Sufficient reproduction-number condition for `nonnegRegion_invariant_of_abVolterraSolution`:
whenever $R_0(p, \alpha, 0) \le 1$ and $R_{0,r}(p, \alpha) \le 1$, both algebraic loop-gain
contraction inequalities hold automatically for all $\alpha \in (0, 1)$ and $B > 0$. -/
theorem nonnegRegion_invariant_of_abVolterraSolution_of_R0_le_one {p : MonkeypoxRates}
    {α B T : ℝ} {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx₀ : x₀ ∈ nonnegRegion) (hinit : x 0 ∈ nonnegRegion)
    (hR0 : p.α1 ^ α * p.β2 ^ α ≤ k1 p α * (p.μh ^ α + p.δh ^ α + p.γ ^ α))
    (hR0r : p.α3 ^ α * p.β3 ^ α ≤ k4 p α * k5 p α)
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      x t ∈ nonnegRegion ∧ 0 < sh (x t) ∧ 0 < sr (x t) ∧
        0 < totalHuman (x t) ∧ 0 < totalRodent (x t) := by
  have hc : 0 < (1 - α) / B := div_pos (sub_pos.mpr hα1) hB
  have hk1 := k1_pos hp α
  have hk20 : 0 < p.μh ^ α + p.δh ^ α + p.γ ^ α :=
    add_pos (add_pos (hp.μh_rpow_pos α) (hp.δh_rpow_pos α)) (hp.γ_rpow_pos α)
  have hk4 := k4_pos hp α; have hk5 := k5_pos hp α
  have hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)) := by
    nlinarith [mul_le_mul_of_nonneg_left hR0 (sq_nonneg ((1 - α) / B)),
      mul_pos hc (add_pos hk1 hk20)]
  have hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α) := by
    nlinarith [mul_le_mul_of_nonneg_left hR0r (sq_nonneg ((1 - α) / B)),
      mul_pos hc (add_pos hk4 hk5)]
  exact nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont hx₀ hinit
    hloop_h hloop_r hsol

/-- Forward invariance of `positiveInteriorRegion` for continuous `IsControlledABVolterraSolution`
trajectories starting in `positiveInteriorRegion` on the nonnegative initial branch
`x 0 ∈ nonnegRegion` under the contractive loop-gain condition. -/
theorem positiveInteriorRegion_invariant_of_abVolterraSolution {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hx₀ : x₀ ∈ positiveInteriorRegion) (hinit : x 0 ∈ nonnegRegion)
    (hloop_h : ((1 - α) / B) ^ 2 * p.α1 ^ α * p.β2 ^ α <
      (1 + ((1 - α) / B) * k1 p α) *
        (1 + ((1 - α) / B) * (p.μh ^ α + p.δh ^ α + p.γ ^ α)))
    (hloop_r : ((1 - α) / B) ^ 2 * p.α3 ^ α * p.β3 ^ α <
      (1 + ((1 - α) / B) * k4 p α) * (1 + ((1 - α) / B) * k5 p α))
    (hsol : IsControlledABVolterraSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveInteriorRegion := by
  have hx₀' := mem_positiveInteriorRegion_iff.mp hx₀
  have hnn := nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB hu hu_cont
    (positiveInteriorRegion_subset_nonnegRegion hx₀) hinit hloop_h hloop_r hsol
  intro t ht
  have hx_cont : ContinuousOn x (Icc 0 T) := (isControlledABVolterraSolution_iff.mp hsol).1
  have heq : ∀ s ∈ Icc 0 T, x s = x₀ +
      MeasureTheory.abIntegral α B 0 (fun y ↦ controlledDrift p α (u y) (x y)) s :=
    (isControlledABVolterraSolution_iff.mp hsol).2
  have hNh_ne : ∀ s ∈ Icc 0 T, totalHuman (x s) ≠ 0 := fun s hs ↦ (hnn s hs).2.2.2.1.ne'
  have hNr_ne : ∀ s ∈ Icc 0 T, totalRodent (x s) ≠ 0 := fun s hs ↦ (hnn s hs).2.2.2.2.ne'
  have hg_cont : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T) :=
    continuousOn_controlledDrift_comp hu_cont hx_cont hNh_ne hNr_ne
  have heh_pos : 0 < eh (x t) := by
    let f : ℝ → ℝ := fun s ↦
      (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) * sh (x s) / totalHuman (x s)
    refine (abVolterra_lower_of_forcing_ge (f := f) hα0 hα1 hB (k1_pos hp α) le_rfl
      (continuousOn_eh_comp hx_cont) ?_ ?_ hx₀'.2.1.le ?_ ht).2 hx₀'.2.1
    · exact (((continuousOn_const.mul (continuousOn_ir_comp hx_cont)).add
        (continuousOn_const.mul (continuousOn_ih_comp hx_cont))).mul
        (continuousOn_sh_comp hx_cont)).div (continuousOn_totalHuman_comp hx_cont) hNh_ne
    · intro s hs; have hp_eq := proj_abVolterra_eq hα0 ehCLM heq hg_cont s hs
      simp only [ehCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f]; rw [eh_controlledDrift, k1_apply]) fun y _ ↦ ?_
      dsimp only [f]; rw [eh_controlledDrift, k1_apply]
    · intro s hs; have hxs := mem_nonnegRegion_iff.mp (hnn s hs).1
      have hh := mem_humanNonnegRegion_iff.mp hxs.1
      have hr := mem_rodentNonnegRegion_iff.mp hxs.2
      exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (hp.β1_rpow_pos α).le hr.2.2)
        (mul_nonneg (hp.β2_rpow_pos α).le hh.2.2.1)) hh.1) (hnn s hs).2.2.2.1.le
  have hih_pos : 0 < ih (x t) := by
    let k20 := p.μh ^ α + p.δh ^ α + p.γ ^ α
    let M := k20 + 2
    let f : ℝ → ℝ := fun s ↦ p.α1 ^ α * eh (x s) + (2 - u s 1 - u s 2) * ih (x s)
    have hM_pos : 0 < M := by
      have := hp.μh_rpow_pos α; have := hp.δh_rpow_pos α; have := hp.γ_rpow_pos α
      dsimp only [M, k20]; linarith
    refine (abVolterra_lower_of_forcing_ge (f := f) hα0 hα1 hB hM_pos le_rfl
      (continuousOn_ih_comp hx_cont) ?_ ?_ hx₀'.2.2.1.le ?_ ht).2 hx₀'.2.2.1
    · exact (continuousOn_const.mul (continuousOn_eh_comp hx_cont)).add
        (((continuousOn_const.sub ((continuous_apply 1).comp_continuousOn hu_cont)).sub
          ((continuous_apply 2).comp_continuousOn hu_cont)).mul (continuousOn_ih_comp hx_cont))
    · intro s hs; have hp_eq := proj_abVolterra_eq hα0 ihCLM heq hg_cont s hs
      simp only [ihCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f, M, k20]; rw [ih_controlledDrift]; ring) fun y _ ↦ ?_
      dsimp only [f, M, k20]; rw [ih_controlledDrift]; ring
    · intro s hs; have hh := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hnn s hs).1).1
      have hu1 := (mem_admissibleControls_iff.mp hu s hs 1).2
      have hu2 := (mem_admissibleControls_iff.mp hu s hs 2).2
      dsimp only [f]; nlinarith [mul_nonneg (hp.α1_rpow_pos α).le hh.2.1, hh.2.2.1]
  have hqh_pos : 0 < qh (x t) := by
    let f : ℝ → ℝ := fun s ↦ p.α2 ^ α * eh (x s) + u s 2 * ih (x s)
    refine (abVolterra_lower_of_forcing_ge (f := f) hα0 hα1 hB (k3_pos hp α) le_rfl
      (continuousOn_qh_comp hx_cont) ?_ ?_ hx₀'.2.2.2.1.le ?_ ht).2 hx₀'.2.2.2.1
    · exact (continuousOn_const.mul (continuousOn_eh_comp hx_cont)).add
        (((continuous_apply 2).comp_continuousOn hu_cont).mul (continuousOn_ih_comp hx_cont))
    · intro s hs; have hp_eq := proj_abVolterra_eq hα0 qhCLM heq hg_cont s hs
      simp only [qhCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f]; rw [qh_controlledDrift, k3_apply]; ring) fun y _ ↦ ?_
      dsimp only [f]; rw [qh_controlledDrift, k3_apply]; ring
    · intro s hs; have hh := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hnn s hs).1).1
      exact add_nonneg (mul_nonneg (hp.α2_rpow_pos α).le hh.2.1)
        (mul_nonneg (mem_admissibleControls_iff.mp hu s hs 2).1 hh.2.2.1)
  have hrh_pos : 0 < rh (x t) := by
    let f : ℝ → ℝ := fun s ↦
      p.γ ^ α * ih (x s) + p.τ ^ α * qh (x s) + u s 0 * sh (x s) + u s 1 * ih (x s)
    refine (abVolterra_lower_of_forcing_ge (f := f) hα0 hα1 hB (hp.μh_rpow_pos α) le_rfl
      (continuousOn_rh_comp hx_cont) ?_ ?_ hx₀'.2.2.2.2.1.le ?_ ht).2 hx₀'.2.2.2.2.1
    · exact (((continuousOn_const.mul (continuousOn_ih_comp hx_cont)).add
        (continuousOn_const.mul (continuousOn_qh_comp hx_cont))).add
        (((continuous_apply 0).comp_continuousOn hu_cont).mul
          (continuousOn_sh_comp hx_cont))).add
        (((continuous_apply 1).comp_continuousOn hu_cont).mul (continuousOn_ih_comp hx_cont))
    · intro s hs; have hp_eq := proj_abVolterra_eq hα0 rhCLM heq hg_cont s hs
      simp only [rhCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f]; rw [rh_controlledDrift]; ring) fun y _ ↦ ?_
      dsimp only [f]; rw [rh_controlledDrift]; ring
    · intro s hs; have hh := mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hnn s hs).1).1
      have hu0 := (mem_admissibleControls_iff.mp hu s hs 0).1
      have hu1 := (mem_admissibleControls_iff.mp hu s hs 1).1
      have := (hp.γ_rpow_pos α).le; have := (hp.τ_rpow_pos α).le
      have := hh.1; have := hh.2.2.1; have := hh.2.2.2.1
      dsimp only [f]; positivity
  have her_pos : 0 < er (x t) := by
    let f : ℝ → ℝ := fun s ↦ p.β3 ^ α * sr (x s) * ir (x s) / totalRodent (x s)
    refine (abVolterra_lower_of_forcing_ge (f := f) hα0 hα1 hB (k4_pos hp α) le_rfl
      (continuousOn_er_comp hx_cont) ?_ ?_ hx₀'.2.2.2.2.2.2.1.le ?_ ht).2 hx₀'.2.2.2.2.2.2.1
    · exact ((continuousOn_const.mul (continuousOn_sr_comp hx_cont)).mul
        (continuousOn_ir_comp hx_cont)).div (continuousOn_totalRodent_comp hx_cont) hNr_ne
    · intro s hs; have hp_eq := proj_abVolterra_eq hα0 erCLM heq hg_cont s hs
      simp only [erCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f]; rw [er_controlledDrift, k4_apply]) fun y _ ↦ ?_
      dsimp only [f]; rw [er_controlledDrift, k4_apply]
    · intro s hs; have hr := mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hnn s hs).1).2
      exact div_nonneg (mul_nonneg (mul_nonneg (hp.β3_rpow_pos α).le hr.1) hr.2.2)
        (hnn s hs).2.2.2.2.le
  have hir_pos : 0 < ir (x t) := by
    let f : ℝ → ℝ := fun s ↦ p.α3 ^ α * er (x s)
    refine (abVolterra_lower_of_forcing_ge (f := f) hα0 hα1 hB (k5_pos hp α) le_rfl
      (continuousOn_ir_comp hx_cont) ?_ ?_ hx₀'.2.2.2.2.2.2.2.le ?_ ht).2 hx₀'.2.2.2.2.2.2.2
    · exact continuousOn_const.mul (continuousOn_er_comp hx_cont)
    · intro s hs; have hp_eq := proj_abVolterra_eq hα0 irCLM heq hg_cont s hs
      simp only [irCLM_apply] at hp_eq; rw [hp_eq]; congr 1
      refine MeasureTheory.abIntegral_congr
        (by dsimp only [f]; rw [ir_controlledDrift, k5_apply]) fun y _ ↦ ?_
      dsimp only [f]; rw [ir_controlledDrift, k5_apply]
    · intro s hs; exact mul_nonneg (hp.α3_rpow_pos α).le
        (mem_rodentNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp (hnn s hs).1).2).2.1
  exact mem_positiveInteriorRegion_iff.mpr
    ⟨(hnn t ht).2.1, heh_pos, hih_pos, hqh_pos, hrh_pos, (hnn t ht).2.2.1, her_pos, hir_pos⟩

/-- The benchmark initial state `section7InitialPoint` satisfies the hypotheses of
`nonnegRegion_invariant_of_abVolterraSolution` on `section7Rates` with $\alpha = 9 / 10$,
$B = 1$, and zero control $u = 0$. -/
theorem section7_volterra_nonneg_invariant {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hinit : x 0 ∈ nonnegRegion)
    (hsol : IsControlledABVolterraSolution section7Rates (9 / 10) 1 T 0 section7InitialPoint x) :
    ∀ t ∈ Icc 0 T,
      x t ∈ nonnegRegion ∧ 0 < sh (x t) ∧ 0 < sr (x t) ∧
        0 < totalHuman (x t) ∧ 0 < totalRodent (x t) := by
  have hp := section7Rates_isPositive
  have hα0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hα1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hB : (0 : ℝ) < 1 := one_pos
  have hu : (0 : ℝ → Fin 3 → ℝ) ∈ admissibleControls T := zero_mem_admissibleControls T
  have hα1_le : section7Rates.α1 ^ (9 / 10 : ℝ) ≤ 1 :=
    Real.rpow_le_one hp.α1_pos.le (by rw [section7Rates_α1]; norm_num) hα0.le
  have hβ2_le : section7Rates.β2 ^ (9 / 10 : ℝ) ≤ 9 :=
    (Real.rpow_le_rpow_of_exponent_le (by rw [section7Rates_β2]; norm_num) hα1.le).trans
      (by rw [section7Rates_β2, Real.rpow_one])
  have hα3_le : section7Rates.α3 ^ (9 / 10 : ℝ) ≤ 1 :=
    Real.rpow_le_one hp.α3_pos.le (by rw [section7Rates_α3]; norm_num) hα0.le
  have hβ3_le : section7Rates.β3 ^ (9 / 10 : ℝ) ≤ 6 :=
    (Real.rpow_le_rpow_of_exponent_le (by rw [section7Rates_β3]; norm_num) hα1.le).trans
      (by rw [section7Rates_β3, Real.rpow_one])
  have hk1_nn : 0 ≤ k1 section7Rates (9 / 10) := (k1_pos hp _).le
  have hk20_nn : 0 ≤ section7Rates.μh ^ (9 / 10 : ℝ) + section7Rates.δh ^ (9 / 10 : ℝ) +
      section7Rates.γ ^ (9 / 10 : ℝ) :=
    add_nonneg (add_nonneg (hp.μh_rpow_pos _).le (hp.δh_rpow_pos _).le) (hp.γ_rpow_pos _).le
  have hk4_nn : 0 ≤ k4 section7Rates (9 / 10) := (k4_pos hp _).le
  have hk5_nn : 0 ≤ k5 section7Rates (9 / 10) := (k5_pos hp _).le
  have hloop_h : ((1 - (9 / 10 : ℝ)) / 1) ^ 2 * section7Rates.α1 ^ (9 / 10 : ℝ) *
        section7Rates.β2 ^ (9 / 10 : ℝ) <
      (1 + ((1 - (9 / 10 : ℝ)) / 1) * k1 section7Rates (9 / 10)) *
        (1 + ((1 - (9 / 10 : ℝ)) / 1) * (section7Rates.μh ^ (9 / 10 : ℝ) +
          section7Rates.δh ^ (9 / 10 : ℝ) + section7Rates.γ ^ (9 / 10 : ℝ))) := by
    have hprod : section7Rates.α1 ^ (9 / 10 : ℝ) * section7Rates.β2 ^ (9 / 10 : ℝ) ≤ 9 := by
      nlinarith [hp.α1_rpow_pos (9 / 10 : ℝ), hp.β2_rpow_pos (9 / 10 : ℝ)]
    have hrhs : (1 : ℝ) ≤ (1 + ((1 - (9 / 10 : ℝ)) / 1) * k1 section7Rates (9 / 10)) *
        (1 + ((1 - (9 / 10 : ℝ)) / 1) * (section7Rates.μh ^ (9 / 10 : ℝ) +
          section7Rates.δh ^ (9 / 10 : ℝ) + section7Rates.γ ^ (9 / 10 : ℝ))) := by
      nlinarith
    linarith
  have hloop_r : ((1 - (9 / 10 : ℝ)) / 1) ^ 2 * section7Rates.α3 ^ (9 / 10 : ℝ) *
        section7Rates.β3 ^ (9 / 10 : ℝ) <
      (1 + ((1 - (9 / 10 : ℝ)) / 1) * k4 section7Rates (9 / 10)) *
        (1 + ((1 - (9 / 10 : ℝ)) / 1) * k5 section7Rates (9 / 10)) := by
    have hprod : section7Rates.α3 ^ (9 / 10 : ℝ) * section7Rates.β3 ^ (9 / 10 : ℝ) ≤ 6 := by
      nlinarith [hp.α3_rpow_pos (9 / 10 : ℝ), hp.β3_rpow_pos (9 / 10 : ℝ)]
    have hrhs : (1 : ℝ) ≤ (1 + ((1 - (9 / 10 : ℝ)) / 1) * k4 section7Rates (9 / 10)) *
        (1 + ((1 - (9 / 10 : ℝ)) / 1) * k5 section7Rates (9 / 10)) := by
      nlinarith
    linarith
  exact nonnegRegion_invariant_of_abVolterraSolution hp hα0 hα1 hB hu continuousOn_const
    section7InitialPoint_mem_nonnegRegion hinit hloop_h hloop_r hsol

end Papers.arxiv_2602_13208
