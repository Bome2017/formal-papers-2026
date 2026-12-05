module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauExcitationFrequency

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Two-Cell Stuart-Landau Excitation-Frequency Paths and Bifurcation Diagrams

Continuation of `Papers.arxiv_2602_12434.StuartLandauExcitationFrequency` formalizing
Section 4.2.2 of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, and Samir Sahoo,
*Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`, 2026-02-12)
under standard Lean axioms.

## Main declarations

* **Parameter paths (`(σ̃, μ̃)`)**: `stuartLandauExcitPathSigma`, `stuartLandauExcitPathMu`,
  `stuartLandauExcitPath_lam_scaling_and_sigma_line`,
  `tendsto_stuartLandauExcitPath_mu_atTop`,
  `tendsto_stuartLandauExcitPath_mu_nhdsGT_zero_of_pos`,
  `tendsto_stuartLandauExcitPath_mu_nhdsGT_neg_of_neg`,
  `tendsto_stuartLandauExcitPath_eps_limits`.
* **Zero-`z₁` invariant subspace and Hopf bifurcations (`HB₁`, `HB₂`)**:
  `stuartLandauCellPlanarField`, `stuartLandauCellJacobian`,
  `stuartLandauExcitFreqFullField_zero_fst`, `stuartLandauExcitFreqFullField_hopf_HB1_HB2`.
* **Multi-crossing `μ`-path witness (`Fig. 9`)**: `stuartLandauExcitPath_samirMasha_witness`.

## Source correspondence

- `main.tex`: Section 4.2.2 (`\label{sec:system3_paths}`,
  lines 834--863), Figure 8 (`\label{fig:system3_paths}`, `Figures/System3_paths.pdf`), and
  Figure 9 (`\label{fig:Samir_Masha}`, `Figures/SamirMasha.pdf`).
-/

public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### Section 4.2.2 — `λ`-Scaling, `σ`-Lines, `μ`-Paths, `ε`-Paths, `HB₁`/`HB₂`, and `SamirMasha`
-/

section ExcitFreqPaths

/-- Reduced detuning along a `(μ, ε)`-path: `σ̃(lam, σ, ε, μ) = (σ / lam) * √((μ + ε) / μ)`. -/
@[expose] noncomputable def stuartLandauExcitPathSigma (lam σ ε μ : ℝ) : ℝ :=
  (σ / lam) * Real.sqrt ((μ + ε) / μ)
theorem stuartLandauExcitPathSigma_def :
    stuartLandauExcitPathSigma = fun lam σ ε μ : ℝ ↦ (σ / lam) * Real.sqrt ((μ + ε) / μ) := rfl
@[simp, grind =] theorem stuartLandauExcitPathSigma_apply (lam σ ε μ : ℝ) :
    stuartLandauExcitPathSigma lam σ ε μ = (σ / lam) * Real.sqrt ((μ + ε) / μ) := rfl

/-- Reduced excitation along a `(μ, ε)`-path: `μ̃(lam, ε, μ) = ((μ + ε) / lam) * √((μ + ε) / μ)`.
-/
@[expose] noncomputable def stuartLandauExcitPathMu (lam ε μ : ℝ) : ℝ :=
  ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
theorem stuartLandauExcitPathMu_def :
    stuartLandauExcitPathMu = fun lam ε μ : ℝ ↦ ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ) := rfl
@[simp, grind =] theorem stuartLandauExcitPathMu_apply (lam ε μ : ℝ) :
    stuartLandauExcitPathMu lam ε μ = ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ) := rfl

/-- **Section 4.2.2 `λ`-scaling and `σ`-paths (`main.tex:836`)**: `(σ̃, μ̃)` is homogeneous of
degree `-1` in `lam`, and varying `σ` at fixed `lam, μ, ε` (`0 < lam, 0 < μ, 0 < μ + ε`) traces
a strictly monotone horizontal line `σ ↦ (σ̃(σ), μ̃)` in the upper half-plane. -/
theorem stuartLandauExcitPath_lam_scaling_and_sigma_line (lam ε μ : ℝ) :
    (∀ {c : ℝ}, c ≠ 0 → ∀ σ : ℝ,
      stuartLandauExcitPathSigma (c * lam) σ ε μ =
        c⁻¹ * stuartLandauExcitPathSigma lam σ ε μ ∧
      stuartLandauExcitPathMu (c * lam) ε μ =
        c⁻¹ * stuartLandauExcitPathMu lam ε μ) ∧
    (0 < lam → 0 < μ → 0 < μ + ε →
      0 < stuartLandauExcitPathMu lam ε μ ∧
      0 < stuartLandauExcitPathSigma lam 1 ε μ ∧
      (∀ σ : ℝ, stuartLandauExcitPathSigma lam σ ε μ =
        σ * stuartLandauExcitPathSigma lam 1 ε μ) ∧
      IsLinearMap ℝ (fun σ : ℝ ↦ stuartLandauExcitPathSigma lam σ ε μ) ∧
      StrictMono (fun σ : ℝ ↦ stuartLandauExcitPathSigma lam σ ε μ) ∧
      range (fun σ : ℝ ↦
        (stuartLandauExcitPathSigma lam σ ε μ, stuartLandauExcitPathMu lam ε μ)) =
        {p : ℝ × ℝ | p.2 = stuartLandauExcitPathMu lam ε μ}) := by
  refine ⟨fun {c} hc σ ↦ ⟨?_, ?_⟩, fun hlam hμ hsum ↦ ?_⟩
  · rw [stuartLandauExcitPathSigma_apply, stuartLandauExcitPathSigma_apply]
    exact (eq_inv_mul_iff_mul_eq₀ hc).mpr
      (by rw [← mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hc])
  · rw [stuartLandauExcitPathMu_apply, stuartLandauExcitPathMu_apply]
    exact (eq_inv_mul_iff_mul_eq₀ hc).mpr
      (by rw [← mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hc])
  · refine ⟨by rw [stuartLandauExcitPathMu_apply]; positivity,
      by rw [stuartLandauExcitPathSigma_apply]; positivity,
      fun σ ↦ by simp only [stuartLandauExcitPathSigma_apply]; ring,
      ⟨fun _ _ ↦ by simp only [stuartLandauExcitPathSigma_apply]; ring,
       fun _ _ ↦ by simp only [stuartLandauExcitPathSigma_apply, smul_eq_mul]; ring⟩,
      fun a b hab ↦ ?_, ?_⟩
    · simp only [stuartLandauExcitPathSigma_apply]
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hab hlam)
        (Real.sqrt_pos.mpr (div_pos hsum hμ))
    · ext ⟨s, m⟩; simp only [mem_range, mem_ofPred_eq, Prod.ext_iff]; constructor
      · rintro ⟨σ, _, hm⟩; exact hm.symm
      · intro hm
        have hsq_ne : Real.sqrt ((μ + ε) / μ) ≠ 0 :=
          (Real.sqrt_pos.mpr (div_pos hsum hμ)).ne'
        refine ⟨s * lam / Real.sqrt ((μ + ε) / μ), ?_, hm.symm⟩
        rw [stuartLandauExcitPathSigma_apply]
        field_simp [hlam.ne', hsq_ne]

private lemma tendsto_sqrt_atTop_of {F : Filter ℝ} {g : ℝ → ℝ} (hg : Tendsto g F atTop) :
    Tendsto (fun x ↦ Real.sqrt (g x)) F atTop := by
  rw [Filter.tendsto_atTop] at hg ⊢; intro B
  filter_upwards [hg ((max B 0) ^ 2)] with x hx
  exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hx)

private lemma path_tendsto_zero_of_ratio_lin {F : Filter ℝ} {lam σ : ℝ} {r l : ℝ → ℝ}
    (hr : Tendsto r F (𝓝 0)) (hl : Tendsto l F (𝓝 0)) :
    Tendsto (fun x ↦ (σ / lam) * Real.sqrt (r x)) F (𝓝 0) ∧
      Tendsto (fun x ↦ l x * Real.sqrt (r x)) F (𝓝 0) := by
  have hsq : Tendsto (fun x ↦ Real.sqrt (r x)) F (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr
  exact ⟨by simpa only [mul_zero] using tendsto_const_nhds.mul hsq,
    by simpa only [mul_zero] using hl.mul hsq⟩

/-- **Section 4.2.2 vertical asymptote (`μ → +∞`)**: `σ̃ → σ / lam` and `μ̃ → +∞`. -/
theorem tendsto_stuartLandauExcitPath_mu_atTop {lam : ℝ} (hlam : 0 < lam) (σ ε : ℝ) :
    Tendsto (fun μ : ℝ ↦ stuartLandauExcitPathSigma lam σ ε μ) atTop (𝓝 (σ / lam)) ∧
      Tendsto (fun μ : ℝ ↦ stuartLandauExcitPathMu lam ε μ) atTop atTop := by
  have hratio : Tendsto (fun μ : ℝ ↦ (μ + ε) / μ) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (tendsto_const_nhds (x := ε) |>.div_atTop tendsto_id)
    rw [add_zero] at h1; simp only [id_eq] at h1
    exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ; field_simp [hμ.ne'])
  have hsq : Tendsto (fun μ : ℝ ↦ Real.sqrt ((μ + ε) / μ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hratio
  have hlin : Tendsto (fun μ : ℝ ↦ (μ + ε) / lam) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := ε))).atTop_div_const hlam
  exact ⟨by simpa only [stuartLandauExcitPathSigma_apply, mul_one] using tendsto_const_nhds.mul hsq,
    by simpa only [stuartLandauExcitPathMu_apply] using hlin.atTop_mul_pos one_pos hsq⟩

/-- **Section 4.2.2 `μ`-path (`ε > 0`)**: as `μ → 0⁺`, `μ̃ → +∞` and (`σ ≠ 0`) `|σ̃| → +∞`. -/
theorem tendsto_stuartLandauExcitPath_mu_nhdsGT_zero_of_pos {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (σ : ℝ) :
    Tendsto (fun μ : ℝ ↦ stuartLandauExcitPathMu lam ε μ) (𝓝[>] (0 : ℝ)) atTop ∧
      (σ ≠ 0 → Tendsto (fun μ : ℝ ↦ |stuartLandauExcitPathSigma lam σ ε μ|)
        (𝓝[>] (0 : ℝ)) atTop) ∧
      (∀ μ : ℝ, 0 < μ → ε / lam < stuartLandauExcitPathMu lam ε μ ∧
        (σ ≠ 0 → |σ / lam| < |stuartLandauExcitPathSigma lam σ ε μ|)) := by
  have hratio : Tendsto (fun μ : ℝ ↦ (μ + ε) / μ) (𝓝[>] (0 : ℝ)) atTop := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hε)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ; field_simp [(mem_Ioi.mp hμ).ne']
  have hsqrt := tendsto_sqrt_atTop_of hratio
  refine ⟨?_, ?_, fun μ hμ ↦ ?_⟩
  · rw [Filter.tendsto_atTop]; intro B
    filter_upwards [self_mem_nhdsWithin, hsqrt.eventually (Ici_mem_atTop (B * lam / ε))] with
      μ hμ_mem (hB : B * lam / ε ≤ _)
    have hμ : 0 < μ := mem_Ioi.mp hμ_mem; rw [stuartLandauExcitPathMu_apply]
    have h2 : B ≤ (ε / lam) * Real.sqrt ((μ + ε) / μ) := by
      have hm := mul_le_mul_of_nonneg_left hB (div_pos hε hlam).le
      rwa [show (ε / lam) * (B * lam / ε) = B by field_simp [hε.ne', hlam.ne']] at hm
    exact h2.trans (mul_le_mul_of_nonneg_right
      (div_lt_div_of_pos_right (by linarith) hlam).le (Real.sqrt_nonneg _))
  · intro hσ
    refine (hsqrt.const_mul_atTop (abs_pos.mpr (div_ne_zero hσ hlam.ne'))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ _
    rw [stuartLandauExcitPathSigma_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hsqrt_gt : 1 < Real.sqrt ((μ + ε) / μ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hμ).mpr (by linarith))
    have he_lt : ε / lam < (μ + ε) / lam := div_lt_div_of_pos_right (by linarith) hlam
    refine ⟨by rw [stuartLandauExcitPathMu_apply]; nlinarith [div_pos hε hlam], fun hσ ↦ ?_⟩
    rw [stuartLandauExcitPathSigma_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact lt_mul_of_one_lt_right (abs_pos.mpr (div_ne_zero hσ hlam.ne')) hsqrt_gt

/-- **Section 4.2.2 `μ`-path (`ε < 0`)**: as `μ → (-ε)⁺`, both `σ̃ → 0` and `μ̃ → 0`. -/
theorem tendsto_stuartLandauExcitPath_mu_nhdsGT_neg_of_neg {lam ε : ℝ} (_hlam : 0 < lam)
    (hε : ε < 0) (σ : ℝ) :
    Tendsto (fun μ : ℝ ↦ stuartLandauExcitPathSigma lam σ ε μ) (𝓝[>] (-ε)) (𝓝 0) ∧
      Tendsto (fun μ : ℝ ↦ stuartLandauExcitPathMu lam ε μ) (𝓝[>] (-ε)) (𝓝 0) := by
  have hneg_pos : 0 < -ε := neg_pos.mpr hε
  have hr : Tendsto (fun μ : ℝ ↦ (μ + ε) / μ) (𝓝[>] (-ε)) (𝓝 0) := by
    simpa [neg_add_cancel, zero_div] using
      ((by fun_prop (disch := positivity) :
        ContinuousAt (fun μ : ℝ ↦ (μ + ε) / μ) (-ε)).tendsto.mono_left nhdsWithin_le_nhds)
  have hl : Tendsto (fun μ : ℝ ↦ (μ + ε) / lam) (𝓝[>] (-ε)) (𝓝 0) := by
    simpa [neg_add_cancel, zero_div] using
      ((by fun_prop : ContinuousAt (fun μ : ℝ ↦ (μ + ε) / lam) (-ε)).tendsto.mono_left
        nhdsWithin_le_nhds)
  exact path_tendsto_zero_of_ratio_lin hr hl

/-- **Section 4.2.2 `ε`-path limits (`μ > 0, lam > 0`)**: `ε → (-μ)⁺` gives `(0, 0)` and
`ε → +∞` enters `|σ̃| > 1` and `μ̃^2/8 + σ̃^2/2 > 1`. -/
theorem tendsto_stuartLandauExcitPath_eps_limits {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (σ : ℝ) :
    (Tendsto (fun ε : ℝ ↦ stuartLandauExcitPathSigma lam σ ε μ) (𝓝[>] (-μ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ stuartLandauExcitPathMu lam ε μ) (𝓝[>] (-μ)) (𝓝 0)) ∧
    (Tendsto (fun ε : ℝ ↦ stuartLandauExcitPathMu lam ε μ) atTop atTop ∧
      (σ ≠ 0 → Tendsto (fun ε : ℝ ↦ |stuartLandauExcitPathSigma lam σ ε μ|) atTop atTop ∧
        ∀ᶠ ε in atTop, 1 < |stuartLandauExcitPathSigma lam σ ε μ| ∧
          1 < stuartLandauExcitPathMu lam ε μ ^ 2 / 8 +
            stuartLandauExcitPathSigma lam σ ε μ ^ 2 / 2)) := by
  have hr0 : Tendsto (fun ε : ℝ ↦ (μ + ε) / μ) (𝓝[>] (-μ)) (𝓝 0) := by
    simpa [add_neg_cancel, zero_div] using
      ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ (μ + ε) / μ) (-μ)).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hl0 : Tendsto (fun ε : ℝ ↦ (μ + ε) / lam) (𝓝[>] (-μ)) (𝓝 0) := by
    simpa [add_neg_cancel, zero_div] using
      ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ (μ + ε) / lam) (-μ)).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hsqrtTop := tendsto_sqrt_atTop_of
    (((tendsto_const_nhds (x := μ)).add_atTop tendsto_id).atTop_div_const hμ)
  simp only [id_eq] at hsqrtTop
  have hlinTop : Tendsto (fun ε : ℝ ↦ (μ + ε) / lam) atTop atTop :=
    ((tendsto_const_nhds (x := μ)).add_atTop tendsto_id).atTop_div_const hlam
  refine ⟨path_tendsto_zero_of_ratio_lin hr0 hl0, ⟨?_, fun hσ ↦ ?_⟩⟩
  · rw [Filter.tendsto_atTop]; intro B
    filter_upwards [hsqrtTop.eventually (Ici_mem_atTop 1),
      hlinTop.eventually (Ici_mem_atTop (max B 0))] with ε (hε1 : 1 ≤ _) (hε2 : max B 0 ≤ _)
    rw [stuartLandauExcitPathMu_apply]
    exact (le_max_left B 0).trans (hε2.trans (le_mul_of_one_le_right
      ((le_max_right B 0).trans hε2) hε1))
  · have habs : Tendsto (fun ε : ℝ ↦ |stuartLandauExcitPathSigma lam σ ε μ|) atTop atTop := by
      refine (hsqrtTop.const_mul_atTop (abs_pos.mpr (div_ne_zero hσ hlam.ne'))).congr' ?_
      filter_upwards with ε
      rw [stuartLandauExcitPathSigma_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨habs, ?_⟩
    filter_upwards [habs.eventually (Ioi_mem_atTop 2)] with ε (hgt : 2 < _)
    have h2 : 4 < stuartLandauExcitPathSigma lam σ ε μ ^ 2 := by rw [← sq_abs]; nlinarith
    exact ⟨by linarith, by nlinarith [sq_nonneg (stuartLandauExcitPathMu lam ε μ)]⟩

/-- Single-cell Stuart-Landau planar vector field `((a - |p|^2) p.1 - b p.2, (a - |p|^2) p.2 + b
p.1)`. -/
@[expose] def stuartLandauCellPlanarField (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((a - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - b * p.2, (a - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + b * p.1)
theorem stuartLandauCellPlanarField_def (a b : ℝ) (p : ℝ × ℝ) : stuartLandauCellPlanarField a b p =
    ((a - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - b * p.2, (a - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + b * p.1) := rfl
@[simp, grind =] theorem stuartLandauCellPlanarField_apply (a b x y : ℝ) :
    stuartLandauCellPlanarField a b (x, y) =
      ((a - (x ^ 2 + y ^ 2)) * x - b * y, (a - (x ^ 2 + y ^ 2)) * y + b * x) := rfl

/-- Origin Jacobian matrix `[[a, -b], [b, a]]` of `stuartLandauCellPlanarField a b` at `(0, 0)`. -/
@[expose] def stuartLandauCellJacobian (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then a else (if i = 0 then -b else b)
theorem stuartLandauCellJacobian_def (a b : ℝ) : stuartLandauCellJacobian a b =
    Matrix.of fun i j ↦ if i = j then a else (if i = 0 then -b else b) := rfl
@[simp, grind =] theorem stuartLandauCellJacobian_apply (a b : ℝ) (i j : Fin 2) :
    stuartLandauCellJacobian a b i j = if i = j then a else (if i = 0 then -b else b) := rfl
@[simp, grind =] theorem stuartLandauCellJacobian_trace (a b : ℝ) :
    (stuartLandauCellJacobian a b).trace = 2 * a := by
  simp [stuartLandauCellJacobian, Matrix.trace_fin_two]; ring
@[simp, grind =] theorem stuartLandauCellJacobian_det (a b : ℝ) :
    (stuartLandauCellJacobian a b).det = a ^ 2 + b ^ 2 := by
  simp [stuartLandauCellJacobian, Matrix.det_fin_two]; ring

/-- Reduction of `stuartLandauExcitFreqFullField` on cell 1 and the `z₁ = 0` invariant subspace. -/
theorem stuartLandauExcitFreqFullField_zero_fst (μ ω σ ε lam : ℝ) (z₁ z₂ : ℂ) :
    Complex.equivRealProdCLM (stuartLandauExcitFreqFullField μ ω σ ε lam (z₁, z₂)).1 =
      stuartLandauCellPlanarField μ ω (Complex.equivRealProdCLM z₁) ∧
    (stuartLandauExcitFreqFullField μ ω σ ε lam (0, z₂)).1 = 0 ∧
    Complex.equivRealProdCLM (stuartLandauExcitFreqFullField μ ω σ ε lam (0, z₂)).2 =
      stuartLandauCellPlanarField (μ + ε) (ω + σ) (Complex.equivRealProdCLM z₂) := by
  have hn1 : ((‖z₁‖ ^ 2 : ℝ) : ℂ) = ((z₁.re ^ 2 + z₁.im ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ((‖z₂‖ ^ 2 : ℝ) : ℂ) = ((z₂.re ^ 2 + z₂.im ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨?_, by simp [stuartLandauExcitFreqFullField_apply], ?_⟩
  · rw [stuartLandauExcitFreqFullField_apply, hn1]
    ext <;> simp only [Complex.equivRealProdCLM_apply, stuartLandauCellPlanarField_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im] <;> ring
  · rw [stuartLandauExcitFreqFullField_apply, hn2]
    ext <;> simp only [Complex.equivRealProdCLM_apply, stuartLandauCellPlanarField_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, mul_zero, sub_zero] <;>
      ring

private lemma stuartLandauCell_hopf_core (b a₀ : ℝ) (hb : b ≠ 0) :
    let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s ↦ stuartLandauCellPlanarField (s - a₀) b
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ stuartLandauCellJacobian (s - a₀) b
    (∀ s, f s 0 = 0 ∧ (M s).trace = 2 * (s - a₀) ∧ (M s).det = (s - a₀) ^ 2 + b ^ 2) ∧
    (0 < |b| ∧ ∀ z : ℂ, ((M a₀).map Complex.ofReal).charpoly.eval z = 0 ↔
      z = ⟨0, |b|⟩ ∨ z = ⟨0, -|b|⟩) ∧
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (a₀ - δ) (a₀ + δ),
      (s < a₀ → IsLocallyAsymptoticallyStable (f s) 0) ∧
      (a₀ < s → ¬ IsLyapunovStable (f s) 0) := by
  intro f M
  have hf_c1 : ∀ s, ContDiff ℝ 1 (f s) := fun s ↦ by
    let h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
    let h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    let hamp := (contDiff_const (c := s - a₀)).sub ((h1.pow 2).add (h2.pow 2))
    exact ((hamp.mul h1).sub (contDiff_const.mul h2)).prodMk
      ((hamp.mul h2).add (contDiff_const.mul h1))
  have hf' : ∀ s, HasFDerivAt (f s) (prodMatrixCLM (M s)) 0 := fun s ↦ by
    have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0 : ℝ × ℝ))
    have hs1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0 : ℝ × ℝ))
    have hamp := (((hf1.pow 2).add (hs1.pow 2)).const_sub (s - a₀))
    refine (((hamp.mul hf1).sub (hs1.const_mul b)).prodMk
      ((hamp.mul hs1).add (hf1.const_mul b))).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_) <;>
      · simp [prodMatrixCLM_apply, M, stuartLandauCellJacobian_apply]; ring
  have hcont : ContinuousAt M a₀ := continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
    simp only [M, stuartLandauCellJacobian_def, Matrix.of_apply]
    split_ifs <;> first | exact (continuousAt_id.sub continuousAt_const) | exact continuousAt_const
  have hderiv : HasDerivAt (fun s ↦ (M s).trace) 2 a₀ := by
    simp only [M, stuartLandauCellJacobian_trace]
    simpa using (((hasDerivAt_id a₀).sub_const a₀).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hf0 : ∀ s, f s 0 = 0 := fun s ↦ by simp [f, stuartLandauCellPlanarField_def]
  have hpure' : 0 < |b| ∧ ∀ z : ℂ, ((M a₀).map Complex.ofReal).charpoly.eval z = 0 ↔
      z = ⟨0, |b|⟩ ∨ z = ⟨0, -|b|⟩ := by
    simpa only [M, stuartLandauCellJacobian_det, sub_self, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs] using charpoly_finTwo_purelyImaginary_of_trace_zero (M := M a₀)
        (by simp [M]) (by simp [M, sq_pos_of_ne_zero hb])
  obtain ⟨δ, hδ, hsw⟩ := planar_hopf_stability_switch hf0 (fun s ↦ (hf_c1 s).contDiffAt) hf'
    (by simp [M]) (by simp [M, sq_pos_of_ne_zero hb]) hcont hderiv two_ne_zero
  exact ⟨fun s ↦ ⟨hf0 s, by simp [M], by simp [M]⟩, hpure', δ, hδ, fun s hs ↦
    ⟨fun hlt ↦ (hsw s hs).1 (by linarith), fun hgt ↦ (hsw s hs).2 (by linarith)⟩⟩

/-- **Section 4.2.2 Hopf bifurcations `HB₁` (`μ = -ε`) and `HB₂` (`μ = 0`)**. -/
theorem stuartLandauExcitFreqFullField_hopf_HB1_HB2 (ω σ ε : ℝ) (hωσ : ω + σ ≠ 0) (hω : ω ≠ 0) :
    (let f₂ : ℝ → ℝ × ℝ → ℝ × ℝ := fun μ ↦ stuartLandauCellPlanarField (μ + ε) (ω + σ)
     let M₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦ stuartLandauCellJacobian (μ + ε) (ω + σ)
     (∀ μ, f₂ μ 0 = 0 ∧ (M₂ μ).trace = 2 * (μ + ε) ∧ (M₂ μ).det = (μ + ε) ^ 2 + (ω + σ) ^ 2) ∧
     (0 < |ω + σ| ∧ ∀ z : ℂ, ((M₂ (-ε)).map Complex.ofReal).charpoly.eval z = 0 ↔
       z = ⟨0, |ω + σ|⟩ ∨ z = ⟨0, -|ω + σ|⟩) ∧
     ∃ δ > (0 : ℝ), ∀ μ ∈ Ioo (-ε - δ) (-ε + δ),
       (μ < -ε → IsLocallyAsymptoticallyStable (f₂ μ) 0) ∧
       (-ε < μ → ¬ IsLyapunovStable (f₂ μ) 0)) ∧
    (let f₁ : ℝ → ℝ × ℝ → ℝ × ℝ := fun μ ↦ stuartLandauCellPlanarField μ ω
     let M₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦ stuartLandauCellJacobian μ ω
     (∀ μ, f₁ μ 0 = 0 ∧ (M₁ μ).trace = 2 * μ ∧ (M₁ μ).det = μ ^ 2 + ω ^ 2) ∧
     (0 < |ω| ∧ ∀ z : ℂ, ((M₁ 0).map Complex.ofReal).charpoly.eval z = 0 ↔
       z = ⟨0, |ω|⟩ ∨ z = ⟨0, -|ω|⟩) ∧
     ∃ δ > (0 : ℝ), ∀ μ ∈ Ioo (-δ) δ,
       (μ < 0 → IsLocallyAsymptoticallyStable (f₁ μ) 0) ∧
       (0 < μ → ¬ IsLyapunovStable (f₁ μ) 0)) := by
  have h2 := stuartLandauCell_hopf_core (ω + σ) (-ε) hωσ
  have h1 := stuartLandauCell_hopf_core ω 0 hω
  simp only [sub_neg_eq_add, sub_zero, zero_sub, zero_add] at h2 h1; exact ⟨h2, h1⟩

private lemma one_lt_abs_of_one_lt_sq {a : ℝ} (h : 1 < a ^ 2) : 1 < |a| := by
  by_contra hle; rw [not_lt, abs_le] at hle; nlinarith

private lemma pathSigma_sq {lam σ ε μ : ℝ} (h : 0 ≤ (μ + ε) / μ) :
    stuartLandauExcitPathSigma lam σ ε μ ^ 2 = (σ / lam) ^ 2 * ((μ + ε) / μ) := by
  rw [stuartLandauExcitPathSigma_apply, mul_pow, Real.sq_sqrt h]

private lemma pathMu_sq {lam ε μ : ℝ} (h : 0 ≤ (μ + ε) / μ) :
    stuartLandauExcitPathMu lam ε μ ^ 2 = ((μ + ε) / lam) ^ 2 * ((μ + ε) / μ) := by
  rw [stuartLandauExcitPathMu_apply, mul_pow, Real.sq_sqrt h]

private lemma freq_lhs_strictMonoOn_of_quad {m s : ℝ} (h : m ^ 2 / 3 < s ^ 2) :
    StrictMonoOn (fun x : ℝ ↦ x * (m ^ 2 * (1 - x) ^ 2 + s ^ 2)) (Ici 0) := fun a _ b _ hab ↦ by
  have hdiff : b * (m ^ 2 * (1 - b) ^ 2 + s ^ 2) - a * (m ^ 2 * (1 - a) ^ 2 + s ^ 2) =
      (b - a) * (m ^ 2 * (a ^ 2 + a * b + b ^ 2 - 2 * a - 2 * b + 1) + s ^ 2) := by ring
  have hquad : -(1 / 3 : ℝ) ≤ a ^ 2 + a * b + b ^ 2 - 2 * a - 2 * b + 1 := by
    nlinarith [sq_nonneg (a + b - 4 / 3), sq_nonneg (a - b)]
  linarith [mul_pos (sub_pos.mpr hab) (by nlinarith [sq_nonneg m] :
    0 < m ^ 2 * (a ^ 2 + a * b + b ^ 2 - 2 * a - 2 * b + 1) + s ^ 2)]

private lemma samirMasha_five_halves_no_large_eq {x : ℝ} (hx : 1 / 2 ≤ x) :
    1 < x * ((19683 / 2500 : ℝ) * (1 - x) ^ 2 + 64827 / 62500) := by
  by_cases hx1 : 1 < x
  · nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 19683 / 2500) (sq_nonneg (1 - x))]
  · push Not at hx1; set t := 1 - x
    rw [← sub_pos, show x * ((19683 / 2500 : ℝ) * (1 - x) ^ 2 + 64827 / 62500) - 1 =
      2327 / 62500 - 64827 / 62500 * t + 19683 / 2500 * (1 - t) * t ^ 2 by dsimp [t]; ring]
    by_cases ht13 : t ≤ 1 / 13
    · have h1 : 2327 / 62500 - 64827 / 62500 * t + (12 / 13) * (19683 / 2500) * t ^ 2 ≤
          2327 / 62500 - 64827 / 62500 * t + 19683 / 2500 * (1 - t) * t ^ 2 := by
        nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg (236196 * t - 1685502 / 100)]
    · push Not at ht13; set s := t - 1 / 13; have hs0 : 0 < s := by dsimp [s]; linarith
      rw [show 2327 / 62500 - 64827 / 62500 * t + 19683 / 2500 * (1 - t) * t ^ 2 =
        448901 / 1000000000 + (2327 / 62500 - 64827 / 62500 * (1 / 13 : ℝ) + 19683 / 2500 *
          (1 - 1 / 13) * (1 / 13) ^ 2 - 448901 / 1000000000) + s * (19683 / 2500 * (2 * (1 / 13) -
          3 * (1 / 13) ^ 2) - 64827 / 62500) + (19683 / 2500) * s ^ 2 * (10 / 13 - s) by
        dsimp [s]; ring]
      nlinarith [mul_pos (sq_pos_of_pos hs0) (show (0 : ℝ) < 10 / 13 - s by dsimp [s]; linarith)]

/-- **Section 4.2.2 `SamirMasha` multi-crossing witness (`σ = 98/100, ε = 1/5, lam = 1`)** at
`μ = 1/5, 1, 5/2, 10`. -/
theorem stuartLandauExcitPath_samirMasha_witness :
    let σ : ℝ := 98 / 100; let ε : ℝ := 1 / 5; let lam : ℝ := 1
    let σt := stuartLandauExcitPathSigma lam σ ε; let μt := stuartLandauExcitPathMu lam ε
    (1 < μt (1 / 5) ^ 2 / 8 + σt (1 / 5) ^ 2 / 2 ∧ 1 < |σt (1 / 5)| ∧ μt (1 / 5) < 2 ∧
      ∀ p : ℝ × ℝ, stuartLandauFreqPlanarField (μt (1 / 5)) (σt (1 / 5)) p = 0 →
        0 < (stuartLandauFreqJacobian (μt (1 / 5)) (σt (1 / 5)) p.1 p.2).trace) ∧
    (μt 1 ^ 2 / 8 + σt 1 ^ 2 / 2 < 1 ∧ μt 1 < 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ 1 < |σt 1| ∧
      ∃! p : ℝ × ℝ, stuartLandauFreqPlanarField (μt 1) (σt 1) p = 0 ∧
        1 / 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField (μt 1) (σt 1)) p) ∧
    (1 < μt (5 / 2) ^ 2 / 8 + σt (5 / 2) ^ 2 / 2 ∧ 1 < |σt (5 / 2)| ∧ 2 < μt (5 / 2) ∧
      ∀ p : ℝ × ℝ, stuartLandauFreqPlanarField (μt (5 / 2)) (σt (5 / 2)) p = 0 →
        p.1 ^ 2 + p.2 ^ 2 < 1 / 2 ∧
        0 < (stuartLandauFreqJacobian (μt (5 / 2)) (σt (5 / 2)) p.1 p.2).trace) ∧
    (|σt 10| < 1 ∧ 2 * Real.sqrt 2 < μt 10 ∧
      (∃! p : ℝ × ℝ, 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧
        stuartLandauFreqPlanarField (μt 10) (σt 10) p = 0 ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField (μt 10) (σt 10)) p) ∧
      (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 1 / 2 ∧ 1 / 2 < x₂ ∧ x₂ < 1 ∧
        stuartLandauFreqPlanarField (μt 10) (σt 10)
          (stuartLandauFreqEqParam (μt 10) (σt 10) x₁) = 0 ∧
        stuartLandauFreqPlanarField (μt 10) (σt 10)
          (stuartLandauFreqEqParam (μt 10) (σt 10) x₂) = 0)) := by
  intro σ ε lam σt μt
  have hσsq : ∀ {μ : ℝ}, 0 < μ → σt μ ^ 2 = (98 / 100 : ℝ) ^ 2 * ((μ + 1 / 5) / μ) :=
    fun h ↦ by
      simpa only [σt, σ, ε, lam, div_one] using
        pathSigma_sq (lam := lam) (σ := σ) (ε := ε) (by positivity)
  have hμsq : ∀ {μ : ℝ}, 0 < μ → μt μ ^ 2 = ((μ + 1 / 5) / 1) ^ 2 * ((μ + 1 / 5) / μ) :=
    fun h ↦ by simpa only [μt, ε, lam] using pathMu_sq (lam := lam) (ε := ε) (by positivity)
  have hmpos : ∀ {μ : ℝ}, 0 < μ → 0 < μt μ := fun h ↦ by dsimp [μt, ε, lam]; positivity
  have h15_s : σt (1 / 5) ^ 2 = 2401 / 1250 := by rw [hσsq (by norm_num)]; norm_num
  have h15_m : μt (1 / 5) ^ 2 = 8 / 25 := by rw [hμsq (by norm_num)]; norm_num
  have h1_s : σt 1 ^ 2 = 7203 / 6250 := by rw [hσsq (by norm_num)]; norm_num
  have h1_m : μt 1 ^ 2 = 216 / 125 := by rw [hμsq (by norm_num)]; norm_num
  have h52_s : σt (5 / 2) ^ 2 = 64827 / 62500 := by rw [hσsq (by norm_num)]; norm_num
  have h52_m : μt (5 / 2) ^ 2 = 19683 / 2500 := by rw [hμsq (by norm_num)]; norm_num
  have h10_s : σt 10 ^ 2 = 122451 / 125000 := by rw [hσsq (by norm_num)]; norm_num
  have h10_m : μt 10 ^ 2 = 132651 / 1250 := by rw [hμsq (by norm_num)]; norm_num
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hgt10 : 2 * Real.sqrt 2 < μt 10 :=
    lt_of_pow_lt_pow_left₀ 2 (hmpos (by norm_num)).le (by linarith)
  have hs10_le : |σt 10| ≤ 1 := ((sq_lt_one_iff_abs_lt_one _).mp (by linarith)).le
  refine ⟨⟨by linarith, one_lt_abs_of_one_lt_sq (by linarith),
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith), fun p hp ↦ ?_⟩,
    ⟨by linarith, ?_, one_lt_abs_of_one_lt_sq (by linarith), ?_⟩,
    ⟨by linarith, one_lt_abs_of_one_lt_sq (by linarith),
      lt_of_pow_lt_pow_left₀ 2 (hmpos (by norm_num)).le (by linarith), fun p hp ↦ ?_⟩,
    ⟨(sq_lt_one_iff_abs_lt_one _).mp (by linarith), hgt10, ?_, ?_⟩⟩
  · obtain ⟨hx_eq, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff _ _ p).mp hp
    have hlt_half : p.1 ^ 2 + p.2 ^ 2 < 1 / 2 := by
      by_contra hge; push Not at hge
      have hle := (freq_lhs_strictMonoOn_of_quad (m := μt (1 / 5)) (s := σt (1 / 5))
        (by linarith)).monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) hge
      linarith
    rw [stuartLandauFreqJacobian_trace]
    exact mul_pos (mul_pos two_pos (hmpos (by norm_num : (0 : ℝ) < 1 / 5))) (by linarith)
  · have hcrit2 : (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) ^ 2 = 27 / 8 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
  · have hf_half : (1 / 2 : ℝ) * (μt 1 ^ 2 * (1 - 1 / 2) ^ 2 + σt 1 ^ 2) < 1 := by linarith
    have hf_one : 1 < (1 : ℝ) * (μt 1 ^ 2 * (1 - 1) ^ 2 + σt 1 ^ 2) := by linarith
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by fun_prop : Continuous (fun x : ℝ ↦ x * (μt 1 ^ 2 * (1 - x) ^ 2 + σt 1 ^ 2))).continuousOn
      ⟨hf_half.le, hf_one.le⟩
    have hx₀_oo : 1 / 2 < x₀ ∧ x₀ < 1 := ⟨lt_of_le_of_ne hx₀.1 (fun h ↦ hf_half.ne (h ▸ hx₀_eq)),
      lt_of_le_of_ne hx₀.2 (fun h ↦ hf_one.ne' (h ▸ hx₀_eq))⟩
    obtain ⟨hp₀_eq, hp₀_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse hx₀_eq
    have hdet₀ : 0 < (stuartLandauFreqJacobian (μt 1) (σt 1)
        (stuartLandauFreqEqParam (μt 1) (σt 1) x₀).1
        (stuartLandauFreqEqParam (μt 1) (σt 1) x₀).2).det := by
      have h1 := stuartLandauFreqJacobian_det_on_eq hp₀_eq; dsimp only at h1; rw [h1, hp₀_norm]
      have hcub := (stuartLandauFreqCritCubic_le_max.2 x₀ ⟨by linarith [hx₀_oo.1], hx₀_oo.2.le⟩).1
      rw [stuartLandauFreqCritCubic_def] at hcub
      exact div_pos (by nlinarith [sq_nonneg (μt 1)]) (by linarith [hx₀_oo.1])
    have htr₀ : (stuartLandauFreqJacobian (μt 1) (σt 1)
        (stuartLandauFreqEqParam (μt 1) (σt 1) x₀).1
        (stuartLandauFreqEqParam (μt 1) (σt 1) x₀).2).trace < 0 := by
      rw [stuartLandauFreqJacobian_trace, hp₀_norm]
      exact mul_neg_of_pos_of_neg (mul_pos two_pos (hmpos (by norm_num : (0 : ℝ) < 1)))
        (by linarith [hx₀_oo.1])
    have hmono := freq_lhs_strictMonoOn_of_quad (m := μt 1) (s := σt 1) (by linarith)
    refine ⟨stuartLandauFreqEqParam (μt 1) (σt 1) x₀,
      ⟨hp₀_eq, by rw [hp₀_norm]; exact hx₀_oo.1, by rw [hp₀_norm]; exact hx₀_oo.2,
        isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg hp₀_eq hdet₀ htr₀⟩,
      fun q ⟨hq, _⟩ ↦ ?_⟩
    obtain ⟨hq_eq, hq_param⟩ := (stuartLandauFreqPlanarField_eq_zero_iff _ _ q).mp hq
    rwa [hmono.injOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by linarith [hx₀_oo.1]))
      (hq_eq.trans hx₀_eq.symm)] at hq_param
  · obtain ⟨hx_eq, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff _ _ p).mp hp
    have hlt_half : p.1 ^ 2 + p.2 ^ 2 < 1 / 2 := by
      by_contra hge; push Not at hge
      have hgt := samirMasha_five_halves_no_large_eq hge; rw [← h52_m, ← h52_s] at hgt; linarith
    refine ⟨hlt_half, ?_⟩
    rw [stuartLandauFreqJacobian_trace]
    exact mul_pos (mul_pos two_pos (hmpos (by norm_num : (0 : ℝ) < 5 / 2))) (by linarith)
  · obtain ⟨⟨p₀, ⟨hp₀_norm, hp₀_eq⟩, hp₀_uniq⟩, hp_all⟩ :=
      stuartLandauFreq_unique_large_eq_stable (hmpos (by norm_num : (0 : ℝ) < 10)) hs10_le
    exact ⟨p₀, ⟨hp₀_norm, hp₀_eq, (hp_all p₀ hp₀_norm hp₀_eq).2.2⟩,
      fun q ⟨hq1, hq2, _⟩ ↦ hp₀_uniq q ⟨hq1, hq2⟩⟩
  · obtain ⟨⟨x₁, x₂, hx₁0, hx₁h, hx₂h, hx₂1, hx₁S, hx₂S⟩, _⟩ :=
      witchRoots_Ioo_two_of_gt_two_sqrt_two hgt10 hs10_le
    exact ⟨x₁, x₂, hx₁0, hx₁h, hx₂h, hx₂1, (stuartLandauFreqEqParam_is_eq_of_ellipse hx₁S).1,
      (stuartLandauFreqEqParam_is_eq_of_ellipse hx₂S).1⟩

end ExcitFreqPaths

end Papers.arxiv_2602_12434

end
