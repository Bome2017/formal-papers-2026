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

public import Papers.arxiv_2602_12434.StuartLandauFrequencyPhaseDiagram
public import Papers.arxiv_2602_12434.StuartLandauExcitationFrequency
public import Papers.arxiv_2602_12434.StuartLandauCubicStrip

/-!
# Phase-Locked Region Transfer and Asymptotic Detuning Range

Formalizes the full transfer of Proposition 1(3)--(4) (`stuartLandauFreq_phaseLocked_region_iff`
and `stuartLandauFreq_three_equilibria_subregions`) to the co-rotating excitation-frequency system
`μ + ε > 0` (Proposition 2(1) of `arXiv:2602.12434v1`), together with the sharp Section 4.5
Item 2 asymptotic phase-locked detuning range as `μ + ε → 0⁺` for both `γ = 0` and general
`γ ∈ ℝ`, and the refutation witness for the printed range `\eqref{eq:phase_locked_range}`, under
standard Lean axioms.

## Main declarations

* `stuartLandauExcitFreq_coRotJacobian_trace`,
  `stuartLandauExcitFreq_coRotJacobian_det`,
  `isLyapunovStable_stuartLandauExcitFreq_pos_iff`: Jacobian trace/determinant scaling and
  Lyapunov stability equivalence for `μ + ε > 0`.
* `stuartLandauExcitFreq_coRot_pos_phaseLocked_region_iff`,
  `stuartLandauExcitFreq_coRot_pos_amp_range`,
  `stuartLandauExcitFreq_coRot_pos_three_equilibria_iff`: full Proposition 2(1) transfer of
  Proposition 1(3)--(4) to `stuartLandauExcitFreqCoRotField`.
* `stuartLandauFreq_phaseLocked_range_asymptotic`: exact `μ + ε → 0⁺` phase-locked threshold
  `|σ| < lam √(μ/s) √(2 - μ̃^2/4)` and asymptotic ratio `→ 1` to `lam √(μ/s) √2` (`γ = 0`).
* `stuartLandauCubic_phaseLocked_range_asymptotic`: sharp `μ + ε → 0⁺` asymptotic phase-locked
  range `θ < √2` (existence of a locally asymptotically stable equilibrium with `s/2 < ‖u‖^2`)
  and `√2 < θ` (all equilibria satisfy `‖u‖^2 < s/2`, `0 < tr J`, `0 < det J`, and fail
  Lyapunov stability) for ALL `γ : ℝ`.
* `stuartLandauCubic_phaseLocked_range_erratum_witness`: explicit refutation of the printed
  `\eqref{eq:phase_locked_range}` bound `|σ| < lam √((μ+ε)/μ) √2`.

## Source correspondence & errata

- `main.tex`: Section 4.2 Proposition 2(1) (`line 824`) and
  Section 4.5 Item 2 (`\eqref{eq:phase_locked_range}`, lines 1154--1158).
- `Source erratum` (`arXiv:2602.12434v1`, `main.tex:1157`, `\eqref{eq:phase_locked_range}`):
  the printed interval `|σ| < λ √((μ + ε) / μ) √2` has the ratio `(μ + ε) / μ` inverted; the
  true asymptotic interval as `s := μ + ε → 0⁺` is `|σ| < λ √(μ / (μ + ε)) √2`, tending to
  `+∞` rather than `0` (`stuartLandauCubic_phaseLocked_range_erratum_witness`).
-/

public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Rescaling & Jacobian Identities for `μ + ε > 0` -/

section ScalingAndJacobians

private lemma norm_sq_div_eq {s : ℝ} (hs : 0 < s) (u : ℂ) :
    (u.re / Real.sqrt s) ^ 2 + (u.im / Real.sqrt s) ^ 2 = ‖u‖ ^ 2 / s := by
  have hnu : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [div_pow, div_pow, ← add_div, hnu, Real.sq_sqrt hs.le]

private lemma complex_mul_sqrt_pair {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) :
    let u : ℂ := (Real.sqrt s : ℂ) * ⟨p.1, p.2⟩
    u.re / Real.sqrt s = p.1 ∧ u.im / Real.sqrt s = p.2 ∧
      (u.re / Real.sqrt s, u.im / Real.sqrt s) = p ∧
      ‖u‖ ^ 2 = s * (p.1 ^ 2 + p.2 ^ 2) := by
  intro u
  have hsr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hre : u.re / Real.sqrt s = p.1 := by simp [u, hsr]
  have him : u.im / Real.sqrt s = p.2 := by simp [u, hsr]
  have hnorm : ‖u‖ ^ 2 = s * (p.1 ^ 2 + p.2 ^ 2) := by
    have hnu : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hnu]
    simp [u, mul_pow, Real.sq_sqrt hs.le]
    ring
  exact ⟨hre, him, Prod.ext hre him, hnorm⟩

private lemma complex_eq_sqrt_mul_div {s : ℝ} (hs : 0 < s) (u : ℂ) :
    (Real.sqrt s : ℂ) * ⟨u.re / Real.sqrt s, u.im / Real.sqrt s⟩ = u := by
  have hsr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  apply Complex.ext <;> simp [mul_div_cancel₀ _ hsr]

private lemma cubicCoRotJacobian_trace_eq {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (σ γ : ℝ) (u : ℂ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).trace =
      ((μ + ε) / muTilde) *
        (stuartLandauCubicJacobian muTilde sigmaTilde γ
          (u.re / Real.sqrt (μ + ε)) (u.im / Real.sqrt (μ + ε))).trace := by
  intro muTilde sigmaTilde
  have hm_pos : 0 < muTilde := by positivity
  have hnu : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [stuartLandauCubicCoRotJacobian_trace, stuartLandauCubicJacobian_trace,
    norm_sq_div_eq hsum, hnu]
  field_simp [hm_pos.ne', hsum.ne']

private lemma cubicCoRotJacobian_det_eq {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (σ γ : ℝ) (u : ℂ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    (stuartLandauCubicCoRotJacobian μ σ ε γ u.re u.im).det =
      (lam ^ 2 * μ / (μ + ε)) *
        (stuartLandauCubicJacobian muTilde sigmaTilde γ
          (u.re / Real.sqrt (μ + ε)) (u.im / Real.sqrt (μ + ε))).det := by
  intro muTilde sigmaTilde
  have hm2 : muTilde ^ 2 = (μ + ε) ^ 3 / (lam ^ 2 * μ) := by
    dsimp [muTilde]
    rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hsum.le hμ.le)]
    ring
  have hnu : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [stuartLandauCubicCoRotJacobian_det, stuartLandauCubicJacobian_det,
    norm_sq_div_eq hsum, hnu]
  have hlin : (sigmaTilde - muTilde * γ * (‖u‖ ^ 2 / (μ + ε))) *
      (sigmaTilde - 3 * muTilde * γ * (‖u‖ ^ 2 / (μ + ε))) =
      ((μ + ε) / (lam ^ 2 * μ)) *
        ((σ - γ * ‖u‖ ^ 2) * (σ - 3 * γ * ‖u‖ ^ 2)) := by
    dsimp [muTilde, sigmaTilde]
    have hsq : Real.sqrt ((μ + ε) / μ) ^ 2 = (μ + ε) / μ :=
      Real.sq_sqrt (div_nonneg hsum.le hμ.le)
    calc (σ / lam * Real.sqrt ((μ + ε) / μ) -
          (μ + ε) / lam * Real.sqrt ((μ + ε) / μ) * γ * (‖u‖ ^ 2 / (μ + ε))) *
          (σ / lam * Real.sqrt ((μ + ε) / μ) -
          3 * ((μ + ε) / lam * Real.sqrt ((μ + ε) / μ)) * γ * (‖u‖ ^ 2 / (μ + ε)))
        = Real.sqrt ((μ + ε) / μ) ^ 2 / lam ^ 2 *
            ((σ - γ * ‖u‖ ^ 2) * (σ - 3 * γ * ‖u‖ ^ 2)) := by
          field_simp [hsum.ne', hlam.ne']
      _ = ((μ + ε) / (lam ^ 2 * μ)) * ((σ - γ * ‖u‖ ^ 2) * (σ - 3 * γ * ‖u‖ ^ 2)) := by
          rw [hsq]; field_simp [hμ.ne', hlam.ne']
  rw [hm2, hlin]
  field_simp [hlam.ne', hμ.ne', hsum.ne']

/-- Trace scaling connecting the co-rotating excitation-frequency Jacobian at `γ = 0` (`μ + ε >
0`) with the reduced frequency Jacobian `stuartLandauFreqJacobian`. -/
theorem stuartLandauExcitFreq_coRotJacobian_trace {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) (u : ℂ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).trace =
      ((μ + ε) / muTilde) *
        (stuartLandauFreqJacobian muTilde sigmaTilde
          (u.re / Real.sqrt (μ + ε)) (u.im / Real.sqrt (μ + ε))).trace := by
  intro muTilde sigmaTilde
  rw [cubicCoRotJacobian_trace_eq hμ hsum hlam σ 0 u,
    stuartLandauCubicJacobian_trace, stuartLandauFreqJacobian_trace]

/-- Determinant scaling connecting the co-rotating excitation-frequency Jacobian at `γ = 0`
(`μ + ε > 0`) with the reduced frequency Jacobian `stuartLandauFreqJacobian`. -/
theorem stuartLandauExcitFreq_coRotJacobian_det {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) (u : ℂ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).det =
      (lam ^ 2 * μ / (μ + ε)) *
        (stuartLandauFreqJacobian muTilde sigmaTilde
          (u.re / Real.sqrt (μ + ε)) (u.im / Real.sqrt (μ + ε))).det := by
  intro muTilde sigmaTilde
  rw [cubicCoRotJacobian_det_eq hμ hsum hlam σ 0 u,
    stuartLandauCubicJacobian_det, stuartLandauFreqJacobian_det]
  ring

/-- Lyapunov stability equivalence between `stuartLandauExcitFreqCoRotField` (`μ + ε > 0`) and
`stuartLandauFreqPlanarField μ̃ σ̃`. -/
theorem isLyapunovStable_stuartLandauExcitFreq_pos_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) (u : ℂ) :
    IsLyapunovStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u ↔
      IsLyapunovStable (stuartLandauFreqPlanarField
        (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ)))
        (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)) := by
  let v : ℂ := ⟨u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)⟩
  have huv : (Real.sqrt (μ + ε) : ℂ) * v = u := complex_eq_sqrt_mul_div hsum u
  have hv_pair : (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)) = (v.re, v.im) := rfl
  rw [hv_pair, show stuartLandauExcitFreqCoRotField μ σ ε lam =
      stuartLandauCubicCoRotField μ σ ε lam 0 from
      funext (stuartLandauExcitFreqCoRotField_eq_cubic_zero μ σ ε lam),
    show stuartLandauFreqPlanarField _ _ = stuartLandauCubicPlanarField _ _ 0 from
      (funext (stuartLandauCubicPlanarField_zero_gamma _ _)).symm]
  conv_lhs => rw [← huv]
  exact isLyapunovStable_stuartLandauCubicCoRot_iff hμ hsum hlam σ 0 v

private lemma isLocallyAsymptoticallyStable_excitFreq_pos_u_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) (u : ℂ) :
    IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u ↔
      IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField
        (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ)))
        (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)) := by
  let v : ℂ := ⟨u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)⟩
  have huv : (Real.sqrt (μ + ε) : ℂ) * v = u := complex_eq_sqrt_mul_div hsum u
  have hv_pair : (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)) = (v.re, v.im) := rfl
  rw [hv_pair]
  conv_lhs => rw [← huv]
  exact isLocallyAsymptoticallyStable_stuartLandauExcitFreq_pos_iff hμ hsum hlam σ v

private lemma cubicCoRotField_pos_eq_zero_iff {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (σ γ : ℝ) (u : ℂ) :
    stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ↔
      stuartLandauCubicPlanarField (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ))
        ((σ / lam) * Real.sqrt ((μ + ε) / μ)) γ
        (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε)) = 0 := by
  let s : ℝ := Real.sqrt (μ + ε); have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum
  let v : ℂ := ⟨u.re / s, u.im / s⟩
  have hu_eq : (s : ℂ) * v = u := complex_eq_sqrt_mul_div hsum u
  have hnorm : ‖(s : ℂ) * v‖ ^ 2 = (μ + ε) * ‖v‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Real.sq_sqrt hsum.le]
  let c : ℝ := lam * Real.sqrt (μ / (μ + ε)); have hc_pos : 0 < c := by positivity
  have hrel : stuartLandauCubicCoRotField μ σ ε lam γ u = ((s * c : ℝ) : ℂ) *
      stuartLandauCubicReducedField (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ))
        ((σ / lam) * Real.sqrt ((μ + ε) / μ)) γ v := by
    rw [← hu_eq, stuartLandauCubicCoRotField_apply, stuartLandauCubicReducedField_apply, hnorm]
    dsimp only [c, s]; rw [Real.sqrt_div hμ.le _, Real.sqrt_div hsum.le _]
    have hsq_s : (Real.sqrt (μ + ε) : ℂ) ^ 2 = ((μ + ε : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hsum.le]
    have hsq_mu : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
    have hsC : (Real.sqrt (μ + ε) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hmC : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
    have hlC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast; field_simp [hsC, hmC, hlC]; ring
  rw [hrel, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr (mul_pos hs_pos hc_pos).ne')]
  have hconj := stuartLandauCubicPlanarField_conj_equivRealProd
    (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ((σ / lam) * Real.sqrt ((μ + ε) / μ)) γ v
  have hv_pair : Complex.equivRealProdCLM v = (u.re / s, u.im / s) := rfl
  rw [hv_pair] at hconj
  exact ⟨fun h ↦ by rw [← hconj, h, map_zero],
    fun h ↦ Complex.equivRealProdCLM.injective (by rw [hconj, h, map_zero])⟩

end ScalingAndJacobians

/-! ### 2. Proposition 2(1) Full Transfer of Proposition 1(3)--(4) -/

section Proposition2Transfer

/-- **Proposition 2(1) transfer of Proposition 1(3)**: exact characterization of the open
phase-locked region (`det J > 0`, `tr J < 0`, local asymptotic stability with `(μ + ε)/2 <
‖u‖^2`), together with the trace-zero ellipse boundary and fold boundary in co-rotating
coordinates (`μ > 0`, `μ + ε > 0`, `lam > 0`). -/
theorem stuartLandauExcitFreq_coRot_pos_phaseLocked_region_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    ((∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ∧
        0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).det ∧
        (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).trace < 0) ↔
      stuartLandauFreqStableRegion muTilde sigmaTilde ∧
        ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |sigmaTilde| = 3 / (2 * Real.sqrt 2))) ∧
    (stuartLandauFreqStableRegion muTilde sigmaTilde ∧
        ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |sigmaTilde| = 3 / (2 * Real.sqrt 2)) →
      ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ∧
        (μ + ε) / 2 < ‖u‖ ^ 2 ∧
        IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u) ∧
    (muTilde ≤ 4 * Real.sqrt 2 / 3 → stuartLandauFreqTraceEllipse muTilde sigmaTilde →
      ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ∧
        ‖u‖ ^ 2 = (μ + ε) / 2 ∧
        (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).trace = 0 ∧
        (muTilde < 4 * Real.sqrt 2 / 3 →
          0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).det)) ∧
    (∀ x ∈ Ico (3 / 4 : ℝ) 1,
      muTilde = stuartLandauFreqCritMu x → |sigmaTilde| = stuartLandauFreqCritSigma x →
      ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ∧
        ‖u‖ ^ 2 = (μ + ε) * x ∧
        (stuartLandauCubicCoRotJacobian μ σ ε 0 u.re u.im).det = 0) := by
  intro muTilde sigmaTilde
  have hmu_pos : 0 < muTilde := by positivity
  have hc_tr : 0 < (μ + ε) / muTilde := div_pos hsum hmu_pos
  have hc_det : 0 < lam ^ 2 * μ / (μ + ε) := by positivity
  have hphase := stuartLandauFreq_phaseLocked_region_iff hmu_pos sigmaTilde
  refine ⟨?_, fun hreg ↦ ?_, fun hle4 hell ↦ ?_, fun x hx hm hs ↦ ?_⟩
  · constructor
    · rintro ⟨u, heq, hdet, htr⟩
      rw [stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ] at heq
      rw [stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u] at hdet
      rw [stuartLandauExcitFreq_coRotJacobian_trace hμ hsum hlam σ u] at htr
      exact hphase.1.mp ⟨_, heq, pos_of_mul_pos_right hdet hc_det.le,
        neg_of_mul_neg_right htr hc_tr.le⟩
    · intro hreg
      obtain ⟨p, hp_eq, hp_det, hp_tr⟩ := hphase.1.mpr hreg
      let u : ℂ := (Real.sqrt (μ + ε) : ℂ) * ⟨p.1, p.2⟩
      obtain ⟨hp_re, hp_im, hp_pair, _⟩ := complex_mul_sqrt_pair hsum p
      refine ⟨u, (stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u).mpr
          (by rwa [hp_pair]), ?_, ?_⟩
      · rw [stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u, hp_re, hp_im]
        exact mul_pos hc_det hp_det
      · rw [stuartLandauExcitFreq_coRotJacobian_trace hμ hsum hlam σ u, hp_re, hp_im]
        exact mul_neg_of_pos_of_neg hc_tr hp_tr
  · obtain ⟨p, hp_eq, hp_half, hp_las⟩ := hphase.2.1 hreg
    let u : ℂ := (Real.sqrt (μ + ε) : ℂ) * ⟨p.1, p.2⟩
    obtain ⟨_, _, hp_pair, hu_norm⟩ := complex_mul_sqrt_pair hsum p
    refine ⟨u, (stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u).mpr
        (by rwa [hp_pair]), ?_, ?_⟩
    · rw [hu_norm]; nlinarith
    · exact (isLocallyAsymptoticallyStable_excitFreq_pos_u_iff hμ hsum hlam σ u).mpr
        (by rwa [hp_pair])
  · obtain ⟨p, hp_eq, hp_norm, hp_tr, hp_det⟩ := hphase.2.2.1 hle4 hell
    let u : ℂ := (Real.sqrt (μ + ε) : ℂ) * ⟨p.1, p.2⟩
    obtain ⟨hp_re, hp_im, hp_pair, hu_norm⟩ := complex_mul_sqrt_pair hsum p
    refine ⟨u, (stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u).mpr
        (by rwa [hp_pair]), by rw [hu_norm, hp_norm]; ring, ?_, fun hlt ↦ ?_⟩
    · rw [stuartLandauExcitFreq_coRotJacobian_trace hμ hsum hlam σ u,
        hp_re, hp_im, hp_tr, mul_zero]
    · rw [stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u, hp_re, hp_im]
      exact mul_pos hc_det (hp_det hlt)
  · obtain ⟨p, hp_eq, hp_norm, hp_det⟩ := hphase.2.2.2.1 x hx hm hs
    let u : ℂ := (Real.sqrt (μ + ε) : ℂ) * ⟨p.1, p.2⟩
    obtain ⟨hp_re, hp_im, hp_pair, hu_norm⟩ := complex_mul_sqrt_pair hsum p
    refine ⟨u, (stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u).mpr
        (by rwa [hp_pair]), by rw [hu_norm, hp_norm], ?_⟩
    rw [stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u, hp_re, hp_im, hp_det, mul_zero]

/-- **Proposition 2(1) amplitude range (`μ + ε > 0`)**: every squared amplitude `r ∈ ((μ + ε)/2,
∞)` is realized by a locally asymptotically stable phase-locked equilibrium of
`stuartLandauExcitFreqCoRotField μ σ ε lam` for suitable `lam > 0` and `σ : ℝ`. -/
theorem stuartLandauExcitFreq_coRot_pos_amp_range {μ ε : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    {r : ℝ} (hr : r ∈ Ioi ((μ + ε) / 2)) :
    ∃ lam σ : ℝ, 0 < lam ∧
      ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ∧
        ‖u‖ ^ 2 = r ∧
        IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u := by
  have hx : r / (μ + ε) ∈ Ioi (1 / 2 : ℝ) := by
    rw [mem_Ioi, lt_div_iff₀ hsum]; linarith [mem_Ioi.mp hr]
  obtain ⟨mu, s0, hreg, _, p, hp_eq, hp_norm, hp_las⟩ :=
    (stuartLandauFreq_phaseLocked_region_iff (by norm_num : (0 : ℝ) < 1) 0).2.2.2.2
      (r / (μ + ε)) hx
  have hmu_pos : 0 < mu := hreg.1
  let q : ℝ := Real.sqrt ((μ + ε) / μ); have hq : 0 < q := by positivity
  let lam : ℝ := ((μ + ε) / mu) * q; have hlam : 0 < lam := by positivity
  let σ : ℝ := (s0 * lam) / q
  have hmuT : ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ) = mu := by
    dsimp [lam, q]; field_simp [hsum.ne', hmu_pos.ne', hq.ne']
  have hsigT : (σ / lam) * Real.sqrt ((μ + ε) / μ) = s0 := by
    dsimp [σ, q]; field_simp [hlam.ne', hq.ne']
  let u : ℂ := (Real.sqrt (μ + ε) : ℂ) * ⟨p.1, p.2⟩
  obtain ⟨_, _, hp_pair, hu_norm⟩ := complex_mul_sqrt_pair hsum p
  refine ⟨lam, σ, hlam, u, ?_, ?_, ?_⟩
  · rw [stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u, hmuT, hsigT, hp_pair]
    exact hp_eq
  · rw [hu_norm, hp_norm, mul_div_cancel₀ _ hsum.ne']
  · rw [isLocallyAsymptoticallyStable_excitFreq_pos_u_iff hμ hsum hlam σ u, hmuT, hsigT, hp_pair]
    exact hp_las

/-- **Proposition 2(1) transfer of Proposition 1(4) and the three-equilibria classification**: for
`3√3 / (2√2) < μ̃`, the 3-equilibria region (`g(x₁) < σ̃^2 < g(x₂)`) transfers to three distinct
equilibria `u₁, u₂, u₃ : ℂ` of `stuartLandauExcitFreqCoRotField μ σ ε lam` ordered by
`‖u₁‖^2 < (μ + ε) x₁ < ‖u₂‖^2 < (μ + ε) x₂ < ‖u₃‖^2`, with `u₃` locally asymptotically stable,
`u₂` an unstable saddle, and `u₁` classified across the 2-LAS, 1-LAS source, and Hopf boundary
regions. -/
theorem stuartLandauExcitFreq_coRot_pos_three_equilibria_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ : ℝ)
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ =
      1 / (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ =
      1 / (((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)) ^ 2) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    ((stuartLandauFreqEllipseSigmaSq muTilde x₁ < sigmaTilde ^ 2 ∧
        sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂) ↔
      ∃ u₁ u₂ u₃ : ℂ, u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ ∧
        (∀ u : ℂ, stuartLandauExcitFreqCoRotField μ σ ε lam u = 0 ↔
          u = u₁ ∨ u = u₂ ∨ u = u₃) ∧
        ‖u₁‖ ^ 2 < (μ + ε) * x₁ ∧ (μ + ε) * x₁ < ‖u₂‖ ^ 2 ∧
        ‖u₂‖ ^ 2 < (μ + ε) * x₂ ∧ (μ + ε) * x₂ < ‖u₃‖ ^ 2) ∧
    ∀ u₁ u₂ u₃ : ℂ,
      stuartLandauExcitFreqCoRotField μ σ ε lam u₁ = 0 →
      stuartLandauExcitFreqCoRotField μ σ ε lam u₂ = 0 →
      stuartLandauExcitFreqCoRotField μ σ ε lam u₃ = 0 →
      ‖u₁‖ ^ 2 < (μ + ε) * x₁ → (μ + ε) * x₁ < ‖u₂‖ ^ 2 →
      ‖u₂‖ ^ 2 < (μ + ε) * x₂ → (μ + ε) * x₂ < ‖u₃‖ ^ 2 →
      (0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u₃.re u₃.im).det ∧
        (stuartLandauCubicCoRotJacobian μ σ ε 0 u₃.re u₃.im).trace < 0 ∧
        IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u₃) ∧
      ((stuartLandauCubicCoRotJacobian μ σ ε 0 u₂.re u₂.im).det < 0 ∧
        ¬ IsLyapunovStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u₂) ∧
      0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u₁.re u₁.im).det ∧
      (((1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ↔
          (stuartLandauCubicCoRotJacobian μ σ ε 0 u₁.re u₁.im).trace < 0) ∧
        (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1 →
          muTilde < 2 ∧
          IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u₁) ∧
        ((|sigmaTilde| ≤ 1 ∨ 1 < muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2) →
          0 < (stuartLandauCubicCoRotJacobian μ σ ε 0 u₁.re u₁.im).trace ∧
          ¬ IsLyapunovStable (stuartLandauExcitFreqCoRotField μ σ ε lam) u₁) ∧
        (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1 →
          (stuartLandauCubicCoRotJacobian μ σ ε 0 u₁.re u₁.im).trace = 0)) := by
  intro muTilde sigmaTilde
  have hmu_pos : 0 < muTilde := by positivity
  have hc_tr : 0 < (μ + ε) / muTilde := div_pos hsum hmu_pos
  have hc_det : 0 < lam ^ 2 * μ / (μ + ε) := by positivity
  have hsub := stuartLandauFreq_three_equilibria_subregions (sigmaTilde := sigmaTilde)
    hgt hx₁ hx₂ hx₁_eq hx₂_eq
  let toP : ℂ → ℝ × ℝ := fun u ↦ (u.re / Real.sqrt (μ + ε), u.im / Real.sqrt (μ + ε))
  let toU : ℝ × ℝ → ℂ := fun p ↦ (Real.sqrt (μ + ε) : ℂ) * ⟨p.1, p.2⟩
  have htoU_inj : Function.Injective toU := fun a b hab ↦ by
    have h1 := (complex_mul_sqrt_pair hsum a).2.2.1
    have h2 := (complex_mul_sqrt_pair hsum b).2.2.1
    dsimp [toU] at hab; rw [← h1, ← h2, hab]
  have htoP_toU : ∀ u : ℂ, toU (toP u) = u := fun u ↦ complex_eq_sqrt_mul_div hsum u
  have hn_lt : ∀ u : ℂ, ∀ x : ℝ, (toP u).1 ^ 2 + (toP u).2 ^ 2 < x ↔ ‖u‖ ^ 2 < (μ + ε) * x :=
    fun u x ↦ by rw [norm_sq_div_eq hsum, div_lt_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hlt_n : ∀ u : ℂ, ∀ x : ℝ, x < (toP u).1 ^ 2 + (toP u).2 ^ 2 ↔ (μ + ε) * x < ‖u‖ ^ 2 :=
    fun u x ↦ by rw [norm_sq_div_eq hsum, lt_div_iff₀ hsum]; constructor <;> intro h <;> linarith
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun u₁ u₂ u₃ hu₁ hu₂ hu₃ h₁ h₂a h₂b h₃ ↦ ?_⟩
  · obtain ⟨p₁, p₂, p₃, h12, h23, h13, hall, hp₁, hp₂a, hp₂b, hp₃⟩ := hsub.1.mp h
    refine ⟨toU p₁, toU p₂, toU p₃, htoU_inj.ne h12, htoU_inj.ne h23, htoU_inj.ne h13,
      fun u ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u]
      change stuartLandauFreqPlanarField muTilde sigmaTilde (toP u) = 0 ↔ _
      rw [hall (toP u)]
      have heq_iff : ∀ p : ℝ × ℝ, toP u = p ↔ u = toU p := fun p ↦
        ⟨fun hp ↦ by rw [← hp, htoP_toU u],
          fun hu ↦ by rw [hu]; exact (complex_mul_sqrt_pair hsum p).2.2.1⟩
      rw [heq_iff p₁, heq_iff p₂, heq_iff p₃]
    · rw [(complex_mul_sqrt_pair hsum p₁).2.2.2]; nlinarith
    · rw [(complex_mul_sqrt_pair hsum p₂).2.2.2]; nlinarith
    · rw [(complex_mul_sqrt_pair hsum p₂).2.2.2]; nlinarith
    · rw [(complex_mul_sqrt_pair hsum p₃).2.2.2]; nlinarith
  · obtain ⟨u₁, u₂, u₃, h12, h23, h13, hall, h₁, h₂a, h₂b, h₃⟩ := h
    have htoP_inj : Function.Injective toP := fun a b hab ↦ by
      rw [← htoP_toU a, ← htoP_toU b, hab]
    refine hsub.1.mpr ⟨toP u₁, toP u₂, toP u₃, htoP_inj.ne h12, htoP_inj.ne h23, htoP_inj.ne h13,
      fun p ↦ ?_, (hn_lt u₁ x₁).mpr h₁, (hlt_n u₂ x₁).mpr h₂a, (hn_lt u₂ x₂).mpr h₂b,
      (hlt_n u₃ x₂).mpr h₃⟩
    have hp_eq : toP (toU p) = p := (complex_mul_sqrt_pair hsum p).2.2.1
    have hp_field : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ↔
        stuartLandauExcitFreqCoRotField μ σ ε lam (toU p) = 0 := by
      rw [stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ (toU p)]
      change stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ↔
        stuartLandauFreqPlanarField muTilde sigmaTilde (toP (toU p)) = 0
      rw [hp_eq]
    rw [hp_field, hall (toU p)]
    have heq_iff : ∀ u : ℂ, toU p = u ↔ p = toP u := fun u ↦
      ⟨fun hu ↦ by rw [← hu, hp_eq], fun hp ↦ by rw [hp, htoP_toU u]⟩
    rw [heq_iff u₁, heq_iff u₂, heq_iff u₃]
  · obtain ⟨⟨hdet₃, htr₃, hlas₃⟩, ⟨hdet₂, hstab₂⟩, hdet₁, hb₁_iff, hb₁_pink, hb₁_green, hb₁_hopf⟩ :=
      hsub.2 (toP u₁) (toP u₂) (toP u₃)
        ((stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u₁).mp hu₁)
        ((stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u₂).mp hu₂)
        ((stuartLandauExcitFreqCoRotField_pos_eq_zero_iff hμ hsum hlam σ u₃).mp hu₃)
        ((hn_lt u₁ x₁).mpr h₁) ((hlt_n u₂ x₁).mpr h₂a)
        ((hn_lt u₂ x₂).mpr h₂b) ((hlt_n u₃ x₂).mpr h₃)
    rw [stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u₃,
      stuartLandauExcitFreq_coRotJacobian_trace hμ hsum hlam σ u₃,
      stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u₂,
      stuartLandauExcitFreq_coRotJacobian_det hμ hsum hlam σ u₁,
      stuartLandauExcitFreq_coRotJacobian_trace hμ hsum hlam σ u₁]
    refine ⟨⟨mul_pos hc_det hdet₃, mul_neg_of_pos_of_neg hc_tr htr₃,
        (isLocallyAsymptoticallyStable_excitFreq_pos_u_iff hμ hsum hlam σ u₃).mpr hlas₃⟩,
      ⟨mul_neg_of_pos_of_neg hc_det hdet₂,
        fun h ↦ hstab₂ ((isLyapunovStable_stuartLandauExcitFreq_pos_iff hμ hsum hlam σ u₂).mp h)⟩,
      mul_pos hc_det hdet₁,
      ⟨hb₁_iff.trans ⟨fun h ↦ mul_neg_of_pos_of_neg hc_tr h,
          fun h ↦ neg_of_mul_neg_right h hc_tr.le⟩,
        fun h ↦ ⟨(hb₁_pink h).1,
          (isLocallyAsymptoticallyStable_excitFreq_pos_u_iff hμ hsum hlam σ u₁).mpr
            (hb₁_pink h).2⟩,
        fun h ↦ ⟨mul_pos hc_tr (hb₁_green h).1,
          fun hs ↦ (hb₁_green h).2
            ((isLyapunovStable_stuartLandauExcitFreq_pos_iff hμ hsum hlam σ u₁).mp hs)⟩,
        fun h ↦ by rw [hb₁_hopf h, mul_zero]⟩⟩

end Proposition2Transfer

/-! ### 3. Section 4.5 Item 2: Asymptotic Phase-Locked Range as `μ + ε → 0⁺` and Erratum -/

section AsymptoticPhaseLockedRange

private lemma tendsto_muTilde_zero {μ lam : ℝ} :
    Tendsto (fun s : ℝ ↦ (s / lam) * Real.sqrt (s / μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun s : ℝ ↦ (s / lam) * Real.sqrt (s / μ)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma abs_sigmaTilde_eq {μ lam s σ : ℝ} (hμ : 0 < μ) (hs : 0 < s) (hlam : 0 < lam)
    (θ : ℝ) :
    (|(σ / lam) * Real.sqrt (s / μ)| ≤ θ ↔ |σ| ≤ θ * lam * Real.sqrt (μ / s)) ∧
    (|(σ / lam) * Real.sqrt (s / μ)| < θ ↔ |σ| < θ * lam * Real.sqrt (μ / s)) ∧
    (θ ≤ |(σ / lam) * Real.sqrt (s / μ)| ↔ θ * lam * Real.sqrt (μ / s) ≤ |σ|) := by
  have h1 : 0 < Real.sqrt (s / μ) := Real.sqrt_pos.mpr (div_pos hs hμ)
  have h2 : 0 < Real.sqrt (μ / s) := Real.sqrt_pos.mpr (div_pos hμ hs)
  have hinv : Real.sqrt (s / μ) * Real.sqrt (μ / s) = 1 := by
    rw [Real.sqrt_div hs.le, Real.sqrt_div hμ.le]
    field_simp [(Real.sqrt_pos.mpr hμ).ne', (Real.sqrt_pos.mpr hs).ne']
  have habs : |(σ / lam) * Real.sqrt (s / μ)| = |σ| / (lam * Real.sqrt (μ / s)) := by
    rw [abs_mul, abs_div, abs_of_pos hlam, abs_of_pos h1]
    have heq : Real.sqrt (s / μ) = (Real.sqrt (μ / s))⁻¹ := eq_inv_of_mul_eq_one_left hinv
    rw [heq]; ring
  have hden : 0 < lam * Real.sqrt (μ / s) := mul_pos hlam h2
  rw [habs, div_le_iff₀ hden, div_lt_iff₀ hden, le_div_iff₀ hden]
  exact ⟨by rw [mul_assoc], by rw [mul_assoc], by rw [mul_assoc]⟩

private lemma excitFreq_phaseLocked_iff_of_le {μ lam s σ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hs : 0 < s) (hle4 : (s / lam) * Real.sqrt (s / μ) ≤ 4 * Real.sqrt 2 / 3) :
    ((∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ (s - μ) lam u = 0 ∧
        0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) 0 u.re u.im).det ∧
        (stuartLandauCubicCoRotJacobian μ σ (s - μ) 0 u.re u.im).trace < 0) ↔
      |σ| < lam * Real.sqrt (μ / s) *
          Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)) ∧
        ¬((s / lam) * Real.sqrt (s / μ) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |(σ / lam) * Real.sqrt (s / μ)| = 3 / (2 * Real.sqrt 2))) ∧
    (|σ| < lam * Real.sqrt (μ / s) *
          Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)) ∧
        ¬((s / lam) * Real.sqrt (s / μ) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |(σ / lam) * Real.sqrt (s / μ)| = 3 / (2 * Real.sqrt 2)) →
      ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ (s - μ) lam u = 0 ∧
        s / 2 < ‖u‖ ^ 2 ∧
        IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ (s - μ) lam) u) := by
  have hsum : 0 < μ + (s - μ) := by linarith
  have hreg := stuartLandauExcitFreq_coRot_pos_phaseLocked_region_iff hμ hsum hlam σ
  simp only [add_sub_cancel] at hreg
  set muTilde : ℝ := (s / lam) * Real.sqrt (s / μ)
  set sigmaTilde : ℝ := (σ / lam) * Real.sqrt (s / μ)
  have hmuT_pos : 0 < muTilde := by positivity
  have hrad_pos : 0 < 2 - muTilde ^ 2 / 4 := by
    have h4 : (4 * Real.sqrt 2 / 3) ^ 2 = (32 : ℝ) / 9 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq : muTilde ^ 2 ≤ 32 / 9 := by
      rw [← h4]; exact (sq_le_sq₀ hmuT_pos.le (by positivity)).mpr hle4
    linarith
  have hst_iff : stuartLandauFreqStableRegion muTilde sigmaTilde ↔
      |σ| < lam * Real.sqrt (μ / s) * Real.sqrt (2 - muTilde ^ 2 / 4) := by
    rw [stuartLandauFreqStableRegion_iff]
    have hell_iff : muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1 ↔
        |sigmaTilde| < Real.sqrt (2 - muTilde ^ 2 / 4) := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hrad_pos.le]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [mul_comm (lam * Real.sqrt (μ / s)), ← mul_assoc,
      ← (abs_sigmaTilde_eq hμ hs hlam (Real.sqrt (2 - muTilde ^ 2 / 4))).2.1, ← hell_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim And.right fun ⟨hgt, _⟩ ↦ absurd hgt (not_lt.mpr hle4),
      fun h ↦ ⟨hmuT_pos, Or.inl ⟨hle4, h⟩⟩⟩
  refine ⟨hreg.1.trans (and_congr_left' hst_iff), fun ⟨hbd, hnc⟩ ↦ ?_⟩
  exact hreg.2.1 ⟨hst_iff.mpr hbd, hnc⟩

/-- **Section 4.5 Item 2 (`γ = 0`)**: for `0 < μ`, `0 < lam`, and `0 < s := μ + ε` with
`μ̃(s) = (s / lam) √(s / μ) ≤ 4 √2 / 3`, a hyperbolic phase-locked equilibrium (`det J > 0`,
`tr J < 0`) exists iff `|σ| < lam √(μ / s) √(2 - μ̃(s)^2 / 4)` away from the cusp
`(μ̃, |σ̃|) = (3 √3 / (2 √2), 3 / (2 √2))` (and without cusp proviso whenever `μ̃(s) < 3 √3 /
(2 √2)`, in particular for `∀ᶠ s in 𝓝[>] 0`). Moreover, the ratio of the exact threshold to
`lam √(μ / s) √2` tends to `1` as `s → 0⁺`. -/
theorem stuartLandauFreq_phaseLocked_range_asymptotic {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (∀ {s σ : ℝ}, 0 < s → (s / lam) * Real.sqrt (s / μ) ≤ 4 * Real.sqrt 2 / 3 →
      ((∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ (s - μ) lam u = 0 ∧
          0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) 0 u.re u.im).det ∧
          (stuartLandauCubicCoRotJacobian μ σ (s - μ) 0 u.re u.im).trace < 0) ↔
        |σ| < lam * Real.sqrt (μ / s) *
            Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)) ∧
          ¬((s / lam) * Real.sqrt (s / μ) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
            |(σ / lam) * Real.sqrt (s / μ)| = 3 / (2 * Real.sqrt 2))) ∧
      (|σ| < lam * Real.sqrt (μ / s) *
            Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)) ∧
          ¬((s / lam) * Real.sqrt (s / μ) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
            |(σ / lam) * Real.sqrt (s / μ)| = 3 / (2 * Real.sqrt 2)) →
        ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ (s - μ) lam u = 0 ∧
          s / 2 < ‖u‖ ^ 2 ∧
          IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ (s - μ) lam) u)) ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ σ : ℝ,
      ((∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ (s - μ) lam u = 0 ∧
          0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) 0 u.re u.im).det ∧
          (stuartLandauCubicCoRotJacobian μ σ (s - μ) 0 u.re u.im).trace < 0) ↔
        |σ| < lam * Real.sqrt (μ / s) *
          Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4))) ∧
      (|σ| < lam * Real.sqrt (μ / s) *
          Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)) →
        ∃ u : ℂ, stuartLandauExcitFreqCoRotField μ σ (s - μ) lam u = 0 ∧
          s / 2 < ‖u‖ ^ 2 ∧
          IsLocallyAsymptoticallyStable (stuartLandauExcitFreqCoRotField μ σ (s - μ) lam) u)) ∧
    Tendsto (fun s : ℝ ↦
      (lam * Real.sqrt (μ / s) * Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4))) /
        (lam * Real.sqrt (μ / s) * Real.sqrt 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine ⟨fun hs hle4 ↦ excitFreq_phaseLocked_iff_of_le hμ hlam hs hle4, ?_, ?_⟩
  · have htip_lt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < 4 * Real.sqrt 2 / 3 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
        rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num)]; norm_num
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_muTilde_zero).eventually (Iio_mem_nhds (by positivity :
        (0 : ℝ) < 3 * Real.sqrt 3 / (2 * Real.sqrt 2)))] with s hs hlt_tip
    intro σ
    obtain ⟨h1, h2⟩ :=
      excitFreq_phaseLocked_iff_of_le hμ hlam (mem_Ioi.mp hs) (hlt_tip.le.trans htip_lt.le)
    have hnc : ¬((s / lam) * Real.sqrt (s / μ) = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
        |(σ / lam) * Real.sqrt (s / μ)| = 3 / (2 * Real.sqrt 2)) :=
      fun ⟨heq, _⟩ ↦ (mem_Iio.mp hlt_tip).ne heq
    exact ⟨h1.trans ⟨And.left, fun h ↦ ⟨h, hnc⟩⟩, fun h ↦ h2 ⟨h, hnc⟩⟩
  · have hlim : Tendsto (fun s : ℝ ↦
        Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)) / Real.sqrt 2)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h2 : Tendsto (fun s : ℝ ↦
          Real.sqrt (2 - (((s / lam) * Real.sqrt (s / μ)) ^ 2 / 4)))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 2)) :=
        (Real.continuous_sqrt.tendsto 2).comp <| by
          simpa using tendsto_const_nhds.sub (((tendsto_muTilde_zero).pow 2).div_const 4)
      simpa [div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'] using
        h2.div_const (Real.sqrt 2)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hk : lam * Real.sqrt (μ / s) ≠ 0 :=
      (mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ hs_pos))).ne'
    rw [mul_div_mul_left _ _ hk]

private lemma cubic_openStrip_no_tripleRoot_of_small {muTilde sigmaTilde γ : ℝ}
    (hmu : 0 < muTilde) (hstrip : |sigmaTilde - muTilde * γ| < 1)
    (hmu_small : |γ| < Real.sqrt 3 →
      muTilde ^ 2 * (1 + γ ^ 2) * 8 < (3 - Real.sqrt 3 * |γ|) ^ 3) :
    ∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      1 < p.1 ^ 2 + p.2 ^ 2 ∧
      IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p := by
  rcases (stuartLandauCubic_openStrip_eq_and_tripleRoot hmu hstrip).2 with
    ⟨p, hp, hnorm, _, _, hlas⟩ | ⟨xc, hxc, htrip, _, hg_hi⟩
  · exact ⟨p, hp, hnorm, hlas⟩
  · exfalso
    let a3 : ℝ := muTilde ^ 2 * (1 + γ ^ 2)
    have h0 := htrip 0; have h1 := htrip 1; have hm1 := htrip (-1)
    have ha3_xc : a3 * xc ^ 3 = 1 := by dsimp [a3] at *; linear_combination h0
    have ha2 : -2 * muTilde * (muTilde + γ * sigmaTilde) = -3 * a3 * xc := by
      dsimp [a3] at *; linear_combination (1 / 2 : ℝ) * (h1 + hm1 - 2 * h0)
    have ha1 : muTilde ^ 2 + sigmaTilde ^ 2 = 3 * a3 * xc ^ 2 := by
      dsimp [a3] at *; linear_combination (1 / 2 : ℝ) * (h1 - hm1)
    have hgs : γ * sigmaTilde = muTilde * ((3 / 2) * (1 + γ ^ 2) * xc - 1) :=
      mul_left_cancel₀ hmu.ne' (by dsimp [a3] at ha2; linear_combination -(1 / 2 : ℝ) * ha2)
    have hrel : a3 * ((3 * xc - 2) ^ 2 - 3 * γ ^ 2 * xc ^ 2) = 0 := by
      have hmul_g := congrArg (γ ^ 2 * ·) ha1; dsimp [a3] at *
      linear_combination 4 * hmul_g - 4 * congrArg (· ^ 2) hgs
    have hsq_eq : (3 * xc - 2) ^ 2 = 3 * γ ^ 2 * xc ^ 2 := by
      linarith [(mul_eq_zero.mp hrel).resolve_left (by dsimp [a3]; positivity)]
    have hlin : 3 * xc - 2 = Real.sqrt 3 * |γ| * xc := by
      refine (sq_eq_sq₀ (by linarith) (by positivity)).mp ?_
      rw [hsq_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    have h2 : (3 - Real.sqrt 3 * |γ|) * xc = 2 := by linarith
    have hpow : a3 * 8 = (3 - Real.sqrt 3 * |γ|) ^ 3 := by
      calc a3 * 8 = a3 * ((3 - Real.sqrt 3 * |γ|) * xc) ^ 3 := by rw [h2]; norm_num
        _ = (3 - Real.sqrt 3 * |γ|) ^ 3 * (a3 * xc ^ 3) := by ring
        _ = (3 - Real.sqrt 3 * |γ|) ^ 3 := by rw [ha3_xc, mul_one]
    have hlt := hmu_small hg_hi; dsimp [a3] at hpow; linarith

private lemma cubic_outsideStrip_las_of_small {muTilde sigmaTilde γ θ : ℝ} (hmu : 0 < muTilde)
    (hsigma : |sigmaTilde| ≤ θ)
    (hout : 1 ≤ |sigmaTilde - muTilde * γ|) (hmu_quarter : muTilde ≤ 1 / 4)
    (hmu_gam : muTilde * |γ| ≤ 1 / 16)
    (hmu_half : muTilde ^ 2 * (1 + γ ^ 2) / 8 + muTilde * |γ| * θ / 2 < 1 - θ ^ 2 / 2) :
    ∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      1 / 2 < p.1 ^ 2 + p.2 ^ 2 ∧
      IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p := by
  let P : ℝ → ℝ := fun x ↦
    x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) - 1
  have hP_half : P (1 / 2) < 0 := by
    have hsq_b : (sigmaTilde - muTilde * γ * (1 / 2)) ^ 2 ≤ (θ + muTilde * |γ| / 2) ^ 2 := by
      have habs : |sigmaTilde - muTilde * γ * (1 / 2)| ≤ θ + muTilde * |γ| / 2 :=
        (abs_sub _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith)
      rw [← sq_abs (sigmaTilde - muTilde * γ * (1 / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq_c : (θ + muTilde * |γ| / 2) ^ 2 =
        θ ^ 2 + muTilde * |γ| * θ + muTilde ^ 2 * γ ^ 2 / 4 := by
      rw [← sq_abs γ]; ring
    dsimp [P]; linarith
  have hP_one : 0 ≤ P 1 := by
    dsimp [P]
    have h1 : 1 ≤ (sigmaTilde - muTilde * γ) ^ 2 :=
      (one_le_sq_iff_one_le_abs (sigmaTilde - muTilde * γ)).mpr hout
    linarith
  have hP_cont : ContinuousOn P (Icc (1 / 2) 1) := by dsimp [P]; fun_prop
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hP_cont ⟨hP_half.le, hP_one⟩
  have hx_gt : 1 / 2 < x := lt_of_le_of_ne hx_mem.1 fun heq ↦ by rw [← heq] at hx_eq; linarith
  have hx_root : x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) = 1 := by
    dsimp [P] at hx_eq; linarith
  obtain ⟨hp_eq, hp_norm⟩ := stuartLandauCubicEqParam_is_eq_of_ellipse hx_root
  let p := stuartLandauCubicEqParam muTilde sigmaTilde γ x
  have htr : (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace < 0 := by
    rw [stuartLandauCubicJacobian_trace, hp_norm]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hdet : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det := by
    rw [stuartLandauCubicJacobian_det, hp_norm]
    have hs_ge : 15 / 16 ≤ |sigmaTilde| := by
      have htr1 : |sigmaTilde - muTilde * γ| ≤ |sigmaTilde| + |muTilde * γ| :=
        abs_sub sigmaTilde (muTilde * γ)
      rw [abs_mul, abs_of_pos hmu] at htr1; linarith
    have h1x_bd : -(1 : ℝ) ≤ (1 - x) * (1 - 3 * x) := by
      have h1 : 0 ≤ 1 - x := by linarith [hx_mem.2]
      have h2 : 1 - x ≤ 1 / 2 := by linarith [hx_mem.1]
      have h3 : -2 ≤ 1 - 3 * x := by linarith [hx_mem.2]
      nlinarith
    have hfirst : -1 / 16 ≤ muTilde ^ 2 * (1 - x) * (1 - 3 * x) := by
      have hm2 : muTilde ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg muTilde]
    have hcross : |4 * sigmaTilde * (muTilde * γ * x)| ≤ (1 / 4) * |sigmaTilde| := by
      have hx0 : 0 ≤ x := by linarith [hx_mem.1]
      have hmg : |muTilde * γ * x| ≤ 1 / 16 := by
        rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_nonneg hx0]
        nlinarith [hx_mem.2, abs_nonneg γ]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [mul_le_mul_of_nonneg_left hmg (abs_nonneg sigmaTilde)]
    have hsecond :
        165 / 256 ≤ (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x) := by
      have hid : (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x) =
          sigmaTilde ^ 2 - 4 * sigmaTilde * (muTilde * γ * x) + 3 * (muTilde * γ * x) ^ 2 := by ring
      have hle := (abs_le.mp hcross).2
      have hsq_s : sigmaTilde ^ 2 = |sigmaTilde| ^ 2 := (sq_abs _).symm
      nlinarith [sq_nonneg (muTilde * γ * x), sq_nonneg (|sigmaTilde| - 15 / 16)]
    linarith
  exact ⟨p, hp_eq, by rwa [hp_norm],
    isLocallyAsymptoticallyStable_stuartLandauCubic_of_det_pos_trace_neg hp_eq hdet htr⟩

private lemma cubic_outside_half_contradiction {muTilde sigmaTilde γ θ : ℝ} (hmu : 0 < muTilde)
    (hθ : Real.sqrt 2 < θ) (hsigma : θ ≤ |sigmaTilde|)
    (hmu_s1 : 2 * muTilde * (|γ| + 1) < θ - Real.sqrt 2)
    (hmu_s2 : 4 * muTilde < ((θ - 1 / Real.sqrt 2) / (|γ| + 1)) ^ 3)
    {x : ℝ} (hx_ge : 1 / 2 ≤ x)
    (hx_eq : x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) = 1) :
    False := by
  have hx_pos : 0 < x := by linarith
  have h1 : x * (sigmaTilde - muTilde * γ * x) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx_pos.le (mul_nonneg (sq_nonneg muTilde) (sq_nonneg (1 - x)))]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases le_or_gt x 2 with hx2 | hx2
  · have hsq : (sigmaTilde - muTilde * γ * x) ^ 2 ≤ 2 := by nlinarith
    have habs : |sigmaTilde - muTilde * γ * x| ≤ Real.sqrt 2 :=
      calc |sigmaTilde - muTilde * γ * x|
          = Real.sqrt ((sigmaTilde - muTilde * γ * x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq
    have htri : |sigmaTilde| ≤ |sigmaTilde - muTilde * γ * x| + |muTilde * γ * x| := by
      have := abs_add_le (sigmaTilde - muTilde * γ * x) (muTilde * γ * x)
      simpa only [sub_add_cancel] using this
    have hmx : |muTilde * γ * x| ≤ 2 * muTilde * (|γ| + 1) := by
      rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_pos hx_pos]
      have hmul : muTilde * |γ| * x ≤ muTilde * |γ| * 2 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith [hmu.le]
    linarith
  · have hsq : (sigmaTilde - muTilde * γ * x) ^ 2 ≤ 1 / 2 := by nlinarith
    have habs : |sigmaTilde - muTilde * γ * x| ≤ 1 / Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((sigmaTilde - muTilde * γ * x) ^ 2) ≤ Real.sqrt (1 / 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have htri : |sigmaTilde| ≤ |sigmaTilde - muTilde * γ * x| + |muTilde * γ * x| := by
      have := abs_add_le (sigmaTilde - muTilde * γ * x) (muTilde * γ * x)
      simpa only [sub_add_cancel] using this
    have hpos_diff : 0 < θ - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < Real.sqrt 2 :=
        (div_lt_iff₀ hsqrt2_pos).mpr (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num)
      linarith
    have hlow : (θ - 1 / Real.sqrt 2) / (|γ| + 1) ≤ muTilde * x := by
      rw [div_le_iff₀ (by positivity)]
      have hmx : |muTilde * γ * x| = |γ| * (muTilde * x) := by
        rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_pos hx_pos]; ring
      nlinarith [abs_nonneg γ]
    have hpow : ((θ - 1 / Real.sqrt 2) / (|γ| + 1)) ^ 3 ≤ (muTilde * x) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlow 3
    have hx_quad : x ^ 2 / 4 ≤ (1 - x) ^ 2 := by nlinarith
    have h2 : muTilde ^ 2 * x * (1 - x) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hx_pos.le (sq_nonneg (sigmaTilde - muTilde * γ * x))]
    have h3 : (muTilde * x) ^ 3 ≤ 4 * muTilde := by
      have hmul := mul_le_mul_of_nonneg_left hx_quad (mul_nonneg (sq_nonneg muTilde) hx_pos.le)
      have hid1 : muTilde ^ 2 * x * (x ^ 2 / 4) = (muTilde ^ 2 * x ^ 3) / 4 := by ring
      have hlt4 : muTilde ^ 2 * x ^ 3 ≤ 4 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hlt4 hmu.le,
        show (muTilde * x) ^ 3 = muTilde * (muTilde ^ 2 * x ^ 3) by ring]
    linarith

private lemma cubic_outside_det_pos_of_small {muTilde sigmaTilde γ θ x : ℝ} (hmu : 0 < muTilde)
    (hθ : Real.sqrt 2 < θ) (hsig_ge : θ ≤ |sigmaTilde|) (hm_half : muTilde ≤ 1 / 2)
    (hmg : muTilde * |γ| ≤ 1 / 4) (hx_nn : 0 ≤ x) (hx_lt : x < 1 / 2) :
    0 < muTilde ^ 2 * (1 - x) * (1 - 3 * x) +
      (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1x : -(1 : ℝ) ≤ (1 - x) * (1 - 3 * x) := by
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : -1 ≤ 1 - 3 * x := by linarith
    nlinarith
  have hfirst : -1 / 4 ≤ muTilde ^ 2 * (1 - x) * (1 - 3 * x) := by
    have hm2 : muTilde ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg muTilde]
  have hcross : |4 * sigmaTilde * (muTilde * γ * x)| ≤ (1 / 2) * |sigmaTilde| := by
    have hmx : |muTilde * γ * x| ≤ 1 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hmu, abs_of_nonneg hx_nn]
      nlinarith [abs_nonneg γ]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [mul_le_mul_of_nonneg_left hmx (abs_nonneg sigmaTilde)]
  have hsig_sq : 2 < |sigmaTilde| ^ 2 := by
    have : Real.sqrt 2 < |sigmaTilde| := hθ.trans_le hsig_ge
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      (sq_lt_sq₀ hsqrt2_pos.le (abs_nonneg _)).mpr this
  have hsig_gt1 : 1 ≤ |sigmaTilde| := by nlinarith [abs_nonneg sigmaTilde]
  have hsecond : 1 < (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x) := by
    have hid : (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x) =
        sigmaTilde ^ 2 - 4 * sigmaTilde * (muTilde * γ * x) + 3 * (muTilde * γ * x) ^ 2 := by ring
    have hle := (abs_le.mp hcross).2
    have hsq_s : sigmaTilde ^ 2 = |sigmaTilde| ^ 2 := (sq_abs _).symm
    nlinarith [sq_nonneg (muTilde * γ * x)]
  linarith [hfirst, hsecond]

/-- **Section 4.5 Item 2 (`γ ∈ ℝ`)**: exact asymptotic phase-locked detuning range `√2` as
`s := μ + ε → 0⁺` for ALL `γ : ℝ`, `0 < μ`, `0 < lam`:
1. Whenever `0 ≤ θ < √2`, eventually as `s → 0⁺`, EVERY `σ` with `|σ| ≤ θ lam √(μ / s)` admits a
   locally asymptotically stable equilibrium `u` of `stuartLandauCubicCoRotField μ σ (s - μ) lam γ`
   with `s / 2 < ‖u‖^2`;
2. Whenever `√2 < θ`, eventually as `s → 0⁺`, for EVERY `σ` with `θ lam √(μ / s) ≤ |σ|` and every
   equilibrium `u` of `stuartLandauCubicCoRotField μ σ (s - μ) lam γ`, we have `‖u‖^2 < s / 2`,
   `0 < tr J`, `0 < det J`, and `¬ IsLyapunovStable`. -/
theorem stuartLandauCubic_phaseLocked_range_asymptotic (γ : ℝ) {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) :
    (∀ θ : ℝ, 0 ≤ θ → θ < Real.sqrt 2 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, |σ| ≤ θ * lam * Real.sqrt (μ / s) →
        ∃ u : ℂ, stuartLandauCubicCoRotField μ σ (s - μ) lam γ u = 0 ∧
          s / 2 < ‖u‖ ^ 2 ∧
          IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ σ (s - μ) lam γ) u) ∧
    (∀ θ : ℝ, Real.sqrt 2 < θ →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, θ * lam * Real.sqrt (μ / s) ≤ |σ| →
        ∀ u : ℂ, stuartLandauCubicCoRotField μ σ (s - μ) lam γ u = 0 →
          ‖u‖ ^ 2 < s / 2 ∧
          0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) γ u.re u.im).trace ∧
          0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) γ u.re u.im).det ∧
          ¬ IsLyapunovStable (stuartLandauCubicCoRotField μ σ (s - μ) lam γ) u) := by
  refine ⟨fun θ hθ0 hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · have h3_pos : ∀ hg : |γ| < Real.sqrt 3, 0 < 3 - Real.sqrt 3 * |γ| := fun hg ↦ by
      have hmul : Real.sqrt 3 * |γ| < Real.sqrt 3 * Real.sqrt 3 :=
        mul_lt_mul_of_pos_left hg (Real.sqrt_pos.mpr (by norm_num))
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    let cTrip : ℝ := if |γ| < Real.sqrt 3 then
        Real.sqrt ((3 - Real.sqrt 3 * |γ|) ^ 3 / (8 * (1 + γ ^ 2))) else 1
    have hcTrip : 0 < cTrip := by
      dsimp [cTrip]; split_ifs with hg
      · exact Real.sqrt_pos.mpr (div_pos (pow_pos (h3_pos hg) 3) (by positivity))
      · exact one_pos
    have hδ : 0 < 1 - θ ^ 2 / 2 := by
      have : θ ^ 2 < 2 := by
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
          (sq_lt_sq₀ hθ0 (Real.sqrt_nonneg 2)).mpr hθ
      linarith only [this]
    let M₁ : ℝ := min cTrip (min (1 / 4) (1 / (16 * (|γ| + 1))))
    let M₂ : ℝ := (1 - θ ^ 2 / 2) / ((1 + γ ^ 2) / 8 + |γ| * θ / 2 + 1)
    let M : ℝ := min M₁ (min 1 M₂)
    have hM : 0 < M := by positivity
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_muTilde_zero).eventually (Iio_mem_nhds hM)] with s hs hlt
    intro σ hσ
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hsum : 0 < μ + (s - μ) := by linarith only [hs_pos]
    set muTilde : ℝ := (s / lam) * Real.sqrt (s / μ)
    set sigmaTilde : ℝ := (σ / lam) * Real.sqrt (s / μ)
    have hmuT_pos : 0 < muTilde := by positivity
    have hmuT_lt : muTilde < M := mem_Iio.mp hlt
    have hsig_le : |sigmaTilde| ≤ θ := (abs_sigmaTilde_eq hμ hs_pos hlam θ).1.mpr hσ
    have hp_ex : ∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
        1 / 2 < p.1 ^ 2 + p.2 ^ 2 ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p := by
      by_cases hstrip : |sigmaTilde - muTilde * γ| < 1
      · obtain ⟨p, hp, hnorm, hlas⟩ := cubic_openStrip_no_tripleRoot_of_small hmuT_pos hstrip
            fun hg ↦ by
          have hlt_trip : muTilde < cTrip :=
            hmuT_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have hc_eq : cTrip = Real.sqrt ((3 - Real.sqrt 3 * |γ|) ^ 3 / (8 * (1 + γ ^ 2))) :=
            ite_eq_left_iff.mpr fun hng ↦ absurd hg hng
          rw [hc_eq] at hlt_trip
          have hsq := (sq_lt_sq₀ hmuT_pos.le (Real.sqrt_nonneg _)).mpr hlt_trip
          rw [Real.sq_sqrt (div_nonneg (pow_nonneg (h3_pos hg).le 3) (by positivity)),
            lt_div_iff₀ (by positivity)] at hsq
          linarith only [hsq]
        exact ⟨p, hp, by linarith only [hnorm], hlas⟩
      · push Not at hstrip
        have hq14 : muTilde ≤ 1 / 4 :=
          hmuT_lt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hgam : muTilde * |γ| ≤ 1 / 16 := by
          have hle : muTilde ≤ 1 / (16 * (|γ| + 1)) :=
            hmuT_lt.le.trans ((min_le_left _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _)))
          have hmul : muTilde * (16 * (|γ| + 1)) ≤ 1 :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (|γ| + 1))).mp hle
          have h1 : 16 * (muTilde * |γ|) ≤ muTilde * (16 * (|γ| + 1)) := by
            rw [show muTilde * (16 * (|γ| + 1)) = 16 * (muTilde * |γ|) + 16 * muTilde by ring]
            linarith only [hmuT_pos]
          linarith only [hmul, h1]
        have hhalf : muTilde ^ 2 * (1 + γ ^ 2) / 8 + muTilde * |γ| * θ / 2 < 1 - θ ^ 2 / 2 := by
          have hle1 : muTilde ≤ 1 := hmuT_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hlt2 : muTilde < M₂ :=
            hmuT_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          have hlin : muTilde * ((1 + γ ^ 2) / 8 + |γ| * θ / 2 + 1) < 1 - θ ^ 2 / 2 := by
            dsimp [M₂] at hlt2; rwa [lt_div_iff₀ (by positivity)] at hlt2
          have hm2 : muTilde ^ 2 ≤ muTilde := by nlinarith only [hmuT_pos, hle1]
          have h1 : muTilde ^ 2 * (1 + γ ^ 2) / 8 ≤ muTilde * (1 + γ ^ 2) / 8 := by
            rw [mul_div_assoc, mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hm2 (by positivity)
          have hid : muTilde * ((1 + γ ^ 2) / 8 + |γ| * θ / 2 + 1) =
              muTilde * (1 + γ ^ 2) / 8 + muTilde * |γ| * θ / 2 + muTilde := by ring
          linarith only [hmuT_pos, h1, hlin, hid]
        exact cubic_outsideStrip_las_of_small hmuT_pos hsig_le hstrip hq14 hgam hhalf
    obtain ⟨p, _, hp_norm, hp_las⟩ := hp_ex
    let u : ℂ := (Real.sqrt s : ℂ) * ⟨p.1, p.2⟩
    obtain ⟨_, _, _, hu_norm⟩ := complex_mul_sqrt_pair hs_pos p
    have hlas_u : IsLocallyAsymptoticallyStable
        (stuartLandauCubicCoRotField μ σ (s - μ) lam γ) u := by
      have h := isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_iff
        hμ hsum hlam σ γ ⟨p.1, p.2⟩
      simp only [add_sub_cancel] at h
      exact h.mpr hp_las
    exact ⟨u, hlas_u.apply_eq_zero, by rw [hu_norm]; nlinarith only [hs_pos, hp_norm], hlas_u⟩
  · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpos_diff1 : 0 < θ - Real.sqrt 2 := sub_pos.mpr hθ
    have hpos_diff2 : 0 < θ - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < Real.sqrt 2 :=
        (div_lt_iff₀ hsqrt2_pos).mpr (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num)
      linarith only [this, hθ]
    let M : ℝ := min ((θ - Real.sqrt 2) / (2 * (|γ| + 1)))
      (min (((θ - 1 / Real.sqrt 2) / (|γ| + 1)) ^ 3 / 4) (min (1 / 2) (1 / (4 * (|γ| + 1)))))
    have hM : 0 < M := by positivity
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_muTilde_zero).eventually (Iio_mem_nhds hM)] with s hs hlt
    intro σ hσ u hu_eq
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hsum : 0 < μ + (s - μ) := by linarith only [hs_pos]
    set muTilde : ℝ := (s / lam) * Real.sqrt (s / μ)
    set sigmaTilde : ℝ := (σ / lam) * Real.sqrt (s / μ)
    have hmuT_pos : 0 < muTilde := by positivity
    have hmuT_lt : muTilde < M := mem_Iio.mp hlt
    have hsig_ge : θ ≤ |sigmaTilde| := (abs_sigmaTilde_eq hμ hs_pos hlam θ).2.2.mpr hσ
    have hp_eq := (cubicCoRotField_pos_eq_zero_iff hμ hsum hlam σ γ u).mp hu_eq
    simp only [add_sub_cancel] at hp_eq
    obtain ⟨hx_eq, _⟩ := (stuartLandauCubicPlanarField_eq_zero_iff muTilde sigmaTilde γ _).mp hp_eq
    have hs1 : 2 * muTilde * (|γ| + 1) < θ - Real.sqrt 2 := by
      have h1 : muTilde < (θ - Real.sqrt 2) / (2 * (|γ| + 1)) :=
        hmuT_lt.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ (by positivity)] at h1; linarith only [h1]
    have hs2 : 4 * muTilde < ((θ - 1 / Real.sqrt 2) / (|γ| + 1)) ^ 3 := by
      have h1 : muTilde < ((θ - 1 / Real.sqrt 2) / (|γ| + 1)) ^ 3 / 4 :=
        hmuT_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [h1]
    have hx_lt : (u.re / Real.sqrt s) ^ 2 + (u.im / Real.sqrt s) ^ 2 < 1 / 2 := by
      by_contra hge
      exact cubic_outside_half_contradiction hmuT_pos hθ hsig_ge hs1 hs2 (not_lt.mp hge) hx_eq
    have hu_lt : ‖u‖ ^ 2 < s / 2 := by
      rw [norm_sq_div_eq hs_pos, div_lt_iff₀ hs_pos] at hx_lt; linarith only [hx_lt]
    have htr_p : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ
        (u.re / Real.sqrt s) (u.im / Real.sqrt s)).trace := by
      rw [stuartLandauCubicJacobian_trace]
      exact mul_pos (by positivity) (by linarith only [hx_lt])
    have hdet_p : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ
        (u.re / Real.sqrt s) (u.im / Real.sqrt s)).det := by
      rw [stuartLandauCubicJacobian_det]
      have hm_half : muTilde ≤ 1 / 2 :=
        hmuT_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hmg : muTilde * |γ| ≤ 1 / 4 := by
        have hle : muTilde ≤ 1 / (4 * (|γ| + 1)) :=
          hmuT_lt.le.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))
        have hmul : muTilde * (4 * (|γ| + 1)) ≤ 1 :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|γ| + 1))).mp hle
        have h1 : 4 * (muTilde * |γ|) ≤ muTilde * (4 * (|γ| + 1)) := by
          rw [show muTilde * (4 * (|γ| + 1)) = 4 * (muTilde * |γ|) + 4 * muTilde by ring]
          linarith only [hmuT_pos]
        linarith only [hmul, h1]
      exact cubic_outside_det_pos_of_small hmuT_pos hθ hsig_ge hm_half hmg (by positivity) hx_lt
    have htr_u : 0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) γ u.re u.im).trace := by
      have h := cubicCoRotJacobian_trace_eq hμ hsum hlam σ γ u
      simp only [add_sub_cancel] at h; rw [h]
      exact mul_pos (div_pos hs_pos hmuT_pos) htr_p
    have hdet_u : 0 < (stuartLandauCubicCoRotJacobian μ σ (s - μ) γ u.re u.im).det := by
      have h := cubicCoRotJacobian_det_eq hμ hsum hlam σ γ u
      simp only [add_sub_cancel] at h; rw [h]
      exact mul_pos (by positivity) hdet_p
    have hnot_stab_p :
        ¬ IsLyapunovStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ)
          (u.re / Real.sqrt s, u.im / Real.sqrt s) :=
      not_isLyapunovStable_stuartLandauCubic_of_source hp_eq htr_p hdet_p
    have hnot_stab_u : ¬ IsLyapunovStable (stuartLandauCubicCoRotField μ σ (s - μ) lam γ) u := by
      intro hs_u
      have heq := (isLyapunovStable_stuartLandauCubicCoRot_iff hμ hsum hlam σ γ
        ⟨u.re / Real.sqrt s, u.im / Real.sqrt s⟩).mp
      simp only [add_sub_cancel, complex_eq_sqrt_mul_div hs_pos] at heq
      exact hnot_stab_p (heq hs_u)
    exact ⟨hu_lt, htr_u, hdet_u, hnot_stab_u⟩

/-- **Refutation of the printed Section 4.5 Item 2 asymptotic range**:
1. At `(μ, ε, lam, γ, σ) = (1, -3 / 4, 1, 0, 1)`, `0 < μ + ε` and `σ = 1` exceeds the printed
   bound `lam √((μ + ε) / μ) √2 = √2 / 2`, yet `stuartLandauCubicCoRotField 1 1 (-3 / 4) 1 0`
   still admits a locally asymptotically stable equilibrium;
2. For all `0 < μ`, `0 < lam`, the printed bound `lam √(s / μ) √2 → 0` as `s → 0⁺`, whereas the
   true asymptotic bound `lam √(μ / s) √2 → +∞`. -/
theorem stuartLandauCubic_phaseLocked_range_erratum_witness :
    (0 < (1 : ℝ) + (-3 / 4) ∧
      (1 : ℝ) * Real.sqrt ((1 + (-3 / 4 : ℝ)) / 1) * Real.sqrt 2 < (1 : ℝ) ∧
      ∃ u : ℂ, stuartLandauCubicCoRotField 1 1 (-3 / 4) 1 0 u = 0 ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField 1 1 (-3 / 4) 1 0) u) ∧
    (∀ {μ lam : ℝ}, 0 < μ → 0 < lam →
      Tendsto (fun s : ℝ ↦ lam * Real.sqrt (s / μ) * Real.sqrt 2) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ lam * Real.sqrt (μ / s) * Real.sqrt 2) (𝓝[>] (0 : ℝ)) atTop) := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, fun {μ lam} hμ hlam ↦ ⟨?_, ?_⟩⟩
  · have hval : (1 : ℝ) * Real.sqrt ((1 + (-3 / 4 : ℝ)) / 1) * Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [show (1 + (-3 / 4 : ℝ)) / 1 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [hval]
    have hlt2 : Real.sqrt 2 < 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
        rw [Real.sq_sqrt (by norm_num)]; norm_num)
    linarith
  · obtain ⟨⟨u, ⟨hu_norm, heq⟩, _⟩, hstab⟩ := stuartLandauExcitFreq_pos_unique_large_eq_stable
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 + (-3 / 4))
      (by norm_num : (0 : ℝ) < 1) (σ := 1) (by
        rw [show ((1 : ℝ) / 1) * Real.sqrt ((1 + (-3 / 4 : ℝ)) / 1) = 1 / 2 by
          rw [show (1 + (-3 / 4 : ℝ)) / 1 = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
        norm_num)
    have hfun : stuartLandauExcitFreqCoRotField 1 1 (-3 / 4) 1 =
        stuartLandauCubicCoRotField 1 1 (-3 / 4) 1 0 :=
      funext (stuartLandauExcitFreqCoRotField_eq_cubic_zero 1 1 (-3 / 4) 1)
    have hlas := hstab u hu_norm heq
    rw [hfun] at heq hlas
    exact ⟨u, heq, hlas⟩
  · have hc : Continuous (fun s : ℝ ↦ lam * Real.sqrt (s / μ) * Real.sqrt 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hs_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
        (by filter_upwards [self_mem_nhdsWithin] with s hs
            exact mem_Ioi.mpr (Real.sqrt_pos.mpr (mem_Ioi.mp hs)))
    have hinv : Tendsto (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      hs_tend.inv_tendsto_nhdsGT_zero
    have hmul : Tendsto (fun s : ℝ ↦ (lam * Real.sqrt μ * Real.sqrt 2) * (Real.sqrt s)⁻¹)
        (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (by positivity) hinv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    rw [Real.sqrt_div hμ.le, div_eq_mul_inv]; ring

end AsymptoticPhaseLockedRange

end Papers.arxiv_2602_12434

end
