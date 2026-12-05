module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_02718.LowEnergyAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Attractive Square Well: Exact Transfer Matrix, Threshold Clock, and Dwell Comparison

Explicit solution, low-energy threshold laws, and interior dwell-time comparison for the
one-dimensional attractive square well `V(x) = -V₀` on `(0, a)` (`V₀ > 0, a > 0`).

## Main declarations

* `Papers.arxiv_2606_02718.transferMatrix_squareWell`,
  `Papers.arxiv_2606_02718.transFactor_squareWell`, `Papers.arxiv_2606_02718.swPeresClock_eq`,
  `Papers.arxiv_2606_02718.thrLength_squareWell`,
  `Papers.arxiv_2606_02718.excThrLength_squareWell`: exact transfer matrix, `eq:tauP-exact`,
  `ℓ_thr = cot(κ a) / κ`, and half-bound `ℓ̃_thr = -a / 8`.
* `Papers.arxiv_2606_02718.swPeresClock_threshold_generic`,
  `Papers.arxiv_2606_02718.swSubtractedClock_isBigO_sqrt`,
  `Papers.arxiv_2606_02718.swPeresClock_threshold_halfbound`,
  `Papers.arxiv_2606_02718.swTransFactor_threshold_expansion`: generic and half-bound threshold
  expansions (`eq:tauP-threshold`--`eq:amp-threshold-expansion`).
* `Papers.arxiv_2606_02718.swDwellTime_eq`,
  `Papers.arxiv_2606_02718.swDwellTime_threshold_generic`,
  `Papers.arxiv_2606_02718.swDwellTime_threshold_halfbound`,
  `Papers.arxiv_2606_02718.swWignerDelay_eq_sub`: exact dwell time, threshold laws, and
  `τ_W(E) = τ_P(E) - a / (2 √E)`.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Section `\ref{sec:model}` (`\eqref{eq:V-squarewell}`--`\eqref{eq:Peres-def}`),
  Section `\ref{sec:squarewell}` (`\eqref{eq:tauP-exact}`--`\eqref{eq:amp-threshold-expansion}`),
  and Section `\ref{sec:comparison}` (`\eqref{eq:psiII-def}`--`\eqref{eq:tauW-tauP}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_02718

open Asymptotics Complex Filter MeasureTheory Set Topology

public section

private lemma swKappa_pos {V₀ : ℝ} (hV₀ : 0 < V₀) : 0 < swKappa V₀ := by
  rw [swKappa_apply]; exact Real.sqrt_pos.mpr hV₀

private lemma swKappa_sq {V₀ : ℝ} (hV₀ : 0 ≤ V₀) : swKappa V₀ ^ 2 = V₀ := by
  rw [swKappa_apply, Real.sq_sqrt hV₀]

private lemma swWaveK_pos {E : ℝ} (hE : 0 < E) : 0 < swWaveK E := by
  rw [swWaveK_apply]; exact Real.sqrt_pos.mpr hE

private lemma swWaveK_sq {E : ℝ} (hE : 0 ≤ E) : swWaveK E ^ 2 = E := by
  rw [swWaveK_apply, Real.sq_sqrt hE]

private lemma swWaveQ_pos {V₀ E : ℝ} (h : 0 < E + V₀) : 0 < swWaveQ V₀ E := by
  rw [swWaveQ_apply]; exact Real.sqrt_pos.mpr h

private lemma swWaveQ_sq {V₀ E : ℝ} (h : 0 ≤ E + V₀) : swWaveQ V₀ E ^ 2 = E + V₀ := by
  rw [swWaveQ_apply, Real.sq_sqrt h]

private lemma cos_sq_eq_one_of_sin_eq_zero {x : ℝ} (hsin : Real.sin x = 0) :
    Real.cos x ^ 2 = 1 := by
  have h := Real.sin_sq_add_cos_sq x; rw [hsin] at h; linarith

/-! ### 1. Square-Well ODE Matching and Transfer Matrix (`eq:t-squarewell`, `eq:Peres-def`) -/

/-- The attractive square-well potential `squareWellPotential V₀ a` is compactly supported on
`[0, a]` and integrable for any `0 ≤ a`. -/
theorem isCompactPotential_squareWell (V₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsCompactPotential a (squareWellPotential V₀ a) := by
  refine isCompactPotential_iff.mpr ⟨ha, ?_, fun x hx ↦ ?_⟩
  · have hconst : IntegrableOn (fun _ : ℝ ↦ -V₀) (Icc 0 a) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    refine hconst.congr_fun_ae ?_
    have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp)
    have haea : ∀ᵐ x ∂volume, x ≠ a := mem_ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae (hae0.and haea),
      ae_restrict_mem measurableSet_Icc] with x hxne hx
    have hxoo : x ∈ Ioo 0 a := ⟨lt_of_le_of_ne hx.1 hxne.1.symm, lt_of_le_of_ne hx.2 hxne.2⟩
    rw [squareWellPotential_apply, ite_eq_left_iff.mpr (fun h ↦ (h hxoo).elim)]
  · rw [squareWellPotential_apply,
      ite_eq_right_iff.mpr (fun hmem ↦ (hx (Ioo_subset_Icc_self hmem)).elim)]

private lemma isSchrodingerSolOn_squareWell_trig {V₀ a : ℝ} (hV₀ : 0 < V₀) (_ha : 0 ≤ a)
    (k : ℝ) (c₀ c₁ : ℂ) :
    let q : ℝ := Real.sqrt (k ^ 2 + V₀)
    let ψ : ℝ → ℂ := fun x ↦
      c₀ * Complex.cos ((q : ℂ) * (x : ℂ)) + (c₁ / (q : ℂ)) * Complex.sin ((q : ℂ) * (x : ℂ))
    let ψ' : ℝ → ℂ := fun x ↦
      -c₀ * (q : ℂ) * Complex.sin ((q : ℂ) * (x : ℂ)) + c₁ * Complex.cos ((q : ℂ) * (x : ℂ))
    TitchmarshWeyl.IsSchrodingerSolOn (squareWellPotential V₀ a) ((k : ℂ) ^ 2) ψ ψ' (Icc 0 a) := by
  intro q ψ ψ'
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq_pos.ne'
  have hq_sq : (q : ℂ) ^ 2 = ((k ^ 2 + V₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ (q : ℂ) * (t : ℂ)) (q : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul (q : ℂ)
    have hcos := (Complex.hasDerivAt_cos ((q : ℂ) * (x : ℂ))).comp x harg
    have hsin := (Complex.hasDerivAt_sin ((q : ℂ) * (x : ℂ))).comp x harg
    exact ((hcos.const_mul c₀).add (hsin.const_mul (c₁ / (q : ℂ)))).congr_deriv
      (by dsimp [ψ']; field_simp [hq_ne])
  have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ' (-((q : ℂ) ^ 2) * ψ x) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ (q : ℂ) * (t : ℂ)) (q : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul (q : ℂ)
    have hcos := (Complex.hasDerivAt_cos ((q : ℂ) * (x : ℂ))).comp x harg
    have hsin := (Complex.hasDerivAt_sin ((q : ℂ) * (x : ℂ))).comp x harg
    exact ((hsin.const_mul (-c₀ * (q : ℂ))).add (hcos.const_mul c₁)).congr_deriv
      (by dsimp [ψ]; field_simp [hq_ne]; ring)
  have huniv : TitchmarshWeyl.IsSchrodingerSolOn (fun _ : ℝ ↦ -V₀) ((k : ℂ) ^ 2)
      ψ ψ' Set.univ :=
    TitchmarshWeyl.IsSchrodingerSolOn.of_hasDerivAt continuous_const hψ_deriv fun x ↦ by
      convert hψ'_deriv x using 2; rw [hq_sq]; push_cast; ring
  refine isSchrodingerSolOn_congr_ae Set.ordConnected_Icc (huniv.mono (subset_univ _)) ?_
  have hae0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp)
  have haea : ∀ᵐ t ∂volume, t ≠ a := mem_ae_iff.mpr (by simp)
  filter_upwards [hae0, haea] with t ht0 hta ht
  have htoo : t ∈ Ioo 0 a := ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 hta⟩
  rw [squareWellPotential_apply, ite_eq_left_iff.mpr (fun h ↦ (h htoo).elim)]

/-- Explicit `(0, 0)` transfer-matrix entry `A(k) = cos(q a)` for the square well. -/
theorem transferA_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (k : ℝ) :
    transferA a (squareWellPotential V₀ a) k = Real.cos (Real.sqrt (k ^ 2 + V₀) * a) := by
  have h1 := (transferMatrix_endpoint_eq (isCompactPotential_squareWell V₀ ha)
    (isSchrodingerSolOn_squareWell_trig hV₀ ha k 1 0)).1
  simp only [ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, zero_div, add_zero,
    mul_one, zero_mul] at h1
  rw [one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cos] at h1
  exact Complex.ofReal_injective h1.symm

/-- Explicit `(0, 1)` transfer-matrix entry `B(k) = sin(q a) / q` for the square well. -/
theorem transferB_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (k : ℝ) :
    transferB a (squareWellPotential V₀ a) k =
      Real.sin (Real.sqrt (k ^ 2 + V₀) * a) / Real.sqrt (k ^ 2 + V₀) := by
  have h1 := (transferMatrix_endpoint_eq (isCompactPotential_squareWell V₀ ha)
    (isSchrodingerSolOn_squareWell_trig hV₀ ha k 0 1)).1
  simp only [ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, add_zero,
    zero_add, mul_one] at h1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, one_div, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective (by simpa [div_eq_inv_mul] using h1.symm)

/-- Explicit `(1, 0)` transfer-matrix entry `C(k) = -q sin(q a)` for the square well. -/
theorem transferC_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (k : ℝ) :
    transferC a (squareWellPotential V₀ a) k =
      -Real.sqrt (k ^ 2 + V₀) * Real.sin (Real.sqrt (k ^ 2 + V₀) * a) := by
  have h2 := (transferMatrix_endpoint_eq (isCompactPotential_squareWell V₀ ha)
    (isSchrodingerSolOn_squareWell_trig hV₀ ha k 1 0)).2
  simp only [ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, zero_div, add_zero,
    mul_one, neg_mul, one_mul, zero_mul] at h2
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg] at h2
  exact Complex.ofReal_injective (by simpa [neg_mul] using h2.symm)

/-- Explicit `(1, 1)` transfer-matrix entry `D(k) = cos(q a)` for the square well. -/
theorem transferD_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (k : ℝ) :
    transferD a (squareWellPotential V₀ a) k = Real.cos (Real.sqrt (k ^ 2 + V₀) * a) := by
  have h2 := (transferMatrix_endpoint_eq (isCompactPotential_squareWell V₀ ha)
    (isSchrodingerSolOn_squareWell_trig hV₀ ha k 0 1)).2
  simp only [ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, neg_zero, zero_mul,
    add_zero, zero_add, mul_one] at h2
  rw [one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cos] at h2
  exact Complex.ofReal_injective h2.symm

/-- Explicit Cauchy-data transfer matrix `T(k)` of the attractive square well. -/
theorem transferMatrix_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) (k : ℝ) :
    transferMatrix a (squareWellPotential V₀ a) k =
      let q := Real.sqrt (k ^ 2 + V₀)
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => Real.cos (q * a)
        | 0, 1 => Real.sin (q * a) / q
        | 1, 0 => -q * Real.sin (q * a)
        | 1, 1 => Real.cos (q * a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transferMatrix_apply, Matrix.of_apply, transferA_squareWell hV₀ ha k,
      transferB_squareWell hV₀ ha k, transferC_squareWell hV₀ ha k,
      transferD_squareWell hV₀ ha k]

/-- Zero-energy Cauchy-data transfer matrix `T(0) = wellZeroMat κ a` for the square well. -/
theorem transferMatrix_squareWell_zero {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) :
    transferMatrix a (squareWellPotential V₀ a) 0 = wellZeroMat (swKappa V₀) a := by
  rw [transferMatrix_squareWell hV₀ ha 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swKappa_apply, div_eq_inv_mul]

/-- Exact transmission factor match `transFactor a V (√E) = swTransFactor V₀ a E`
(`eq:t-squarewell`). -/
theorem transFactor_squareWell {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < E) :
    transFactor a (squareWellPotential V₀ a) (Real.sqrt E) = swTransFactor V₀ a E := by
  let k : ℝ := Real.sqrt E
  let q : ℝ := Real.sqrt (k ^ 2 + V₀)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hE
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_eq : q = swWaveQ V₀ E := by rw [swWaveQ_apply]; simp only [q, k, Real.sq_sqrt hE.le]
  have hk_c : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk_pos.ne'
  have hq_c : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq_pos.ne'
  have hsc : scattDenom a (squareWellPotential V₀ a) k =
      2 * I * (k : ℂ) * ((Real.cos (q * a) : ℂ) -
        I * (((k ^ 2 + q ^ 2) / (2 * k * q) * Real.sin (q * a) : ℝ) : ℂ)) := by
    rw [scattDenom_apply, transferA_squareWell hV₀ ha.le k, transferB_squareWell hV₀ ha.le k,
      transferC_squareWell hV₀ ha.le k, transferD_squareWell hV₀ ha.le k]
    change I * (k : ℂ) * ((Real.cos (q * a) : ℂ) + (Real.cos (q * a) : ℂ)) +
      (k : ℂ) ^ 2 * ((Real.sin (q * a) / q : ℝ) : ℂ) -
      ((-q * Real.sin (q * a) : ℝ) : ℂ) = _
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hk_c, hq_c]; ring_nf; rw [Complex.I_sq]; ring
  have h2ik : 2 * I * (k : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk_c
  rw [transFactor_apply, swTransFactor_apply, swWaveK_apply, ← hq_eq, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hsc, div_mul_eq_div_div, div_self h2ik, one_div,
    Complex.ofReal_mul, ← mul_assoc]

/-- Exact transmission amplitude match `transAmp a V (√E) = swTransAmp V₀ a E`. -/
theorem transAmp_squareWell {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < E) :
    transAmp a (squareWellPotential V₀ a) (Real.sqrt E) = swTransAmp V₀ a E := by
  rw [transAmp_apply, swTransAmp_apply, transFactor_squareWell hV₀ ha hE, swWaveK_apply]; ring

/-- Exact Peres clock match `peresClock a V E = swPeresClock V₀ a E` (`eq:Peres-def`). -/
theorem peresClock_squareWell {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < E) :
    peresClock a (squareWellPotential V₀ a) E = swPeresClock V₀ a E := by
  have hev : (fun e : ℝ ↦ transFactor a (squareWellPotential V₀ a) (Real.sqrt e)) =ᶠ[𝓝 E]
      swTransFactor V₀ a := by
    filter_upwards [isOpen_Ioi.mem_nhds hE] with e he
    exact transFactor_squareWell hV₀ ha he
  rw [peresClock_apply, swPeresClock_apply, phaseDeriv_apply, phaseDeriv_apply,
    hev.deriv_eq, hev.eq_of_nhds]

/-- Exact Wigner phase delay match `wignerDelay a V E = swWignerDelay V₀ a E`. -/
theorem wignerDelay_squareWell {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < E) :
    wignerDelay a (squareWellPotential V₀ a) E = swWignerDelay V₀ a E := by
  have hev : (fun e : ℝ ↦ transAmp a (squareWellPotential V₀ a) (Real.sqrt e)) =ᶠ[𝓝 E]
      swTransAmp V₀ a := by
    filter_upwards [isOpen_Ioi.mem_nhds hE] with e he
    exact transAmp_squareWell hV₀ ha he
  rw [wignerDelay_apply, swWignerDelay_apply, phaseDeriv_apply, phaseDeriv_apply,
    hev.deriv_eq, hev.eq_of_nhds]

/-- Zero-energy exceptional condition `C(0) = 0 ↔ sin(κ a) = 0` for the square well. -/
theorem transferC_squareWell_zero_eq_zero_iff {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) :
    transferC a (squareWellPotential V₀ a) 0 = 0 ↔ Real.sin (swKappa V₀ * a) = 0 := by
  rw [transferC_squareWell hV₀ ha.le 0]
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, ← swKappa_apply]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hκ_pos.ne'),
    fun h ↦ by rw [h, mul_zero]⟩

/-- Exact generic threshold length `ℓ_thr = cot(κ a) / κ` for the square well. -/
theorem thrLength_squareWell_eq_cot {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    thrLength a (squareWellPotential V₀ a) = Real.cot (swKappa V₀ * a) / swKappa V₀ := by
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  rw [thrLength_def, transferA_squareWell hV₀ ha.le 0, transferC_squareWell hV₀ ha.le 0,
    transferD_squareWell hV₀ ha.le 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, ← swKappa_apply,
    Real.cot_eq_cos_div_sin]
  field_simp [hκ_pos.ne', hsin]
  ring

/-- Relation `ℓ_thr = -C_thr = -swThresholdCoeff V₀ a` for the generic square well. -/
theorem thrLength_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    thrLength a (squareWellPotential V₀ a) = -swThresholdCoeff V₀ a := by
  rw [thrLength_squareWell_eq_cot hV₀ ha hsin, swThresholdCoeff_def]; ring

/-- Generic subtracted Peres clock match `subPeresClock a V E = swSubtractedClock V₀ a E`. -/
theorem subPeresClock_squareWell {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < E)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    subPeresClock a (squareWellPotential V₀ a) E = swSubtractedClock V₀ a E := by
  rw [subPeresClock_apply, swSubtractedClock_apply, peresClock_squareWell hV₀ ha hE,
    thrLength_squareWell hV₀ ha hsin]
  ring

/-- At the exceptional half-bound tuning `sin(κ a) = 0`, `excZeroTrans = cos(κ a)`. -/
theorem excZeroTrans_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) = 0) :
    excZeroTrans a (squareWellPotential V₀ a) = Real.cos (swKappa V₀ * a) := by
  rw [excZeroTrans_def, transferA_squareWell hV₀ ha.le 0, transferD_squareWell hV₀ ha.le 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, ← swKappa_apply]
  have hcos_sq : Real.cos (swKappa V₀ * a) ^ 2 = 1 := cos_sq_eq_one_of_sin_eq_zero hsin
  have hcos_ne : Real.cos (swKappa V₀ * a) ≠ 0 := fun h0 ↦ by
    rw [h0] at hcos_sq; norm_num at hcos_sq
  field_simp [hcos_ne]; linarith [hcos_sq]

/-- At the exceptional half-bound tuning `sin(κ a) = 0`, `excZeroTrans = ±1`. -/
theorem excZeroTrans_squareWell_eq_pm_one {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) = 0) :
    excZeroTrans a (squareWellPotential V₀ a) = 1 ∨
      excZeroTrans a (squareWellPotential V₀ a) = -1 := by
  rw [excZeroTrans_squareWell hV₀ ha hsin]
  exact sq_eq_one_iff.mp (cos_sq_eq_one_of_sin_eq_zero hsin)

/-- Explicit second-order coefficient `C₂` of `C(k)` for the attractive square well. -/
theorem transferC2_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 ≤ a) :
    transferC2 a (squareWellPotential V₀ a) =
      -(Real.sin (swKappa V₀ * a) / (2 * swKappa V₀) + (a / 2) * Real.cos (swKappa V₀ * a)) := by
  have hV := isCompactPotential_squareWell V₀ ha
  have hf_deriv_c : HasDerivAt (fun t : ℝ ↦ transferEntryCC a (squareWellPotential V₀ a) (t : ℂ))
      (transferC2 a (squareWellPotential V₀ a) : ℂ) 0 := by
    have h0 := ((differentiable_transferEntryCC_pub hV) 0).hasDerivAt.comp_ofReal
    rw [deriv_transferEntryCC_zero_eq hV] at h0
    simpa using h0
  have hf_deriv : HasDerivAt
      (fun t : ℝ ↦ (transferEntryCC a (squareWellPotential V₀ a) (t : ℂ)).re)
      (transferC2 a (squareWellPotential V₀ a)) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf_deriv_c
  let g : ℝ → ℝ := fun t ↦ -Real.sqrt (t + V₀) * Real.sin (Real.sqrt (t + V₀) * a)
  have hq0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + V₀)) (1 / (2 * swKappa V₀)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ t + V₀) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const V₀
    exact ((Real.hasDerivAt_sqrt (by positivity : 0 + V₀ ≠ 0)).comp 0 hadd).congr_deriv
      (by rw [zero_add, ← swKappa_apply, mul_one])
  have hg_deriv : HasDerivAt g
      (-(Real.sin (swKappa V₀ * a) / (2 * swKappa V₀) +
        (a / 2) * Real.cos (swKappa V₀ * a))) 0 := by
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.sqrt (t + V₀) * a))
        (Real.cos (swKappa V₀ * a) * ((1 / (2 * swKappa V₀)) * a)) 0 :=
      (hq0.mul_const a).sin.congr_deriv (by rw [zero_add, ← swKappa_apply])
    refine (hq0.neg.mul hsin).congr_deriv ?_
    have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
    rw [Pi.neg_apply, zero_add, show Real.sqrt V₀ = swKappa V₀ from (swKappa_apply V₀).symm]
    field_simp [hκ_pos.ne']; ring
  have heq : ∀ t ∈ Ici (0 : ℝ),
      (transferEntryCC a (squareWellPotential V₀ a) (t : ℂ)).re = g t := by
    intro t (ht : 0 ≤ t)
    have hsqt : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
    rw [← hsqt, ← transferC_apply, transferC_squareWell hV₀ ha (Real.sqrt t), Real.sq_sqrt ht]
  have hf_within := hf_deriv.hasDerivWithinAt (s := Ici (0 : ℝ))
  have hg_within := (hg_deriv.hasDerivWithinAt (s := Ici (0 : ℝ))).congr
    (fun t ht ↦ heq t ht) (heq 0 le_rfl)
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici (0 : ℝ)) hf_within hg_within

/-- At the exceptional half-bound tuning `sin(κ a) = 0`, `excThrLength = -a / 8`. -/
theorem excThrLength_squareWell {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) = 0) :
    excThrLength a (squareWellPotential V₀ a) = -a / 8 := by
  rw [excThrLength_def, transferA_squareWell hV₀ ha.le 0, transferB_squareWell hV₀ ha.le 0,
    transferD_squareWell hV₀ ha.le 0, transferC2_squareWell hV₀ ha.le]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, ← swKappa_apply,
    hsin, zero_div]
  have hcos_sq : Real.cos (swKappa V₀ * a) ^ 2 = 1 := cos_sq_eq_one_of_sin_eq_zero hsin
  have hcos_ne : Real.cos (swKappa V₀ * a) ≠ 0 := fun h0 ↦ by
    rw [h0] at hcos_sq; norm_num at hcos_sq
  have hcos_ne' : Real.cos (a * swKappa V₀) ≠ 0 := by rwa [mul_comm]
  field_simp [hcos_ne, hcos_ne']; ring

/-! ### 2. Exact Peres Clock and Square-Well Threshold Asymptotics (`sec:squarewell`) -/

private lemma swTransFactor_eq_inv {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let k : ℝ := swWaveK E
    let q : ℝ := swWaveQ V₀ E
    let A : ℝ := Real.cos (q * a)
    let B : ℝ := (k ^ 2 + q ^ 2) / (2 * k * q) * Real.sin (q * a)
    swTransFactor V₀ a E = ((A : ℂ) - I * (B : ℂ))⁻¹ ∧ (A : ℂ) - I * (B : ℂ) ≠ 0 := by
  intro k q A B
  have hk_pos : 0 < k := swWaveK_pos hE
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  have heq : swTransFactor V₀ a E = ((A : ℂ) - I * (B : ℂ))⁻¹ := by
    rw [swTransFactor_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [A, B, k, q]; push_cast; ring
  have hne : (A : ℂ) - I * (B : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_re, zero_im] at hre him
    have hre' : A = 0 := by linarith
    have him' : B = 0 := by linarith
    have hsin0 : Real.sin (q * a) = 0 :=
      (mul_eq_zero.mp him').resolve_left (by positivity : (k ^ 2 + q ^ 2) / (2 * k * q) ≠ 0)
    have h1 := Real.sin_sq_add_cos_sq (q * a)
    rw [hsin0] at h1; dsimp [A] at hre'; rw [hre'] at h1; norm_num at h1
  exact ⟨heq, hne⟩

private lemma hasDerivAt_swTransFactor {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let k : ℝ := swWaveK E
    let q : ℝ := swWaveQ V₀ E
    let A : ℝ := Real.cos (q * a)
    let A' : ℝ := -(a / (2 * q)) * Real.sin (q * a)
    let C : ℝ := (k ^ 2 + q ^ 2) / (2 * k * q)
    let C' : ℝ := -((q ^ 2 - k ^ 2) ^ 2) / (4 * k ^ 3 * q ^ 3)
    let B : ℝ := C * Real.sin (q * a)
    let B' : ℝ := C' * Real.sin (q * a) + C * (a / (2 * q)) * Real.cos (q * a)
    HasDerivAt (swTransFactor V₀ a)
      (-(((A' : ℂ) - I * (B' : ℂ)) / ((A : ℂ) - I * (B : ℂ)) ^ 2)) E := by
  intro k q A A' C C' B B'
  have hk_pos : 0 < k := swWaveK_pos hE
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  have hk_d : HasDerivAt swWaveK (1 / (2 * k)) E := by
    convert (Real.hasDerivAt_sqrt hE.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun e ↦ swWaveK_apply e) using 1
    rw [← swWaveK_apply]
  have hq_d : HasDerivAt (swWaveQ V₀) (1 / (2 * q)) E := by
    have hadd : HasDerivAt (fun e : ℝ ↦ e + V₀) 1 E := by
      simpa using (hasDerivAt_id E).add_const V₀
    have hrt := (Real.hasDerivAt_sqrt (by positivity : E + V₀ ≠ 0)).comp E hadd
    convert hrt.congr_of_eventuallyEq (Eventually.of_forall fun e ↦ swWaveQ_apply V₀ e) using 1
    dsimp [q]; rw [swWaveQ_apply, mul_one]
  have hA_d : HasDerivAt (fun e : ℝ ↦ Real.cos (swWaveQ V₀ e * a)) A' E :=
    (hq_d.mul_const a).cos.congr_deriv (by dsimp [A']; ring)
  have hC_d : HasDerivAt (fun e : ℝ ↦ (swWaveK e ^ 2 + swWaveQ V₀ e ^ 2) /
      (2 * swWaveK e * swWaveQ V₀ e)) C' E := by
    have hnum : HasDerivAt (fun e : ℝ ↦ swWaveK e ^ 2 + swWaveQ V₀ e ^ 2)
        (2 * k * (1 / (2 * k)) + 2 * q * (1 / (2 * q))) E := by
      convert (hk_d.pow 2).add (hq_d.pow 2) using 1
      dsimp [k, q]; ring
    have hden : HasDerivAt (fun e : ℝ ↦ 2 * swWaveK e * swWaveQ V₀ e)
        (2 * ((1 / (2 * k)) * q + k * (1 / (2 * q)))) E :=
      ((hk_d.mul hq_d).const_mul 2).congr_of_eventuallyEq
        (Eventually.of_forall fun e ↦ mul_assoc 2 (swWaveK e) (swWaveQ V₀ e))
    refine (hnum.div hden (by positivity : 2 * k * q ≠ 0)).congr_deriv ?_
    dsimp [C', k, q] at hk_pos hq_pos ⊢
    field_simp [hk_pos.ne', hq_pos.ne']; ring
  have hsin_d : HasDerivAt (fun e : ℝ ↦ Real.sin (swWaveQ V₀ e * a))
      (Real.cos (q * a) * ((1 / (2 * q)) * a)) E := (hq_d.mul_const a).sin
  have hB_d : HasDerivAt (fun e : ℝ ↦ ((swWaveK e ^ 2 + swWaveQ V₀ e ^ 2) /
      (2 * swWaveK e * swWaveQ V₀ e)) * Real.sin (swWaveQ V₀ e * a)) B' E :=
    (hC_d.mul hsin_d).congr_deriv (by dsimp [B', C]; ring)
  have hz_d : HasDerivAt (fun e : ℝ ↦
      (Real.cos (swWaveQ V₀ e * a) : ℂ) -
        I * (((swWaveK e ^ 2 + swWaveQ V₀ e ^ 2) / (2 * swWaveK e * swWaveQ V₀ e) *
          Real.sin (swWaveQ V₀ e * a) : ℝ) : ℂ))
      ((A' : ℂ) - I * (B' : ℂ)) E :=
    hA_d.ofReal_comp.sub (hB_d.ofReal_comp.const_mul I)
  have hinv := hz_d.inv (swTransFactor_eq_inv hV₀ hE).2
  have hev : (fun e : ℝ ↦ (Real.cos (swWaveQ V₀ e * a) : ℂ) -
      I * (((swWaveK e ^ 2 + swWaveQ V₀ e ^ 2) / (2 * swWaveK e * swWaveQ V₀ e) *
        Real.sin (swWaveQ V₀ e * a) : ℝ) : ℂ))⁻¹ =ᶠ[𝓝 E] swTransFactor V₀ a := by
    filter_upwards [isOpen_Ioi.mem_nhds hE] with e he
    exact (swTransFactor_eq_inv hV₀ he).1.symm
  refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  ring

/-- Exact stationary Peres clock time for the attractive square well (`eq:tauP-exact`). -/
theorem swPeresClock_eq {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let k := swWaveK E
    let q := swWaveQ V₀ E
    swPeresClock V₀ a E =
      (a * k ^ 2 * q * (k ^ 2 + q ^ 2) -
        (1 / 2 : ℝ) * (q ^ 2 - k ^ 2) ^ 2 * Real.sin (2 * q * a)) /
      (k * q * (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2)) := by
  intro k q
  have hk_pos : 0 < k := swWaveK_pos hE
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  let A := Real.cos (q * a)
  let A' := -(a / (2 * q)) * Real.sin (q * a)
  let C := (k ^ 2 + q ^ 2) / (2 * k * q)
  let C' := -((q ^ 2 - k ^ 2) ^ 2) / (4 * k ^ 3 * q ^ 3)
  let B := C * Real.sin (q * a)
  let B' := C' * Real.sin (q * a) + C * (a / (2 * q)) * Real.cos (q * a)
  have hd := hasDerivAt_swTransFactor (a := a) hV₀ hE
  obtain ⟨hinv, hne⟩ := swTransFactor_eq_inv (a := a) hV₀ hE
  rw [swPeresClock_apply, phaseDeriv_apply, hd.deriv, hinv, div_inv_eq_mul]
  have hsimp : -(((A' : ℂ) - I * (B' : ℂ)) / ((A : ℂ) - I * (B : ℂ)) ^ 2) *
      ((A : ℂ) - I * (B : ℂ)) =
      -(((A' : ℂ) - I * (B' : ℂ)) / ((A : ℂ) - I * (B : ℂ))) := by field_simp [hne]
  have him_eq : (-(((A' : ℂ) - I * (B' : ℂ)) / ((A : ℂ) - I * (B : ℂ)))).im =
      (A * B' - B * A') / (A ^ 2 + B ^ 2) := by
    rw [neg_im, Complex.div_im, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have htrig : A * B' - B * A' =
      C * (a / (2 * q)) + (1 / 2 : ℝ) * C' * Real.sin (2 * q * a) := by
    dsimp [A, A', B, B']
    have hsc : Real.cos (q * a) ^ 2 + Real.sin (q * a) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (q * a)]
    rw [show 2 * q * a = 2 * (q * a) by ring, Real.sin_two_mul]
    linear_combination (C * (a / (2 * q))) * hsc
  have hden : A ^ 2 + B ^ 2 =
      (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2) / (4 * k ^ 2 * q ^ 2) := by
    dsimp [A, B, C]
    rw [show Real.cos (q * a) ^ 2 = 1 - Real.sin (q * a) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (q * a)]]
    field_simp [hk_pos.ne', hq_pos.ne']; ring
  rw [hsimp, him_eq, htrig, hden]
  have hpos_den : 4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2 ≠ 0 := by
    positivity
  dsimp [C, C']; field_simp [hk_pos.ne', hq_pos.ne', hpos_den]; ring

private lemma swPeresClock_eq_rational {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let q := swWaveQ V₀ E
    swPeresClock V₀ a E =
      (a * E * q * (2 * E + V₀) - (1 / 2 : ℝ) * V₀ ^ 2 * Real.sin (2 * q * a)) /
        (Real.sqrt E * q * (4 * E * q ^ 2 + V₀ ^ 2 * Real.sin (q * a) ^ 2)) := by
  intro q
  have hk_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
  have hq_sq : q ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
  rw [swPeresClock_eq hV₀ hE, swWaveK_apply]
  dsimp only [q] at hq_sq ⊢
  rw [hk_sq, show E + q ^ 2 = 2 * E + V₀ by linarith, show q ^ 2 - E = V₀ by linarith]

private lemma isBigO_div_sub_of_isBigO {𝕜 : Type*} [NormedField 𝕜] {l : Filter ℝ}
    {N D : ℝ → 𝕜} {N₀ D₀ : 𝕜} {g : ℝ → ℝ} (hD₀ : D₀ ≠ 0)
    (hN : (fun x ↦ N x - N₀) =O[l] g) (hD : (fun x ↦ D x - D₀) =O[l] g)
    (hg : Tendsto g l (𝓝 0)) :
    (fun x ↦ N x / D x - N₀ / D₀) =O[l] g := by
  have htD : Tendsto (fun x ↦ D x - D₀) l (𝓝 0) := hD.trans_tendsto hg
  have hD_lb : ∀ᶠ x in l, ‖D₀‖ / 2 ≤ ‖D x‖ := by
    filter_upwards [htD (Metric.ball_mem_nhds 0 (by positivity : 0 < ‖D₀‖ / 2))] with x hx
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
    linarith [norm_sub_norm_le D₀ (D x), norm_sub_rev D₀ (D x)]
  obtain ⟨C_N, _, hCN⟩ := hN.exists_nonneg
  obtain ⟨C_D, _, hCD⟩ := hD.exists_nonneg
  refine IsBigO.of_bound ((C_N * ‖D₀‖ + ‖N₀‖ * C_D) / ((‖D₀‖ / 2) * ‖D₀‖)) ?_
  filter_upwards [hD_lb, hCN.bound, hCD.bound] with x hDx hnx hdx
  have hD₀_norm : 0 < ‖D₀‖ := norm_pos_iff.mpr hD₀
  have hDx_ne : D x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [div_sub_div _ _ hDx_ne hD₀, norm_div, norm_mul]
  have hnum : ‖N x * D₀ - D x * N₀‖ ≤ (C_N * ‖D₀‖ + ‖N₀‖ * C_D) * ‖g x‖ := by
    rw [show N x * D₀ - D x * N₀ = (N x - N₀) * D₀ - N₀ * (D x - D₀) by ring]
    calc ‖(N x - N₀) * D₀ - N₀ * (D x - D₀)‖
        ≤ ‖(N x - N₀) * D₀‖ + ‖N₀ * (D x - D₀)‖ := norm_sub_le _ _
      _ = ‖N x - N₀‖ * ‖D₀‖ + ‖N₀‖ * ‖D x - D₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ (C_N * ‖g x‖) * ‖D₀‖ + ‖N₀‖ * (C_D * ‖g x‖) := by gcongr
      _ = (C_N * ‖D₀‖ + ‖N₀‖ * C_D) * ‖g x‖ := by ring
  calc ‖N x * D₀ - D x * N₀‖ / (‖D x‖ * ‖D₀‖)
      ≤ ((C_N * ‖D₀‖ + ‖N₀‖ * C_D) * ‖g x‖) / ((‖D₀‖ / 2) * ‖D₀‖) := by gcongr
    _ = ((C_N * ‖D₀‖ + ‖N₀‖ * C_D) / ((‖D₀‖ / 2) * ‖D₀‖)) * ‖g x‖ := by ring

private lemma tendsto_id_nhdsGT_zero : Tendsto (fun E : ℝ ↦ E) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma isBigO_mul_bounded {l : Filter ℝ} {f g h : ℝ → ℝ}
    (hf : f =O[l] g) (hh : h =O[l] (fun _ ↦ (1 : ℝ))) : (fun x ↦ f x * h x) =O[l] g := by
  simpa [mul_one] using hf.mul hh

private lemma isBigO_bounded_mul {l : Filter ℝ} {f g h : ℝ → ℝ}
    (hf : f =O[l] (fun _ ↦ (1 : ℝ))) (hh : h =O[l] g) : (fun x ↦ f x * h x) =O[l] g := by
  simpa [one_mul] using hf.mul hh

private lemma isBigO_ofReal_comp {l : Filter ℝ} {f g : ℝ → ℝ} (h : f =O[l] g) :
    (fun x ↦ (f x : ℂ)) =O[l] g :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
    rw [Complex.norm_real, one_mul])).trans h

private lemma rpow_three_halves_eq {E : ℝ} (hE : 0 < E) : Real.sqrt E * E = E ^ (3 / 2 : ℝ) := by
  calc Real.sqrt E * E = E ^ (1 / 2 : ℝ) * E ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
    _ = E ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hE _ _).symm
    _ = E ^ (3 / 2 : ℝ) := by norm_num

private lemma eventuallyEq_id_mul_inv_sqrt :
    (fun E : ℝ ↦ E * (Real.sqrt E)⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] Real.sqrt := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  calc E * (Real.sqrt E)⁻¹ = (Real.sqrt E * Real.sqrt E) * (Real.sqrt E)⁻¹ := by
        rw [Real.mul_self_sqrt hE.1.le]
    _ = Real.sqrt E := by field_simp [Real.sqrt_ne_zero'.mpr hE.1]

private lemma isBigO_sqrt_of_div_inv_sqrt {f g Num Den : ℝ → ℝ} {C₀ : ℝ}
    (hrat : (fun E ↦ Num E / Den E - C₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E))
    (hf : ∀ᶠ E in 𝓝[>] (0 : ℝ), (Num E / Den E) * (Real.sqrt E)⁻¹ = f E)
    (hg : ∀ᶠ E in 𝓝[>] (0 : ℝ), C₀ * (Real.sqrt E)⁻¹ = g E) :
    (fun E ↦ f E - g E) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  refine (hrat.mul (isBigO_refl (fun E : ℝ ↦ (Real.sqrt E)⁻¹) (𝓝[>] (0 : ℝ)))).congr' ?_
    eventuallyEq_id_mul_inv_sqrt
  filter_upwards [hf, hg] with E hE hCE
  rw [sub_mul, hE, hCE]

private lemma eventuallyEq_sqrt_mul_id :
    (fun E : ℝ ↦ Real.sqrt E * E) =ᶠ[𝓝[>] (0 : ℝ)] fun E : ℝ ↦ E ^ (3 / 2 : ℝ) := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  exact rpow_three_halves_eq hE.1

private lemma normSq_sub_I_mul (A B : ℝ) :
    Complex.normSq ((A : ℂ) - I * (B : ℂ)) = A ^ 2 + B ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

private lemma swWaveQ_sub_kappa_le {V₀ E : ℝ} (hV₀ : 0 < V₀) (hE : 0 ≤ E) :
    0 ≤ swWaveQ V₀ E - swKappa V₀ ∧ swWaveQ V₀ E - swKappa V₀ ≤ E / swKappa V₀ := by
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by positivity)
  have hdiff : swWaveQ V₀ E - swKappa V₀ = E / (swWaveQ V₀ E + swKappa V₀) := by
    apply eq_div_of_mul_eq (by positivity)
    have h1 : swWaveQ V₀ E ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
    have h2 : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
    linear_combination h1 - h2
  rw [hdiff]
  exact ⟨by positivity, div_le_div_of_nonneg_left hE hκ_pos (by linarith)⟩

private lemma swWaveQ_sub_kappa_isBigO {V₀ : ℝ} (hV₀ : 0 < V₀) :
    (fun E : ℝ ↦ swWaveQ V₀ E - swKappa V₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
  refine IsBigO.of_bound (1 / swKappa V₀) ?_
  filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
  obtain ⟨h0, h1⟩ := swWaveQ_sub_kappa_le hV₀ hE.1.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_pos hE.1]
  linarith [show E / swKappa V₀ = (1 / swKappa V₀) * E by ring]

private lemma swWaveQ_inv_mul_sub_kappa_isBigO {V₀ : ℝ} (hV₀ : 0 < V₀) :
    (fun E : ℝ ↦ V₀ / swWaveQ V₀ E - swKappa V₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
  refine (IsBigO.of_bound 1 ?_).trans (swWaveQ_sub_kappa_isBigO hV₀)
  filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by linarith [hE.1])
  have hκ_le : swKappa V₀ ≤ swWaveQ V₀ E := by linarith [(swWaveQ_sub_kappa_le hV₀ hE.1.le).1]
  have hκ2 : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
  have heq : V₀ / swWaveQ V₀ E - swKappa V₀ =
      -(swKappa V₀ / swWaveQ V₀ E) * (swWaveQ V₀ E - swKappa V₀) := by
    calc V₀ / swWaveQ V₀ E - swKappa V₀
        = (swKappa V₀ ^ 2 - swKappa V₀ * swWaveQ V₀ E) / swWaveQ V₀ E := by
          rw [congrArg (· / swWaveQ V₀ E) hκ2.symm]; field_simp [hq_pos.ne']
      _ = -(swKappa V₀ / swWaveQ V₀ E) * (swWaveQ V₀ E - swKappa V₀) := by ring
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_neg,
    abs_of_pos (div_pos hκ_pos hq_pos)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hq_pos).mpr hκ_le)

private lemma swWaveQ_isBigO_one {V₀ : ℝ} (hV₀ : 0 < V₀) :
    swWaveQ V₀ =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (2 * swKappa V₀) ?_
  filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
  have hq2 : swWaveQ V₀ E ^ 2 = E + V₀ := swWaveQ_sq (by linarith [hE.1])
  have hκ2 : swKappa V₀ ^ 2 = V₀ := swKappa_sq hV₀.le
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (swWaveQ_pos (by linarith [hE.1])).le]
  nlinarith [hE.2, hq2, hκ2, (swWaveQ_pos (by linarith [hE.1])).le, hκ_pos.le]

private lemma isBigO_sin_one {l : Filter ℝ} (f : ℝ → ℝ) :
    (fun E ↦ Real.sin (f E)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun E ↦ by
    rw [Real.norm_eq_abs, norm_one, mul_one]; exact Real.abs_sin_le_one _)

private lemma isBigO_cos_one {l : Filter ℝ} (f : ℝ → ℝ) :
    (fun E ↦ Real.cos (f E)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun E ↦ by
    rw [Real.norm_eq_abs, norm_one, mul_one]; exact Real.abs_cos_le_one _)

private lemma sin_swWaveQ_sub_isBigO {V₀ : ℝ} (hV₀ : 0 < V₀) (c : ℝ) :
    (fun E : ℝ ↦ Real.sin (swWaveQ V₀ E * c) - Real.sin (swKappa V₀ * c)) =O[𝓝[>] (0 : ℝ)]
      (fun E ↦ E) := by
  refine (IsBigO.of_bound |c| ?_).trans (swWaveQ_sub_kappa_isBigO hV₀)
  filter_upwards with E
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |Real.sin (swWaveQ V₀ E * c) - Real.sin (swKappa V₀ * c)|
      ≤ |swWaveQ V₀ E * c - swKappa V₀ * c| := Real.abs_sin_sub_sin_le _ _
    _ = |c| * |swWaveQ V₀ E - swKappa V₀| := by rw [← sub_mul, abs_mul, mul_comm]

private lemma sin_sq_swWaveQ_sub_isBigO {V₀ : ℝ} (hV₀ : 0 < V₀) (a : ℝ) :
    (fun E : ℝ ↦ Real.sin (swWaveQ V₀ E * a) ^ 2 - Real.sin (swKappa V₀ * a) ^ 2) =O[𝓝[>]
      (0 : ℝ)] (fun E ↦ E) := by
  have hsum : (fun E ↦ Real.sin (swWaveQ V₀ E * a) + Real.sin (swKappa V₀ * a)) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) :=
    (isBigO_sin_one (fun E ↦ swWaveQ V₀ E * a)).add
      (isBigO_const_one ℝ (Real.sin (swKappa V₀ * a)) _)
  exact (isBigO_bounded_mul hsum (sin_swWaveQ_sub_isBigO hV₀ a)).congr'
    (Eventually.of_forall fun E ↦ by ring) EventuallyEq.rfl

private lemma abs_sin_sub_id_le_sq {x : ℝ} (hx : 0 ≤ x) : |Real.sin x - x| ≤ x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t
  have hf_diff : ∀ t ∈ Icc (0 : ℝ) x, DifferentiableAt ℝ f t := fun t _ ↦
    Real.differentiableAt_sin.sub differentiableAt_id
  have hbound : ∀ t ∈ Icc (0 : ℝ) x, ‖deriv f t‖ ≤ x := fun t ht ↦ by
    have hd : HasDerivAt f (Real.cos t - 1) t := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    rw [hd.deriv, Real.norm_eq_abs, ← Real.cos_zero]
    exact (Real.abs_cos_sub_cos_le t 0).trans (by simpa [abs_of_nonneg ht.1] using ht.2)
  simpa [f, Real.norm_eq_abs, abs_of_nonneg hx, sq] using
    (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le hf_diff hbound
      ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩

private lemma halfbound_sin_bounds {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) = 0) :
    (fun E : ℝ ↦ Real.sin (swWaveQ V₀ E * a) ^ 2 / E) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) ∧
    (fun E : ℝ ↦ Real.sin (2 * swWaveQ V₀ E * a)) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) ∧
    (fun E : ℝ ↦ Real.sin (2 * swWaveQ V₀ E * a) / E - a / swKappa V₀) =O[𝓝[>] (0 : ℝ)]
      (fun E ↦ E) := by
  let κ := swKappa V₀
  have hκ_pos : 0 < κ := swKappa_pos hV₀
  have hcos_sq : Real.cos (κ * a) ^ 2 = 1 := cos_sq_eq_one_of_sin_eq_zero hsin
  have hsin2 : Real.sin (2 * κ * a) = 0 := by
    rw [show 2 * κ * a = 2 * (κ * a) by ring, Real.sin_two_mul, hsin]; ring
  have hcos2 : Real.cos (2 * κ * a) = 1 := by
    rw [show 2 * κ * a = 2 * (κ * a) by ring, Real.cos_two_mul, hcos_sq]; ring
  have hlin : ∀ E ≥ 0,
      |swWaveQ V₀ E - κ - E / (2 * κ)| ≤ E ^ 2 / (2 * κ ^ 3) := fun E hE ↦ by
    have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by positivity)
    have h1 : swWaveQ V₀ E ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
    have h2 : κ ^ 2 = V₀ := swKappa_sq hV₀.le
    have hdiff : swWaveQ V₀ E - κ = E / (swWaveQ V₀ E + κ) := by
      apply eq_div_of_mul_eq (by positivity); linear_combination h1 - h2
    have heq : swWaveQ V₀ E - κ - E / (2 * κ) =
        -(E ^ 2 / (2 * κ * (swWaveQ V₀ E + κ) ^ 2)) := by
      rw [hdiff]; field_simp [hκ_pos.ne', (by positivity : swWaveQ V₀ E + κ ≠ 0)]
      have hdiff2 : swWaveQ V₀ E ^ 2 - κ ^ 2 = E := by linarith [h1, h2]
      rw [show E * (swWaveQ V₀ E + κ) * (κ * 2 - (swWaveQ V₀ E + κ)) =
        -E * (swWaveQ V₀ E ^ 2 - κ ^ 2) by ring, hdiff2]; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg E) (by positivity)
      (by nlinarith [sq_nonneg (swWaveQ V₀ E), show κ ≤ swWaveQ V₀ E + κ by linarith])
  have hqa : ∀ E > 0, |Real.sin (swWaveQ V₀ E * a)| ≤ (a / κ) * E := fun E hE ↦ by
    obtain ⟨h0, h1⟩ := swWaveQ_sub_kappa_le hV₀ hE.le
    have heq : Real.sin (swWaveQ V₀ E * a) =
        Real.cos (κ * a) * Real.sin ((swWaveQ V₀ E - κ) * a) := by
      rw [show swWaveQ V₀ E * a = κ * a + (swWaveQ V₀ E - κ) * a by ring,
        Real.sin_add, hsin]; ring
    rw [heq, abs_mul]
    calc |Real.cos (κ * a)| * |Real.sin ((swWaveQ V₀ E - κ) * a)|
        ≤ 1 * |(swWaveQ V₀ E - κ) * a| :=
          mul_le_mul (Real.abs_cos_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
      _ = (swWaveQ V₀ E - κ) * a := by rw [one_mul, abs_of_nonneg (mul_nonneg h0 ha.le)]
      _ ≤ (E / κ) * a := mul_le_mul_of_nonneg_right h1 ha.le
      _ = (a / κ) * E := by ring
  refine ⟨IsBigO.of_bound ((a / κ) ^ 2) ?_, IsBigO.of_bound (2 * (a / κ)) ?_,
    IsBigO.of_bound ((2 * a / κ) ^ 2 + a / κ ^ 3) ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE.1, abs_div, abs_of_nonneg (sq_nonneg _),
      abs_of_pos hE.1]
    have hsq : Real.sin (swWaveQ V₀ E * a) ^ 2 ≤ ((a / κ) * E) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le (hqa E hE.1)) (le_of_abs_le (hqa E hE.1))
    exact (div_le_div_of_nonneg_right hsq hE.1.le).trans_eq (by field_simp [hE.1.ne'])
  · filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
    obtain ⟨h0, h1⟩ := swWaveQ_sub_kappa_le hV₀ hE.1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE.1,
      show 2 * swWaveQ V₀ E * a = 2 * κ * a + 2 * (swWaveQ V₀ E - κ) * a by ring,
      Real.sin_add, hsin2, hcos2, zero_mul, zero_add, one_mul]
    calc |Real.sin (2 * (swWaveQ V₀ E - κ) * a)|
        ≤ |2 * (swWaveQ V₀ E - κ) * a| := Real.abs_sin_le_abs
      _ = 2 * a * (swWaveQ V₀ E - κ) := by
          rw [show 2 * (swWaveQ V₀ E - κ) * a = 2 * a * (swWaveQ V₀ E - κ) by ring, abs_mul,
            abs_of_pos (by positivity), abs_of_nonneg h0]
      _ ≤ 2 * a * (E / κ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * (a / κ)) * E := by ring
  · filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
    obtain ⟨h0, h1⟩ := swWaveQ_sub_kappa_le hV₀ hE.1.le
    let θ := (swWaveQ V₀ E - κ) * a
    have hθ0 : 0 ≤ θ := mul_nonneg h0 ha.le
    have hθ1 : θ ≤ (a / κ) * E := (mul_le_mul_of_nonneg_right h1 ha.le).trans_eq (by ring)
    have hsin_eq : Real.sin (2 * swWaveQ V₀ E * a) = Real.sin (2 * θ) := by
      rw [show 2 * swWaveQ V₀ E * a = 2 * κ * a + 2 * θ by dsimp [θ]; ring,
        Real.sin_add, hsin2, hcos2]; ring
    have h2 : |2 * θ - a * E / κ| ≤ (a / κ ^ 3) * E ^ 2 := by
      rw [show 2 * θ - a * E / κ = 2 * a * (swWaveQ V₀ E - κ - E / (2 * κ)) by
        dsimp [θ]; ring, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hlin E hE.1.le) (by positivity)).trans_eq (by ring)
    have hnum : |Real.sin (2 * swWaveQ V₀ E * a) - a * E / κ| ≤
        ((2 * a / κ) ^ 2 + a / κ ^ 3) * E ^ 2 := by
      rw [hsin_eq]
      calc |Real.sin (2 * θ) - a * E / κ|
          ≤ |Real.sin (2 * θ) - 2 * θ| + |2 * θ - a * E / κ| := abs_sub_le _ _ _
        _ ≤ (2 * θ) ^ 2 + (a / κ ^ 3) * E ^ 2 :=
            add_le_add (abs_sin_sub_id_le_sq (mul_nonneg zero_le_two hθ0)) h2
        _ ≤ (2 * ((a / κ) * E)) ^ 2 + (a / κ ^ 3) * E ^ 2 := by gcongr
        _ = ((2 * a / κ) ^ 2 + a / κ ^ 3) * E ^ 2 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE.1,
      show Real.sin (2 * swWaveQ V₀ E * a) / E - a / κ =
        (Real.sin (2 * swWaveQ V₀ E * a) - a * E / κ) / E by field_simp [hE.1.ne'],
      abs_div, abs_of_pos hE.1]
    exact (div_le_div_of_nonneg_right hnum hE.1.le).trans_eq (by field_simp [hE.1.ne'])

/-- Generic low-energy threshold law `τ_P(E) + cot(κ a)/(κ √E) = O(√E)` (`eq:tauP-threshold`). -/
theorem swPeresClock_threshold_generic {V₀ a : ℝ} (hV₀ : 0 < V₀)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    (fun E : ℝ ↦
      swPeresClock V₀ a E - (-Real.cot (swKappa V₀ * a) / (swKappa V₀ * Real.sqrt E)))
      =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  let κ := swKappa V₀
  have hκ_pos : 0 < κ := swKappa_pos hV₀
  let N₀ : ℝ := -(1 / 2 : ℝ) * V₀ ^ 2 * Real.sin (2 * κ * a)
  let D₀ : ℝ := κ * V₀ ^ 2 * Real.sin (κ * a) ^ 2
  have hD₀_ne : D₀ ≠ 0 := by positivity
  let Num : ℝ → ℝ := fun E ↦ a * E * swWaveQ V₀ E * (2 * E + V₀) -
    (1 / 2 : ℝ) * V₀ ^ 2 * Real.sin (2 * swWaveQ V₀ E * a)
  let Den : ℝ → ℝ := fun E ↦
    swWaveQ V₀ E * (4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2)
  have hq1 := swWaveQ_isBigO_one hV₀
  have hid : (fun E : ℝ ↦ E) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := isBigO_refl _ _
  have hE1 : (fun E : ℝ ↦ E) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    IsBigO.of_bound V₀ (by
      filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
      rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos hE.1]; exact hE.2.le)
  have h2EV : (fun E : ℝ ↦ 2 * E + V₀) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (hE1.const_mul_left 2).add (isBigO_const_one ℝ V₀ _)
  have hNum : (fun E ↦ Num E - N₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have ht1 : (fun E ↦ a * E * swWaveQ V₀ E * (2 * E + V₀)) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) :=
      isBigO_mul_bounded (isBigO_mul_bounded (hid.const_mul_left a) hq1) h2EV
    have ht2 := (sin_swWaveQ_sub_isBigO hV₀ (2 * a)).const_mul_left ((1 / 2 : ℝ) * V₀ ^ 2)
    refine (ht1.sub ht2).congr' (Eventually.of_forall fun E ↦ ?_) EventuallyEq.rfl
    dsimp [Num, N₀, κ]
    rw [show swWaveQ V₀ E * (2 * a) = 2 * swWaveQ V₀ E * a by ring,
      show κ * (2 * a) = 2 * κ * a by ring]
    ring
  have hDen : (fun E ↦ Den E - D₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have ht1 : (fun E ↦ 4 * E * swWaveQ V₀ E ^ 3) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
      simpa [one_pow, mul_assoc] using (hid.const_mul_left 4).mul (hq1.pow 3)
    have ht2 : (fun E ↦ V₀ ^ 2 * (swWaveQ V₀ E * Real.sin (swWaveQ V₀ E * a) ^ 2 -
        κ * Real.sin (κ * a) ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
      have hsin_sq1 : (fun E ↦ Real.sin (swWaveQ V₀ E * a) ^ 2) =O[𝓝[>] (0 : ℝ)]
          (fun _ ↦ (1 : ℝ)) := by
        simpa [one_pow] using (isBigO_sin_one (fun E ↦ swWaveQ V₀ E * a)).pow 2
      have h1 := isBigO_mul_bounded (swWaveQ_sub_kappa_isBigO hV₀) hsin_sq1
      have h2 := (sin_sq_swWaveQ_sub_isBigO hV₀ a).const_mul_left κ
      refine ((h1.add h2).const_mul_left (V₀ ^ 2)).congr'
        (Eventually.of_forall fun E ↦ by dsimp [κ]; ring) EventuallyEq.rfl
    exact (ht1.add ht2).congr' (Eventually.of_forall fun E ↦ by dsimp [Den, D₀]; ring)
      EventuallyEq.rfl
  have hrat := isBigO_div_sub_of_isBigO hD₀_ne hNum hDen tendsto_id_nhdsGT_zero
  have hN₀D₀ : N₀ / D₀ = -Real.cot (κ * a) / κ := by
    dsimp [N₀, D₀]
    rw [Real.cot_eq_cos_div_sin, show 2 * κ * a = 2 * (κ * a) by ring, Real.sin_two_mul]
    field_simp [hκ_pos.ne', hsin, hV₀.ne']
  refine isBigO_sqrt_of_div_inv_sqrt hrat ?_ (Eventually.of_forall fun E ↦ by
    rw [hN₀D₀]; dsimp [κ]; ring)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  have hE_pos : 0 < E := hE.1
  have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by linarith)
  rw [swPeresClock_eq_rational hV₀ hE_pos]; dsimp [Num, Den]
  field_simp [(Real.sqrt_pos.mpr hE_pos).ne', hq_pos.ne', (by positivity :
    4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2 ≠ 0)]

/-- Equivalence form `τ_P(E) ~ C_thr / √E` when `cos(κ a) ≠ 0` (`eq:Cthr-def`). -/
theorem swPeresClock_threshold_generic_isEquivalent {V₀ a : ℝ} (hV₀ : 0 < V₀)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) (hcos : Real.cos (swKappa V₀ * a) ≠ 0) :
    swPeresClock V₀ a ~[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ swThresholdCoeff V₀ a / Real.sqrt E) := by
  have hκ_pos : 0 < swKappa V₀ := swKappa_pos hV₀
  have hC_ne : swThresholdCoeff V₀ a ≠ 0 := by
    rw [swThresholdCoeff_def, Real.cot_eq_cos_div_sin, div_ne_zero_iff, neg_ne_zero,
      div_ne_zero_iff]
    exact ⟨⟨hcos, hsin⟩, hκ_pos.ne'⟩
  have ho : Real.sqrt =o[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ swThresholdCoeff V₀ a / Real.sqrt E) := by
    rw [isLittleO_iff_tendsto']
    · have ht : Tendsto (fun E : ℝ ↦ E / swThresholdCoeff V₀ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zero_div] using
          ((continuousAt_id (x := (0 : ℝ))).div_const
            (swThresholdCoeff V₀ a)).tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
      have hsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.1.le
      field_simp [Real.sqrt_ne_zero'.mpr hE.1, hC_ne]; exact hsq.symm
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE h0
      exact absurd h0 (div_ne_zero hC_ne (Real.sqrt_ne_zero'.mpr hE.1))
  have hsub_eq : (fun E : ℝ ↦ swPeresClock V₀ a E - swThresholdCoeff V₀ a / Real.sqrt E) =
      (fun E : ℝ ↦
        swPeresClock V₀ a E - (-Real.cot (swKappa V₀ * a) / (swKappa V₀ * Real.sqrt E))) := by
    ext E; rw [swThresholdCoeff_def]; ring
  exact IsLittleO.isEquivalent (by
    rw [Pi.sub_def, hsub_eq]
    exact (swPeresClock_threshold_generic hV₀ hsin).trans_isLittleO ho)

/-- Generic threshold-subtracted clock satisfies `τ_sub(E) = O(√E)` (`eq:tausub-vanish`). -/
theorem swSubtractedClock_isBigO_sqrt {V₀ a : ℝ} (hV₀ : 0 < V₀)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    swSubtractedClock V₀ a =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
  (swPeresClock_threshold_generic hV₀ hsin).congr'
    (Eventually.of_forall fun E ↦ by rw [swSubtractedClock_apply, swThresholdCoeff_def]; ring)
    EventuallyEq.rfl

/-- Generic threshold-subtracted clock vanishes at threshold: `τ_sub(E) → 0` as `E → 0⁺`
(`eq:tausub-vanish`). -/
theorem tendsto_swSubtractedClock_zero {V₀ a : ℝ} (hV₀ : 0 < V₀)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    Tendsto (swSubtractedClock V₀ a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (swSubtractedClock_isBigO_sqrt hV₀ hsin).trans_tendsto
    (by simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)

/-- Half-bound threshold law `τ_P(E) - a / (8 √E) = O(√E)` when `sin(κ a) = 0`
(`eq:tauP-halfbound`). -/
theorem swPeresClock_threshold_halfbound {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) = 0) :
    (fun E : ℝ ↦ swPeresClock V₀ a E - a / (8 * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  let κ := swKappa V₀
  have hκ_pos : 0 < κ := swKappa_pos hV₀
  have hκ_sq : κ ^ 2 = V₀ := swKappa_sq hV₀.le
  obtain ⟨hsin_sq, _, hsin_2_div⟩ := halfbound_sin_bounds hV₀ ha hsin
  have hq_sub := swWaveQ_sub_kappa_isBigO hV₀
  have hq1 := swWaveQ_isBigO_one hV₀
  let NumE : ℝ → ℝ := fun E ↦ a * swWaveQ V₀ E * (2 * E + V₀) -
    (1 / 2 : ℝ) * V₀ ^ 2 * (Real.sin (2 * swWaveQ V₀ E * a) / E)
  let DenE : ℝ → ℝ := fun E ↦
    swWaveQ V₀ E * (4 * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * (Real.sin (swWaveQ V₀ E * a) ^ 2 / E))
  have hq3_sub : (fun E ↦ swWaveQ V₀ E ^ 3 - κ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have hbd : (fun E ↦ swWaveQ V₀ E ^ 2 + swWaveQ V₀ E * κ + κ ^ 2) =O[𝓝[>] (0 : ℝ)]
        (fun _ ↦ (1 : ℝ)) := by
      have hq2_1 : (fun E ↦ swWaveQ V₀ E ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
        simpa [one_pow] using hq1.pow 2
      exact (hq2_1.add (isBigO_mul_bounded hq1 (isBigO_const_one ℝ κ _))).add
        (isBigO_const_one ℝ (κ ^ 2) _)
    exact (isBigO_mul_bounded hq_sub hbd).congr'
      (Eventually.of_forall fun E ↦ by dsimp [κ]; ring) EventuallyEq.rfl
  have hNumE : (fun E ↦ NumE E - (1 / 2 : ℝ) * a * κ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have ht1 : (fun E ↦ a * (swWaveQ V₀ E * (2 * E + V₀) - κ * V₀)) =O[𝓝[>] (0 : ℝ)]
        (fun E ↦ E) :=
      (((hq_sub.const_mul_left V₀).add ((isBigO_mul_bounded (isBigO_refl _ _)
        hq1).const_mul_left 2)).const_mul_left a).congr'
        (Eventually.of_forall fun E ↦ by ring) EventuallyEq.rfl
    have ht2 := hsin_2_div.const_mul_left ((1 / 2 : ℝ) * V₀ ^ 2)
    have hκ3 : κ ^ 3 = κ * V₀ := by rw [pow_succ, hκ_sq, mul_comm]
    have hVκ : V₀ ^ 2 * (a / κ) = a * κ * V₀ := by
      rw [show V₀ ^ 2 = κ ^ 2 * V₀ by rw [← hκ_sq, sq]]; field_simp [hκ_pos.ne']
    refine (ht1.sub ht2).congr' (Eventually.of_forall fun E ↦ ?_) EventuallyEq.rfl
    rw [hκ3]; dsimp [NumE, κ]; dsimp [κ] at hVκ; linear_combination (1 / 2 : ℝ) * hVκ
  have hDenE : (fun E ↦ DenE E - 4 * κ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have ht1 := hq3_sub.const_mul_left 4
    have ht2 := (isBigO_bounded_mul hq1 hsin_sq).const_mul_left (V₀ ^ 2)
    refine (ht1.add ht2).congr' (Eventually.of_forall fun E ↦ by dsimp [DenE]; ring)
      EventuallyEq.rfl
  have hrat := isBigO_div_sub_of_isBigO (by positivity : (4 * κ ^ 3 : ℝ) ≠ 0)
    hNumE hDenE tendsto_id_nhdsGT_zero
  refine isBigO_sqrt_of_div_inv_sqrt hrat ?_ (Eventually.of_forall fun E ↦ by
    rw [show ((1 / 2 : ℝ) * a * κ ^ 3 / (4 * κ ^ 3)) * (Real.sqrt E)⁻¹ =
      a / (8 * Real.sqrt E) by field_simp [hκ_pos.ne']; ring])
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  have hE_pos : 0 < E := hE.1
  have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by linarith)
  rw [swPeresClock_eq_rational hV₀ hE_pos]; dsimp [NumE, DenE]
  field_simp [(Real.sqrt_pos.mpr hE_pos).ne', hq_pos.ne', hE_pos.ne', (by positivity :
    4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2 ≠ 0)]

/-- Low-energy expansion of the transmission factor `t(E) e^{ika}`
(`eq:amp-threshold-expansion`). -/
theorem swTransFactor_threshold_expansion {V₀ a : ℝ} (hV₀ : 0 < V₀)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    (fun E : ℝ ↦ swTransFactor V₀ a E -
      ((2 * I * (Real.sqrt E : ℂ) /
        ((swKappa V₀ * Real.sin (swKappa V₀ * a) : ℝ) : ℂ)) *
        (1 - 2 * I * ((Real.cot (swKappa V₀ * a) / swKappa V₀ : ℝ) : ℂ) *
          (Real.sqrt E : ℂ))))
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) := by
  let κ := swKappa V₀
  have hκ_pos : 0 < κ := swKappa_pos hV₀
  have hκ_sq : κ ^ 2 = V₀ := swKappa_sq hV₀.le
  let A₀ : ℂ := ((V₀ * Real.sin (κ * a) : ℝ) : ℂ)
  let A₁ : ℂ := 2 * I * (κ : ℂ) * (Real.cos (κ * a) : ℂ)
  let N₀ : ℂ := 2 * I * (κ : ℂ)
  have hA₀_ne : A₀ ≠ 0 := ofReal_ne_zero.mpr (mul_ne_zero hV₀.ne' hsin)
  let N : ℝ → ℂ := fun E ↦ 2 * I * (Real.sqrt E : ℂ) * (swWaveQ V₀ E : ℂ)
  let D : ℝ → ℂ := fun E ↦ ((2 * E + V₀ : ℝ) : ℂ) * (Real.sin (swWaveQ V₀ E * a) : ℂ) +
    2 * I * (Real.sqrt E : ℂ) * (swWaveQ V₀ E : ℂ) * (Real.cos (swWaveQ V₀ E * a) : ℂ)
  let R_D : ℝ → ℂ := fun E ↦ D E - (A₀ + A₁ * (Real.sqrt E : ℂ))
  have hid : (fun E : ℝ ↦ E) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := isBigO_refl _ _
  have hsqrt1 : (fun E : ℝ ↦ Real.sqrt E) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    IsBigO.of_bound (Real.sqrt V₀) (by
      filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
      rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hE.2.le)
  have hq_sub := swWaveQ_sub_kappa_isBigO hV₀
  have hsin_sub := sin_swWaveQ_sub_isBigO hV₀ a
  have hcos_sub : (fun E ↦ Real.cos (swWaveQ V₀ E * a) - Real.cos (κ * a)) =O[𝓝[>] (0 : ℝ)]
      (fun E ↦ E) := by
    refine (IsBigO.of_bound |a| ?_).trans hq_sub
    filter_upwards with E
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
      show a * (swWaveQ V₀ E - κ) = swWaveQ V₀ E * a - κ * a by ring]
    exact Real.abs_cos_sub_cos_le _ _
  have hRD : R_D =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have hre : (fun E : ℝ ↦ ((2 * E + V₀) * Real.sin (swWaveQ V₀ E * a) -
        V₀ * Real.sin (κ * a) : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
      have h1 := isBigO_mul_bounded (hid.const_mul_left 2)
        (isBigO_sin_one (fun E ↦ swWaveQ V₀ E * a))
      have h2 := hsin_sub.const_mul_left V₀
      exact (h1.add h2).congr' (Eventually.of_forall fun E ↦ by ring) EventuallyEq.rfl
    have him : (fun E : ℝ ↦ 2 * Real.sqrt E * (swWaveQ V₀ E * Real.cos (swWaveQ V₀ E * a) -
        κ * Real.cos (κ * a))) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
      have hsub := (isBigO_mul_bounded hq_sub (isBigO_cos_one (fun E ↦ swWaveQ V₀ E * a))).add
        (hcos_sub.const_mul_left κ)
      exact (isBigO_bounded_mul (hsqrt1.const_mul_left 2) hsub).congr'
        (Eventually.of_forall fun E ↦ by ring) EventuallyEq.rfl
    have hre_c := isBigO_ofReal_comp hre
    have him_c := (isBigO_ofReal_comp him).const_mul_left I
    exact (hre_c.add him_c).congr' (Eventually.of_forall fun E ↦ by
      dsimp [R_D, D, A₀, A₁]; push_cast; ring) EventuallyEq.rfl
  have hD_lim : Tendsto (fun E ↦ D E - A₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun E : ℝ ↦ (Real.sqrt E : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Function.comp_def, Real.sqrt_zero] using h
    have hsum : Tendsto (fun E : ℝ ↦ A₁ * (Real.sqrt E : ℂ) + R_D E) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (h0.const_mul A₁).add (hRD.trans_tendsto tendsto_id_nhdsGT_zero)
    exact hsum.congr' (Eventually.of_forall fun E ↦ by dsimp [R_D]; ring)
  have hD_lb : ∀ᶠ E in 𝓝[>] (0 : ℝ), ‖A₀‖ / 2 ≤ ‖D E‖ := by
    filter_upwards [hD_lim (Metric.ball_mem_nhds 0 (by positivity : 0 < ‖A₀‖ / 2))] with E hE
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hE
    linarith [norm_sub_norm_le A₀ (D E), norm_sub_rev A₀ (D E)]
  obtain ⟨C_R, hCR0, hCR⟩ := hRD.exists_nonneg
  let C_tot : ℝ := (2 / κ * ‖A₀‖ ^ 2 + ‖N₀‖ * ‖A₁‖ ^ 2 +
    C_R * ‖N₀‖ * (‖A₀‖ + ‖A₁‖ * Real.sqrt V₀)) / ((‖A₀‖ / 2) * ‖A₀‖ ^ 2)
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [Ioo_mem_nhdsGT hV₀, hD_lb, hCR.bound] with E hE hDx hrx
  have hE_pos : 0 < E := hE.1
  have hk_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
  have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by linarith)
  have hDx_ne : D E ≠ 0 := norm_pos_iff.mp (by linarith [norm_pos_iff.mpr hA₀_ne])
  have htf_eq : swTransFactor V₀ a E = N E / D E := by
    obtain ⟨hinv, hz⟩ := swTransFactor_eq_inv (a := a) hV₀ hE_pos
    rw [hinv, eq_div_iff hDx_ne]
    set z := (Real.cos (swWaveQ V₀ E * a) : ℂ) - I * (((swWaveK E ^ 2 + swWaveQ V₀ E ^ 2) /
      (2 * swWaveK E * swWaveQ V₀ E) * Real.sin (swWaveQ V₀ E * a) : ℝ) : ℂ)
    have hDz : D E = N E * z := by
      have hk2 : swWaveK E ^ 2 = E := swWaveK_sq hE_pos.le
      have hq2 : swWaveQ V₀ E ^ 2 = E + V₀ := swWaveQ_sq (by linarith)
      dsimp [D, N, z]; rw [hk2, hq2, swWaveK_apply]
      have hkc : (Real.sqrt E : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk_pos.ne'
      have hqc : (swWaveQ V₀ E : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq_pos.ne'
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hkc, hqc]; ring_nf; rw [Complex.I_sq]; ring
    rw [hDz, mul_comm (N E) z, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hT_eq : (2 * I * (Real.sqrt E : ℂ) / ((κ * Real.sin (κ * a) : ℝ) : ℂ)) *
      (1 - 2 * I * ((Real.cot (κ * a) / κ : ℝ) : ℂ) * (Real.sqrt E : ℂ)) =
      N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ)) / A₀ ^ 2 := by
    have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ_pos.ne'
    have hsc : Complex.sin ((κ : ℂ) * (a : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; exact ofReal_ne_zero.mpr hsin
    have hVκ : (V₀ : ℂ) = (κ : ℂ) ^ 2 := by exact_mod_cast hκ_sq.symm
    rw [Real.cot_eq_cos_div_sin]
    dsimp [N₀, A₀, A₁]; push_cast; rw [hVκ]; field_simp [hκc, hsc]
  rw [htf_eq, hT_eq, div_sub_div _ _ hDx_ne (pow_ne_zero 2 hA₀_ne)]
  have hnum_id : N E * A₀ ^ 2 - D E * (N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ))) =
      (N E - N₀ * (Real.sqrt E : ℂ)) * A₀ ^ 2 + N₀ * A₁ ^ 2 * ((Real.sqrt E : ℂ) * (E : ℂ)) -
        R_D E * N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ)) := by
    have hsq : (E : ℂ) = (Real.sqrt E : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hE_pos.le]
    have hD_sub : D E = A₀ + A₁ * (Real.sqrt E : ℂ) + R_D E := by dsimp [R_D]; ring
    rw [hD_sub, hsq]; ring
  have hsqrt_norm : ‖(Real.sqrt E : ℂ)‖ = Real.sqrt E := by
    rw [Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
  have ht1 : ‖(N E - N₀ * (Real.sqrt E : ℂ)) * A₀ ^ 2‖ ≤
      (2 / κ * ‖A₀‖ ^ 2) * (Real.sqrt E * E) := by
    have heq : (N E - N₀ * (Real.sqrt E : ℂ)) * A₀ ^ 2 =
        2 * I * (Real.sqrt E : ℂ) * ((swWaveQ V₀ E - κ : ℝ) : ℂ) * A₀ ^ 2 := by
      dsimp [N, N₀]; push_cast; ring
    obtain ⟨h0, h1⟩ := swWaveQ_sub_kappa_le hV₀ hE_pos.le
    have hsub_norm : ‖((swWaveQ V₀ E - κ : ℝ) : ℂ)‖ = swWaveQ V₀ E - κ := by
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
    rw [heq]
    simp only [norm_mul, norm_pow, Complex.norm_I,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one, hsqrt_norm, hsub_norm]
    exact (by gcongr : 2 * Real.sqrt E * (swWaveQ V₀ E - κ) * ‖A₀‖ ^ 2 ≤
      2 * Real.sqrt E * (E / κ) * ‖A₀‖ ^ 2).trans_eq (by ring)
  have ht2 : ‖N₀ * A₁ ^ 2 * ((Real.sqrt E : ℂ) * (E : ℂ))‖ =
      (‖N₀‖ * ‖A₁‖ ^ 2) * (Real.sqrt E * E) := by
    have hEnorm : ‖(E : ℂ)‖ = E := by rw [Complex.norm_real, Real.norm_of_nonneg hE_pos.le]
    simp only [norm_mul, norm_pow, hsqrt_norm, hEnorm]
  have ht3 : ‖R_D E * N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ))‖ ≤
      (C_R * ‖N₀‖ * (‖A₀‖ + ‖A₁‖ * Real.sqrt V₀)) * (Real.sqrt E * E) := by
    have hR : ‖R_D E‖ ≤ C_R * E := by
      simpa [Real.norm_eq_abs, abs_of_pos hE_pos] using hrx
    have hA : ‖A₀ - A₁ * (Real.sqrt E : ℂ)‖ ≤ ‖A₀‖ + ‖A₁‖ * Real.sqrt V₀ :=
      (norm_sub_le _ _).trans (by rw [norm_mul, hsqrt_norm]; gcongr; exact hE.2.le)
    rw [norm_mul, norm_mul, norm_mul, hsqrt_norm]
    calc ‖R_D E‖ * ‖N₀‖ * Real.sqrt E * ‖A₀ - A₁ * (Real.sqrt E : ℂ)‖
        ≤ (C_R * E) * ‖N₀‖ * Real.sqrt E * (‖A₀‖ + ‖A₁‖ * Real.sqrt V₀) := by gcongr
      _ = (C_R * ‖N₀‖ * (‖A₀‖ + ‖A₁‖ * Real.sqrt V₀)) * (Real.sqrt E * E) := by ring
  have hnum_le : ‖N E * A₀ ^ 2 - D E * (N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ)))‖ ≤
      (2 / κ * ‖A₀‖ ^ 2 + ‖N₀‖ * ‖A₁‖ ^ 2 +
        C_R * ‖N₀‖ * (‖A₀‖ + ‖A₁‖ * Real.sqrt V₀)) * (Real.sqrt E * E) := by
    rw [hnum_id]
    linarith [norm_sub_le ((N E - N₀ * (Real.sqrt E : ℂ)) * A₀ ^ 2 +
        N₀ * A₁ ^ 2 * ((Real.sqrt E : ℂ) * (E : ℂ)))
        (R_D E * N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ))),
      norm_add_le ((N E - N₀ * (Real.sqrt E : ℂ)) * A₀ ^ 2)
        (N₀ * A₁ ^ 2 * ((Real.sqrt E : ℂ) * (E : ℂ))), ht1, ht2, ht3]
  rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hE_pos.le _),
    ← rpow_three_halves_eq hE_pos]
  calc ‖N E * A₀ ^ 2 - D E * (N₀ * (Real.sqrt E : ℂ) * (A₀ - A₁ * (Real.sqrt E : ℂ)))‖ /
        (‖D E‖ * ‖A₀‖ ^ 2)
      ≤ ((2 / κ * ‖A₀‖ ^ 2 + ‖N₀‖ * ‖A₁‖ ^ 2 +
          C_R * ‖N₀‖ * (‖A₀‖ + ‖A₁‖ * Real.sqrt V₀)) * (Real.sqrt E * E)) /
          ((‖A₀‖ / 2) * ‖A₀‖ ^ 2) := by gcongr
    _ = C_tot * (Real.sqrt E * E) := by dsimp [C_tot]; ring

/-! ### 3. Interior Wavefunction, Dwell Time, and Wigner Phase Delay (`sec:comparison`) -/

private lemma swInteriorWave_trig_eq {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) (x : ℝ) :
    let q := swWaveQ V₀ E
    let k := swWaveK E
    let c₀ := swInteriorCoeffA V₀ a E + swInteriorCoeffB V₀ a E
    let c₁ := I * (q : ℂ) * (swInteriorCoeffA V₀ a E - swInteriorCoeffB V₀ a E)
    swInteriorWave V₀ a E x =
      c₀ * Complex.cos ((q : ℂ) * (x : ℂ)) + (c₁ / (q : ℂ)) * Complex.sin ((q : ℂ) * (x : ℂ)) ∧
    swInteriorWave V₀ a E x =
      swTransFactor V₀ a E * ((Real.cos (q * (x - a)) : ℂ) +
        I * ((k / q : ℝ) : ℂ) * (Real.sin (q * (x - a)) : ℂ)) := by
  intro q k c₀ c₁
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  have hqc : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq_pos.ne'
  have hexp_p (z : ℂ) : exp (I * z) = Complex.cos z + Complex.sin z * I := by
    rw [mul_comm I z]; exact Complex.exp_mul_I z
  have hexp_m (z : ℂ) : exp (-I * z) = Complex.cos z - Complex.sin z * I := by
    rw [show -I * z = (-z) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  constructor
  · dsimp only [q, c₀, c₁] at hqc ⊢
    rw [swInteriorWave_apply, mul_assoc I, mul_assoc (-I), hexp_p, hexp_m]
    field_simp [hqc]; ring
  · have ha1 : exp (-I * (q : ℂ) * (a : ℂ)) * exp (I * (q : ℂ) * (x : ℂ)) =
        exp (I * ((q * (x - a) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have ha2 : exp (I * (q : ℂ) * (a : ℂ)) * exp (-I * (q : ℂ) * (x : ℂ)) =
        exp (-I * ((q * (x - a) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hpull : (((q + k) / (2 * q) : ℝ) : ℂ) * exp (-I * (q : ℂ) * (a : ℂ)) *
          swTransFactor V₀ a E * exp (I * (q : ℂ) * (x : ℂ)) +
        (((q - k) / (2 * q) : ℝ) : ℂ) * exp (I * (q : ℂ) * (a : ℂ)) * swTransFactor V₀ a E *
          exp (-I * (q : ℂ) * (x : ℂ)) =
        swTransFactor V₀ a E * ((((q + k) / (2 * q) : ℝ) : ℂ) *
          exp (I * ((q * (x - a) : ℝ) : ℂ)) +
          (((q - k) / (2 * q) : ℝ) : ℂ) * exp (-I * ((q * (x - a) : ℝ) : ℂ))) := by
      rw [← ha1, ← ha2]; ring
    rw [swInteriorWave_apply, swInteriorCoeffA_apply, swInteriorCoeffB_apply, hpull,
      hexp_p, hexp_m, Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast; field_simp [hqc]; ring

/-- On `[0, a]`, any left-incidence scattering solution of the attractive square well at energy
`E > 0` coincides with the interior wavefunction `swInteriorWave V₀ a E` (`eq:psiII-def`). -/
theorem swInteriorWave_eq_scattSol {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a) (hE : 0 < E)
    {ψ ψ' : ℝ → ℂ} {r t : ℂ}
    (hsol : TitchmarshWeyl.IsSchrodingerSolOn (squareWellPotential V₀ a) (E : ℂ) ψ ψ' Set.univ)
    (hL_neg : ∀ x < 0, ψ x = exp (I * (Real.sqrt E : ℂ) * (x : ℂ)) +
      r * exp (-I * (Real.sqrt E : ℂ) * (x : ℂ)))
    (hR_pos : ∀ x > a, ψ x = t * exp (I * (Real.sqrt E : ℂ) * (x : ℂ)))
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ψ x = swInteriorWave V₀ a E x := by
  let k := Real.sqrt E
  let q := swWaveQ V₀ E
  have hk_ne : k ≠ 0 := Real.sqrt_ne_zero'.mpr hE
  have hV := isCompactPotential_squareWell V₀ ha.le
  have hEk : ((k : ℂ) ^ 2) = (E : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hE.le]
  have hsol_k : TitchmarshWeyl.IsSchrodingerSolOn (squareWellPotential V₀ a) ((k : ℂ) ^ 2)
      ψ ψ' Set.univ := hEk.symm ▸ hsol
  have ht_eq : t = swTransAmp V₀ a E :=
    (leftIncidenceScattSol_amps_eq hV hk_ne hsol_k hL_neg hR_pos).2.trans
      (transAmp_squareWell hV₀ ha hE)
  let φR (s : ℝ) : ℂ := swTransAmp V₀ a E * exp (I * (k : ℂ) * (s : ℂ))
  let φR' (s : ℝ) : ℂ := I * (k : ℂ) * swTransAmp V₀ a E * exp (I * (k : ℂ) * (s : ℂ))
  have hcexp_cont : Continuous (fun s : ℝ ↦ exp (I * (k : ℂ) * (s : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hφR_cont : Continuous φR := continuous_const.mul hcexp_cont
  have hφR'_cont : Continuous φR' := continuous_const.mul hcexp_cont
  have hφR_d : ∀ s : ℝ, HasDerivAt φR (φR' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (I * (k : ℂ) * (u : ℂ)))
        (exp (I * (k : ℂ) * (s : ℂ)) * (I * (k : ℂ))) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (I * (k : ℂ))).cexp
    convert h1.const_mul (swTransAmp V₀ a E) using 1; ring
  have hcont_ψ : Continuous ψ := hsol.continuous
  have hcont_ψ' : Continuous ψ' := hsol.continuous_deriv
  have hcexp_cancel : exp (-I * (Real.sqrt E : ℂ) * (a : ℂ)) *
      exp (I * (k : ℂ) * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp [k]
  have hψa : ψ a = swTransFactor V₀ a E := by
    have h1 := (hcont_ψ.continuousAt (x := a)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi a))
    have h2 : Tendsto ψ (𝓝[>] a) (𝓝 (φR a)) :=
      (hφR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ by rw [hR_pos s hs, ht_eq])
    rw [tendsto_nhds_unique h1 h2]; dsimp [φR]; rw [swTransAmp_apply, swWaveK_apply]
    linear_combination swTransFactor V₀ a E * hcexp_cancel
  have hψ'a : ψ' a = I * (k : ℂ) * swTransFactor V₀ a E := by
    have hder : ∀ s ∈ Ioi a, ψ' s = φR' s := fun s hs ↦ by
      have hev : ψ =ᶠ[𝓝 s] φR := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu; rw [hR_pos u hu, ht_eq]
      exact ((hφR_d s).congr_of_eventuallyEq hev).unique (hsol.hasDerivAt s) |>.symm
    have h1 := (hcont_ψ'.continuousAt (x := a)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi a))
    have h2 : Tendsto ψ' (𝓝[>] a) (𝓝 (φR' a)) :=
      (hφR'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hder s hs).symm)
    rw [tendsto_nhds_unique h1 h2]; dsimp [φR']; rw [swTransAmp_apply, swWaveK_apply]
    linear_combination I * (k : ℂ) * swTransFactor V₀ a E * hcexp_cancel
  let c₀ := swInteriorCoeffA V₀ a E + swInteriorCoeffB V₀ a E
  let c₁ := I * (q : ℂ) * (swInteriorCoeffA V₀ a E - swInteriorCoeffB V₀ a E)
  let φ' (s : ℝ) : ℂ :=
    -c₀ * (q : ℂ) * Complex.sin ((q : ℂ) * (s : ℂ)) + c₁ * Complex.cos ((q : ℂ) * (s : ℂ))
  have hq_eq : Real.sqrt (k ^ 2 + V₀) = q := by dsimp [q]; rw [swWaveQ_apply, Real.sq_sqrt hE.le]
  have hsw_sol : TitchmarshWeyl.IsSchrodingerSolOn (squareWellPotential V₀ a) ((k : ℂ) ^ 2)
      (swInteriorWave V₀ a E) φ' (Icc 0 a) := by
    have htrig := isSchrodingerSolOn_squareWell_trig hV₀ ha.le k c₀ c₁
    have h1 : (fun x : ℝ ↦ c₀ * Complex.cos ((Real.sqrt (k ^ 2 + V₀) : ℂ) * (x : ℂ)) +
        (c₁ / (Real.sqrt (k ^ 2 + V₀) : ℂ)) *
          Complex.sin ((Real.sqrt (k ^ 2 + V₀) : ℂ) * (x : ℂ))) =
        swInteriorWave V₀ a E :=
      funext fun s ↦ by rw [hq_eq]; exact (swInteriorWave_trig_eq (a := a) hV₀ hE s).1.symm
    have h2 : (fun x : ℝ ↦ -c₀ * (Real.sqrt (k ^ 2 + V₀) : ℂ) *
          Complex.sin ((Real.sqrt (k ^ 2 + V₀) : ℂ) * (x : ℂ)) +
        c₁ * Complex.cos ((Real.sqrt (k ^ 2 + V₀) : ℂ) * (x : ℂ))) = φ' :=
      funext fun s ↦ by rw [hq_eq]
    dsimp only at htrig; rw [h1, h2] at htrig; exact htrig
  have hφa : swInteriorWave V₀ a E a = swTransFactor V₀ a E := by
    rw [(swInteriorWave_trig_eq (a := a) hV₀ hE a).2]; simp
  have hφ'a : φ' a = I * (k : ℂ) * swTransFactor V₀ a E := by
    have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (swWaveQ_pos (by positivity)).ne'
    have h1 : HasDerivAt (swInteriorWave V₀ a E) (φ' a) a := by
      have harg : HasDerivAt (fun s : ℝ ↦ (q : ℂ) * (s : ℂ)) (q : ℂ) a := by
        simpa using (hasDerivAt_id a).ofReal_comp.const_mul (q : ℂ)
      have hd := (((Complex.hasDerivAt_cos _).comp a harg).const_mul c₀).add
        (((Complex.hasDerivAt_sin _).comp a harg).const_mul (c₁ / (q : ℂ)))
      change HasDerivAt (fun s : ℝ ↦ c₀ * Complex.cos ((q : ℂ) * (s : ℂ)) +
          (c₁ / (q : ℂ)) * Complex.sin ((q : ℂ) * (s : ℂ))) _ a at hd
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [q, c₀, c₁]
        exact (swInteriorWave_trig_eq (a := a) hV₀ hE s).1)).congr_deriv ?_
      dsimp [φ']; field_simp [hq_ne]
    have h2 : HasDerivAt (swInteriorWave V₀ a E) (I * (k : ℂ) * swTransFactor V₀ a E) a := by
      have harg : HasDerivAt (fun s : ℝ ↦ q * (s - a)) q a := by
        simpa using ((hasDerivAt_id a).sub_const a).const_mul q
      have hc := (Real.hasDerivAt_cos (q * (a - a))).comp a harg
      have hs := (Real.hasDerivAt_sin (q * (a - a))).comp a harg
      have hd := (hc.ofReal_comp.add (hs.ofReal_comp.const_mul
        (I * ((swWaveK E / q : ℝ) : ℂ)))).const_mul (swTransFactor V₀ a E)
      change HasDerivAt (fun s : ℝ ↦ swTransFactor V₀ a E * ((Real.cos (q * (s - a)) : ℂ) +
          I * ((swWaveK E / q : ℝ) : ℂ) * (Real.sin (q * (s - a)) : ℂ))) _ a at hd
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [q]; exact (swInteriorWave_trig_eq (a := a) hV₀ hE s).2)).congr_deriv ?_
      rw [swWaveK_apply, sub_self, mul_zero, Real.sin_zero, Real.cos_zero]
      dsimp [k, q] at hq_ne ⊢; push_cast; field_simp [hq_ne]; ring
    exact h1.unique h2
  have hEnd1 := transferMatrix_endpoint_eq hV (hsol_k.mono (subset_univ _))
  have hEnd2 := transferMatrix_endpoint_eq hV hsw_sol
  have hdet_c : (transferA a (squareWellPotential V₀ a) k : ℂ) *
      (transferD a (squareWellPotential V₀ a) k : ℂ) -
      (transferB a (squareWellPotential V₀ a) k : ℂ) *
      (transferC a (squareWellPotential V₀ a) k : ℂ) = 1 := by
    exact_mod_cast transfer_det_eq_one hV k
  have hEq1 : (transferA a (squareWellPotential V₀ a) k : ℂ) * ψ 0 +
      (transferB a (squareWellPotential V₀ a) k : ℂ) * ψ' 0 =
      (transferA a (squareWellPotential V₀ a) k : ℂ) * swInteriorWave V₀ a E 0 +
      (transferB a (squareWellPotential V₀ a) k : ℂ) * φ' 0 := by
    rw [← hEnd1.1, ← hEnd2.1, hψa, hφa]
  have hEq2 : (transferC a (squareWellPotential V₀ a) k : ℂ) * ψ 0 +
      (transferD a (squareWellPotential V₀ a) k : ℂ) * ψ' 0 =
      (transferC a (squareWellPotential V₀ a) k : ℂ) * swInteriorWave V₀ a E 0 +
      (transferD a (squareWellPotential V₀ a) k : ℂ) * φ' 0 := by
    rw [← hEnd1.2, ← hEnd2.2, hψ'a, hφ'a]
  have h0 : ψ 0 = swInteriorWave V₀ a E 0 := by
    linear_combination (transferD a (squareWellPotential V₀ a) k : ℂ) * hEq1 -
      (transferB a (squareWellPotential V₀ a) k : ℂ) * hEq2 -
      (ψ 0 - swInteriorWave V₀ a E 0) * hdet_c
  have h0' : ψ' 0 = φ' 0 := by
    linear_combination -(transferC a (squareWellPotential V₀ a) k : ℂ) * hEq1 +
      (transferA a (squareWellPotential V₀ a) k : ℂ) * hEq2 - (ψ' 0 - φ' 0) * hdet_c
  exact (TitchmarshWeyl.eqOn_of_isSchrodingerSolOn hV.locallyIntegrable Set.ordConnected_Icc
    (hsol_k.mono (subset_univ _)) hsw_sol ⟨le_rfl, ha.le⟩ h0 h0').1 hx

/-- Existence of a left-incidence square-well scattering state agreeing with `swInteriorWave`
on `[0, a]` (`eq:psiII-def`). -/
theorem exists_leftIncidenceScattSol_squareWell {V₀ a E : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hE : 0 < E) :
    ∃ ψ ψ' : ℝ → ℂ,
      TitchmarshWeyl.IsSchrodingerSolOn (squareWellPotential V₀ a) (E : ℂ) ψ ψ' Set.univ ∧
      (∀ x < 0, ψ x = exp (I * (swWaveK E : ℂ) * (x : ℂ)) +
        reflAmp a (squareWellPotential V₀ a) (swWaveK E) *
          exp (-I * (swWaveK E : ℂ) * (x : ℂ))) ∧
      (∀ x ∈ Icc 0 a, ψ x = swInteriorWave V₀ a E x) ∧
      (∀ x > a, ψ x = swTransAmp V₀ a E * exp (I * (swWaveK E : ℂ) * (x : ℂ))) := by
  obtain ⟨ψ, ψ', hsol, hL, hR⟩ := existsUnique_leftIncidenceScattSol
    (isCompactPotential_squareWell V₀ ha.le) (Real.sqrt_ne_zero'.mpr hE)
  have hEk : ((Real.sqrt E : ℂ) ^ 2) = (E : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hE.le]
  have hsol_E : TitchmarshWeyl.IsSchrodingerSolOn (squareWellPotential V₀ a) (E : ℂ)
      ψ ψ' Set.univ := hEk ▸ hsol
  have ht_eq : transAmp a (squareWellPotential V₀ a) (Real.sqrt E) = swTransAmp V₀ a E :=
    transAmp_squareWell hV₀ ha hE
  refine ⟨ψ, ψ', hsol_E, fun x hx ↦ by simpa [swWaveK_apply] using hL x hx,
    fun x hx ↦ swInteriorWave_eq_scattSol hV₀ ha hE hsol_E hL hR hx,
    fun x hx ↦ by rw [swWaveK_apply, ← ht_eq]; exact hR x hx⟩

/-- Exact dwell time `τ_D(E)` for the attractive square well (`eq:tauD-exact`). -/
theorem swDwellTime_eq {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let k := swWaveK E
    let q := swWaveQ V₀ E
    swDwellTime V₀ a E =
      (k * (2 * a * (k ^ 2 + q ^ 2) + (q ^ 2 - k ^ 2) / q * Real.sin (2 * q * a))) /
        (2 * (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2)) := by
  intro k q
  have hk_pos : 0 < k := swWaveK_pos hE
  have hq_pos : 0 < q := swWaveQ_pos (by positivity)
  have hnorm : ∀ x : ℝ, ‖swInteriorWave V₀ a E x‖ ^ 2 =
      ‖swTransFactor V₀ a E‖ ^ 2 *
        ((k ^ 2 + q ^ 2) / (2 * q ^ 2) +
          ((q ^ 2 - k ^ 2) / (2 * q ^ 2)) * Real.cos (2 * q * (x - a))) := fun x ↦ by
    rw [(swInteriorWave_trig_eq (a := a) hV₀ hE x).2, norm_mul, mul_pow]
    have hnsq : ‖(Real.cos (q * (x - a)) : ℂ) +
        I * ((k / q : ℝ) : ℂ) * (Real.sin (q * (x - a)) : ℂ)‖ ^ 2 =
        Real.cos (q * (x - a)) ^ 2 + (k / q) ^ 2 * Real.sin (q * (x - a)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [hnsq]; congr 1
    rw [show 2 * q * (x - a) = 2 * (q * (x - a)) by ring, Real.cos_two_mul,
      show Real.sin (q * (x - a)) ^ 2 = 1 - Real.cos (q * (x - a)) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (q * (x - a))]]
    field_simp [hq_pos.ne']; ring
  let g : ℝ → ℝ := fun x ↦
    (k ^ 2 + q ^ 2) / (2 * q ^ 2) + ((q ^ 2 - k ^ 2) / (2 * q ^ 2)) * Real.cos (2 * q * (x - a))
  let F : ℝ → ℝ := fun x ↦
    ((k ^ 2 + q ^ 2) / (2 * q ^ 2)) * x +
      ((q ^ 2 - k ^ 2) / (4 * q ^ 3)) * Real.sin (2 * q * (x - a))
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (g x) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * q * (t - a)) (2 * q) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (2 * q)
    refine (((hasDerivAt_id x).const_mul ((k ^ 2 + q ^ 2) / (2 * q ^ 2))).add
      (((Real.hasDerivAt_sin (2 * q * (x - a))).comp x harg).const_mul
        ((q ^ 2 - k ^ 2) / (4 * q ^ 3)))).congr_deriv ?_
    dsimp [g]; field_simp [hq_pos.ne']; ring
  have hg_cont : Continuous g := by continuity
  have hint_g : ∫ x in (0 : ℝ)..a, g x =
      a * (k ^ 2 + q ^ 2) / (2 * q ^ 2) +
        ((q ^ 2 - k ^ 2) / (4 * q ^ 3)) * Real.sin (2 * q * a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hg_cont.intervalIntegrable 0 a)]
    dsimp [F]
    rw [sub_self, mul_zero, Real.sin_zero, zero_sub, show 2 * q * -a = -(2 * q * a) by ring,
      Real.sin_neg]; ring
  have htf_sq : ‖swTransFactor V₀ a E‖ ^ 2 =
      (4 * k ^ 2 * q ^ 2) / (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2) := by
    rw [(swTransFactor_eq_inv (a := a) hV₀ hE).1, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
      normSq_sub_I_mul]
    have hden_eq : Real.cos (swWaveQ V₀ E * a) ^ 2 +
        ((swWaveK E ^ 2 + swWaveQ V₀ E ^ 2) / (2 * swWaveK E * swWaveQ V₀ E) *
          Real.sin (swWaveQ V₀ E * a)) ^ 2 =
        (4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2) /
          (4 * k ^ 2 * q ^ 2) := by
      have hsc : Real.cos (q * a) ^ 2 = 1 - Real.sin (q * a) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (q * a)]
      dsimp only [k, q] at hk_pos hq_pos hsc ⊢
      rw [hsc]; field_simp [hk_pos.ne', hq_pos.ne']; ring
    rw [hden_eq, inv_div]
  have hpos_den : 4 * k ^ 2 * q ^ 2 + (q ^ 2 - k ^ 2) ^ 2 * Real.sin (q * a) ^ 2 ≠ 0 := by
    positivity
  rw [swDwellTime_apply, intervalIntegral.integral_congr (fun x _ ↦ hnorm x),
    intervalIntegral.integral_const_mul, hint_g, htf_sq]
  dsimp only [k, q] at hk_pos hq_pos hpos_den ⊢
  field_simp [hk_pos.ne', hq_pos.ne', hpos_den]; ring

private lemma swDwellTime_eq_rational {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    let q := swWaveQ V₀ E
    swDwellTime V₀ a E =
      Real.sqrt E * (2 * a * (2 * E + V₀) + (V₀ / q) * Real.sin (2 * q * a)) /
        (2 * (4 * E * q ^ 2 + V₀ ^ 2 * Real.sin (q * a) ^ 2)) := by
  intro q
  have hk_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
  have hq_sq : q ^ 2 = E + V₀ := swWaveQ_sq (by positivity)
  rw [swDwellTime_eq hV₀ hE, swWaveK_apply]
  dsimp only [q] at hq_sq ⊢
  rw [hk_sq, show E + q ^ 2 = 2 * E + V₀ by linarith, show q ^ 2 - E = V₀ by linarith]

/-- Generic low-energy dwell time satisfies `τ_D(E) = C_D √E + O(E^{3/2})`
(`eq:tauD-threshold`). -/
theorem swDwellTime_threshold_generic {V₀ a : ℝ} (hV₀ : 0 < V₀)
    (hsin : Real.sin (swKappa V₀ * a) ≠ 0) :
    (fun E : ℝ ↦ swDwellTime V₀ a E -
      Real.sqrt E * (2 * a * swKappa V₀ + Real.sin (2 * swKappa V₀ * a)) /
        (2 * swKappa V₀ ^ 3 * Real.sin (swKappa V₀ * a) ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) := by
  let κ := swKappa V₀
  have hκ_pos : 0 < κ := swKappa_pos hV₀
  have hκ_sq : κ ^ 2 = V₀ := swKappa_sq hV₀.le
  let N₀ : ℝ := 2 * a * V₀ + κ * Real.sin (2 * κ * a)
  let D₀ : ℝ := 2 * V₀ ^ 2 * Real.sin (κ * a) ^ 2
  have hD₀_ne : D₀ ≠ 0 := by positivity
  let NumD : ℝ → ℝ := fun E ↦
    2 * a * (2 * E + V₀) + (V₀ / swWaveQ V₀ E) * Real.sin (2 * swWaveQ V₀ E * a)
  let DenD : ℝ → ℝ := fun E ↦
    2 * (4 * E * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * Real.sin (swWaveQ V₀ E * a) ^ 2)
  have hid : (fun E : ℝ ↦ E) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := isBigO_refl _ _
  have hq1 := swWaveQ_isBigO_one hV₀
  have hNumD : (fun E ↦ NumD E - N₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have ht1 : (fun E : ℝ ↦ 4 * a * E) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := hid.const_mul_left (4 * a)
    have ht2 := isBigO_mul_bounded (swWaveQ_inv_mul_sub_kappa_isBigO hV₀)
      (isBigO_sin_one (fun E ↦ 2 * swWaveQ V₀ E * a))
    have ht3 := (sin_swWaveQ_sub_isBigO hV₀ (2 * a)).const_mul_left κ
    refine ((ht1.add ht2).add ht3).congr' (Eventually.of_forall fun E ↦ ?_) EventuallyEq.rfl
    dsimp [NumD, N₀, κ]
    rw [show swWaveQ V₀ E * (2 * a) = 2 * swWaveQ V₀ E * a by ring,
      show κ * (2 * a) = 2 * κ * a by ring]
    ring
  have hDenD : (fun E ↦ DenD E - D₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have ht1 : (fun E ↦ 8 * E * swWaveQ V₀ E ^ 2) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
      simpa [one_pow, mul_assoc] using (hid.const_mul_left 8).mul (hq1.pow 2)
    have ht2 := (sin_sq_swWaveQ_sub_isBigO hV₀ a).const_mul_left (2 * V₀ ^ 2)
    exact (ht1.add ht2).congr' (Eventually.of_forall fun E ↦ by dsimp [DenD, D₀, κ]; ring)
      EventuallyEq.rfl
  have hrat := isBigO_div_sub_of_isBigO hD₀_ne hNumD hDenD tendsto_id_nhdsGT_zero
  have hN₀D₀ : N₀ / D₀ =
      (2 * a * κ + Real.sin (2 * κ * a)) / (2 * κ ^ 3 * Real.sin (κ * a) ^ 2) := by
    dsimp [N₀, D₀]; rw [← hκ_sq]; field_simp [hκ_pos.ne', hsin]
  refine ((isBigO_refl Real.sqrt (𝓝[>] (0 : ℝ))).mul hrat).congr' ?_ eventuallyEq_sqrt_mul_id
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  rw [mul_sub, swDwellTime_eq_rational hV₀ hE.1, hN₀D₀]
  dsimp [NumD, DenD, κ]; ring

/-- Half-bound threshold dwell time satisfies `τ_D(E) - a / (4 √E) = O(√E)` when `sin(κ a) = 0`
(`eq:tauD-halfbound`). -/
theorem swDwellTime_threshold_halfbound {V₀ a : ℝ} (hV₀ : 0 < V₀) (ha : 0 < a)
    (hsin : Real.sin (swKappa V₀ * a) = 0) :
    (fun E : ℝ ↦ swDwellTime V₀ a E - a / (4 * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  let κ := swKappa V₀
  have hκ_pos : 0 < κ := swKappa_pos hV₀
  have hκ2 : κ ^ 2 = V₀ := swKappa_sq hV₀.le
  obtain ⟨hsin_sq, hsin_2, _⟩ := halfbound_sin_bounds hV₀ ha hsin
  have hid : (fun E : ℝ ↦ E) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := isBigO_refl _ _
  let NumDE : ℝ → ℝ := fun E ↦
    2 * a * (2 * E + V₀) + (V₀ / swWaveQ V₀ E) * Real.sin (2 * swWaveQ V₀ E * a)
  let DenDE : ℝ → ℝ := fun E ↦
    2 * (4 * swWaveQ V₀ E ^ 2 + V₀ ^ 2 * (Real.sin (swWaveQ V₀ E * a) ^ 2 / E))
  have hNumDE : (fun E ↦ NumDE E - 2 * a * V₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have hq_inv : (fun E : ℝ ↦ V₀ / swWaveQ V₀ E) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
      IsBigO.of_bound κ (by
        filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE
        have hq_pos : 0 < swWaveQ V₀ E := swWaveQ_pos (by linarith [hE.1])
        have hκ_le : κ ≤ swWaveQ V₀ E := by linarith [(swWaveQ_sub_kappa_le hV₀ hE.1.le).1]
        rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (div_pos hV₀ hq_pos),
          congrArg (· / swWaveQ V₀ E) hκ2.symm, sq, mul_div_assoc]
        exact mul_le_of_le_one_right hκ_pos.le ((div_le_one hq_pos).mpr hκ_le))
    exact ((hid.const_mul_left (4 * a)).add (isBigO_bounded_mul hq_inv hsin_2)).congr'
      (Eventually.of_forall fun E ↦ by dsimp [NumDE]; ring) EventuallyEq.rfl
  have hDenDE : (fun E ↦ DenDE E - 8 * V₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
    have hq2_sub : (fun E ↦ swWaveQ V₀ E ^ 2 - V₀) =O[𝓝[>] (0 : ℝ)] (fun E ↦ E) := by
      refine hid.congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hV₀] with E hE; rw [swWaveQ_sq (by linarith [hE.1])]; ring
    exact ((hq2_sub.const_mul_left 8).add (hsin_sq.const_mul_left (2 * V₀ ^ 2))).congr'
      (Eventually.of_forall fun E ↦ by dsimp [DenDE]; ring) EventuallyEq.rfl
  have hrat := isBigO_div_sub_of_isBigO (by positivity : (8 * V₀ : ℝ) ≠ 0)
    hNumDE hDenDE tendsto_id_nhdsGT_zero
  refine isBigO_sqrt_of_div_inv_sqrt hrat ?_ (Eventually.of_forall fun E ↦ by
    rw [show (2 * a * V₀ / (8 * V₀)) * (Real.sqrt E)⁻¹ = a / (4 * Real.sqrt E) by
      field_simp [hV₀.ne']; ring])
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  have hk_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.1.le
  rw [swDwellTime_eq_rational hV₀ hE.1]; dsimp [NumDE, DenDE]
  field_simp [(Real.sqrt_pos.mpr hE.1).ne', hE.1.ne']; rw [hk_sq]; ring

/-- Relationship `τ_W(E) = τ_P(E) - a / (2 √E)` between transmission Wigner phase delay and
stationary Peres clock time (`eq:tauW-tauP`). -/
theorem swWignerDelay_eq_sub {V₀ a E : ℝ} (hV₀ : 0 < V₀) (hE : 0 < E) :
    swWignerDelay V₀ a E = swPeresClock V₀ a E - a / (2 * Real.sqrt E) := by
  let u : ℝ → ℂ := fun e ↦ exp (-I * (Real.sqrt e : ℂ) * (a : ℂ))
  let v : ℝ → ℂ := swTransFactor V₀ a
  have hsqrt : HasDerivAt (fun e : ℝ ↦ (Real.sqrt e : ℂ))
      (((1 / (2 * Real.sqrt E) : ℝ) : ℂ)) E := (Real.hasDerivAt_sqrt hE.ne').ofReal_comp
  have hu : HasDerivAt u (u E * (-I * (((1 / (2 * Real.sqrt E) : ℝ) : ℂ)) * (a : ℂ))) E :=
    ((hsqrt.const_mul (-I)).mul_const (a : ℂ)).cexp
  have hv : HasDerivAt v (deriv v E) E :=
    (hasDerivAt_swTransFactor (a := a) hV₀ hE).differentiableAt.hasDerivAt
  have hu_ne : u E ≠ 0 := Complex.exp_ne_zero _
  have hv_ne : v E ≠ 0 := by
    rw [show v E = swTransFactor V₀ a E from rfl, (swTransFactor_eq_inv (a := a) hV₀ hE).1]
    exact inv_ne_zero (swTransFactor_eq_inv (a := a) hV₀ hE).2
  have huv_eq : swTransAmp V₀ a = u * v := by
    ext e; rw [Pi.mul_apply, swTransAmp_apply, swWaveK_apply]
  have hquot : deriv (swTransAmp V₀ a) E / swTransAmp V₀ a E =
      -I * (((1 / (2 * Real.sqrt E) : ℝ) : ℂ)) * (a : ℂ) + deriv v E / v E := by
    rw [huv_eq, (hu.mul hv).deriv, Pi.mul_apply]; field_simp [hu_ne, hv_ne]
  rw [swWignerDelay_apply, swPeresClock_apply, phaseDeriv_apply, phaseDeriv_apply, hquot,
    Complex.add_im]
  simp only [mul_im, neg_im, I_im, I_re, ofReal_im, ofReal_re, mul_re,
    zero_mul, sub_zero, zero_add, neg_mul, one_mul]
  change -(1 / (2 * Real.sqrt E) * a) + (deriv v E / v E).im = _
  ring

end

end Papers.arxiv_2606_02718
