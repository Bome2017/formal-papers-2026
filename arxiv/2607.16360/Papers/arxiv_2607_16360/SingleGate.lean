module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, "EML-AirComp: Layered
   Over-the-Air Computation from a Single Nomographic Gate", arXiv:2607.16360 (v1),
   https://arxiv.org/abs/2607.16360v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.HasLaw
public import PaperLib.Probability.GaussianTail.MillsRatio

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Single EML Gate over AWGN and Fading Channels

This module formalizes Section 2 and the nomographic representation
`\eqref{eq:nomographic}` of Onur Günlü, *"EML-AirComp: Layered Over-the-Air Computation from a
Single Nomographic Gate"* (`arXiv:2607.16360v1`, `main_v3.tex`),
verified under standard Lean axioms.

It develops:
1. The nomographic function class and the two-input exp-minus-log (EML) operation
   $\mathrm{eml}(u, v) = \exp(u) - \log(v)$ together with its compact-domain input amplitude
   bounds on $[a, b] \times [c, d]$ ($c > 0$).
2. Two-sided Gaussian tail identities for $\mathcal{N}(0, v)$ ($v > 0$) in terms of the standard
   Gaussian tail function `ProbabilityTheory.gaussianQ`.
3. The real two-user additive white Gaussian noise (AWGN) EML-AirComp gate under peak-power
   constraints, including the extended-real maximum feasible scaling $A_{\max}^{\mathrm{AWGN}}$,
   the exact Gaussian error law, mean-squared error (MSE) $\sigma^2 / A^2$, tail probability
   $2 Q(A \varepsilon / \sigma)$, and MSE optimality of $A_{\max}^{\mathrm{AWGN}}$.
4. The coherent flat-fading EML-AirComp gate with channel inversion, including the channel-dependent
   maximum feasible scaling $A_{\max}^{\mathrm{fad}}$, conditional MSE and Gaussian tail bounds
   given $(h_{\mathrm{L}}, h_{\mathrm{R}})$, MSE optimality of $A_{\max}^{\mathrm{fad}}$, and the
   exact Rayleigh channel-inversion feasibility probability.

## Main declarations

- `Papers.arxiv_2607_16360.IsNomographic`, `Papers.arxiv_2607_16360.isNomographic_def`,
  `Papers.arxiv_2607_16360.isNomographic_iff`: nomographic functions.
- `Papers.arxiv_2607_16360.eml`, `Papers.arxiv_2607_16360.eml_def`,
  `Papers.arxiv_2607_16360.emlPhiL`, `Papers.arxiv_2607_16360.emlPhiL_def`,
  `Papers.arxiv_2607_16360.emlPhiL_apply`, `Papers.arxiv_2607_16360.emlPhiR`,
  `Papers.arxiv_2607_16360.emlPhiR_def`, `Papers.arxiv_2607_16360.emlPhiR_apply`,
  `Papers.arxiv_2607_16360.emlPsi`, `Papers.arxiv_2607_16360.emlPsi_def`,
  `Papers.arxiv_2607_16360.emlPsi_apply`: EML gate operation and pre- and post-processing maps.
- `Papers.arxiv_2607_16360.intervalLogBound`, `Papers.arxiv_2607_16360.intervalLogBound_def`,
  `Papers.arxiv_2607_16360.intervalLogBound_nonneg`,
  `Papers.arxiv_2607_16360.abs_log_le_intervalLogBound`,
  `Papers.arxiv_2607_16360.intervalLogBound_eq_zero_iff`: interval logarithm bound $B_J$.
- `Papers.arxiv_2607_16360.awgnTxLeft`, `Papers.arxiv_2607_16360.awgnTxLeft_def`,
  `Papers.arxiv_2607_16360.awgnTxLeft_apply`, `Papers.arxiv_2607_16360.awgnTxRight`,
  `Papers.arxiv_2607_16360.awgnTxRight_def`, `Papers.arxiv_2607_16360.awgnTxRight_apply`,
  `Papers.arxiv_2607_16360.isNomographic_eml`, `Papers.arxiv_2607_16360.fact_eml_gate`:
  AWGN channel inputs, nomographic structure, and amplitude bounds.
- `Papers.arxiv_2607_16360.gaussianReal_real_abs_le`,
  `Papers.arxiv_2607_16360.gaussianReal_real_abs_gt`: two-sided centered Gaussian tail formulas.
- `Papers.arxiv_2607_16360.awgnMaxScaling`, `Papers.arxiv_2607_16360.awgnMaxScaling_def`,
  `Papers.arxiv_2607_16360.awgnMaxScalingReal`,
  `Papers.arxiv_2607_16360.awgnMaxScalingReal_def`,
  `Papers.arxiv_2607_16360.awgnMaxScaling_pos`, `Papers.arxiv_2607_16360.awgnMaxScaling_lt_top`,
  `Papers.arxiv_2607_16360.awgnMaxScaling_ne_top`,
  `Papers.arxiv_2607_16360.awgnMaxScalingReal_pos`,
  `Papers.arxiv_2607_16360.ofReal_le_awgnMaxScaling_iff`,
  `Papers.arxiv_2607_16360.ofReal_le_awgnMaxScaling_iff_le_real`,
  `Papers.arxiv_2607_16360.awgnMaxScalingReal_eq_if`: maximum feasible AWGN scaling.
- `Papers.arxiv_2607_16360.awgnChannelOut`, `Papers.arxiv_2607_16360.awgnChannelOut_def`,
  `Papers.arxiv_2607_16360.awgnChannelOut_apply`, `Papers.arxiv_2607_16360.awgnEstimate`,
  `Papers.arxiv_2607_16360.awgnEstimate_def`, `Papers.arxiv_2607_16360.awgnEstimate_apply`,
  `Papers.arxiv_2607_16360.fact_awgn_gate_feasible_iff`,
  `Papers.arxiv_2607_16360.fact_awgn_gate_feasible`,
  `Papers.arxiv_2607_16360.fact_awgn_gate_law_mse_tail`,
  `Papers.arxiv_2607_16360.fact_awgn_gate_min_mse`: AWGN EML-AirComp gate analysis.
- `Papers.arxiv_2607_16360.fadingTxLeft`, `Papers.arxiv_2607_16360.fadingTxLeft_def`,
  `Papers.arxiv_2607_16360.fadingTxLeft_apply`, `Papers.arxiv_2607_16360.fadingTxRight`,
  `Papers.arxiv_2607_16360.fadingTxRight_def`, `Papers.arxiv_2607_16360.fadingTxRight_apply`,
  `Papers.arxiv_2607_16360.fadingChannelOut`, `Papers.arxiv_2607_16360.fadingChannelOut_def`,
  `Papers.arxiv_2607_16360.fadingChannelOut_apply`, `Papers.arxiv_2607_16360.fadingEstimate`,
  `Papers.arxiv_2607_16360.fadingEstimate_def`, `Papers.arxiv_2607_16360.fadingEstimate_apply`:
  coherent flat-fading channel-inversion transmitters, channel model, and receiver estimate.
- `Papers.arxiv_2607_16360.fadingMaxScaling`, `Papers.arxiv_2607_16360.fadingMaxScaling_def`,
  `Papers.arxiv_2607_16360.fadingMaxScalingReal`,
  `Papers.arxiv_2607_16360.fadingMaxScalingReal_def`,
  `Papers.arxiv_2607_16360.fadingMaxScaling_pos`,
  `Papers.arxiv_2607_16360.fadingMaxScaling_lt_top`,
  `Papers.arxiv_2607_16360.fadingMaxScaling_ne_top`,
  `Papers.arxiv_2607_16360.fadingMaxScalingReal_pos`,
  `Papers.arxiv_2607_16360.ofReal_le_fadingMaxScaling_iff`,
  `Papers.arxiv_2607_16360.ofReal_le_fadingMaxScaling_iff_le_real`,
  `Papers.arxiv_2607_16360.fadingMaxScalingReal_eq_if`: maximum feasible fading scaling.
- `Papers.arxiv_2607_16360.fact_fading_gate_feasible`,
  `Papers.arxiv_2607_16360.fadingEstimate_channelOut_eq`,
  `Papers.arxiv_2607_16360.fact_fading_gate_law_mse_tail`,
  `Papers.arxiv_2607_16360.fact_fading_gate_uncond_law_mse_tail`,
  `Papers.arxiv_2607_16360.fact_fading_gate_cond_mse_tail`,
  `Papers.arxiv_2607_16360.fact_fading_gate_min_mse`,
  `Papers.arxiv_2607_16360.rayleighFeasibilityProb`,
  `Papers.arxiv_2607_16360.rayleighFeasibilityProb_def`,
  `Papers.arxiv_2607_16360.fact_fading_gate_rayleigh_feas`,
  `Papers.arxiv_2607_16360.fact_fading_gate_rayleigh_feas_of_indepFun`:
  coherent flat-fading EML-AirComp gate and Rayleigh feasibility probability.

## Source correspondence

`main_v3.tex`:
- `\eqref{eq:nomographic}`: `IsNomographic`, `isNomographic_def`, `isNomographic_iff`.
- `\label{sec:single_gate}` (Section 2.1): `eml`, `emlPhiL`, `emlPhiR`, `emlPsi`,
  `intervalLogBound`, `abs_log_le_intervalLogBound`, `intervalLogBound_eq_zero_iff`.
- `\label{fact:eml_gate}`: `awgnTxLeft`, `awgnTxRight`, `isNomographic_eml`, `fact_eml_gate`.
- `\label{fact:awgn_gate}`: `awgnMaxScaling`, `awgnMaxScalingReal`, `awgnChannelOut`,
  `awgnEstimate`, `fact_awgn_gate_feasible_iff`, `fact_awgn_gate_feasible`,
  `fact_awgn_gate_law_mse_tail`, `fact_awgn_gate_min_mse`.
- `\label{fact:fading_gate}`: `fadingTxLeft`, `fadingTxRight`, `fadingChannelOut`,
  `fadingEstimate`, `fadingMaxScaling`, `fadingMaxScalingReal`, `fact_fading_gate_feasible`,
  `fadingEstimate_channelOut_eq`, `fact_fading_gate_law_mse_tail`,
  `fact_fading_gate_uncond_law_mse_tail`, `fact_fading_gate_cond_mse_tail`,
  `fact_fading_gate_min_mse`, `rayleighFeasibilityProb`,
  `fact_fading_gate_rayleigh_feas`, `fact_fading_gate_rayleigh_feas_of_indepFun`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_16360

/-! ### Nomographic functions and the EML gate -/

/-- A $K$-input real function $f(s_1, \ldots, s_K)$ is *nomographic* if it admits a
post-processed additive representation $f(s) = \psi\bigl(\sum_{k=1}^K \phi_k(s_k)\bigr)$
for some $\psi : \mathbb{R} \to \mathbb{R}$ and $\phi_k : \mathbb{R} \to \mathbb{R}$. -/
def IsNomographic {K : ℕ} (f : (Fin K → ℝ) → ℝ) : Prop :=
  ∃ (ψ : ℝ → ℝ) (φ : Fin K → ℝ → ℝ), ∀ s, f s = ψ (∑ k, φ k (s k))

/-- Definitional unfolding of `IsNomographic`. -/
theorem isNomographic_def {K : ℕ} (f : (Fin K → ℝ) → ℝ) :
    IsNomographic f ↔ ∃ (ψ : ℝ → ℝ) (φ : Fin K → ℝ → ℝ), ∀ s, f s = ψ (∑ k, φ k (s k)) :=
  Iff.rfl

/-- Characterization of `IsNomographic`. -/
theorem isNomographic_iff {K : ℕ} (f : (Fin K → ℝ) → ℝ) :
    IsNomographic f ↔ ∃ (ψ : ℝ → ℝ) (φ : Fin K → ℝ → ℝ), ∀ s, f s = ψ (∑ k, φ k (s k)) :=
  Iff.rfl

/-- The two-input exp-minus-log (EML) operation $\mathrm{eml}(u, v) = \exp(u) - \log(v)$. -/
def eml (u v : ℝ) : ℝ :=
  Real.exp u - Real.log v

/-- Definitional unfolding of `eml`. -/
theorem eml_def (u v : ℝ) : eml u v = Real.exp u - Real.log v := rfl

/-- Left pre-processing map $\phi_{\mathrm{L}}(u) = \exp(u)$ of the EML gate. -/
def emlPhiL (u : ℝ) : ℝ :=
  Real.exp u

/-- Definitional unfolding of `emlPhiL`. -/
theorem emlPhiL_def (u : ℝ) : emlPhiL u = Real.exp u := rfl

@[simp]
theorem emlPhiL_apply (u : ℝ) : emlPhiL u = Real.exp u := rfl

/-- Right pre-processing map $\phi_{\mathrm{R}}(v) = -\log(v)$ of the EML gate. -/
def emlPhiR (v : ℝ) : ℝ :=
  -Real.log v

/-- Definitional unfolding of `emlPhiR`. -/
theorem emlPhiR_def (v : ℝ) : emlPhiR v = -Real.log v := rfl

@[simp]
theorem emlPhiR_apply (v : ℝ) : emlPhiR v = -Real.log v := rfl

/-- Post-processing map $\psi(y) = y$ of the EML gate. -/
def emlPsi (y : ℝ) : ℝ :=
  y

/-- Definitional unfolding of `emlPsi`. -/
theorem emlPsi_def (y : ℝ) : emlPsi y = y := rfl

@[simp]
theorem emlPsi_apply (y : ℝ) : emlPsi y = y := rfl

/-- Peak logarithmic magnitude $B_J = \max\{|\log c|, |\log d|\}$ over $[c, d]$. -/
def intervalLogBound (c d : ℝ) : ℝ :=
  max |Real.log c| |Real.log d|

/-- Definitional unfolding of `intervalLogBound`. -/
theorem intervalLogBound_def (c d : ℝ) :
    intervalLogBound c d = max |Real.log c| |Real.log d| := rfl

/-- `intervalLogBound c d` is always nonnegative. -/
theorem intervalLogBound_nonneg (c d : ℝ) : 0 ≤ intervalLogBound c d :=
  le_max_of_le_left (abs_nonneg _)

/-- On $[c, d] \subset (0, \infty)$, $|\log v|$ is bounded above by `intervalLogBound c d`. -/
theorem abs_log_le_intervalLogBound {c d v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hvd : v ≤ d) :
    |Real.log v| ≤ intervalLogBound c d := by
  have hv : 0 < v := lt_of_lt_of_le hc hcv
  rw [intervalLogBound_def, abs_le]
  refine ⟨?_, ?_⟩
  · have hlog : Real.log c ≤ Real.log v := Real.log_le_log hc hcv
    have habs : -|Real.log c| ≤ Real.log c := neg_abs_le _
    linarith [le_max_left |Real.log c| |Real.log d|]
  · have hlog : Real.log v ≤ Real.log d := Real.log_le_log hv hvd
    have habs : Real.log d ≤ |Real.log d| := le_abs_self _
    linarith [le_max_right |Real.log c| |Real.log d|]

/-- On $[c, d] \subset (0, \infty)$, `intervalLogBound c d = 0` iff $c = d = 1$. -/
theorem intervalLogBound_eq_zero_iff {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    intervalLogBound c d = 0 ↔ c = 1 ∧ d = 1 := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  rw [intervalLogBound_def]
  constructor
  · intro hmax
    have hc0 : |Real.log c| = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hmax) (abs_nonneg _)
    have hd0 : |Real.log d| = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hmax) (abs_nonneg _)
    rw [abs_eq_zero, Real.log_eq_zero] at hc0 hd0
    refine ⟨?_, ?_⟩
    · rcases hc0 with rfl | rfl | rfl
      · exact absurd hc (lt_irrefl 0)
      · rfl
      · linarith
    · rcases hd0 with rfl | rfl | rfl
      · exact absurd hd (lt_irrefl 0)
      · rfl
      · linarith
  · rintro ⟨rfl, rfl⟩
    simp

/-- Left transmitter output $X_{\mathrm{L}} = A \exp(u)$ for the real AWGN EML gate. -/
def awgnTxLeft (A u : ℝ) : ℝ :=
  A * Real.exp u

/-- Definitional unfolding of `awgnTxLeft`. -/
theorem awgnTxLeft_def (A u : ℝ) : awgnTxLeft A u = A * Real.exp u := rfl

@[simp]
theorem awgnTxLeft_apply (A u : ℝ) : awgnTxLeft A u = A * Real.exp u := rfl

/-- Right transmitter output $X_{\mathrm{R}} = -A \log(v)$ for the real AWGN EML gate. -/
def awgnTxRight (A v : ℝ) : ℝ :=
  -A * Real.log v

/-- Definitional unfolding of `awgnTxRight`. -/
theorem awgnTxRight_def (A v : ℝ) : awgnTxRight A v = -A * Real.log v := rfl

@[simp]
theorem awgnTxRight_apply (A v : ℝ) : awgnTxRight A v = -A * Real.log v := rfl

/-- The two-input EML operation is nomographic. -/
theorem isNomographic_eml : IsNomographic (fun s : Fin 2 → ℝ ↦ eml (s 0) (s 1)) := by
  refine ⟨emlPsi, fun k ↦ if k = 0 then emlPhiL else emlPhiR, fun s ↦ ?_⟩
  simp [Fin.sum_univ_two, eml_def, sub_eq_add_neg]

/-- Nomographic representation and input amplitude bounds for the EML gate on
$[a, b] \times [c, d]$ with $c > 0$ and scaling $A > 0$. -/
theorem fact_eml_gate {a b c d u v A : ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc c d) (hc : 0 < c) (hA : 0 < A) :
    eml u v = emlPsi (emlPhiL u + emlPhiR v) ∧
      IsNomographic (fun s : Fin 2 → ℝ ↦ eml (s 0) (s 1)) ∧
      |awgnTxLeft A u| ≤ A * Real.exp b ∧
      |awgnTxRight A v| ≤ A * intervalLogBound c d := by
  refine ⟨?_, isNomographic_eml, ?_, ?_⟩
  · simp [eml_def, sub_eq_add_neg]
  · rw [awgnTxLeft_def, abs_of_pos (mul_pos hA (Real.exp_pos u))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hA.le
  · rw [awgnTxRight_def, abs_mul, abs_neg, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (abs_log_le_intervalLogBound hc hv.1 hv.2) hA.le

/-! ### Two-sided Gaussian tail helpers -/

/-- For a centered Gaussian law $\mathcal{N}(0, v)$ with $v > 0$ and any $\varepsilon \ge 0$,
$\mathbb{P}[|X| \le \varepsilon] = 1 - 2 Q(\varepsilon / \sqrt{v})$. -/
theorem gaussianReal_real_abs_le (v : ℝ≥0) (hv : 0 < v) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 v).real {x : ℝ | |x| ≤ ε} =
      1 - 2 * ProbabilityTheory.gaussianQ (ε / Real.sqrt v) := by
  have hv_ne : v ≠ 0 := hv.ne'
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv_ne (by linarith)
    (fun x hx ↦ (abs_lt.2 hx).le) (fun x hx ↦ abs_le.1 hx)]
  simp only [sub_zero, neg_div]
  rw [← ProbabilityTheory.gaussianQ_eq_cdf_neg, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  ring

/-- For a centered Gaussian law $\mathcal{N}(0, v)$ with $v > 0$ and any $\varepsilon \ge 0$,
$\mathbb{P}[|X| > \varepsilon] = 2 Q(\varepsilon / \sqrt{v})$. -/
theorem gaussianReal_real_abs_gt (v : ℝ≥0) (hv : 0 < v) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 v).real {x : ℝ | ε < |x|} =
      2 * ProbabilityTheory.gaussianQ (ε / Real.sqrt v) := by
  have hcompl : {x : ℝ | ε < |x|} = {x : ℝ | |x| ≤ ε}ᶜ := by
    ext x
    simp [not_le]
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hcompl, measureReal_compl hmeas, probReal_univ, gaussianReal_real_abs_le v hv hε]
  ring

private lemma hasLaw_div_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ A : ℝ} (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ X ω / A) (gaussianReal 0 ⟨(σ / A) ^ 2, sq_nonneg _⟩) P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let v' : ℝ≥0 := ⟨(σ / A) ^ 2, sq_nonneg _⟩
  have hX' : HasLaw X (gaussianReal 0 v) P := hX
  have h := gaussianReal_div_const hX' A
  have hμ : 0 / A = (0 : ℝ) := zero_div A
  have hv : v / NNReal.mk (A ^ 2) (sq_nonneg A) = v' := by
    ext
    rw [NNReal.coe_div]
    change σ ^ 2 / A ^ 2 = (σ / A) ^ 2
    exact (div_pow σ A 2).symm
  rw [hμ, hv] at h
  exact h

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ : ℝ}
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, X ω ^ 2 ∂P = σ ^ 2 := by
  have hmean : P[X] = 0 := hX.integral_eq.trans integral_id_gaussianReal
  have hvar : Var[X; P] = (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) :=
    hX.variance_eq.trans variance_id_gaussianReal
  rw [variance_eq_integral hX.aemeasurable, hmean] at hvar
  simpa using hvar

private lemma measureReal_abs_gt_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {ω | ε < |X ω|} = 2 * ProbabilityTheory.gaussianQ (ε / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hX' : HasLaw X (gaussianReal 0 v) P := hX
  have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  have hmeas : MeasurableSet {x : ℝ | ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hX'.measureReal_eq hmeas, gaussianReal_real_abs_gt v hv hε]
  congr 2
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hv_coe, Real.sqrt_sq hσ.le]

private lemma measureReal_abs_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {ω | |X ω| ≤ ε} = 1 - 2 * ProbabilityTheory.gaussianQ (ε / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hX' : HasLaw X (gaussianReal 0 v) P := hX
  have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hX'.measureReal_eq hmeas, gaussianReal_real_abs_le v hv hε]
  congr 2
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hv_coe, Real.sqrt_sq hσ.le]

/-! ### Shared extended-real scaling ratio helpers -/

private lemma scaledRatioMin_pos {c₁ c₂ d₁ d₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < min (ENNReal.ofReal c₁ / ENNReal.ofReal d₁) (ENNReal.ofReal c₂ / ENNReal.ofReal d₂) := by
  refine lt_min ?_ ?_
  · exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr hc₁).ne' ENNReal.ofReal_ne_top
  · exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr hc₂).ne' ENNReal.ofReal_ne_top

private lemma scaledRatioMin_lt_top {c₁ c₂ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) :
    min (ENNReal.ofReal c₁ / ENNReal.ofReal d₁) (ENNReal.ofReal c₂ / ENNReal.ofReal d₂) < ⊤ :=
  (min_le_left _ _).trans_lt
    (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hd₁).ne')

private lemma ofReal_le_scaledRatioMin_iff {c₁ c₂ d₁ d₂ A : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 ≤ d₂) (hA : 0 ≤ A) :
    ENNReal.ofReal A ≤
        min (ENNReal.ofReal c₁ / ENNReal.ofReal d₁) (ENNReal.ofReal c₂ / ENNReal.ofReal d₂) ↔
      A * d₁ ≤ c₁ ∧ A * d₂ ≤ c₂ := by
  rw [le_min_iff]
  refine and_congr ?_ ?_
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hd₁).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hA,
      ENNReal.ofReal_le_ofReal_iff hc₁.le]
  · rcases eq_or_lt_of_le hd₂ with rfl | hd₂_pos
    · simp [ENNReal.div_zero (ENNReal.ofReal_pos.mpr hc₂).ne', hc₂.le]
    · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hd₂_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hA,
        ENNReal.ofReal_le_ofReal_iff hc₂.le]

private lemma scaledRatioMin_toReal_eq_if {c₁ c₂ d₁ d₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 ≤ d₂) :
    (min (ENNReal.ofReal c₁ / ENNReal.ofReal d₁)
      (ENNReal.ofReal c₂ / ENNReal.ofReal d₂)).toReal =
      if d₂ = 0 then c₁ / d₁ else min (c₁ / d₁) (c₂ / d₂) := by
  by_cases hd₂0 : d₂ = 0
  · subst hd₂0
    rw [ite_eq_left rfl]
    simp [ENNReal.div_zero (ENNReal.ofReal_pos.mpr hc₂).ne', ENNReal.toReal_div,
      ENNReal.toReal_ofReal hc₁.le, ENNReal.toReal_ofReal hd₁.le]
  · rw [ite_eq_right hd₂0]
    have hd₂_pos : 0 < d₂ := lt_of_le_of_ne hd₂ (Ne.symm hd₂0)
    set x := ENNReal.ofReal c₁ / ENNReal.ofReal d₁
    set y := ENNReal.ofReal c₂ / ENNReal.ofReal d₂
    have hx_ne : x ≠ ⊤ :=
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hd₁).ne').ne
    have hy_ne : y ≠ ⊤ :=
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hd₂_pos).ne').ne
    have hx_real : x.toReal = c₁ / d₁ := by
      simp [x, ENNReal.toReal_div, ENNReal.toReal_ofReal hc₁.le, ENNReal.toReal_ofReal hd₁.le]
    have hy_real : y.toReal = c₂ / d₂ := by
      simp [y, ENNReal.toReal_div, ENNReal.toReal_ofReal hc₂.le, ENNReal.toReal_ofReal hd₂_pos.le]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, hx_real, min_eq_left]
      rw [← hx_real, ← hy_real]
      exact (ENNReal.toReal_le_toReal hx_ne hy_ne).2 hxy
    · rw [min_eq_right hyx, hy_real, min_eq_right]
      rw [← hx_real, ← hy_real]
      exact (ENNReal.toReal_le_toReal hy_ne hx_ne).2 hyx

/-! ### AWGN EML-AirComp gate -/

/-- Extended-real maximum peak-power-feasible scaling $A_{\max}^{\mathrm{AWGN}}$ for the AWGN
EML gate, capturing $\sqrt{P_{\mathrm{R}}} / 0 = \infty = \top$ natively when $B_J = 0$. -/
def awgnMaxScaling (P_L P_R b B_J : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Real.sqrt P_L) / ENNReal.ofReal (Real.exp b))
    (ENNReal.ofReal (Real.sqrt P_R) / ENNReal.ofReal B_J)

/-- Definitional unfolding of `awgnMaxScaling`. -/
theorem awgnMaxScaling_def (P_L P_R b B_J : ℝ) :
    awgnMaxScaling P_L P_R b B_J =
      min (ENNReal.ofReal (Real.sqrt P_L) / ENNReal.ofReal (Real.exp b))
        (ENNReal.ofReal (Real.sqrt P_R) / ENNReal.ofReal B_J) := rfl

/-- Real-valued maximum feasible scaling $A_{\max}^{\mathrm{AWGN}} \in \mathbb{R}_{>0}$ for the
AWGN EML gate. -/
def awgnMaxScalingReal (P_L P_R b B_J : ℝ) : ℝ :=
  (awgnMaxScaling P_L P_R b B_J).toReal

/-- Definitional unfolding of `awgnMaxScalingReal`. -/
theorem awgnMaxScalingReal_def (P_L P_R b B_J : ℝ) :
    awgnMaxScalingReal P_L P_R b B_J = (awgnMaxScaling P_L P_R b B_J).toReal := rfl

/-- `awgnMaxScaling` is strictly positive whenever $P_{\mathrm{L}}, P_{\mathrm{R}} > 0$. -/
theorem awgnMaxScaling_pos {P_L P_R b B_J : ℝ}
    (hPL : 0 < P_L) (hPR : 0 < P_R) :
    0 < awgnMaxScaling P_L P_R b B_J :=
  scaledRatioMin_pos (Real.sqrt_pos.mpr hPL) (Real.sqrt_pos.mpr hPR)

/-- `awgnMaxScaling` is always finite (`< ⊤`). -/
theorem awgnMaxScaling_lt_top (P_L P_R b B_J : ℝ) :
    awgnMaxScaling P_L P_R b B_J < ⊤ :=
  scaledRatioMin_lt_top (Real.exp_pos b)

/-- `awgnMaxScaling` is never `⊤`. -/
theorem awgnMaxScaling_ne_top (P_L P_R b B_J : ℝ) :
    awgnMaxScaling P_L P_R b B_J ≠ ⊤ :=
  (awgnMaxScaling_lt_top P_L P_R b B_J).ne

/-- `awgnMaxScalingReal` is strictly positive whenever $P_{\mathrm{L}}, P_{\mathrm{R}} > 0$. -/
theorem awgnMaxScalingReal_pos {P_L P_R b B_J : ℝ}
    (hPL : 0 < P_L) (hPR : 0 < P_R) :
    0 < awgnMaxScalingReal P_L P_R b B_J :=
  ENNReal.toReal_pos (awgnMaxScaling_pos hPL hPR).ne' (awgnMaxScaling_ne_top P_L P_R b B_J)

/-- Characterization of `ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b B_J` for $A \ge 0$. -/
theorem ofReal_le_awgnMaxScaling_iff {P_L P_R b B_J A : ℝ}
    (hPL : 0 < P_L) (hPR : 0 < P_R) (hB : 0 ≤ B_J) (hA : 0 ≤ A) :
    ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b B_J ↔
      A * Real.exp b ≤ Real.sqrt P_L ∧ A * B_J ≤ Real.sqrt P_R :=
  ofReal_le_scaledRatioMin_iff (Real.sqrt_pos.mpr hPL) (Real.sqrt_pos.mpr hPR)
    (Real.exp_pos b) hB hA

/-- Equivalence between `ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b B_J` and
`A ≤ awgnMaxScalingReal P_L P_R b B_J`. -/
theorem ofReal_le_awgnMaxScaling_iff_le_real (P_L P_R b B_J A : ℝ) :
    ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b B_J ↔
      A ≤ awgnMaxScalingReal P_L P_R b B_J :=
  ENNReal.ofReal_le_iff_le_toReal (awgnMaxScaling_ne_top P_L P_R b B_J)

/-- Piecewise real formula for `awgnMaxScalingReal` separating the $B_J = 0$ degenerate case
from $B_J > 0$. -/
theorem awgnMaxScalingReal_eq_if {P_L P_R b B_J : ℝ}
    (hPL : 0 < P_L) (hPR : 0 < P_R) (hB : 0 ≤ B_J) :
    awgnMaxScalingReal P_L P_R b B_J =
      if B_J = 0 then Real.sqrt P_L / Real.exp b
      else min (Real.sqrt P_L / Real.exp b) (Real.sqrt P_R / B_J) :=
  scaledRatioMin_toReal_eq_if (Real.sqrt_pos.mpr hPL) (Real.sqrt_pos.mpr hPR)
    (Real.exp_pos b) hB

/-- Real two-user AWGN multiple-access channel output $Y = X_{\mathrm{L}} + X_{\mathrm{R}} + Z$. -/
def awgnChannelOut (A u v Z : ℝ) : ℝ :=
  awgnTxLeft A u + awgnTxRight A v + Z

/-- Definitional unfolding of `awgnChannelOut`. -/
theorem awgnChannelOut_def (A u v Z : ℝ) :
    awgnChannelOut A u v Z = awgnTxLeft A u + awgnTxRight A v + Z := rfl

@[simp]
theorem awgnChannelOut_apply (A u v Z : ℝ) :
    awgnChannelOut A u v Z = awgnTxLeft A u + awgnTxRight A v + Z := rfl

/-- Receiver estimate $\widehat{G} = Y / A$ for the real AWGN EML gate. -/
def awgnEstimate (A Y : ℝ) : ℝ :=
  Y / A

/-- Definitional unfolding of `awgnEstimate`. -/
theorem awgnEstimate_def (A Y : ℝ) : awgnEstimate A Y = Y / A := rfl

@[simp]
theorem awgnEstimate_apply (A Y : ℝ) : awgnEstimate A Y = Y / A := rfl

/-- Peak-power feasibility equivalence for the AWGN EML gate on $[a, b] \times [c, d]$. -/
theorem fact_awgn_gate_feasible_iff {a b c d P_L P_R A : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (hPL : 0 < P_L) (hPR : 0 < P_R) (hA : 0 < A) :
    ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b (intervalLogBound c d) ↔
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
        awgnTxLeft A u ^ 2 ≤ P_L ∧ awgnTxRight A v ^ 2 ≤ P_R := by
  have hB : 0 ≤ intervalLogBound c d := intervalLogBound_nonneg c d
  rw [ofReal_le_awgnMaxScaling_iff hPL hPR hB hA.le]
  constructor
  · rintro ⟨hL, hR⟩ u hu v hv
    obtain ⟨_, _, hXL, hXR⟩ := fact_eml_gate hu hv hc hA
    refine ⟨?_, ?_⟩
    · calc
        awgnTxLeft A u ^ 2 = |awgnTxLeft A u| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt P_L) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hXL.trans hL) 2
        _ = P_L := Real.sq_sqrt hPL.le
    · calc
        awgnTxRight A v ^ 2 = |awgnTxRight A v| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt P_R) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hXR.trans hR) 2
        _ = P_R := Real.sq_sqrt hPR.le
  · intro hall
    have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
    have hc_mem : c ∈ Set.Icc c d := Set.left_mem_Icc.mpr hcd
    have hd_mem : d ∈ Set.Icc c d := Set.right_mem_Icc.mpr hcd
    refine ⟨?_, ?_⟩
    · have hsq : (A * Real.exp b) ^ 2 ≤ P_L := by
        simpa [awgnTxLeft_def] using (hall b hb_mem c hc_mem).1
      exact Real.le_sqrt_of_sq_le hsq
    · have hsq_c : (A * |Real.log c|) ^ 2 ≤ P_R := by
        have h := (hall b hb_mem c hc_mem).2
        rw [awgnTxRight_def, neg_mul, neg_sq] at h
        rw [mul_pow, sq_abs, ← mul_pow]
        exact h
      have hsq_d : (A * |Real.log d|) ^ 2 ≤ P_R := by
        have h := (hall b hb_mem d hd_mem).2
        rw [awgnTxRight_def, neg_mul, neg_sq] at h
        rw [mul_pow, sq_abs, ← mul_pow]
        exact h
      rw [intervalLogBound_def, mul_max_of_nonneg _ _ hA.le]
      exact max_le (Real.le_sqrt_of_sq_le hsq_c) (Real.le_sqrt_of_sq_le hsq_d)

/-- Peak-power feasibility for the AWGN EML gate under $0 < A \le A_{\max}^{\mathrm{AWGN}}$. -/
theorem fact_awgn_gate_feasible {a b c d P_L P_R A : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (hPL : 0 < P_L) (hPR : 0 < P_R) (hA : 0 < A)
    (hA_le : ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b (intervalLogBound c d)) :
    ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
      awgnTxLeft A u ^ 2 ≤ P_L ∧ awgnTxRight A v ^ 2 ≤ P_R :=
  (fact_awgn_gate_feasible_iff hab hc hcd hPL hPR hA).1 hA_le

/-- Exact error law, mean-squared error, and Gaussian tail probability for the AWGN EML gate. -/
theorem fact_awgn_gate_law_mse_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ A : ℝ}
    (hσ : 0 < σ) (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hA : 0 < A) (u v : ℝ) :
    (∀ ω, awgnEstimate A (awgnChannelOut A u v (Z ω)) = eml u v + Z ω / A) ∧
      HasLaw (fun ω ↦ Z ω / A) (gaussianReal 0 ⟨(σ / A) ^ 2, sq_nonneg _⟩) P ∧
      (∫ ω, (awgnEstimate A (awgnChannelOut A u v (Z ω)) - eml u v) ^ 2 ∂P = σ ^ 2 / A ^ 2) ∧
      (∀ {ε : ℝ}, 0 < ε →
        P.real {ω | ε < |awgnEstimate A (awgnChannelOut A u v (Z ω)) - eml u v|} =
          2 * ProbabilityTheory.gaussianQ (A * ε / σ) ∧
        P.real {ω | |awgnEstimate A (awgnChannelOut A u v (Z ω)) - eml u v| ≤ ε} =
          1 - 2 * ProbabilityTheory.gaussianQ (A * ε / σ)) := by
  have herr : ∀ ω, awgnEstimate A (awgnChannelOut A u v (Z ω)) = eml u v + Z ω / A := by
    intro ω
    rw [awgnEstimate_def, awgnChannelOut_def, awgnTxLeft_def, awgnTxRight_def, eml_def]
    field_simp [hA.ne']
    ring
  have hlaw : HasLaw (fun ω ↦ Z ω / A) (gaussianReal 0 ⟨(σ / A) ^ 2, sq_nonneg _⟩) P :=
    hasLaw_div_gaussianReal hZ
  have hdiff : ∀ ω, awgnEstimate A (awgnChannelOut A u v (Z ω)) - eml u v = Z ω / A := by
    intro ω
    rw [herr ω, add_sub_cancel_left]
  refine ⟨herr, hlaw, ?_, ?_⟩
  · simp_rw [hdiff]
    rw [integral_sq_of_hasLaw_gaussianReal hlaw, div_pow]
  · intro ε hε
    have hσA : 0 < σ / A := div_pos hσ hA
    have harg : ε / (σ / A) = A * ε / σ := by
      field_simp [hA.ne', hσ.ne']
    simp_rw [hdiff]
    refine ⟨?_, ?_⟩
    · rw [measureReal_abs_gt_of_hasLaw_gaussianReal hσA hε.le hlaw, harg]
    · rw [measureReal_abs_le_of_hasLaw_gaussianReal hσA hε.le hlaw, harg]

/-- Among all feasible scalings $A > 0$, $A_{\max}^{\mathrm{AWGN}}$ is feasible and minimizes
the AWGN gate MSE $\sigma^2 / A^2$. -/
theorem fact_awgn_gate_min_mse {P_L P_R b B_J A σ : ℝ}
    (hPL : 0 < P_L) (hPR : 0 < P_R) (hA : 0 < A)
    (hA_le : ENNReal.ofReal A ≤ awgnMaxScaling P_L P_R b B_J) :
    0 < awgnMaxScalingReal P_L P_R b B_J ∧
      ENNReal.ofReal (awgnMaxScalingReal P_L P_R b B_J) ≤ awgnMaxScaling P_L P_R b B_J ∧
      σ ^ 2 / (awgnMaxScalingReal P_L P_R b B_J) ^ 2 ≤ σ ^ 2 / A ^ 2 := by
  have hpos : 0 < awgnMaxScalingReal P_L P_R b B_J := awgnMaxScalingReal_pos hPL hPR
  have hfeas : ENNReal.ofReal (awgnMaxScalingReal P_L P_R b B_J) ≤ awgnMaxScaling P_L P_R b B_J :=
    (ofReal_le_awgnMaxScaling_iff_le_real P_L P_R b B_J _).2 le_rfl
  have hle : A ≤ awgnMaxScalingReal P_L P_R b B_J :=
    (ofReal_le_awgnMaxScaling_iff_le_real P_L P_R b B_J A).1 hA_le
  exact ⟨hpos, hfeas, div_le_div_of_nonneg_left (sq_nonneg σ) (sq_pos_of_pos hA)
    (pow_le_pow_left₀ hA.le hle 2)⟩

/-! ### Coherent flat-fading EML-AirComp gate -/

/-- Left channel-inverting transmitter output
$X_{\mathrm{L}} = A \frac{h_{\mathrm{L}}^*}{|h_{\mathrm{L}}|^2} \exp(u)$ for the coherent
flat-fading EML gate. -/
def fadingTxLeft (A u : ℝ) (h_L : ℂ) : ℂ :=
  (A : ℂ) * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ)) * (Real.exp u : ℂ)

/-- Definitional unfolding of `fadingTxLeft`. -/
theorem fadingTxLeft_def (A u : ℝ) (h_L : ℂ) :
    fadingTxLeft A u h_L =
      (A : ℂ) * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ)) * (Real.exp u : ℂ) := rfl

@[simp]
theorem fadingTxLeft_apply (A u : ℝ) (h_L : ℂ) :
    fadingTxLeft A u h_L =
      (A : ℂ) * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ)) * (Real.exp u : ℂ) := rfl

/-- Right channel-inverting transmitter output
$X_{\mathrm{R}} = -A \frac{h_{\mathrm{R}}^*}{|h_{\mathrm{R}}|^2} \log(v)$ for the coherent
flat-fading EML gate. -/
def fadingTxRight (A v : ℝ) (h_R : ℂ) : ℂ :=
  -(A : ℂ) * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ)) * (Real.log v : ℂ)

/-- Definitional unfolding of `fadingTxRight`. -/
theorem fadingTxRight_def (A v : ℝ) (h_R : ℂ) :
    fadingTxRight A v h_R =
      -(A : ℂ) * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ)) * (Real.log v : ℂ) := rfl

@[simp]
theorem fadingTxRight_apply (A v : ℝ) (h_R : ℂ) :
    fadingTxRight A v h_R =
      -(A : ℂ) * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ)) * (Real.log v : ℂ) := rfl

/-- Complex coherent flat-fading MAC output
$Y = h_{\mathrm{L}} X_{\mathrm{L}} + h_{\mathrm{R}} X_{\mathrm{R}} + Z$. -/
def fadingChannelOut (A u v : ℝ) (h_L h_R Z : ℂ) : ℂ :=
  h_L * fadingTxLeft A u h_L + h_R * fadingTxRight A v h_R + Z

/-- Definitional unfolding of `fadingChannelOut`. -/
theorem fadingChannelOut_def (A u v : ℝ) (h_L h_R Z : ℂ) :
    fadingChannelOut A u v h_L h_R Z =
      h_L * fadingTxLeft A u h_L + h_R * fadingTxRight A v h_R + Z := rfl

@[simp]
theorem fadingChannelOut_apply (A u v : ℝ) (h_L h_R Z : ℂ) :
    fadingChannelOut A u v h_L h_R Z =
      h_L * fadingTxLeft A u h_L + h_R * fadingTxRight A v h_R + Z := rfl

/-- Receiver estimate $\widehat{G} = \Re\{Y\} / A$ for the coherent flat-fading EML gate. -/
def fadingEstimate (A : ℝ) (Y : ℂ) : ℝ :=
  Y.re / A

/-- Definitional unfolding of `fadingEstimate`. -/
theorem fadingEstimate_def (A : ℝ) (Y : ℂ) : fadingEstimate A Y = Y.re / A := rfl

@[simp]
theorem fadingEstimate_apply (A : ℝ) (Y : ℂ) : fadingEstimate A Y = Y.re / A := rfl

private lemma norm_fadingTxLeft {A u : ℝ} {h_L : ℂ} (hhL : h_L ≠ 0) (hA : 0 ≤ A) :
    ‖fadingTxLeft A u h_L‖ = A * Real.exp u / ‖h_L‖ := by
  have hn : 0 < ‖h_L‖ := norm_pos_iff.mpr hhL
  rw [fadingTxLeft_def, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, norm_star, Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (Real.exp_nonneg u), Real.norm_of_nonneg (sq_nonneg ‖h_L‖),
    sq, div_mul_cancel_left₀ hn.ne']
  ring

private lemma norm_fadingTxRight {A v : ℝ} {h_R : ℂ} (hhR : h_R ≠ 0) (hA : 0 ≤ A) :
    ‖fadingTxRight A v h_R‖ = A * |Real.log v| / ‖h_R‖ := by
  have hn : 0 < ‖h_R‖ := norm_pos_iff.mpr hhR
  rw [fadingTxRight_def, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, norm_star, Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (sq_nonneg ‖h_R‖), Real.norm_eq_abs, sq, div_mul_cancel_left₀ hn.ne']
  ring

/-- Extended-real maximum peak-power-feasible scaling $A_{\max}^{\mathrm{fad}}$ for the coherent
flat-fading EML gate. -/
def fadingMaxScaling (P_L P_R b B_J : ℝ) (h_L h_R : ℂ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Real.sqrt P_L * ‖h_L‖) / ENNReal.ofReal (Real.exp b))
    (ENNReal.ofReal (Real.sqrt P_R * ‖h_R‖) / ENNReal.ofReal B_J)

/-- Definitional unfolding of `fadingMaxScaling`. -/
theorem fadingMaxScaling_def (P_L P_R b B_J : ℝ) (h_L h_R : ℂ) :
    fadingMaxScaling P_L P_R b B_J h_L h_R =
      min (ENNReal.ofReal (Real.sqrt P_L * ‖h_L‖) / ENNReal.ofReal (Real.exp b))
        (ENNReal.ofReal (Real.sqrt P_R * ‖h_R‖) / ENNReal.ofReal B_J) := rfl

/-- Real-valued maximum feasible scaling $A_{\max}^{\mathrm{fad}} \in \mathbb{R}_{>0}$ for the
coherent flat-fading EML gate. -/
def fadingMaxScalingReal (P_L P_R b B_J : ℝ) (h_L h_R : ℂ) : ℝ :=
  (fadingMaxScaling P_L P_R b B_J h_L h_R).toReal

/-- Definitional unfolding of `fadingMaxScalingReal`. -/
theorem fadingMaxScalingReal_def (P_L P_R b B_J : ℝ) (h_L h_R : ℂ) :
    fadingMaxScalingReal P_L P_R b B_J h_L h_R =
      (fadingMaxScaling P_L P_R b B_J h_L h_R).toReal := rfl

/-- `fadingMaxScaling` is strictly positive whenever $h_{\mathrm{L}}, h_{\mathrm{R}} \ne 0$ and
$P_{\mathrm{L}}, P_{\mathrm{R}} > 0$. -/
theorem fadingMaxScaling_pos {P_L P_R b B_J : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hPL : 0 < P_L) (hPR : 0 < P_R) :
    0 < fadingMaxScaling P_L P_R b B_J h_L h_R :=
  scaledRatioMin_pos (mul_pos (Real.sqrt_pos.mpr hPL) (norm_pos_iff.mpr hhL))
    (mul_pos (Real.sqrt_pos.mpr hPR) (norm_pos_iff.mpr hhR))

/-- `fadingMaxScaling` is always finite (`< ⊤`). -/
theorem fadingMaxScaling_lt_top (P_L P_R b B_J : ℝ) (h_L h_R : ℂ) :
    fadingMaxScaling P_L P_R b B_J h_L h_R < ⊤ :=
  scaledRatioMin_lt_top (Real.exp_pos b)

/-- `fadingMaxScaling` is never `⊤`. -/
theorem fadingMaxScaling_ne_top (P_L P_R b B_J : ℝ) (h_L h_R : ℂ) :
    fadingMaxScaling P_L P_R b B_J h_L h_R ≠ ⊤ :=
  (fadingMaxScaling_lt_top P_L P_R b B_J h_L h_R).ne

/-- `fadingMaxScalingReal` is strictly positive whenever $h_{\mathrm{L}}, h_{\mathrm{R}} \ne 0$ and
$P_{\mathrm{L}}, P_{\mathrm{R}} > 0$. -/
theorem fadingMaxScalingReal_pos {P_L P_R b B_J : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hPL : 0 < P_L) (hPR : 0 < P_R) :
    0 < fadingMaxScalingReal P_L P_R b B_J h_L h_R :=
  ENNReal.toReal_pos (fadingMaxScaling_pos hhL hhR hPL hPR).ne'
    (fadingMaxScaling_ne_top P_L P_R b B_J h_L h_R)

/-- Characterization of `ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J h_L h_R`
for $A \ge 0$. -/
theorem ofReal_le_fadingMaxScaling_iff {P_L P_R b B_J A : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hPL : 0 < P_L) (hPR : 0 < P_R)
    (hB : 0 ≤ B_J) (hA : 0 ≤ A) :
    ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J h_L h_R ↔
      A * Real.exp b ≤ Real.sqrt P_L * ‖h_L‖ ∧ A * B_J ≤ Real.sqrt P_R * ‖h_R‖ :=
  ofReal_le_scaledRatioMin_iff (mul_pos (Real.sqrt_pos.mpr hPL) (norm_pos_iff.mpr hhL))
    (mul_pos (Real.sqrt_pos.mpr hPR) (norm_pos_iff.mpr hhR)) (Real.exp_pos b) hB hA

/-- Equivalence between `ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J h_L h_R` and
`A ≤ fadingMaxScalingReal P_L P_R b B_J h_L h_R`. -/
theorem ofReal_le_fadingMaxScaling_iff_le_real (P_L P_R b B_J A : ℝ) (h_L h_R : ℂ) :
    ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J h_L h_R ↔
      A ≤ fadingMaxScalingReal P_L P_R b B_J h_L h_R :=
  ENNReal.ofReal_le_iff_le_toReal (fadingMaxScaling_ne_top P_L P_R b B_J h_L h_R)

/-- Piecewise real formula for `fadingMaxScalingReal` separating $B_J = 0$ from $B_J > 0$. -/
theorem fadingMaxScalingReal_eq_if {P_L P_R b B_J : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hPL : 0 < P_L) (hPR : 0 < P_R) (hB : 0 ≤ B_J) :
    fadingMaxScalingReal P_L P_R b B_J h_L h_R =
      if B_J = 0 then Real.sqrt P_L * ‖h_L‖ / Real.exp b
      else min (Real.sqrt P_L * ‖h_L‖ / Real.exp b) (Real.sqrt P_R * ‖h_R‖ / B_J) :=
  scaledRatioMin_toReal_eq_if (mul_pos (Real.sqrt_pos.mpr hPL) (norm_pos_iff.mpr hhL))
    (mul_pos (Real.sqrt_pos.mpr hPR) (norm_pos_iff.mpr hhR)) (Real.exp_pos b) hB

/-- Peak-power feasibility equivalence for the coherent flat-fading EML gate on
$[a, b] \times [c, d]$. -/
theorem fact_fading_gate_feasible {a b c d P_L P_R A : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (hPL : 0 < P_L) (hPR : 0 < P_R) (hA : 0 < A) :
    ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b (intervalLogBound c d) h_L h_R ↔
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d,
        ‖fadingTxLeft A u h_L‖ ^ 2 ≤ P_L ∧ ‖fadingTxRight A v h_R‖ ^ 2 ≤ P_R := by
  have hB : 0 ≤ intervalLogBound c d := intervalLogBound_nonneg c d
  have hnL : 0 < ‖h_L‖ := norm_pos_iff.mpr hhL
  have hnR : 0 < ‖h_R‖ := norm_pos_iff.mpr hhR
  rw [ofReal_le_fadingMaxScaling_iff hhL hhR hPL hPR hB hA.le]
  constructor
  · rintro ⟨hL, hR⟩ u hu v hv
    refine ⟨?_, ?_⟩
    · have hnorm : ‖fadingTxLeft A u h_L‖ ≤ Real.sqrt P_L := by
        rw [norm_fadingTxLeft hhL hA.le, div_le_iff₀ hnL]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hA.le).trans hL
      calc
        ‖fadingTxLeft A u h_L‖ ^ 2 ≤ (Real.sqrt P_L) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = P_L := Real.sq_sqrt hPL.le
    · have hnorm : ‖fadingTxRight A v h_R‖ ≤ Real.sqrt P_R := by
        rw [norm_fadingTxRight hhR hA.le, div_le_iff₀ hnR]
        exact (mul_le_mul_of_nonneg_left
          (abs_log_le_intervalLogBound hc hv.1 hv.2) hA.le).trans hR
      calc
        ‖fadingTxRight A v h_R‖ ^ 2 ≤ (Real.sqrt P_R) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = P_R := Real.sq_sqrt hPR.le
  · intro hall
    have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
    have hc_mem : c ∈ Set.Icc c d := Set.left_mem_Icc.mpr hcd
    have hd_mem : d ∈ Set.Icc c d := Set.right_mem_Icc.mpr hcd
    refine ⟨?_, ?_⟩
    · have hsq : ‖fadingTxLeft A b h_L‖ ^ 2 ≤ P_L := (hall b hb_mem c hc_mem).1
      have hnorm := Real.le_sqrt_of_sq_le hsq
      rwa [norm_fadingTxLeft hhL hA.le, div_le_iff₀ hnL] at hnorm
    · have hnorm_c : A * |Real.log c| ≤ Real.sqrt P_R * ‖h_R‖ := by
        have h := Real.le_sqrt_of_sq_le (hall b hb_mem c hc_mem).2
        rwa [norm_fadingTxRight hhR hA.le, div_le_iff₀ hnR] at h
      have hnorm_d : A * |Real.log d| ≤ Real.sqrt P_R * ‖h_R‖ := by
        have h := Real.le_sqrt_of_sq_le (hall b hb_mem d hd_mem).2
        rwa [norm_fadingTxRight hhR hA.le, div_le_iff₀ hnR] at h
      rw [intervalLogBound_def, mul_max_of_nonneg _ _ hA.le]
      exact max_le hnorm_c hnorm_d

/-- Deterministic coherent channel-inversion cancellation identity for nonzero channel gains
$h_{\mathrm{L}}, h_{\mathrm{R}} \ne 0$ and scaling $A > 0$. -/
theorem fadingEstimate_channelOut_eq {A u v : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hA : 0 < A) (Z : ℂ) :
    fadingEstimate A (fadingChannelOut A u v h_L h_R Z) = eml u v + Z.re / A := by
  have hnL_ne : ((‖h_L‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hhL))
  have hnR_ne : ((‖h_R‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hhR))
  have hinvL : h_L * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      div_self hnL_ne]
  have hinvR : h_R * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      div_self hnR_ne]
  have hout : fadingChannelOut A u v h_L h_R Z = ((A * eml u v : ℝ) : ℂ) + Z := by
    rw [fadingChannelOut_def, fadingTxLeft_def, fadingTxRight_def, eml_def]
    have h1 : h_L * ((A : ℂ) * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ)) * (Real.exp u : ℂ)) =
        (A : ℂ) * (Real.exp u : ℂ) := by
      calc
        h_L * ((A : ℂ) * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ)) * (Real.exp u : ℂ))
            = (A : ℂ) * (h_L * (star h_L / ((‖h_L‖ ^ 2 : ℝ) : ℂ))) * (Real.exp u : ℂ) := by ring
        _ = (A : ℂ) * (Real.exp u : ℂ) := by rw [hinvL, mul_one]
    have h2 : h_R * (-(A : ℂ) * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ)) * (Real.log v : ℂ)) =
        -(A : ℂ) * (Real.log v : ℂ) := by
      calc
        h_R * (-(A : ℂ) * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ)) * (Real.log v : ℂ))
            = -(A : ℂ) * (h_R * (star h_R / ((‖h_R‖ ^ 2 : ℝ) : ℂ))) * (Real.log v : ℂ) := by ring
        _ = -(A : ℂ) * (Real.log v : ℂ) := by rw [hinvR, mul_one]
    rw [h1, h2]
    push_cast
    ring
  rw [fadingEstimate_def, hout, Complex.add_re, Complex.ofReal_re]
  field_simp [hA.ne']

/-- Error law, MSE, and Gaussian tail probability for the coherent flat-fading EML gate at
fixed nonzero channel coefficients $h_{\mathrm{L}}, h_{\mathrm{R}} \ne 0$. -/
theorem fact_fading_gate_law_mse_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℂ} {σ_R A : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hσ : 0 < σ_R)
    (hZ : HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 ⟨σ_R ^ 2, sq_nonneg σ_R⟩) P)
    (hA : 0 < A) (u v : ℝ) :
    (∀ ω, fadingEstimate A (fadingChannelOut A u v h_L h_R (Z ω)) =
      eml u v + (Z ω).re / A) ∧
      HasLaw (fun ω ↦ (Z ω).re / A) (gaussianReal 0 ⟨(σ_R / A) ^ 2, sq_nonneg _⟩) P ∧
      (∫ ω, (fadingEstimate A (fadingChannelOut A u v h_L h_R (Z ω)) - eml u v) ^ 2 ∂P =
        σ_R ^ 2 / A ^ 2) ∧
      (∀ {ε : ℝ}, 0 < ε →
        P.real {ω | ε < |fadingEstimate A (fadingChannelOut A u v h_L h_R (Z ω)) - eml u v|} =
          2 * ProbabilityTheory.gaussianQ (A * ε / σ_R) ∧
        P.real {ω | |fadingEstimate A (fadingChannelOut A u v h_L h_R (Z ω)) - eml u v| ≤ ε} =
          1 - 2 * ProbabilityTheory.gaussianQ (A * ε / σ_R)) := by
  have herr : ∀ ω, fadingEstimate A (fadingChannelOut A u v h_L h_R (Z ω)) =
      eml u v + (Z ω).re / A :=
    fun ω ↦ fadingEstimate_channelOut_eq hhL hhR hA (Z ω)
  have hlaw : HasLaw (fun ω ↦ (Z ω).re / A) (gaussianReal 0 ⟨(σ_R / A) ^ 2, sq_nonneg _⟩) P :=
    hasLaw_div_gaussianReal hZ
  have hdiff : ∀ ω,
      fadingEstimate A (fadingChannelOut A u v h_L h_R (Z ω)) - eml u v = (Z ω).re / A := by
    intro ω
    rw [herr ω, add_sub_cancel_left]
  refine ⟨herr, hlaw, ?_, ?_⟩
  · simp_rw [hdiff]
    rw [integral_sq_of_hasLaw_gaussianReal hlaw, div_pow]
  · intro ε hε
    have hσA : 0 < σ_R / A := div_pos hσ hA
    have harg : ε / (σ_R / A) = A * ε / σ_R := by
      field_simp [hA.ne', hσ.ne']
    simp_rw [hdiff]
    refine ⟨?_, ?_⟩
    · rw [measureReal_abs_gt_of_hasLaw_gaussianReal hσA hε.le hlaw, harg]
    · rw [measureReal_abs_le_of_hasLaw_gaussianReal hσA hε.le hlaw, harg]

/-- Unconditional error law, MSE, and Gaussian tail probability for the coherent flat-fading
EML gate under almost-surely nonzero random channels $h_{\mathrm{L}}, h_{\mathrm{R}}$. -/
theorem fact_fading_gate_uncond_law_mse_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_L h_R Z : Ω → ℂ} {σ_R A : ℝ}
    (hne : ∀ᵐ ω ∂P, h_L ω ≠ 0 ∧ h_R ω ≠ 0) (hσ : 0 < σ_R)
    (hZ : HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 ⟨σ_R ^ 2, sq_nonneg σ_R⟩) P)
    (hA : 0 < A) (u v : ℝ) :
    HasLaw (fun ω ↦ fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v)
      (gaussianReal 0 ⟨(σ_R / A) ^ 2, sq_nonneg _⟩) P ∧
      (∫ ω, (fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v) ^ 2 ∂P =
        σ_R ^ 2 / A ^ 2) ∧
      (∀ {ε : ℝ}, 0 < ε →
        P.real {ω | ε < |fadingEstimate A
          (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v|} =
          2 * ProbabilityTheory.gaussianQ (A * ε / σ_R) ∧
        P.real {ω | |fadingEstimate A
          (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v| ≤ ε} =
          1 - 2 * ProbabilityTheory.gaussianQ (A * ε / σ_R)) := by
  have hae_diff :
      (fun ω ↦ fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v) =ᵐ[P]
        fun ω ↦ (Z ω).re / A := by
    filter_upwards [hne] with ω ⟨h1, h2⟩
    rw [fadingEstimate_channelOut_eq h1 h2 hA (Z ω), add_sub_cancel_left]
  have hlaw :
      HasLaw (fun ω ↦ fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v)
        (gaussianReal 0 ⟨(σ_R / A) ^ 2, sq_nonneg _⟩) P :=
    (hasLaw_div_gaussianReal hZ).congr hae_diff
  refine ⟨hlaw, ?_, ?_⟩
  · rw [integral_sq_of_hasLaw_gaussianReal hlaw, div_pow]
  · intro ε hε
    have hσA : 0 < σ_R / A := div_pos hσ hA
    have harg : ε / (σ_R / A) = A * ε / σ_R := by
      field_simp [hA.ne', hσ.ne']
    refine ⟨?_, ?_⟩
    · rw [measureReal_abs_gt_of_hasLaw_gaussianReal hσA hε.le hlaw, harg]
    · rw [measureReal_abs_le_of_hasLaw_gaussianReal hσA hε.le hlaw, harg]

private lemma condExp_comp_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {mX : MeasurableSpace Ω} (hmX : mX ≤ mΩ)
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y) {g : ℝ → ℝ} (hg : Measurable g)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) mX P) :
    P[(fun ω ↦ g (Y ω)) | mX] =ᵐ[P] fun _ ↦ ∫ ω, g (Y ω) ∂P := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY.comap_le
  have hmeas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun ω ↦ g (Y ω)) :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  exact condExp_indep_eq hmY hmX hmeas hind

/-- Conditional MSE and conditional Gaussian tail probability given the fading pair
$(h_{\mathrm{L}}, h_{\mathrm{R}})$ when $Z$ is independent of $(h_{\mathrm{L}}, h_{\mathrm{R}})$
and $h_{\mathrm{L}}, h_{\mathrm{R}} \ne 0$ almost surely. -/
theorem fact_fading_gate_cond_mse_tail {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h_L h_R Z : Ω → ℂ}
    (hhL : Measurable h_L) (hhR : Measurable h_R) (hZ : Measurable Z)
    (hne : ∀ᵐ ω ∂P, h_L ω ≠ 0 ∧ h_R ω ≠ 0)
    (hindep : IndepFun Z (fun ω ↦ (h_L ω, h_R ω)) P)
    {A : ℝ} (hA : 0 < A) (u v : ℝ) :
    let m_h := MeasurableSpace.comap (fun ω ↦ (h_L ω, h_R ω)) inferInstance
    (∀ {σ_R_sq : ℝ}, Integrable (fun ω ↦ (Z ω).re ^ 2) P →
      σ_R_sq = ∫ ω, (Z ω).re ^ 2 ∂P →
      P[(fun ω ↦
        (fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v) ^ 2) |
        m_h] =ᵐ[P] fun _ ↦ σ_R_sq / A ^ 2) ∧
    (∀ {σ_R : ℝ}, 0 < σ_R →
      HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 ⟨σ_R ^ 2, sq_nonneg σ_R⟩) P →
      ∀ {ε : ℝ}, 0 < ε →
        P[({ω | ε < |fadingEstimate A
          (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v|}).indicator
          (1 : Ω → ℝ) | m_h] =ᵐ[P]
          fun _ ↦ 2 * ProbabilityTheory.gaussianQ (A * ε / σ_R)) := by
  dsimp only
  have hm_h : MeasurableSpace.comap (fun ω ↦ (h_L ω, h_R ω)) inferInstance ≤ mΩ :=
    (hhL.prodMk hhR).comap_le
  have hY : Measurable (fun ω ↦ (Z ω).re) := Complex.measurable_re.comp hZ
  have hindep_re : Indep (MeasurableSpace.comap (fun ω ↦ (Z ω).re) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (h_L ω, h_R ω)) inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).1 (hindep.comp Complex.measurable_re measurable_id)
  have hae_diff : ∀ᵐ ω ∂P,
      fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v =
        (Z ω).re / A := by
    filter_upwards [hne] with ω ⟨h1, h2⟩
    rw [fadingEstimate_channelOut_eq h1 h2 hA (Z ω), add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · intro σ_R_sq _hint hσ_sq
    have hae_sq :
        (fun ω ↦
          (fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v) ^ 2) =ᵐ[P]
          fun ω ↦ (Z ω).re ^ 2 / A ^ 2 := by
      filter_upwards [hae_diff] with ω hω
      rw [hω, div_pow]
    have hg_meas : Measurable (fun r : ℝ ↦ r ^ 2 / A ^ 2) := by fun_prop
    refine (condExp_congr_ae hae_sq).trans ?_
    refine (condExp_comp_indep hm_h hY hg_meas hindep_re).trans ?_
    refine Filter.EventuallyEq.of_eq ?_
    ext _
    rw [integral_div, hσ_sq]
  · intro σ_R hσ hZ_law ε hε
    let S₁ : Set Ω :=
      {ω | ε < |fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v|}
    let R₂ : Set ℝ := {r : ℝ | A * ε < |r|}
    let g₂ : ℝ → ℝ := R₂.indicator (1 : ℝ → ℝ)
    have hR₂_set : MeasurableSet R₂ :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hg₂_meas : Measurable g₂ := (measurable_const : Measurable (1 : ℝ → ℝ)).indicator hR₂_set
    have hae_ind : S₁.indicator (1 : Ω → ℝ) =ᵐ[P] fun ω ↦ g₂ ((Z ω).re) := by
      filter_upwards [hae_diff] with ω hω
      have hmem : ω ∈ S₁ ↔ (Z ω).re ∈ R₂ := by
        change ε < |fadingEstimate A (fadingChannelOut A u v (h_L ω) (h_R ω) (Z ω)) - eml u v| ↔
          A * ε < |(Z ω).re|
        rw [hω, abs_div, abs_of_pos hA, lt_div_iff₀ hA, mul_comm]
      by_cases h1 : ω ∈ S₁
      · simp [g₂, Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.1 h1)]
      · simp [g₂, Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hmem.2 h1)]
    refine (condExp_congr_ae hae_ind).trans ?_
    refine (condExp_comp_indep hm_h hY hg₂_meas hindep_re).trans ?_
    refine Filter.EventuallyEq.of_eq ?_
    ext _
    have hS₂_set : MeasurableSet {ω | A * ε < |(Z ω).re|} := hY hR₂_set
    have hfun : (fun ω ↦ g₂ ((Z ω).re)) =
        ({ω | A * ε < |(Z ω).re|} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : A * ε < |(Z ω).re|
      · simp [g₂, R₂, hω]
      · simp [g₂, R₂, hω]
    rw [hfun, integral_indicator hS₂_set, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
    exact measureReal_abs_gt_of_hasLaw_gaussianReal hσ (mul_pos hA hε).le hZ_law

/-- Among all feasible scalings $A > 0$ for the realized fading coefficients,
$A_{\max}^{\mathrm{fad}}$ is feasible and minimizes the conditional MSE $\sigma_R^2 / A^2$. -/
theorem fact_fading_gate_min_mse {P_L P_R b B_J A σ_R : ℝ} {h_L h_R : ℂ}
    (hhL : h_L ≠ 0) (hhR : h_R ≠ 0) (hPL : 0 < P_L) (hPR : 0 < P_R)
    (hA : 0 < A) (hA_le : ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J h_L h_R) :
    0 < fadingMaxScalingReal P_L P_R b B_J h_L h_R ∧
      ENNReal.ofReal (fadingMaxScalingReal P_L P_R b B_J h_L h_R) ≤
        fadingMaxScaling P_L P_R b B_J h_L h_R ∧
      σ_R ^ 2 / (fadingMaxScalingReal P_L P_R b B_J h_L h_R) ^ 2 ≤ σ_R ^ 2 / A ^ 2 := by
  have hpos : 0 < fadingMaxScalingReal P_L P_R b B_J h_L h_R :=
    fadingMaxScalingReal_pos hhL hhR hPL hPR
  have hfeas :
      ENNReal.ofReal (fadingMaxScalingReal P_L P_R b B_J h_L h_R) ≤
        fadingMaxScaling P_L P_R b B_J h_L h_R :=
    (ofReal_le_fadingMaxScaling_iff_le_real P_L P_R b B_J _ h_L h_R).2 le_rfl
  have hle : A ≤ fadingMaxScalingReal P_L P_R b B_J h_L h_R :=
    (ofReal_le_fadingMaxScaling_iff_le_real P_L P_R b B_J A h_L h_R).1 hA_le
  exact ⟨hpos, hfeas, div_le_div_of_nonneg_left (sq_nonneg σ_R) (sq_pos_of_pos hA)
    (pow_le_pow_left₀ hA.le hle 2)⟩

/-- Rayleigh channel-inversion feasibility probability $p_{\mathrm{feas}}(A)$ for independent
exponential channel power gains $|h_{\mathrm{L}}|^2, |h_{\mathrm{R}}|^2$ with means
$\Omega_{\mathrm{L}}, \Omega_{\mathrm{R}}$. -/
def rayleighFeasibilityProb (A b B_J P_L P_R Ω_L Ω_R : ℝ) : ℝ :=
  Real.exp (-(A ^ 2 * Real.exp (2 * b) / (P_L * Ω_L)) - A ^ 2 * B_J ^ 2 / (P_R * Ω_R))

/-- Definitional unfolding of `rayleighFeasibilityProb`. -/
theorem rayleighFeasibilityProb_def (A b B_J P_L P_R Ω_L Ω_R : ℝ) :
    rayleighFeasibilityProb A b B_J P_L P_R Ω_L Ω_R =
      Real.exp (-(A ^ 2 * Real.exp (2 * b) / (P_L * Ω_L)) - A ^ 2 * B_J ^ 2 / (P_R * Ω_R)) := rfl

private lemma expMeasure_real_Ici {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (expMeasure r).real (Set.Ici x) = if 0 ≤ x then Real.exp (-(r * x)) else 1 := by
  have h : (expMeasure r) (Set.Ici x) = (expMeasure r) (Set.Ioi x) := by
    refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
    calc
      (expMeasure r) (Set.Ici x) = (expMeasure r) (Set.Ioi x ∪ {x}) := by
        rw [Set.Ioi_union_left]
      _ ≤ (expMeasure r) (Set.Ioi x) + (expMeasure r) {x} := measure_union_le _ _
      _ = (expMeasure r) (Set.Ioi x) := by simp
  rw [measureReal_def, h, ← measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure hr x]

/-- Under independent Rayleigh fading with channel-gain means $\Omega_{\mathrm{L}},
\Omega_{\mathrm{R}} > 0$, a fixed scaling $A > 0$ satisfies the peak-power constraints with
probability `rayleighFeasibilityProb A b B_J P_L P_R Ω_L Ω_R`. -/
theorem fact_fading_gate_rayleigh_feas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_L h_R : Ω → ℂ} {A b B_J P_L P_R Ω_L Ω_R : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B_J) (hPL : 0 < P_L) (hPR : 0 < P_R)
    (hΩL : 0 < Ω_L) (hΩR : 0 < Ω_R)
    (hindep : IndepFun (fun ω ↦ ‖h_L ω‖ ^ 2) (fun ω ↦ ‖h_R ω‖ ^ 2) P)
    (hL : HasLaw (fun ω ↦ ‖h_L ω‖ ^ 2) (expMeasure Ω_L⁻¹) P)
    (hR : HasLaw (fun ω ↦ ‖h_R ω‖ ^ 2) (expMeasure Ω_R⁻¹) P) :
    P.real {ω | h_L ω ≠ 0 ∧ h_R ω ≠ 0 ∧
      ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J (h_L ω) (h_R ω)} =
      rayleighFeasibilityProb A b B_J P_L P_R Ω_L Ω_R := by
  have hrL : 0 < Ω_L⁻¹ := inv_pos.mpr hΩL
  have hrR : 0 < Ω_R⁻¹ := inv_pos.mpr hΩR
  have haeL : ∀ᵐ ω ∂P, 0 < ‖h_L ω‖ ^ 2 := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hL
  have haeR : ∀ᵐ ω ∂P, 0 < ‖h_R ω‖ ^ 2 := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hR
  set x_L : ℝ := A ^ 2 * Real.exp (2 * b) / P_L
  set x_R : ℝ := A ^ 2 * B_J ^ 2 / P_R
  have hxL_nonneg : 0 ≤ x_L := by positivity
  have hxR_nonneg : 0 ≤ x_R := by positivity
  let S_L : Set Ω := (fun ω ↦ ‖h_L ω‖ ^ 2) ⁻¹' Set.Ici x_L
  let S_R : Set Ω := (fun ω ↦ ‖h_R ω‖ ^ 2) ⁻¹' Set.Ici x_R
  have hae_set :
      ({ω | h_L ω ≠ 0 ∧ h_R ω ≠ 0 ∧
        ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J (h_L ω) (h_R ω)} : Set Ω) =ᵐ[P]
        (S_L ∩ S_R) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [haeL, haeR] with ω hωL hωR
    have hhL : h_L ω ≠ 0 := norm_ne_zero_iff.mp ((pow_ne_zero_iff (by norm_num)).mp hωL.ne')
    have hhR : h_R ω ≠ 0 := norm_ne_zero_iff.mp ((pow_ne_zero_iff (by norm_num)).mp hωR.ne')
    change (h_L ω ≠ 0 ∧ h_R ω ≠ 0 ∧
      ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J (h_L ω) (h_R ω)) ↔
      x_L ≤ ‖h_L ω‖ ^ 2 ∧ x_R ≤ ‖h_R ω‖ ^ 2
    rw [← and_assoc, and_iff_right ⟨hhL, hhR⟩,
      ofReal_le_fadingMaxScaling_iff hhL hhR hPL hPR hB hA.le]
    refine and_congr ?_ ?_
    · dsimp only [x_L]
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        ← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hPL.le, mul_comm P_L, ← div_le_iff₀ hPL]
    · dsimp only [x_R]
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt hPR.le, mul_comm P_R, ← div_le_iff₀ hPR]
  rw [measureReal_congr hae_set, measureReal_def,
    hindep.meas_inter ⟨Set.Ici x_L, measurableSet_Ici, rfl⟩ ⟨Set.Ici x_R, measurableSet_Ici, rfl⟩,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change P.real {ω | x_L ≤ ‖h_L ω‖ ^ 2} *
    P.real {ω | x_R ≤ ‖h_R ω‖ ^ 2} = _
  rw [hL.measureReal_eq measurableSet_Ici, hR.measureReal_eq measurableSet_Ici]
  change (expMeasure Ω_L⁻¹).real (Set.Ici x_L) *
    (expMeasure Ω_R⁻¹).real (Set.Ici x_R) = _
  rw [expMeasure_real_Ici hrL x_L, expMeasure_real_Ici hrR x_R,
    ite_eq_left hxL_nonneg, ite_eq_left hxR_nonneg, ← Real.exp_add, rayleighFeasibilityProb_def]
  congr 1
  dsimp only [x_L, x_R]
  field_simp [hPL.ne', hPR.ne', hΩL.ne', hΩR.ne']
  ring

/-- Variant of `fact_fading_gate_rayleigh_feas` assuming independence of the complex channel
coefficients $(h_{\mathrm{L}}, h_{\mathrm{R}})$ directly. -/
theorem fact_fading_gate_rayleigh_feas_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_L h_R : Ω → ℂ} {A b B_J P_L P_R Ω_L Ω_R : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B_J) (hPL : 0 < P_L) (hPR : 0 < P_R)
    (hΩL : 0 < Ω_L) (hΩR : 0 < Ω_R)
    (hindep : IndepFun h_L h_R P)
    (hL : HasLaw (fun ω ↦ ‖h_L ω‖ ^ 2) (expMeasure Ω_L⁻¹) P)
    (hR : HasLaw (fun ω ↦ ‖h_R ω‖ ^ 2) (expMeasure Ω_R⁻¹) P) :
    P.real {ω | h_L ω ≠ 0 ∧ h_R ω ≠ 0 ∧
      ENNReal.ofReal A ≤ fadingMaxScaling P_L P_R b B_J (h_L ω) (h_R ω)} =
      rayleighFeasibilityProb A b B_J P_L P_R Ω_L Ω_R :=
  fact_fading_gate_rayleigh_feas hA hB hPL hPR hΩL hΩR
    (hindep.comp (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).measurable
      (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).measurable) hL hR

end Papers.arxiv_2607_16360
