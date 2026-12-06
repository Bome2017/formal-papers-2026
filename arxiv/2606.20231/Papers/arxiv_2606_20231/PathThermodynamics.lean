module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishanu Chattopadhyay, "Thermodynamic
   Measure of Intelligence", arXiv:2606.20231 (v1), https://arxiv.org/abs/2606.20231. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2606_20231.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Trajectory-Space Thermodynamics and Recursive Signature Convergence

This module formalizes the trajectory-space thermodynamic definitions, coarse-grained
path-deviation stability bound, and recursive model-to-control signature convergence results of
`arXiv:2606.20231v1` under standard Lean axioms.

Normalization note: `MeasureTheory.tvDist P Q` in Mathlib is the `L¹` total variation distance
`2 * sup_E |P(E) - Q(E)|`, so `tvDist P Q / 2` is the `[0, 1]`-normalized total variation
distance `\mathrm{TV}(P, Q)`.

## Main declarations

* `Papers.«arxiv-2606.20231».dimensionlessEntropyProd`: dimensionless trajectory entropy
  production `\sigma(\omega) = S(\omega) / k_B`.
* `Papers.«arxiv-2606.20231».infoCorrection`: event-level feedback information correction
  `J_s(B) = s - \log(P_B(A_s^+) / P_B(A_s^-))`.
* `Papers.«arxiv-2606.20231».entropyBinDeviation`: coarse-grained entropy-bin log-ratio deviation
  `\Delta_s(P, Q) = \log(P(A_s^+) / P(A_s^-)) - \log(Q(A_s^+) / Q(A_s^-))`.
* `Papers.«arxiv-2606.20231».NondegenerateEntropyBins`: uniform positive lower bound `m_s > 0` on
  both matched entropy-production bins under `P` and `Q`.
* `Papers.«arxiv-2606.20231».abs_entropyBinDeviation_le`,
  `Papers.«arxiv-2606.20231».ofReal_sq_entropyBinDeviation_le_klDiv`, and
  `Papers.«arxiv-2606.20231».ofReal_abs_entropyBinDeviation_le`: coarse-grained path-deviation
  bounds in `ℝ` and `ℝ≥0∞` proved via `1 / m_s`-Lipschitz continuity of `\log`, coarse-grained
  total variation contraction, and Pinsker's inequality.
* `Papers.«arxiv-2606.20231».ModelToControlStability`,
  `Papers.«arxiv-2606.20231».abs_entropyBinDeviation_sub_le`, and
  `Papers.«arxiv-2606.20231».tendsto_entropyBinDeviation_of_modelToControlStability`:
  quantitative and asymptotic convergence of finite-depth controlled entropy-bin signatures to
  the ideal controlled signature.
* `Papers.«arxiv-2606.20231».exists_pathThermodynamics_witness`: continuous-space joint witness on
  `ℝ` simultaneously inhabiting `NondegenerateEntropyBins`, `ModelToControlStability`, nontrivial
  finite KL divergence, nonzero entropy-bin deviations, and signature convergence.

## Source correspondence

* Section III.A (`sec:thermo`), trajectory entropy production, passive event fluctuation relation,
  event-level information correction `eq:Js_def` and `eq:controlled_event_relation`, and
  coarse-grained deviation `eq:delta_pq` (`main.tex:437-485`).
* Section III.A (`sec:theorem1`), Assumption 1 (`ass:nondegenerate_bins`,
  `eq:nondegenerate_bins`, `main.tex:487-495`), Theorem 3 (`thm:path_deviation`,
  `eq:path_deviation_bound`, `eq:controlled_passive_deviation_bound`, `main.tex:497-515`), and
  Appendix A.3 (`main.tex:1522-1566`).
* Section III.A (`sec:model_to_control_auxiliary`), Assumption 2 (`ass:model_to_control`,
  `eq:model_to_control_stability`, `main.tex:527-539`), Proposition 1
  (`prop:recursive_signature_convergence`, `eq:recursive_signature_convergence`,
  `main.tex:541-557`), and Appendix A.4 (`main.tex:1568-1593`).
-/

public section

namespace Papers.arxiv_2606_20231

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology

/-! ### Trajectory-space thermodynamic quantities -/

section Definitions

/-- Dimensionless trajectory entropy production `σ(ω) = S(ω) / kB`. -/
@[nolint defsWithUnderscore]
noncomputable def dimensionlessEntropyProd {Ω : Type*} (kB : ℝ) (S : Ω → ℝ) (ω : Ω) : ℝ :=
  S ω / kB

theorem dimensionlessEntropyProd_def {Ω : Type*} (kB : ℝ) (S : Ω → ℝ) :
    dimensionlessEntropyProd kB S = fun ω ↦ S ω / kB := by
  rfl

@[simp]
theorem dimensionlessEntropyProd_apply {Ω : Type*} (kB : ℝ) (S : Ω → ℝ) (ω : Ω) :
    dimensionlessEntropyProd kB S ω = S ω / kB := by
  rfl

/-- Recovering dimensional entropy production `S(ω) = kB * σ(ω)` when `kB ≠ 0`. -/
theorem mul_dimensionlessEntropyProd {Ω : Type*} {kB : ℝ} (hkB : kB ≠ 0) (S : Ω → ℝ) (ω : Ω) :
    kB * dimensionlessEntropyProd kB S ω = S ω := by
  rw [dimensionlessEntropyProd_apply, mul_div_cancel₀ _ hkB]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Event-level feedback information correction `J_s(B) = s - log(P_B(A_pos) / P_B(A_neg))` on
matched forward and reverse entropy-production bins. -/
@[nolint defsWithUnderscore]
noncomputable def infoCorrection (s : ℝ) (P_B : Measure Ω) (A_pos A_neg : Set Ω) : ℝ :=
  s - Real.log (P_B.real A_pos / P_B.real A_neg)

theorem infoCorrection_def (s : ℝ) (P_B : Measure Ω) (A_pos A_neg : Set Ω) :
    infoCorrection s P_B A_pos A_neg = s - Real.log (P_B.real A_pos / P_B.real A_neg) := by
  rfl

/-- Controlled event-level log-ratio identity `log(P_B(A_pos) / P_B(A_neg)) = s - J_s(B)`. -/
theorem log_div_eq_sub_infoCorrection (s : ℝ) (P_B : Measure Ω) (A_pos A_neg : Set Ω) :
    Real.log (P_B.real A_pos / P_B.real A_neg) = s - infoCorrection s P_B A_pos A_neg := by
  rw [infoCorrection_def]
  ring

/-- Under exact event-level passive fluctuation symmetry `log(P₀(A_pos) / P₀(A_neg)) = s`, the
passive information correction vanishes. -/
theorem infoCorrection_eq_zero_of_passive {s : ℝ} {P₀ : Measure Ω} {A_pos A_neg : Set Ω}
    (hpass : Real.log (P₀.real A_pos / P₀.real A_neg) = s) :
    infoCorrection s P₀ A_pos A_neg = 0 := by
  rw [infoCorrection_def, hpass, sub_self]

/-- Coarse-grained entropy-bin log-ratio deviation
`Δ_s(P, Q) = log(P(A_pos) / P(A_neg)) - log(Q(A_pos) / Q(A_neg))`. -/
@[nolint defsWithUnderscore]
noncomputable def entropyBinDeviation (P Q : Measure Ω) (A_pos A_neg : Set Ω) : ℝ :=
  Real.log (P.real A_pos / P.real A_neg) - Real.log (Q.real A_pos / Q.real A_neg)

theorem entropyBinDeviation_def (P Q : Measure Ω) (A_pos A_neg : Set Ω) :
    entropyBinDeviation P Q A_pos A_neg =
      Real.log (P.real A_pos / P.real A_neg) - Real.log (Q.real A_pos / Q.real A_neg) := by
  rfl

@[simp]
theorem entropyBinDeviation_self (P : Measure Ω) (A_pos A_neg : Set Ω) :
    entropyBinDeviation P P A_pos A_neg = 0 := by
  rw [entropyBinDeviation_def, sub_self]

/-- Antisymmetry of `entropyBinDeviation` under swapping the two path laws. -/
theorem entropyBinDeviation_anticomm (P Q : Measure Ω) (A_pos A_neg : Set Ω) :
    entropyBinDeviation P Q A_pos A_neg = -entropyBinDeviation Q P A_pos A_neg := by
  rw [entropyBinDeviation_def, entropyBinDeviation_def]
  ring

/-- Symmetry of `|entropyBinDeviation P Q A_pos A_neg|` in `P` and `Q`. -/
theorem abs_entropyBinDeviation_comm (P Q : Measure Ω) (A_pos A_neg : Set Ω) :
    |entropyBinDeviation P Q A_pos A_neg| = |entropyBinDeviation Q P A_pos A_neg| := by
  rw [entropyBinDeviation_anticomm, abs_neg]

/-- Additive cocycle identity `Δ_s(P, Q) + Δ_s(Q, R) = Δ_s(P, R)`. -/
theorem entropyBinDeviation_add_entropyBinDeviation (P Q R : Measure Ω) (A_pos A_neg : Set Ω) :
    entropyBinDeviation P Q A_pos A_neg + entropyBinDeviation Q R A_pos A_neg =
      entropyBinDeviation P R A_pos A_neg := by
  rw [entropyBinDeviation_def, entropyBinDeviation_def, entropyBinDeviation_def]
  ring

/-- Difference cancellation identity `Δ_s(P₁, Q) - Δ_s(P₂, Q) = Δ_s(P₁, P₂)` eliminating the
reference baseline measure `Q`. -/
theorem entropyBinDeviation_sub_entropyBinDeviation (P₁ P₂ Q : Measure Ω) (A_pos A_neg : Set Ω) :
    entropyBinDeviation P₁ Q A_pos A_neg - entropyBinDeviation P₂ Q A_pos A_neg =
      entropyBinDeviation P₁ P₂ A_pos A_neg := by
  rw [entropyBinDeviation_def, entropyBinDeviation_def, entropyBinDeviation_def]
  ring

/-- Swapping the forward and reverse bins negates `entropyBinDeviation` whenever all four bin
probabilities are nonzero. -/
theorem entropyBinDeviation_swap (P Q : Measure Ω) {A_pos A_neg : Set Ω}
    (hP_pos : P.real A_pos ≠ 0) (hP_neg : P.real A_neg ≠ 0)
    (hQ_pos : Q.real A_pos ≠ 0) (hQ_neg : Q.real A_neg ≠ 0) :
    entropyBinDeviation P Q A_neg A_pos = -entropyBinDeviation P Q A_pos A_neg := by
  rw [entropyBinDeviation_def, entropyBinDeviation_def,
    Real.log_div hP_neg hP_pos, Real.log_div hQ_neg hQ_pos,
    Real.log_div hP_pos hP_neg, Real.log_div hQ_pos hQ_neg]
  ring

/-- General relation `Δ_s(P_B, P₀) = J_s(P₀) - J_s(P_B)` at arbitrary reference scale `s`. -/
theorem entropyBinDeviation_eq_infoCorrection_sub (s : ℝ) (P_B P₀ : Measure Ω)
    (A_pos A_neg : Set Ω) :
    entropyBinDeviation P_B P₀ A_pos A_neg =
      infoCorrection s P₀ A_pos A_neg - infoCorrection s P_B A_pos A_neg := by
  rw [entropyBinDeviation_def, infoCorrection_def, infoCorrection_def]
  ring

/-- When the passive event-level fluctuation relation `log(P₀(A_pos) / P₀(A_neg)) = s` holds,
`entropyBinDeviation P_B P₀ A_pos A_neg = log(P_B(A_pos) / P_B(A_neg)) - s`. -/
theorem entropyBinDeviation_eq_sub_of_passive {s : ℝ} (P_B : Measure Ω) {P₀ : Measure Ω}
    {A_pos A_neg : Set Ω} (hpass : Real.log (P₀.real A_pos / P₀.real A_neg) = s) :
    entropyBinDeviation P_B P₀ A_pos A_neg =
      Real.log (P_B.real A_pos / P_B.real A_neg) - s := by
  rw [entropyBinDeviation_def, hpass]

/-- Under the passive fluctuation relation `log(P₀(A_pos) / P₀(A_neg)) = s`, the entropy-bin
deviation `Δ_s(P_B, P₀)` equals `-J_s(B)`. -/
theorem entropyBinDeviation_eq_neg_infoCorrection_of_passive {s : ℝ} (P_B : Measure Ω)
    {P₀ : Measure Ω} {A_pos A_neg : Set Ω}
    (hpass : Real.log (P₀.real A_pos / P₀.real A_neg) = s) :
    entropyBinDeviation P_B P₀ A_pos A_neg = -infoCorrection s P_B A_pos A_neg := by
  rw [entropyBinDeviation_eq_sub_of_passive P_B hpass, infoCorrection_def]
  ring

/-- Dimensional-units specialization of passive fluctuation symmetry at `s = ΔS / kB`. -/
theorem entropyBinDeviation_eq_sub_div_of_passive_dimensional {ΔS kB : ℝ} (P_B : Measure Ω)
    {P₀ : Measure Ω} {A_pos A_neg : Set Ω}
    (hpass : Real.log (P₀.real A_pos / P₀.real A_neg) = ΔS / kB) :
    entropyBinDeviation P_B P₀ A_pos A_neg =
      Real.log (P_B.real A_pos / P_B.real A_neg) - ΔS / kB :=
  entropyBinDeviation_eq_sub_of_passive P_B hpass

end Definitions

/-! ### Nondegenerate entropy bins and coarse-grained path-deviation bound -/

section PathDeviationBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform nondegeneracy of matched measurable entropy-production bins `A_pos, A_neg` with lower
probability bound `m_s > 0` under both `P` and `Q`. -/
@[nolint defsWithUnderscore]
def NondegenerateEntropyBins (P Q : Measure Ω) (A_pos A_neg : Set Ω) (m_s : ℝ) : Prop :=
  MeasurableSet A_pos ∧
    MeasurableSet A_neg ∧
    0 < m_s ∧
    m_s ≤ P.real A_pos ∧
    m_s ≤ P.real A_neg ∧
    m_s ≤ Q.real A_pos ∧
    m_s ≤ Q.real A_neg

@[simp]
theorem nondegenerateEntropyBins_iff (P Q : Measure Ω) (A_pos A_neg : Set Ω) (m_s : ℝ) :
    NondegenerateEntropyBins P Q A_pos A_neg m_s ↔
      MeasurableSet A_pos ∧
        MeasurableSet A_neg ∧
        0 < m_s ∧
        m_s ≤ P.real A_pos ∧
        m_s ≤ P.real A_neg ∧
        m_s ≤ Q.real A_pos ∧
        m_s ≤ Q.real A_neg := by
  rfl

/-- Symmetry of `NondegenerateEntropyBins` in the two path laws `P` and `Q`. -/
theorem NondegenerateEntropyBins.symm {P Q : Measure Ω} {A_pos A_neg : Set Ω} {m_s : ℝ}
    (h : NondegenerateEntropyBins P Q A_pos A_neg m_s) :
    NondegenerateEntropyBins Q P A_pos A_neg m_s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Triangle-inequality decomposition of `|entropyBinDeviation P Q A_pos A_neg|` into forward-bin
and reverse-bin log-probability differences when all four bin probabilities are positive. -/
theorem abs_entropyBinDeviation_le_add_abs_log_sub (P Q : Measure Ω) {A_pos A_neg : Set Ω}
    (hP_pos : 0 < P.real A_pos) (hP_neg : 0 < P.real A_neg)
    (hQ_pos : 0 < Q.real A_pos) (hQ_neg : 0 < Q.real A_neg) :
    |entropyBinDeviation P Q A_pos A_neg| ≤
      |Real.log (P.real A_pos) - Real.log (Q.real A_pos)| +
        |Real.log (P.real A_neg) - Real.log (Q.real A_neg)| := by
  have heq : entropyBinDeviation P Q A_pos A_neg =
      (Real.log (P.real A_pos) - Real.log (Q.real A_pos)) -
        (Real.log (P.real A_neg) - Real.log (Q.real A_neg)) := by
    rw [entropyBinDeviation_def, Real.log_div hP_pos.ne' hP_neg.ne',
      Real.log_div hQ_pos.ne' hQ_neg.ne']
    ring
  rw [heq]
  exact abs_sub _ _

/-- Auxiliary one-sided `1 / m_s`-Lipschitz estimate for `Real.log` on `[m_s, ∞)`. -/
private theorem log_sub_log_le_div_of_le {m_s x y : ℝ} (hm : 0 < m_s) (hy : m_s ≤ y)
    (hyx : y ≤ x) :
    Real.log x - Real.log y ≤ (x - y) / m_s := by
  have hy_pos : 0 < y := hm.trans_le hy
  have hx_pos : 0 < x := hy_pos.trans_le hyx
  calc
    Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx_pos.ne' hy_pos.ne').symm
    _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
    _ = (x - y) / y := by rw [sub_div, div_self hy_pos.ne']
    _ ≤ (x - y) / m_s := div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hm hy

/-- `1 / m_s`-Lipschitz continuity of `Real.log` on `[m_s, ∞)` for `0 < m_s`. -/
theorem abs_log_sub_log_le_div {m_s x y : ℝ} (hm : 0 < m_s) (hx : m_s ≤ x) (hy : m_s ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m_s := by
  have hx_pos : 0 < x := hm.trans_le hx
  have hy_pos : 0 < y := hm.trans_le hy
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy_pos hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact log_sub_log_le_div_of_le hm hy hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx_pos hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact log_sub_log_le_div_of_le hm hx hxy

/-- Under `NondegenerateEntropyBins`, `|entropyBinDeviation P Q A_pos A_neg|` is bounded by
`(|P(A_pos) - Q(A_pos)| + |P(A_neg) - Q(A_neg)|) / m_s`. -/
theorem abs_entropyBinDeviation_le_div_sum_abs_sub {P Q : Measure Ω} {A_pos A_neg : Set Ω}
    {m_s : ℝ} (hbins : NondegenerateEntropyBins P Q A_pos A_neg m_s) :
    |entropyBinDeviation P Q A_pos A_neg| ≤
      (|P.real A_pos - Q.real A_pos| + |P.real A_neg - Q.real A_neg|) / m_s := by
  rcases hbins with ⟨_, _, hm, hP_pos, hP_neg, hQ_pos, hQ_neg⟩
  have h1 := abs_entropyBinDeviation_le_add_abs_log_sub P Q
    (hm.trans_le hP_pos) (hm.trans_le hP_neg) (hm.trans_le hQ_pos) (hm.trans_le hQ_neg)
  have h2 := abs_log_sub_log_le_div hm hP_pos hQ_pos
  have h3 := abs_log_sub_log_le_div hm hP_neg hQ_neg
  rw [add_div]
  exact h1.trans (add_le_add h2 h3)

/-- For probability measures `P, Q` and any measurable event `E`, `|P.real E - Q.real E|` is at
most the `[0, 1]`-normalized total variation distance `tvDist P Q / 2`. -/
theorem abs_measureReal_sub_le_half_tvDist (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {E : Set Ω} (hE : MeasurableSet E) :
    |P.real E - Q.real E| ≤ tvDist P Q / 2 := by
  have h1 : |P.real E - Q.real E| ≤ tvDist (P.restrict E) (Q.restrict E) := by
    have h := abs_measureReal_sub_le_tvDist (μ := P.restrict E) (ν := Q.restrict E)
      MeasurableSet.univ
    simpa [measureReal_restrict_apply_univ] using h
  have h2 : |P.real E - Q.real E| ≤ tvDist (P.restrict Eᶜ) (Q.restrict Eᶜ) := by
    have h := abs_measureReal_sub_le_tvDist (μ := P.restrict Eᶜ) (ν := Q.restrict Eᶜ)
      MeasurableSet.univ
    have hadd (μ : Measure Ω) [IsProbabilityMeasure μ] : μ.real E + μ.real Eᶜ = 1 := by
      have hm := congrArg ENNReal.toReal (measure_add_measure_compl hE (μ := μ))
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), measure_univ,
        ENNReal.toReal_one] at hm
      exact hm
    have hP := hadd P
    have hQ := hadd Q
    have hcompl : |P.real Eᶜ - Q.real Eᶜ| = |P.real E - Q.real E| := by
      rw [show P.real Eᶜ - Q.real Eᶜ = -(P.real E - Q.real E) by linarith, abs_neg]
    simpa [measureReal_restrict_apply_univ, hcompl] using h
  have hsum := tvDist_restrict_add_compl (μ := P) (ν := Q) hE
  linarith

/-- Sum of event probability differences on two measurable events is at most `tvDist P Q`
(`= 2 * (tvDist P Q / 2)`). -/
theorem add_abs_measureReal_sub_le_tvDist (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A_pos A_neg : Set Ω}
    (hA_pos : MeasurableSet A_pos) (hA_neg : MeasurableSet A_neg) :
    |P.real A_pos - Q.real A_pos| + |P.real A_neg - Q.real A_neg| ≤ tvDist P Q := by
  have h1 := abs_measureReal_sub_le_half_tvDist P Q hA_pos
  have h2 := abs_measureReal_sub_le_half_tvDist P Q hA_neg
  linarith

/-- Three-cell coarse-grained `L¹` contraction: for disjoint measurable events `A_pos` and `A_neg`,
the `L¹` distance across the three-cell partition `{A_pos, A_neg, (A_pos ∪ A_neg)ᶜ}` is at most
`tvDist P Q`. -/
theorem three_bin_abs_measureReal_sub_le_tvDist (P Q : Measure Ω) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {A_pos A_neg : Set Ω}
    (hA_pos : MeasurableSet A_pos) (hA_neg : MeasurableSet A_neg)
    (hdisj : Disjoint A_pos A_neg) :
    |P.real A_pos - Q.real A_pos| + |P.real A_neg - Q.real A_neg| +
        |P.real (A_pos ∪ A_neg)ᶜ - Q.real (A_pos ∪ A_neg)ᶜ| ≤
      tvDist P Q := by
  have hsplit1 := tvDist_restrict_add_compl (μ := P) (ν := Q) hA_pos
  have hsplit2 := tvDist_restrict_add_compl (μ := P.restrict A_posᶜ) (ν := Q.restrict A_posᶜ)
    hA_neg
  have h_pos : |P.real A_pos - Q.real A_pos| ≤ tvDist (P.restrict A_pos) (Q.restrict A_pos) := by
    simpa [measureReal_restrict_apply_univ] using
      abs_measureReal_sub_le_tvDist (μ := P.restrict A_pos) (ν := Q.restrict A_pos)
        MeasurableSet.univ
  have h_neg_set : A_posᶜ ∩ A_neg = A_neg :=
    inter_eq_self_of_subset_right hdisj.subset_compl_left
  have h_neg : |P.real A_neg - Q.real A_neg| ≤
      tvDist ((P.restrict A_posᶜ).restrict A_neg) ((Q.restrict A_posᶜ).restrict A_neg) := by
    have hlhs (μ : Measure Ω) : ((μ.restrict A_posᶜ).restrict A_neg).real univ = μ.real A_neg := by
      rw [Measure.restrict_restrict hA_neg, inter_comm, h_neg_set, measureReal_restrict_apply_univ]
    simpa only [hlhs] using
      abs_measureReal_sub_le_tvDist (μ := (P.restrict A_posᶜ).restrict A_neg)
        (ν := (Q.restrict A_posᶜ).restrict A_neg) MeasurableSet.univ
  have h_compl_set : A_negᶜ ∩ A_posᶜ = (A_pos ∪ A_neg)ᶜ := by
    rw [compl_union, inter_comm]
  have h_rem : |P.real (A_pos ∪ A_neg)ᶜ - Q.real (A_pos ∪ A_neg)ᶜ| ≤
      tvDist ((P.restrict A_posᶜ).restrict A_negᶜ) ((Q.restrict A_posᶜ).restrict A_negᶜ) := by
    have hlhs (μ : Measure Ω) :
        ((μ.restrict A_posᶜ).restrict A_negᶜ).real univ = μ.real (A_pos ∪ A_neg)ᶜ := by
      rw [Measure.restrict_restrict hA_neg.compl, h_compl_set, measureReal_restrict_apply_univ]
    simpa only [hlhs] using
      abs_measureReal_sub_le_tvDist (μ := (P.restrict A_posᶜ).restrict A_negᶜ)
        (ν := (Q.restrict A_posᶜ).restrict A_negᶜ) MeasurableSet.univ
  linarith

/-- Total-variation bound `|entropyBinDeviation P Q A_pos A_neg| ≤ tvDist P Q / m_s` under
nondegenerate entropy bins. -/
theorem abs_entropyBinDeviation_le_tvDist_div (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : NondegenerateEntropyBins P Q A_pos A_neg m_s) :
    |entropyBinDeviation P Q A_pos A_neg| ≤ tvDist P Q / m_s := by
  refine (abs_entropyBinDeviation_le_div_sum_abs_sub hbins).trans ?_
  exact div_le_div_of_nonneg_right (add_abs_measureReal_sub_le_tvDist P Q hbins.1 hbins.2.1)
    hbins.2.2.1.le

/-- Unconditional `ℝ≥0∞` Pinsker bound `ENNReal.ofReal (tvDist P Q ^ 2) ≤ 2 * klDiv P Q`. -/
theorem ofReal_tvDist_sq_le_two_mul_klDiv (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ENNReal.ofReal (tvDist P Q ^ 2) ≤ 2 * klDiv P Q := by
  rw [ENNReal.ofReal_pow tvDist_nonneg, ofReal_tvDist]
  exact TauCeti.etvDist_sq_le_two_mul_klDiv

/-- Real Pinsker bound `tvDist P Q ≤ √(2 * (klDiv P Q).toReal)` when `klDiv P Q ≠ ∞`. -/
theorem tvDist_le_sqrt_two_mul_toReal_klDiv (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    tvDist P Q ≤ Real.sqrt (2 * (klDiv P Q).toReal) := by
  have h2kl : 2 * klDiv P Q ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hkl
  have hsq : tvDist P Q ^ 2 ≤ 2 * (klDiv P Q).toReal := by
    have h := (ENNReal.ofReal_le_iff_le_toReal h2kl).mp (ofReal_tvDist_sq_le_two_mul_klDiv P Q)
    simpa [ENNReal.toReal_mul] using h
  exact (Real.le_sqrt tvDist_nonneg (by positivity)).mpr hsq

/-- Normalized `[0, 1]` total-variation Pinsker bound
`tvDist P Q / 2 ≤ √((1 / 2) * (klDiv P Q).toReal)` when `klDiv P Q ≠ ∞`. -/
theorem half_tvDist_le_sqrt_half_toReal_klDiv (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    tvDist P Q / 2 ≤ Real.sqrt ((1 / 2) * (klDiv P Q).toReal) := by
  have h := tvDist_le_sqrt_two_mul_toReal_klDiv P Q hkl
  have hdiv : tvDist P Q / 2 ≤ Real.sqrt (2 * (klDiv P Q).toReal) / 2 :=
    div_le_div_of_nonneg_right h (by norm_num)
  refine hdiv.trans (le_of_eq ?_)
  have hsq_eq : (Real.sqrt (2 * (klDiv P Q).toReal) / 2) ^ 2 =
      (1 / 2) * (klDiv P Q).toReal := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by norm_num)), hsq_eq]

/-- **Coarse-grained path-deviation bound (`ℝ≥0∞` squared form).** Under
`NondegenerateEntropyBins P Q A_pos A_neg m_s`, the unconditional bound
`ENNReal.ofReal (entropyBinDeviation P Q A_pos A_neg ^ 2) ≤`
`ENNReal.ofReal (2 / m_s ^ 2) * klDiv P Q` holds without assuming `klDiv P Q ≠ ∞`. -/
theorem ofReal_sq_entropyBinDeviation_le_klDiv (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : NondegenerateEntropyBins P Q A_pos A_neg m_s) :
    ENNReal.ofReal (entropyBinDeviation P Q A_pos A_neg ^ 2) ≤
      ENNReal.ofReal (2 / m_s ^ 2) * klDiv P Q := by
  have hm := hbins.2.2.1
  have htv := abs_entropyBinDeviation_le_tvDist_div P Q hbins
  have hsq : entropyBinDeviation P Q A_pos A_neg ^ 2 ≤ (1 / m_s ^ 2) * tvDist P Q ^ 2 := by
    have habs_sq : |entropyBinDeviation P Q A_pos A_neg| ^ 2 ≤ (tvDist P Q / m_s) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) htv 2
    rw [sq_abs, div_pow] at habs_sq
    rwa [one_div_mul_eq_div]
  calc
    ENNReal.ofReal (entropyBinDeviation P Q A_pos A_neg ^ 2)
      ≤ ENNReal.ofReal ((1 / m_s ^ 2) * tvDist P Q ^ 2) := ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (1 / m_s ^ 2) * ENNReal.ofReal (tvDist P Q ^ 2) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (1 / m_s ^ 2) * (2 * klDiv P Q) :=
      mul_le_mul_right (ofReal_tvDist_sq_le_two_mul_klDiv P Q) _
    _ = (ENNReal.ofReal (1 / m_s ^ 2) * ENNReal.ofReal 2) * klDiv P Q := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, mul_assoc]
    _ = ENNReal.ofReal (2 / m_s ^ 2) * klDiv P Q := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      ring_nf

/-- **Coarse-grained path-deviation bound (`ℝ≥0∞` root form).** Under
`NondegenerateEntropyBins P Q A_pos A_neg m_s`, the unconditional bound
`ENNReal.ofReal |entropyBinDeviation P Q A_pos A_neg| ≤`
`ENNReal.ofReal (√2 / m_s) * (klDiv P Q) ^ (1 / 2)` holds without assuming `klDiv P Q ≠ ∞`. -/
theorem ofReal_abs_entropyBinDeviation_le (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : NondegenerateEntropyBins P Q A_pos A_neg m_s) :
    ENNReal.ofReal |entropyBinDeviation P Q A_pos A_neg| ≤
      ENNReal.ofReal (Real.sqrt 2 / m_s) * (klDiv P Q) ^ (1 / 2 : ℝ) := by
  by_cases hkl : klDiv P Q = ∞
  · rw [hkl, ENNReal.top_rpow_of_pos (by norm_num)]
    have hpos : 0 < ENNReal.ofReal (Real.sqrt 2 / m_s) :=
      ENNReal.ofReal_pos.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num)) hbins.2.2.1)
    rw [ENNReal.mul_top hpos.ne']
    exact le_top
  · have hm := hbins.2.2.1
    have htv := abs_entropyBinDeviation_le_tvDist_div P Q hbins
    have hpin := tvDist_le_sqrt_two_mul_toReal_klDiv P Q hkl
    have hreal : |entropyBinDeviation P Q A_pos A_neg| ≤
        (Real.sqrt 2 / m_s) * Real.sqrt (klDiv P Q).toReal := by
      calc
        |entropyBinDeviation P Q A_pos A_neg| ≤ tvDist P Q / m_s := htv
        _ ≤ Real.sqrt (2 * (klDiv P Q).toReal) / m_s :=
          div_le_div_of_nonneg_right hpin hm.le
        _ = (Real.sqrt 2 / m_s) * Real.sqrt (klDiv P Q).toReal := by
          rw [Real.sqrt_mul (by norm_num), mul_div_right_comm]
    calc
      ENNReal.ofReal |entropyBinDeviation P Q A_pos A_neg|
        ≤ ENNReal.ofReal ((Real.sqrt 2 / m_s) * Real.sqrt (klDiv P Q).toReal) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (Real.sqrt 2 / m_s) * ENNReal.ofReal (Real.sqrt (klDiv P Q).toReal) :=
        ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (Real.sqrt 2 / m_s) * (klDiv P Q) ^ (1 / 2 : ℝ) := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hkl]

/-- **Coarse-grained path-deviation bound (`ℝ` form).** Under
`NondegenerateEntropyBins P Q A_pos A_neg m_s` and `klDiv P Q ≠ ∞`,
`|entropyBinDeviation P Q A_pos A_neg| ≤ (√2 / m_s) * √(klDiv P Q).toReal`. -/
theorem abs_entropyBinDeviation_le (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : NondegenerateEntropyBins P Q A_pos A_neg m_s) (hkl : klDiv P Q ≠ ∞) :
    |entropyBinDeviation P Q A_pos A_neg| ≤
      (Real.sqrt 2 / m_s) * Real.sqrt (klDiv P Q).toReal := by
  have hm := hbins.2.2.1
  calc
    |entropyBinDeviation P Q A_pos A_neg| ≤ tvDist P Q / m_s :=
      abs_entropyBinDeviation_le_tvDist_div P Q hbins
    _ ≤ Real.sqrt (2 * (klDiv P Q).toReal) / m_s :=
      div_le_div_of_nonneg_right (tvDist_le_sqrt_two_mul_toReal_klDiv P Q hkl) hm.le
    _ = (Real.sqrt 2 / m_s) * Real.sqrt (klDiv P Q).toReal := by
      rw [Real.sqrt_mul (by norm_num), mul_div_right_comm]

/-- Controlled-versus-passive specialization bounding `|infoCorrection s P_B A_pos A_neg|` when
the passive fluctuation relation `log(P₀(A_pos) / P₀(A_neg)) = s` holds. -/
theorem abs_infoCorrection_le_of_passive {s : ℝ} (P_B P₀ : Measure Ω) [IsProbabilityMeasure P_B]
    [IsProbabilityMeasure P₀] {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hpass : Real.log (P₀.real A_pos / P₀.real A_neg) = s)
    (hbins : NondegenerateEntropyBins P_B P₀ A_pos A_neg m_s) (hkl : klDiv P_B P₀ ≠ ∞) :
    |infoCorrection s P_B A_pos A_neg| ≤
      (Real.sqrt 2 / m_s) * Real.sqrt (klDiv P_B P₀).toReal := by
  have heq := entropyBinDeviation_eq_neg_infoCorrection_of_passive P_B hpass
  have habs : |infoCorrection s P_B A_pos A_neg| = |entropyBinDeviation P_B P₀ A_pos A_neg| := by
    rw [heq, abs_neg]
  rw [habs]
  exact abs_entropyBinDeviation_le P_B P₀ hbins hkl

end PathDeviationBound

/-! ### Model-to-control stability and recursive signature convergence -/

section RecursiveSignatureConvergence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Model-to-control stability: there exist a constant `C > 0` and a modulus `ρ` converging to `0`
on `[0, ∞)` at `0` such that `klDiv (P_k k) P_star ≤ ENNReal.ofReal (C * ρ (ε k))` for every
recursive modeling depth `k`. -/
@[nolint defsWithUnderscore]
def ModelToControlStability (P_k : ℕ → Measure Ω) (P_star : Measure Ω) (C : ℝ) (ρ : ℝ → ℝ)
    (ε : ℕ → ℝ) : Prop :=
  0 < C ∧
    Tendsto ρ (nhdsWithin 0 (Ici 0)) (nhds 0) ∧
    ∀ k, klDiv (P_k k) P_star ≤ ENNReal.ofReal (C * ρ (ε k))

@[simp]
theorem modelToControlStability_iff (P_k : ℕ → Measure Ω) (P_star : Measure Ω) (C : ℝ)
    (ρ : ℝ → ℝ) (ε : ℕ → ℝ) :
    ModelToControlStability P_k P_star C ρ ε ↔
      0 < C ∧
        Tendsto ρ (nhdsWithin 0 (Ici 0)) (nhds 0) ∧
        ∀ k, klDiv (P_k k) P_star ≤ ENNReal.ofReal (C * ρ (ε k)) := by
  rfl

/-- **Quantitative recursive signature convergence bound (single-step form).** If `P` and `P_star`
satisfy `NondegenerateEntropyBins P P_star A_pos A_neg m_s`, `0 < C`, and
`klDiv P P_star ≤ ENNReal.ofReal (C * r)`, then for any reference measure `P₀`,
`|Δ_s(P, P₀) - Δ_s(P_star, P₀)| ≤ (√(2 * C) / m_s) * √r`. -/
theorem abs_entropyBinDeviation_sub_le (P P_star P₀ : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P_star] {A_pos A_neg : Set Ω} {m_s C r : ℝ}
    (hbins : NondegenerateEntropyBins P P_star A_pos A_neg m_s) (hC : 0 < C)
    (hkl_le : klDiv P P_star ≤ ENNReal.ofReal (C * r)) :
    |entropyBinDeviation P P₀ A_pos A_neg - entropyBinDeviation P_star P₀ A_pos A_neg| ≤
      (Real.sqrt (2 * C) / m_s) * Real.sqrt r := by
  rw [entropyBinDeviation_sub_entropyBinDeviation P P_star P₀ A_pos A_neg]
  rcases le_or_gt 0 r with hr | hr
  · have hm := hbins.2.2.1
    have hkl_fin : klDiv P P_star ≠ ∞ :=
      (hkl_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hto : (klDiv P P_star).toReal ≤ C * r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC.le hr)] at h
    calc
      |entropyBinDeviation P P_star A_pos A_neg| ≤
          (Real.sqrt 2 / m_s) * Real.sqrt (klDiv P P_star).toReal :=
        abs_entropyBinDeviation_le P P_star hbins hkl_fin
      _ ≤ (Real.sqrt 2 / m_s) * Real.sqrt (C * r) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hto) (by positivity)
      _ = (Real.sqrt (2 * C) / m_s) * Real.sqrt r := by
        rw [Real.sqrt_mul hC.le, Real.sqrt_mul (by norm_num)]
        ring
  · have hCr : C * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le hr.le
    have hkl_zero : klDiv P P_star = 0 :=
      nonpos_iff_eq_zero.mp (hkl_le.trans (ENNReal.ofReal_eq_zero.mpr hCr).le)
    have hPQ : P = P_star := klDiv_eq_zero_iff.mp hkl_zero
    rw [hPQ, entropyBinDeviation_self, abs_zero, Real.sqrt_eq_zero_of_nonpos hr.le, mul_zero]

/-- **Quantitative recursive signature convergence bound (`ModelToControlStability` form).** Under
`ModelToControlStability P_k P_star C ρ ε` and nondegenerate bins at depth `k`,
`|Δ_s(P_k k, P₀) - Δ_s(P_star, P₀)| ≤ (√(2 * C) / m_s) * √(ρ (ε k))`. -/
theorem abs_entropyBinDeviation_sub_le_of_modelToControlStability (P_k : ℕ → Measure Ω)
    (P_star P₀ : Measure Ω) {C : ℝ} {ρ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hst : ModelToControlStability P_k P_star C ρ ε) (k : ℕ)
    [IsProbabilityMeasure (P_k k)] [IsProbabilityMeasure P_star]
    {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : NondegenerateEntropyBins (P_k k) P_star A_pos A_neg m_s) :
    |entropyBinDeviation (P_k k) P₀ A_pos A_neg - entropyBinDeviation P_star P₀ A_pos A_neg| ≤
      (Real.sqrt (2 * C) / m_s) * Real.sqrt (ρ (ε k)) :=
  abs_entropyBinDeviation_sub_le (P_k k) P_star P₀ hbins hst.1 (hst.2.2 k)

/-- **Asymptotic convergence to the ideal controlled thermodynamic signature.** Under
`ModelToControlStability P_k P_star C ρ ε`, uniform bin nondegeneracy `m_s > 0`, and
`0 ≤ ε k → 0`, `entropyBinDeviation (P_k k) P₀ A_pos A_neg` converges to
`entropyBinDeviation P_star P₀ A_pos A_neg`. -/
theorem tendsto_entropyBinDeviation_of_modelToControlStability (P_k : ℕ → Measure Ω)
    (P_star P₀ : Measure Ω) [∀ k, IsProbabilityMeasure (P_k k)] [IsProbabilityMeasure P_star]
    {C : ℝ} {ρ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hst : ModelToControlStability P_k P_star C ρ ε)
    {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : ∀ k, NondegenerateEntropyBins (P_k k) P_star A_pos A_neg m_s)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ entropyBinDeviation (P_k k) P₀ A_pos A_neg) atTop
      (𝓝 (entropyBinDeviation P_star P₀ A_pos A_neg)) := by
  have hε_within : Tendsto ε atTop (nhdsWithin 0 (Ici 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε_nn⟩
  have hρ_lim : Tendsto (fun k ↦ ρ (ε k)) atTop (𝓝 0) :=
    hst.2.1.comp hε_within
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (ρ (ε k))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hρ_lim
  have hrhs_lim : Tendsto
      (fun k ↦ (Real.sqrt (2 * C) / m_s) * Real.sqrt (ρ (ε k))) atTop (𝓝 0) := by
    simpa using hsqrt_lim.const_mul (Real.sqrt (2 * C) / m_s)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs_lim
  simpa [Real.norm_eq_abs] using
    abs_entropyBinDeviation_sub_le_of_modelToControlStability P_k P_star P₀ hst k (hbins k)

/-- Corresponding asymptotic convergence of the event-level information correction
`infoCorrection s (P_k k) A_pos A_neg → infoCorrection s P_star A_pos A_neg`. -/
theorem tendsto_infoCorrection_of_modelToControlStability (s : ℝ) (P_k : ℕ → Measure Ω)
    (P_star : Measure Ω) [∀ k, IsProbabilityMeasure (P_k k)] [IsProbabilityMeasure P_star]
    {C : ℝ} {ρ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hst : ModelToControlStability P_k P_star C ρ ε)
    {A_pos A_neg : Set Ω} {m_s : ℝ}
    (hbins : ∀ k, NondegenerateEntropyBins (P_k k) P_star A_pos A_neg m_s)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ infoCorrection s (P_k k) A_pos A_neg) atTop
      (𝓝 (infoCorrection s P_star A_pos A_neg)) := by
  have hdev := tendsto_entropyBinDeviation_of_modelToControlStability P_k P_star P_star
    hst hbins hε_nn hε_lim
  rw [entropyBinDeviation_self] at hdev
  have hsub : ∀ k, infoCorrection s (P_k k) A_pos A_neg =
      infoCorrection s P_star A_pos A_neg - entropyBinDeviation (P_k k) P_star A_pos A_neg := by
    intro k
    rw [entropyBinDeviation_eq_infoCorrection_sub s (P_k k) P_star A_pos A_neg]
    ring
  simpa [hsub] using (tendsto_const_nhds (x := infoCorrection s P_star A_pos A_neg)).sub hdev

end RecursiveSignatureConvergence

/-! ### Joint continuous-space non-vacuity witness -/

section NonVacuity

private noncomputable def thermoPassive : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureThermoPassive :
    IsProbabilityMeasure thermoPassive := by
  refine ⟨?_⟩
  rw [thermoPassive, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private theorem thermoPassive_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    thermoPassive (Ioc a b) = ENNReal.ofReal (b - a) := by
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha hb
  rw [thermoPassive, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioc]

private noncomputable def idealWeight (x : ℝ) : ℝ≥0∞ :=
  if x ∈ Ioc (0 : ℝ) (1 / 4) then ENNReal.ofReal (3 / 2)
  else if x ∈ Ioc (1 / 4 : ℝ) (1 / 2) then ENNReal.ofReal (1 / 2)
  else 1

private theorem measurable_idealWeight : Measurable idealWeight := by
  unfold idealWeight
  exact Measurable.ite measurableSet_Ioc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

private noncomputable def thermoIdeal : Measure ℝ :=
  thermoPassive.withDensity idealWeight

private theorem thermoIdeal_Ioc_pos : thermoIdeal (Ioc 0 (1 / 4)) = ENNReal.ofReal (3 / 8) := by
  rw [thermoIdeal, withDensity_apply _ measurableSet_Ioc]
  have hcongr : EqOn idealWeight (fun _ ↦ ENNReal.ofReal (3 / 2)) (Ioc (0 : ℝ) (1 / 4)) := by
    intro x hx
    unfold idealWeight
    split_ifs with h1
    · rfl
    · exact False.elim (h1 hx)
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
    thermoPassive_Ioc (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem thermoIdeal_Ioc_neg :
    thermoIdeal (Ioc (1 / 4) (1 / 2)) = ENNReal.ofReal (1 / 8) := by
  rw [thermoIdeal, withDensity_apply _ measurableSet_Ioc]
  have hcongr : EqOn idealWeight (fun _ ↦ ENNReal.ofReal (1 / 2))
      (Ioc (1 / 4 : ℝ) (1 / 2)) := by
    intro x hx
    unfold idealWeight
    split_ifs with h1
    · rcases hx with ⟨hxl, _⟩; rcases h1 with ⟨_, h1r⟩; linarith
    · rfl
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
    thermoPassive_Ioc (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem thermoIdeal_Ioc_rem : thermoIdeal (Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 2) := by
  rw [thermoIdeal, withDensity_apply _ measurableSet_Ioc]
  have hcongr : EqOn idealWeight (fun _ ↦ (1 : ℝ≥0∞)) (Ioc (1 / 2 : ℝ) 1) := by
    intro x hx
    unfold idealWeight
    rcases hx with ⟨hxl, _⟩
    split_ifs with h1 h2
    · rcases h1 with ⟨_, h1r⟩; linarith
    · rcases h2 with ⟨_, h2r⟩; linarith
    · rfl
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one,
    thermoPassive_Ioc (by norm_num) (by norm_num)]
  norm_num

private theorem thermoIdeal_univ : thermoIdeal univ = 1 := by
  have hpart1 : Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hpart2 : Ioc (0 : ℝ) (1 / 2) = Ioc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hd1 : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hd2 : Disjoint (Ioc (0 : ℝ) (1 / 4)) (Ioc (1 / 4) (1 / 2)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hnull : thermoPassive (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [thermoPassive, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
      measure_empty]
  have hnull_ideal : thermoIdeal (Ioc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous thermoPassive idealWeight hnull
  have huniv : thermoIdeal univ = thermoIdeal (Ioc (0 : ℝ) 1) := by
    have hm := (measure_add_measure_compl (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
      (μ := thermoIdeal)).symm
    rw [hnull_ideal, add_zero] at hm
    exact hm
  rw [huniv, hpart1, measure_union hd1 measurableSet_Ioc,
    hpart2, measure_union hd2 measurableSet_Ioc,
    thermoIdeal_Ioc_pos, thermoIdeal_Ioc_neg, thermoIdeal_Ioc_rem,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private instance instIsProbabilityMeasureThermoIdeal :
    IsProbabilityMeasure thermoIdeal :=
  ⟨thermoIdeal_univ⟩

private noncomputable def witnessErr (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 4)

private theorem witnessErr_pos (k : ℕ) : 0 < witnessErr k := by
  rw [witnessErr]
  positivity

private theorem witnessErr_le_quarter (k : ℕ) : witnessErr k ≤ 1 / 4 := by
  rw [witnessErr]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

private noncomputable def depthWeight (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if x ∈ Ioc (0 : ℝ) (1 / 4) then ENNReal.ofReal (1 - witnessErr k / 3)
  else if x ∈ Ioc (1 / 4 : ℝ) (1 / 2) then ENNReal.ofReal (1 + witnessErr k)
  else 1

private theorem measurable_depthWeight (k : ℕ) : Measurable (depthWeight k) := by
  unfold depthWeight
  exact Measurable.ite measurableSet_Ioc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

private noncomputable def thermoDepth (k : ℕ) : Measure ℝ :=
  thermoIdeal.withDensity (depthWeight k)

private theorem thermoDepth_Ioc_pos (k : ℕ) :
    thermoDepth k (Ioc 0 (1 / 4)) = ENNReal.ofReal ((1 - witnessErr k / 3) * (3 / 8)) := by
  have h1 : 0 ≤ 1 - witnessErr k / 3 := by linarith [witnessErr_le_quarter k]
  rw [thermoDepth, withDensity_apply _ measurableSet_Ioc]
  have hcongr : EqOn (depthWeight k) (fun _ ↦ ENNReal.ofReal (1 - witnessErr k / 3))
      (Ioc (0 : ℝ) (1 / 4)) := by
    intro x hx
    unfold depthWeight
    split_ifs with h1'
    · rfl
    · exact False.elim (h1' hx)
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, thermoIdeal_Ioc_pos,
    ← ENNReal.ofReal_mul h1]

private theorem thermoDepth_Ioc_neg (k : ℕ) :
    thermoDepth k (Ioc (1 / 4) (1 / 2)) = ENNReal.ofReal ((1 + witnessErr k) * (1 / 8)) := by
  have h1 : 0 ≤ 1 + witnessErr k := by linarith [witnessErr_pos k]
  rw [thermoDepth, withDensity_apply _ measurableSet_Ioc]
  have hcongr : EqOn (depthWeight k) (fun _ ↦ ENNReal.ofReal (1 + witnessErr k))
      (Ioc (1 / 4 : ℝ) (1 / 2)) := by
    intro x hx
    unfold depthWeight
    split_ifs with h1'
    · rcases hx with ⟨hxl, _⟩; rcases h1' with ⟨_, h1r⟩; linarith
    · rfl
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, thermoIdeal_Ioc_neg,
    ← ENNReal.ofReal_mul h1]

private theorem thermoDepth_Ioc_rem (k : ℕ) :
    thermoDepth k (Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 2) := by
  rw [thermoDepth, withDensity_apply _ measurableSet_Ioc]
  have hcongr : EqOn (depthWeight k) (fun _ ↦ (1 : ℝ≥0∞)) (Ioc (1 / 2 : ℝ) 1) := by
    intro x hx
    unfold depthWeight
    rcases hx with ⟨hxl, _⟩
    split_ifs with h1' h2'
    · rcases h1' with ⟨_, h1r⟩; linarith
    · rcases h2' with ⟨_, h2r⟩; linarith
    · rfl
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one, thermoIdeal_Ioc_rem]

private theorem thermoDepth_univ (k : ℕ) : thermoDepth k univ = 1 := by
  have hpart1 : Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hpart2 : Ioc (0 : ℝ) (1 / 2) = Ioc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hd1 : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hd2 : Disjoint (Ioc (0 : ℝ) (1 / 4)) (Ioc (1 / 4) (1 / 2)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hnull_passive : thermoPassive (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [thermoPassive, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
      measure_empty]
  have hnull_ideal : thermoIdeal (Ioc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous thermoPassive idealWeight hnull_passive
  have hnull_depth : thermoDepth k (Ioc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous thermoIdeal (depthWeight k) hnull_ideal
  have huniv : thermoDepth k univ = thermoDepth k (Ioc (0 : ℝ) 1) := by
    have hm := (measure_add_measure_compl (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
      (μ := thermoDepth k)).symm
    rw [hnull_depth, add_zero] at hm
    exact hm
  have hnn1 : 0 ≤ (1 - witnessErr k / 3) * (3 / 8) := by
    nlinarith [witnessErr_le_quarter k]
  have hnn2 : 0 ≤ (1 + witnessErr k) * (1 / 8) := by
    nlinarith [witnessErr_pos k]
  rw [huniv, hpart1, measure_union hd1 measurableSet_Ioc,
    hpart2, measure_union hd2 measurableSet_Ioc,
    thermoDepth_Ioc_pos k, thermoDepth_Ioc_neg k, thermoDepth_Ioc_rem k,
    ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) (by norm_num)]
  have hsum : (1 - witnessErr k / 3) * (3 / 8) + (1 + witnessErr k) * (1 / 8) + 1 / 2 = 1 := by
    ring
  rw [hsum, ENNReal.ofReal_one]

private instance instIsProbabilityMeasureThermoDepth (k : ℕ) :
    IsProbabilityMeasure (thermoDepth k) :=
  ⟨thermoDepth_univ k⟩

private theorem klFun_le_sq_sub_one {x : ℝ} (hx : 0 < x) :
    klFun x ≤ (x - 1) ^ 2 := by
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have hmul : x * Real.log x ≤ x * (x - 1) := mul_le_mul_of_nonneg_left hlog hx.le
  rw [klFun_apply]
  nlinarith

/-- Continuous-space joint non-vacuity witness on `ℝ` inhabiting `NondegenerateEntropyBins`,
`ModelToControlStability`, strictly positive finite KL divergence, nonzero finite-depth and ideal
entropy-bin deviations, and signature convergence. -/
theorem exists_pathThermodynamics_witness :
    ∃ (P₀ P_star : Measure ℝ) (P_k : ℕ → Measure ℝ) (A_pos A_neg : Set ℝ)
      (m_s C : ℝ) (ρ : ℝ → ℝ) (ε : ℕ → ℝ),
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P_star ∧
      (∀ k, IsProbabilityMeasure (P_k k)) ∧
      Disjoint A_pos A_neg ∧
      Real.log (P₀.real A_pos / P₀.real A_neg) = 0 ∧
      NondegenerateEntropyBins P_star P₀ A_pos A_neg m_s ∧
      (∀ k, NondegenerateEntropyBins (P_k k) P_star A_pos A_neg m_s) ∧
      ModelToControlStability P_k P_star C ρ ε ∧
      (∀ k, 0 < ε k) ∧
      Tendsto ε atTop (𝓝 0) ∧
      0 < klDiv (P_k 0) P_star ∧
      klDiv (P_k 0) P_star < ∞ ∧
      entropyBinDeviation P_star P₀ A_pos A_neg ≠ 0 ∧
      entropyBinDeviation (P_k 0) P_star A_pos A_neg ≠ 0 ∧
      Tendsto (fun k ↦ entropyBinDeviation (P_k k) P₀ A_pos A_neg) atTop
        (𝓝 (entropyBinDeviation P_star P₀ A_pos A_neg)) := by
  refine ⟨thermoPassive, thermoIdeal, thermoDepth, Ioc 0 (1 / 4), Ioc (1 / 4) (1 / 2),
    1 / 8, 1, fun u ↦ u ^ 2, witnessErr,
    inferInstance, inferInstance, inferInstance, Ioc_disjoint_Ioc_of_le le_rfl, ?_⟩
  have hP0_pos : thermoPassive.real (Ioc 0 (1 / 4)) = 1 / 4 := by
    rw [measureReal_def, thermoPassive_Ioc (by norm_num) (by norm_num)]
    norm_num
  have hP0_neg : thermoPassive.real (Ioc (1 / 4) (1 / 2)) = 1 / 4 := by
    rw [measureReal_def, thermoPassive_Ioc (by norm_num) (by norm_num)]
    norm_num
  have hPs_pos : thermoIdeal.real (Ioc 0 (1 / 4)) = 3 / 8 := by
    rw [measureReal_def, thermoIdeal_Ioc_pos]
    norm_num
  have hPs_neg : thermoIdeal.real (Ioc (1 / 4) (1 / 2)) = 1 / 8 := by
    rw [measureReal_def, thermoIdeal_Ioc_neg]
    norm_num
  have hPk_pos : ∀ k, (thermoDepth k).real (Ioc 0 (1 / 4)) =
      (1 - witnessErr k / 3) * (3 / 8) := by
    intro k
    have hnn : 0 ≤ (1 - witnessErr k / 3) * (3 / 8) := by nlinarith [witnessErr_le_quarter k]
    rw [measureReal_def, thermoDepth_Ioc_pos k, ENNReal.toReal_ofReal hnn]
  have hPk_neg : ∀ k, (thermoDepth k).real (Ioc (1 / 4) (1 / 2)) =
      (1 + witnessErr k) * (1 / 8) := by
    intro k
    have hnn : 0 ≤ (1 + witnessErr k) * (1 / 8) := by nlinarith [witnessErr_pos k]
    rw [measureReal_def, thermoDepth_Ioc_neg k, ENNReal.toReal_ofReal hnn]
  have hpass_log :
      Real.log (thermoPassive.real (Ioc 0 (1 / 4)) /
        thermoPassive.real (Ioc (1 / 4) (1 / 2))) = 0 := by
    rw [hP0_pos, hP0_neg, div_self (by norm_num), Real.log_one]
  have hbins_ideal :
      NondegenerateEntropyBins thermoIdeal thermoPassive (Ioc 0 (1 / 4)) (Ioc (1 / 4) (1 / 2))
        (1 / 8) := by
    refine ⟨measurableSet_Ioc, measurableSet_Ioc, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
      linarith
  have hbins_k : ∀ k,
      NondegenerateEntropyBins (thermoDepth k) thermoIdeal (Ioc 0 (1 / 4)) (Ioc (1 / 4) (1 / 2))
        (1 / 8) := by
    intro k
    have hpos_k := hPk_pos k
    have hneg_k := hPk_neg k
    have herr_le := witnessErr_le_quarter k
    have herr_pos := witnessErr_pos k
    refine ⟨measurableSet_Ioc, measurableSet_Ioc, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith
  have hρ_lim : Tendsto (fun u : ℝ ↦ u ^ 2) (nhdsWithin 0 (Ici 0)) (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ ↦ u ^ 2) := continuous_pow 2
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hkl_bound : ∀ k, klDiv (thermoDepth k) thermoIdeal ≤
      ENNReal.ofReal (1 * witnessErr k ^ 2) := by
    intro k
    have hac : thermoDepth k ≪ thermoIdeal :=
      withDensity_absolutelyContinuous thermoIdeal (depthWeight k)
    have hrn : (thermoDepth k).rnDeriv thermoIdeal =ᵐ[thermoIdeal] depthWeight k :=
      thermoIdeal.rnDeriv_withDensity (measurable_depthWeight k)
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hae : ∀ᵐ ω ∂thermoIdeal,
        ENNReal.ofReal (klFun ((thermoDepth k).rnDeriv thermoIdeal ω).toReal) ≤
          ENNReal.ofReal (witnessErr k ^ 2) := by
      filter_upwards [hrn] with ω hω
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hω]
      unfold depthWeight
      have herr_le := witnessErr_le_quarter k
      have herr_pos := witnessErr_pos k
      split_ifs
      · have hpos : 0 < 1 - witnessErr k / 3 := by linarith
        rw [ENNReal.toReal_ofReal hpos.le]
        refine (klFun_le_sq_sub_one hpos).trans ?_
        nlinarith
      · have hpos : 0 < 1 + witnessErr k := by linarith
        rw [ENNReal.toReal_ofReal hpos.le]
        refine (klFun_le_sq_sub_one hpos).trans ?_
        nlinarith
      · rw [ENNReal.toReal_one, klFun_one]
        positivity
    calc
      ∫⁻ ω, ENNReal.ofReal (klFun ((thermoDepth k).rnDeriv thermoIdeal ω).toReal) ∂thermoIdeal
        ≤ ∫⁻ _, ENNReal.ofReal (witnessErr k ^ 2) ∂thermoIdeal := lintegral_mono_ae hae
      _ = ENNReal.ofReal (witnessErr k ^ 2) * thermoIdeal univ := lintegral_const _
      _ = ENNReal.ofReal (1 * witnessErr k ^ 2) := by
        rw [thermoIdeal_univ, mul_one, one_mul]
  have hst : ModelToControlStability thermoDepth thermoIdeal 1 (fun u ↦ u ^ 2) witnessErr :=
    ⟨by norm_num, hρ_lim, hkl_bound⟩
  have hε_lim : Tendsto witnessErr atTop (𝓝 0) := by
    unfold witnessErr
    have hshift : Tendsto (fun k : ℕ ↦ (k : ℝ) + 4) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hshift
  have hdev0_ne : entropyBinDeviation (thermoDepth 0) thermoIdeal
      (Ioc 0 (1 / 4)) (Ioc (1 / 4) (1 / 2)) ≠ 0 := by
    have h0_pos : (thermoDepth 0).real (Ioc 0 (1 / 4)) = 11 / 32 := by
      rw [hPk_pos 0, witnessErr]
      norm_num
    have h0_neg : (thermoDepth 0).real (Ioc (1 / 4) (1 / 2)) = 5 / 32 := by
      rw [hPk_neg 0, witnessErr]
      norm_num
    rw [entropyBinDeviation_def, h0_pos, h0_neg, hPs_pos, hPs_neg]
    intro heq
    have hlog_eq : Real.log ((11 / 32 : ℝ) / (5 / 32)) =
        Real.log ((3 / 8 : ℝ) / (1 / 8)) := sub_eq_zero.mp heq
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num))
      (Set.mem_Ioi.mpr (by norm_num)) hlog_eq
    norm_num at hinj
  have hdev_ideal_ne : entropyBinDeviation thermoIdeal thermoPassive
      (Ioc 0 (1 / 4)) (Ioc (1 / 4) (1 / 2)) ≠ 0 := by
    rw [entropyBinDeviation_def, hPs_pos, hPs_neg, hP0_pos, hP0_neg]
    intro heq
    have hlog_eq : Real.log ((3 / 8 : ℝ) / (1 / 8)) =
        Real.log ((1 / 4 : ℝ) / (1 / 4)) := sub_eq_zero.mp heq
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num))
      (Set.mem_Ioi.mpr (by norm_num)) hlog_eq
    norm_num at hinj
  have hkl0_pos : 0 < klDiv (thermoDepth 0) thermoIdeal := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hdev0_ne ?_
    have heq : thermoDepth 0 = thermoIdeal := klDiv_eq_zero_iff.mp h0
    rw [heq, entropyBinDeviation_self]
  have hkl0_lt : klDiv (thermoDepth 0) thermoIdeal < ∞ :=
    (hkl_bound 0).trans_lt ENNReal.ofReal_lt_top
  have hconv := tendsto_entropyBinDeviation_of_modelToControlStability
    thermoDepth thermoIdeal thermoPassive hst hbins_k (fun k ↦ (witnessErr_pos k).le) hε_lim
  exact ⟨hpass_log, hbins_ideal, hbins_k, hst, witnessErr_pos, hε_lim,
    hkl0_pos, hkl0_lt, hdev_ideal_ne, hdev0_ne, hconv⟩

end NonVacuity

end Papers.arxiv_2606_20231
