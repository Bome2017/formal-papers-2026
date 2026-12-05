module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Condrey, "Privacy-Preserving Proof of
   Human Authorship via Zero-Knowledge Process Attestation", arXiv:2603.00179 (v3),
   https://arxiv.org/abs/2603.00179. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Minimum Information Leakage Bound and Multi-Checkpoint Compounding

This module formalizes Section III.C (`\label{thm:leakage}`, Corollary 1, and Figure 2
`\label{fig:sequence}`) of `paper.tex` (`arXiv:2603.00179v3`):

1. **Information-theoretic minimum leakage bound** (Theorem 1):
   binary entropy in bits `binEntropyBits`, canonical mutual information in bits
   `InformationTheory.mutualInfoRVBase2`, the Fano and data-processing minimum leakage theorem
   `one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le`, the general $\beta$-completeness
   formulation `minimum_leakage_of_beta_complete_and_sound`, the perfect-completeness ($\beta = 1$)
   specialization `minimum_leakage_of_complete_and_sound`, positive sharpness witness
   `exists_complete_and_sound_witness`, numerical binary-entropy bounds
   `one_sub_binEntropyBits_001_bounds`, `one_sub_binEntropyBits_0029_bounds`, and
   `one_sub_binEntropyBits_0058_bounds`, and counterexamples illustrating the necessity of
   completeness and $\alpha \le \beta$ (`exists_alpha_gt_beta_zero_leakage_counterexample`,
   `exists_no_completeness_zero_leakage_counterexample`,
   `exists_alpha_gt_half_zero_leakage_counterexample`).
2. **Discrete decision leakage and multi-checkpoint false-acceptance bounds** (Corollary 1 and
   Figure 2 `\label{fig:sequence}`): the 1-bit per-decision bound
   `mutualInfoRVBase2_bool_decision_le_one`, the $n$-checkpoint total leakage bound
   `mutualInfoRVBase2_fin_bool_le` ($\le n$ bits across $n$ binary checkpoint decisions),
   independent checkpoint compounding `measureReal_iInter_eq_prod_of_iIndepSet` and
   `measureReal_iInter_le_pow_of_iIndepSet`, `false_accept_120_lt` ($\alpha^{120} < 10^{-148}$ at
   $\alpha = 0.058$), lag-1 autocorrelation effective checkpoint count `effectiveCheckpoints`, and
   `false_accept_neff_96_lt` ($\alpha^{96} < 10^{-118}$).

## Main declarations

* `Papers.arxiv_2603_00179.binEntropyBits`,
  `Papers.arxiv_2603_00179.mutualInfoRVBase2_comp_right_le`,
  `Papers.arxiv_2603_00179.one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le`,
  `Papers.arxiv_2603_00179.minimum_leakage_of_beta_complete_and_sound`,
  `Papers.arxiv_2603_00179.minimum_leakage_of_complete_and_sound`,
  `Papers.arxiv_2603_00179.exists_complete_and_sound_witness`,
  `Papers.arxiv_2603_00179.exists_alpha_gt_beta_zero_leakage_counterexample`,
  `Papers.arxiv_2603_00179.exists_no_completeness_zero_leakage_counterexample`,
  `Papers.arxiv_2603_00179.exists_alpha_gt_half_zero_leakage_counterexample`,
  `Papers.arxiv_2603_00179.one_sub_binEntropyBits_001_bounds`,
  `Papers.arxiv_2603_00179.one_sub_binEntropyBits_0029_bounds`,
  `Papers.arxiv_2603_00179.one_sub_binEntropyBits_0058_bounds`.
* `Papers.arxiv_2603_00179.mutualInfoRVBase2_bool_decision_le_one`,
  `Papers.arxiv_2603_00179.mutualInfoRVBase2_fin_bool_le`,
  `Papers.arxiv_2603_00179.measureReal_iInter_eq_prod_of_iIndepSet`,
  `Papers.arxiv_2603_00179.measureReal_iInter_le_pow_of_iIndepSet`,
  `Papers.arxiv_2603_00179.false_accept_120_lt`,
  `Papers.arxiv_2603_00179.effectiveCheckpoints`,
  `Papers.arxiv_2603_00179.effectiveCheckpoints_120_0111`,
  `Papers.arxiv_2603_00179.false_accept_neff_96_lt`.

## Source correspondence

* `\label{thm:leakage}` (Section III.C, lines 186–193):
  `binEntropyBits`, `InformationTheory.mutualInfoRVBase2`,
  `one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le`,
  `minimum_leakage_of_beta_complete_and_sound`, `minimum_leakage_of_complete_and_sound`,
  `exists_complete_and_sound_witness`, `exists_alpha_gt_beta_zero_leakage_counterexample`,
  `exists_no_completeness_zero_leakage_counterexample`,
  `exists_alpha_gt_half_zero_leakage_counterexample`, `one_sub_binEntropyBits_001_bounds`,
  `one_sub_binEntropyBits_0029_bounds`.
* Section III.C Corollary 1 (lines 195–197):
  `mutualInfoRVBase2_bool_decision_le_one`, `one_sub_binEntropyBits_0029_bounds`,
  `one_sub_binEntropyBits_0058_bounds`, `measureReal_iInter_eq_prod_of_iIndepSet`,
  `measureReal_iInter_le_pow_of_iIndepSet`, `false_accept_120_lt`, `effectiveCheckpoints`,
  `effectiveCheckpoints_120_0111`, `false_accept_neff_96_lt`.
* `\label{fig:sequence}` (Section III.C Figure 2, line 292): `mutualInfoRVBase2_fin_bool_le`.

## Formalization notes

In `arXiv:2603.00179v3`, Theorem 1 (`\label{thm:leakage}`, `paper.tex:186-193`) and Corollary 1
(`paper.tex:195-197`) incorporate explicit per-decision completeness $\beta = \Pr[\text{accept} \mid
H_0]$, prove $I(H; V) \ge 1 - h(\frac{(1 - \beta) + \alpha}{2})$, simplify to $1 - h(\alpha / 2)$
when $\beta = 1$, and evaluate at $\alpha = 0.058$ to $1 - h(0.029) \approx 0.81$ bits (ratio
$\sim 1.23\times$; verified in `one_sub_binEntropyBits_0029_bounds`). For general $\beta < 1$,
passing from $P_e \le \frac{(1 - \beta) + \alpha}{2}$ to $1 - h(\frac{(1 - \beta) + \alpha}{2}) \le
I(H; V)$ via monotonicity of $h$ on $[0, 1/2]$ still implicitly requires $P_e \le 1/2$, i.e.,
$\alpha \le \beta$ (witnessed by `exists_alpha_gt_beta_zero_leakage_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set PaperLib
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_00179

/-! ### Information-Theoretic Minimum Leakage Bound (Section III.C) -/

/-- Binary Shannon entropy in bits $h(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$, defined via the
canonical base-$2$ normalized entropy `Real.qaryEntropyBase 2 p`. -/
def binEntropyBits (p : ℝ) : ℝ := Real.qaryEntropyBase 2 p

/-- Definitional unfolding of `binEntropyBits`. -/
theorem binEntropyBits_def (p : ℝ) : binEntropyBits p = Real.qaryEntropyBase 2 p := by rfl

/-- `binEntropyBits p` equals natural-logarithm binary entropy `Real.binEntropy p` divided by
`Real.log 2`. -/
theorem binEntropyBits_eq_binEntropy_div_log_two (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rw [binEntropyBits_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat]

/-- Binary entropy in bits vanishes at `0`. -/
@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by simp [binEntropyBits_def]

/-- Binary entropy in bits vanishes at `1`. -/
@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_eq_binEntropy_div_log_two]

/-- Binary entropy in bits equals `1` at `1 / 2`. -/
theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  rw [binEntropyBits_def]
  exact Real.qaryEntropyBase_two_half

/-- Symmetry of binary entropy in bits under $p \mapsto 1 - p$. -/
theorem binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits_eq_binEntropy_div_log_two, binEntropyBits_eq_binEntropy_div_log_two,
    Real.binEntropy_one_sub]

/-- Binary entropy in bits is nonnegative on `[0, 1]`. -/
theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p := by
  rw [binEntropyBits_def]
  exact Real.qaryEntropyBase_nonneg 2 hp0 hp1

/-- Binary entropy in bits is at most `1` on `[0, 1]`. -/
theorem binEntropyBits_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropyBits p ≤ 1 := by
  rw [binEntropyBits_def]
  exact Real.qaryEntropyBase_le_one (by decide) hp0 hp1

/-- Binary entropy in bits is strictly less than `1` on `[0, 1]` away from `1 / 2`. -/
theorem binEntropyBits_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hne : p ≠ 1 / 2) :
    binEntropyBits p < 1 := by
  rw [binEntropyBits_def]
  have h := Real.qaryEntropyBase_lt_one (q := 2) (by decide) hp0 hp1
  norm_num at h
  exact h hne

/-- Binary entropy in bits is strictly increasing on `[0, 1 / 2]`. -/
theorem binEntropyBits_strictMonoOn : StrictMonoOn binEntropyBits (Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  rw [show (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at h
  intro x hx y hy hxy
  rw [binEntropyBits_def, binEntropyBits_def]
  exact h hx hy hxy

/-- **Data processing inequality for `InformationTheory.mutualInfoRVBase2`**: post-processing the
second random variable $V$ by a measurable map $g : \beta \to \gamma$ cannot increase mutual
information in bits. -/
theorem mutualInfoRVBase2_comp_right_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] {g : β → γ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hg : Measurable g) :
    InformationTheory.mutualInfoRVBase2 U (g ∘ V) P ≤
      InformationTheory.mutualInfoRVBase2 U V P := by
  rw [InformationTheory.mutualInfoRVBase2_def, InformationTheory.mutualInfoRVBase2_def]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (InformationTheory.mutualInfoRV_ne_top_of_fintype U V P)
      (InformationTheory.mutualInfoRV_comp_le (f := id) (g := g) hU hV measurable_id hg))
    (Real.log_nonneg (by norm_num))

/-- **Minimum information leakage bound from Fano's inequality and data processing**: under a
balanced binary hypothesis prior $\Pr[H = b] = 1/2$, if a verifier view map
$\mathsf{view} : \mathrm{Proof} \to \mathrm{View}$ and decision rule
$\mathsf{decide} : \mathrm{View} \to \mathrm{Bool}$ achieve hypothesis-testing error probability
$\Pr[\mathsf{decide}(\mathsf{view}(\pi)) \ne H] \le \alpha$ with $\alpha \le 1/2$, then both the
verifier's view and the proof carry at least $1 - h(\alpha)$ bits of mutual information about $H$:
$1 - h(\alpha) \le I(H; \mathsf{view}(\pi)) \le I(H; \pi)$. -/
theorem one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le {Ω Proof View : Type*}
    [MeasurableSpace Ω] [Finite Proof] [MeasurableSpace Proof] [MeasurableSingletonClass Proof]
    [Finite View] [MeasurableSpace View] [MeasurableSingletonClass View]
    {H : Ω → Bool} {π : Ω → Proof} {P : Measure Ω} [IsProbabilityMeasure P]
    {view : Proof → View} {decide : View → Bool} {α : ℝ}
    (hH : AEMeasurable H P) (hπ : AEMeasurable π P)
    (hview : Measurable view) (hdecide : Measurable decide)
    (hbal : ∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹)
    (herr : P.real {ω | decide (view (π ω)) ≠ H ω} ≤ α) (hα : α ≤ 1 / 2) :
    1 - binEntropyBits α ≤ InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ≤
        InformationTheory.mutualInfoRVBase2 H π P := by
  refine ⟨?_, mutualInfoRVBase2_comp_right_le hH hπ hview⟩
  set pe : ℝ := P.real {ω | decide ((view ∘ π) ω) ≠ H ω}
  have hpe_nn : 0 ≤ pe := measureReal_nonneg
  have hmono : binEntropyBits pe ≤ binEntropyBits α :=
    binEntropyBits_strictMonoOn.monotoneOn ⟨hpe_nn, herr.trans hα⟩ ⟨hpe_nn.trans herr, hα⟩ herr
  have hfano := InformationTheory.log_card_sub_toReal_mutualInfoRV_le_qaryEntropy
    (X := Bool) (β := View) (by decide) hH (hview.comp_aemeasurable hπ)
    (fun b ↦ by simpa [Fintype.card_bool] using hbal b) hdecide
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.qaryEntropy_two] at hfano
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (div_le_div_iff_of_pos_right hlog2).mpr hfano
  rw [sub_div, div_self hlog2.ne', ← InformationTheory.mutualInfoRVBase2_def,
    ← binEntropyBits_eq_binEntropy_div_log_two] at hdiv
  linarith

private lemma probReal_eq_half_of_balanced {Ω : Type*} [MeasurableSpace Ω] {H : Ω → Bool}
    {P : Measure Ω} (hH : AEMeasurable H P)
    (hbal : ∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹) (b : Bool) :
    P.real {ω | H ω = b} = 1 / 2 := by
  have hmap := Measure.map_apply_of_aemeasurable hH (measurableSet_singleton b)
  have hpre : H ⁻¹' ({b} : Set Bool) = {ω | H ω = b} := rfl
  rw [← hpre, Measure.real, ← hmap, hbal b, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma error_set_eq_union {Ω Proof View : Type*} {H : Ω → Bool} {π : Ω → Proof}
    {view : Proof → View} {decide : View → Bool} :
    {ω | decide (view (π ω)) ≠ H ω} =
      {ω | H ω = false ∧ decide (view (π ω)) = true} ∪
        {ω | H ω = true ∧ decide (view (π ω)) = false} := by
  ext ω; simp only [mem_ofPred_eq, mem_union]; cases H ω <;> cases decide (view (π ω)) <;> decide

/-- **Minimum leakage bound with explicit completeness $\beta$** (Theorem 1):
under balanced prior $\Pr[H_0] = \Pr[H_1] = 1/2$, per-decision completeness
$\Pr[H = \mathrm{false} \land \mathsf{decide}(\mathsf{view}(\pi)) = \mathrm{false}] =
\beta \Pr[H = \mathrm{false}]$, and soundness
$\Pr[H = \mathrm{true} \land \mathsf{decide}(\mathsf{view}(\pi)) = \mathrm{false}] \le
\alpha \Pr[H = \mathrm{true}]$:
1. The hypothesis-testing error probability satisfies $P_e \le \frac{(1 - \beta) + \alpha}{2}$.
2. Whenever $(1 - \beta) + \alpha \le 1$ (equivalently $\alpha \le \beta$),
   $1 - h(\frac{(1 - \beta) + \alpha}{2}) \le I(H; \mathsf{view}(\pi)) \le I(H; \pi)$. -/
theorem minimum_leakage_of_beta_complete_and_sound {Ω Proof View : Type*}
    [MeasurableSpace Ω] [Finite Proof] [MeasurableSpace Proof] [MeasurableSingletonClass Proof]
    [Finite View] [MeasurableSpace View] [MeasurableSingletonClass View]
    {H : Ω → Bool} {π : Ω → Proof} {P : Measure Ω} [IsProbabilityMeasure P]
    {view : Proof → View} {decide : View → Bool} {β α : ℝ}
    (hH : AEMeasurable H P) (hπ : AEMeasurable π P)
    (hview : Measurable view) (hdecide : Measurable decide)
    (hbal : ∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹)
    (hcomp : P.real {ω | H ω = false ∧ decide (view (π ω)) = false} =
      β * P.real {ω | H ω = false})
    (hsound : P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤
      α * P.real {ω | H ω = true}) :
    P.real {ω | decide (view (π ω)) ≠ H ω} ≤ ((1 - β) + α) / 2 ∧
      ((1 - β) + α ≤ 1 →
        1 - binEntropyBits (((1 - β) + α) / 2) ≤
            InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ∧
          InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ≤
            InformationTheory.mutualInfoRVBase2 H π P) := by
  have hdisj : Disjoint {ω | H ω = false ∧ decide (view (π ω)) = false}
      {ω | H ω = false ∧ decide (view (π ω)) = true} := by
    rw [Set.disjoint_left]; rintro ω ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; cases h2
  have hs_rej_pre : {ω | H ω = false ∧ decide (view (π ω)) = true} =
      (fun ω ↦ (H ω, decide (view (π ω)))) ⁻¹' {(false, true)} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
  have hs_rej_nm : NullMeasurableSet {ω | H ω = false ∧ decide (view (π ω)) = true} P := by
    rw [hs_rej_pre]
    exact (hH.prodMk ((hdecide.comp hview).comp_aemeasurable hπ)).nullMeasurableSet_preimage
      (measurableSet_singleton (false, true))
  have hunion_h0 : {ω | H ω = false ∧ decide (view (π ω)) = false} ∪
      {ω | H ω = false ∧ decide (view (π ω)) = true} = {ω | H ω = false} := by
    ext ω; simp only [mem_ofPred_eq, mem_union]; cases H ω <;> cases decide (view (π ω)) <;> decide
  have hsum_h0 := measureReal_union₀ hs_rej_nm hdisj.aedisjoint
  rw [hunion_h0] at hsum_h0
  have hh0 : P.real {ω | H ω = false} = 1 / 2 := probReal_eq_half_of_balanced hH hbal false
  have hh1 : P.real {ω | H ω = true} = 1 / 2 := probReal_eq_half_of_balanced hH hbal true
  have hcomp' : P.real {ω | H ω = false ∧ decide (view (π ω)) = false} = β * (1 / 2) :=
    hh0 ▸ hcomp
  have hfalse_rej :
      P.real {ω | H ω = false ∧ decide (view (π ω)) = true} = (1 - β) * (1 / 2) := by
    have h : P.real {ω | H ω = false ∧ decide (view (π ω)) = true} = 1 / 2 - β * (1 / 2) := by
      linarith
    rw [h]; ring
  have hsound' : P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤ α * (1 / 2) :=
    hh1 ▸ hsound
  have herr : P.real {ω | decide (view (π ω)) ≠ H ω} ≤ ((1 - β) + α) / 2 := by
    have hunion : P.real {ω | decide (view (π ω)) ≠ H ω} ≤
        P.real {ω | H ω = false ∧ decide (view (π ω)) = true} +
          P.real {ω | H ω = true ∧ decide (view (π ω)) = false} :=
      (error_set_eq_union (H := H) (π := π) (view := view) (decide := decide)) ▸
        measureReal_union_le _ _
    calc P.real {ω | decide (view (π ω)) ≠ H ω} ≤ (1 - β) * (1 / 2) + α * (1 / 2) := by linarith
      _ = ((1 - β) + α) / 2 := by ring
  exact ⟨herr, fun hαβ ↦
    one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le hH hπ hview hdecide hbal herr
      (by linarith)⟩

/-- **Complete-and-sound hypothesis-testing formulation of the minimum leakage bound**: let
$H = \mathrm{false}$ denote human evidence ($H_0$), $H = \mathrm{true}$ denote machine evidence
($H_1$), and $\mathsf{decide}(v) = \mathrm{false}$ denote verifier acceptance. Under a balanced
prior $\Pr[H_0] = \Pr[H_1] = 1/2$, perfect completeness on $H_0$
($\Pr[H = \mathrm{false} \land \mathsf{decide}(\mathsf{view}(\pi)) = \mathrm{true}] = 0$), and
soundness on $H_1$ with conditional false-acceptance rate at most $\alpha$
($\Pr[H = \mathrm{true} \land \mathsf{decide}(\mathsf{view}(\pi)) = \mathrm{false}] \le
\alpha \Pr[H = \mathrm{true}]$):
1. The total hypothesis-testing error probability is at most $\alpha / 2$.
2. For every $\alpha \le 1$, $1 - h(\alpha / 2) \le I(H; \mathsf{view}(\pi)) \le I(H; \pi)$.
3. For every $\alpha \le 1/2$, $1 - h(\alpha) \le I(H; \mathsf{view}(\pi)) \le I(H; \pi)$. -/
theorem minimum_leakage_of_complete_and_sound {Ω Proof View : Type*}
    [MeasurableSpace Ω] [Finite Proof] [MeasurableSpace Proof] [MeasurableSingletonClass Proof]
    [Finite View] [MeasurableSpace View] [MeasurableSingletonClass View]
    {H : Ω → Bool} {π : Ω → Proof} {P : Measure Ω} [IsProbabilityMeasure P]
    {view : Proof → View} {decide : View → Bool} {α : ℝ}
    (hH : AEMeasurable H P) (hπ : AEMeasurable π P)
    (hview : Measurable view) (hdecide : Measurable decide)
    (hbal : ∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹)
    (hcomp : P.real {ω | H ω = false ∧ decide (view (π ω)) = true} = 0)
    (hsound : P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤
      α * P.real {ω | H ω = true}) :
    P.real {ω | decide (view (π ω)) ≠ H ω} ≤ α / 2 ∧
      (α ≤ 1 →
        1 - binEntropyBits (α / 2) ≤ InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ∧
          InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ≤
            InformationTheory.mutualInfoRVBase2 H π P) ∧
      (α ≤ 1 / 2 →
        1 - binEntropyBits α ≤ InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ∧
          InformationTheory.mutualInfoRVBase2 H (view ∘ π) P ≤
            InformationTheory.mutualInfoRVBase2 H π P) := by
  have hsound' : P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤ α * (1 / 2) :=
    probReal_eq_half_of_balanced hH hbal true ▸ hsound
  have herr_half : P.real {ω | decide (view (π ω)) ≠ H ω} ≤ α / 2 := by
    have hunion : P.real {ω | decide (view (π ω)) ≠ H ω} ≤
        P.real {ω | H ω = false ∧ decide (view (π ω)) = true} +
          P.real {ω | H ω = true ∧ decide (view (π ω)) = false} :=
      (error_set_eq_union (H := H) (π := π) (view := view) (decide := decide)) ▸
        measureReal_union_le _ _
    linarith
  have hα_nn : 0 ≤ α := by linarith [measureReal_nonneg.trans herr_half]
  exact ⟨herr_half,
    fun hα1 ↦ one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le hH hπ hview hdecide hbal
      herr_half (by linarith),
    fun hα_half ↦ one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le hH hπ hview hdecide hbal
      (herr_half.trans (by linarith)) hα_half⟩

/-- **Counterexample when $\alpha \le \beta$ is omitted**: for any $0 \le \beta < \alpha \le 1$,
on `Ω = Bool × Bool` with balanced uniform $H = \mathrm{fst}$ and independent acceptance
probability $\beta$ on the second coordinate, completeness $\beta$ and soundness $\le \alpha$ hold
while $I(H; \mathsf{view}(\pi)) = 0 < 1 - h(\frac{(1 - \beta) + \alpha}{2})$. -/
theorem exists_alpha_gt_beta_zero_leakage_counterexample {β α : ℝ} (hβ0 : 0 ≤ β)
    (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ (P : Measure (Bool × Bool)) (H π : Bool × Bool → Bool) (view decide : Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable H ∧ Measurable π ∧ Measurable view ∧ Measurable decide ∧
      (∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹) ∧
      P.real {ω | H ω = false ∧ decide (view (π ω)) = false} = β * P.real {ω | H ω = false} ∧
      P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤ α * P.real {ω | H ω = true} ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P = 0 ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P <
        1 - binEntropyBits (((1 - β) + α) / 2) := by
  let q : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ match b with
      | false => ENNReal.ofReal β
      | true => ENNReal.ofReal (1 - β))
    (by
      rw [Fintype.sum_bool]
      dsimp only
      rw [← ENNReal.ofReal_add (by linarith) hβ0, show (1 - β) + β = 1 by ring,
        ENNReal.ofReal_one])
  let P : Measure (Bool × Bool) := (PMF.uniformFintype Bool).toMeasure.prod q.toMeasure
  have hbal : ∀ b : Bool, (P.map Prod.fst) {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    change P.fst {b} = (2 : ℝ≥0∞)⁻¹
    rw [Measure.fst_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  have hpair : ∀ a : Bool, P.real {(a, false)} = (1 / 2) * β := fun a ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      PMF.toMeasure_apply_singleton (PMF.uniformFintype Bool) a (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton q false (measurableSet_singleton false),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    dsimp only [q]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal hβ0]
  have hmi : InformationTheory.mutualInfoRVBase2 Prod.fst (id ∘ Prod.snd) P = 0 := by
    rw [InformationTheory.mutualInfoRVBase2_def, InformationTheory.mutualInfoRV_def,
      show (fun ω : Bool × Bool ↦ (Prod.fst ω, (id ∘ Prod.snd) ω)) = id from rfl,
      Measure.map_id, InformationTheory.mutualInfo_prod, ENNReal.toReal_zero, zero_div]
  have hs0 : {ω : Bool × Bool | Prod.fst ω = false ∧ id (id (Prod.snd ω)) = false} =
      {(false, false)} := by ext ⟨a, b⟩; simp
  have hs1 : {ω : Bool × Bool | Prod.fst ω = true ∧ id (id (Prod.snd ω)) = false} =
      {(true, false)} := by ext ⟨a, b⟩; simp
  refine ⟨P, Prod.fst, Prod.snd, id, id, inferInstance, measurable_fst, measurable_snd,
    measurable_id, measurable_id, hbal, ?_, ?_, hmi, ?_⟩
  · rw [hs0, hpair false, probReal_eq_half_of_balanced measurable_fst.aemeasurable hbal false]; ring
  · rw [hs1, hpair true, probReal_eq_half_of_balanced measurable_fst.aemeasurable hbal true]
    linarith
  · rw [hmi, sub_pos]; exact binEntropyBits_lt_one (by linarith) (by linarith) (by linarith)

/-- **Counterexample when completeness on $H_0$ is omitted**: on `Ω = Bool` with uniform prior $P$,
$H = \mathrm{id}$, constant proof $\pi(\omega) = \mathrm{false}$, $\mathsf{view} = \mathrm{id}$, and
always-rejecting verifier $\mathsf{decide}(v) = \mathrm{true}$, the balanced prior and soundness
bound $\Pr[\text{accept} \mid H_1] = 0 \le \alpha$ hold for every $\alpha \in [0, 1/2)$, yet
$I(H; \mathsf{view}(\pi)) = 0 < 1 - h(\alpha)$. -/
theorem exists_no_completeness_zero_leakage_counterexample {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 1 / 2) :
    ∃ (P : Measure Bool) (H π : Bool → Bool) (view decide : Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable H ∧ Measurable π ∧ Measurable view ∧ Measurable decide ∧
      (∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹) ∧
      P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤ α * P.real {ω | H ω = true} ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P = 0 ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P < 1 - binEntropyBits α := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  refine ⟨P, id, fun _ ↦ false, id, fun _ ↦ true, inferInstance, measurable_id,
    measurable_const, measurable_id, measurable_const, fun b ↦ ?_, ?_,
    InformationTheory.mutualInfoRVBase2_const_right false measurable_id.aemeasurable, ?_⟩
  · rw [Measure.map_id, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  · rw [show {ω : Bool | id ω = true ∧ (fun _ : Bool ↦ true) (id false) = false} = ∅ by ext; simp,
      measureReal_empty]
    exact mul_nonneg hα0 measureReal_nonneg
  · rw [Function.id_comp,
      InformationTheory.mutualInfoRVBase2_const_right false measurable_id.aemeasurable, sub_pos]
    exact binEntropyBits_lt_one hα0 (by linarith) hα.ne

/-- **Counterexample when $\alpha \le 1/2$ is omitted**: on `Ω = Bool` with uniform prior $P$,
$H = \mathrm{id}$, constant proof $\pi(\omega) = \mathrm{false}$, $\mathsf{view} = \mathrm{id}$, and
always-accepting verifier $\mathsf{decide}(v) = \mathrm{false}$, the balanced prior, completeness on
$H_0$, and soundness at $\alpha = 1 > 1/2$ hold, yet
$I(H; \mathsf{view}(\pi)) = 0 < 1 = 1 - h(1)$. -/
theorem exists_alpha_gt_half_zero_leakage_counterexample :
    ∃ (P : Measure Bool) (H π : Bool → Bool) (view decide : Bool → Bool) (α : ℝ),
      IsProbabilityMeasure P ∧ Measurable H ∧ Measurable π ∧ Measurable view ∧ Measurable decide ∧
      1 / 2 < α ∧ α ≤ 1 ∧
      (∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹) ∧
      P.real {ω | H ω = false ∧ decide (view (π ω)) = true} = 0 ∧
      P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤ α * P.real {ω | H ω = true} ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P = 0 ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P < 1 - binEntropyBits α := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  refine ⟨P, id, fun _ ↦ false, id, fun _ ↦ false, 1, inferInstance, measurable_id,
    measurable_const, measurable_id, measurable_const, by norm_num, le_rfl, fun b ↦ ?_, ?_, ?_,
    InformationTheory.mutualInfoRVBase2_const_right false measurable_id.aemeasurable, ?_⟩
  · rw [Measure.map_id, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  · rw [show {ω : Bool | id ω = false ∧ (fun _ : Bool ↦ false) (id false) = true} = ∅ by ext; simp,
      measureReal_empty]
  · rw [one_mul]; exact measureReal_mono fun ω hω ↦ hω.1
  · rw [Function.id_comp,
      InformationTheory.mutualInfoRVBase2_const_right false measurable_id.aemeasurable,
      binEntropyBits_one, sub_zero]
    exact zero_lt_one

/-! ### Discrete Decision Leakage and Session False-Acceptance Bounds (Section III.C) -/

/-- Any binary checkpoint decision $D : \Omega \to \mathrm{Bool}$ reveals at most `1` bit of mutual
information about the binary source hypothesis $H : \Omega \to \mathrm{Bool}$. -/
theorem mutualInfoRVBase2_bool_decision_le_one {Ω : Type*} [MeasurableSpace Ω]
    {H D : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hH : AEMeasurable H P) (hD : AEMeasurable D P) :
    InformationTheory.mutualInfoRVBase2 H D P ≤ 1 := by
  have _ : IsProbabilityMeasure (P.map D) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hD MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.mutualInfoRVBase2_def, InformationTheory.mutualInfoRV_comm hH hD,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hD hH, div_le_one hlog2]
  have hcond := InformationTheory.condEntropyRVReal_nonneg D H P
  have hsh : InformationTheory.shannonEntropyRVReal D P ≤ Real.log 2 := by
    simpa [InformationTheory.shannonEntropyRVReal_def, Fintype.card_bool] using
      InformationTheory.shannonEntropyReal_le_log_card (P.map D)
  linarith

/-- Across $n$ binary checkpoint decisions $D : \Omega \to (\mathrm{Fin}\,n \to \mathrm{Bool})$,
the total mutual information revealed about any finite measurable source $S : \Omega \to \gamma$ is
at most $n$ bits (matching Figure 2 `\label{fig:sequence}`: ``Verifier learns $\le n$ bits
total''). -/
theorem mutualInfoRVBase2_fin_bool_le {Ω γ : Type*} [MeasurableSpace Ω]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {n : ℕ} {S : Ω → γ} {D : Ω → Fin n → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hD : AEMeasurable D P) :
    InformationTheory.mutualInfoRVBase2 S D P ≤ n := by
  let _ : Fintype γ := Fintype.ofFinite γ
  have _ : IsProbabilityMeasure (P.map D) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hD MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InformationTheory.mutualInfoRVBase2_def, InformationTheory.mutualInfoRV_comm hS hD,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hD hS, div_le_iff₀ hlog2]
  have hcond := InformationTheory.condEntropyRVReal_nonneg D S P
  have hsh : InformationTheory.shannonEntropyRVReal D P ≤ (n : ℝ) * Real.log 2 := by
    have hcard := InformationTheory.shannonEntropyReal_le_log_card (P.map D)
    rw [← InformationTheory.shannonEntropyRVReal_def, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hcard
    exact hcard
  linarith

/-- **Positive non-vacuity and sharpness witness**: on `Ω = Bool` with uniform probability measure
$P$, identity hypothesis $H = \mathrm{id}$, identity proof $\pi = \mathrm{id}$, identity view
$\mathsf{view} = \mathrm{id}$, identity decision $\mathsf{decide} = \mathrm{id}$, and $\alpha = 0$,
all hypotheses of `minimum_leakage_of_complete_and_sound` hold and both the minimum leakage lower
bound and the 1-bit decision upper bound `mutualInfoRVBase2_bool_decision_le_one` are attained with
equality $I(H; \mathsf{view}(\pi)) = 1 = 1 - h(0)$. -/
theorem exists_complete_and_sound_witness :
    ∃ (P : Measure Bool) (H π : Bool → Bool) (view decide : Bool → Bool) (α : ℝ),
      IsProbabilityMeasure P ∧ Measurable H ∧ Measurable π ∧ Measurable view ∧ Measurable decide ∧
      α = 0 ∧
      (∀ b : Bool, (P.map H) {b} = (2 : ℝ≥0∞)⁻¹) ∧
      P.real {ω | H ω = false ∧ decide (view (π ω)) = true} = 0 ∧
      P.real {ω | H ω = true ∧ decide (view (π ω)) = false} ≤ α * P.real {ω | H ω = true} ∧
      InformationTheory.mutualInfoRVBase2 H (view ∘ π) P = 1 ∧
      1 - binEntropyBits α = 1 := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  have hbal : ∀ b : Bool, (P.map id) {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [Measure.map_id, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  have hcomp : P.real {ω : Bool | id ω = false ∧ id (id (id ω)) = true} = 0 := by
    rw [show {ω : Bool | id ω = false ∧ id (id (id ω)) = true} = ∅ by ext ω; cases ω <;> simp,
      measureReal_empty]
  have hsound : P.real {ω : Bool | id ω = true ∧ id (id (id ω)) = false} ≤
      0 * P.real {ω : Bool | id ω = true} := by
    rw [show {ω : Bool | id ω = true ∧ id (id (id ω)) = false} = ∅ by ext ω; cases ω <;> simp,
      measureReal_empty, zero_mul]
  have hlow : 1 ≤ InformationTheory.mutualInfoRVBase2 id (id ∘ id) P := by
    have h := (minimum_leakage_of_complete_and_sound measurable_id.aemeasurable
      measurable_id.aemeasurable measurable_id measurable_id hbal hcomp hsound).2.2 (by norm_num)
    simpa only [binEntropyBits_zero, sub_zero] using h.1
  have hhigh : InformationTheory.mutualInfoRVBase2 id (id ∘ id) P ≤ 1 :=
    mutualInfoRVBase2_bool_decision_le_one measurable_id.aemeasurable measurable_id.aemeasurable
  refine ⟨P, id, id, id, id, 0, inferInstance, measurable_id, measurable_id, measurable_id,
    measurable_id, rfl, hbal, hcomp, hsound, le_antisymm hhigh hlow, ?_⟩
  rw [binEntropyBits_zero, sub_zero]

/-! ### Numerical Binary-Entropy Bounds -/

private lemma lt_log_of_exp_bound5 {a y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : (∑ m ∈ Finset.range 5, a ^ m / (m.factorial : ℝ)) +
      a ^ 5 * ((5 : ℝ) + 1) / ((Nat.factorial 5 : ℝ) * 5) < y) :
    a < Real.log y := by
  have hexp : Real.exp a < y :=
    lt_of_le_of_lt (by simpa [Nat.cast_ofNat] using Real.exp_bound' ha0 ha1 (n := 5) (by decide)) h
  have hy : 0 < y := lt_trans (Real.exp_pos a) hexp
  rwa [Real.lt_log_iff_exp_lt hy]

private lemma log_lt_of_exp_sum5 {b y : ℝ} (hb0 : 0 ≤ b) (hy : 0 < y)
    (h : y < ∑ m ∈ Finset.range 5, b ^ m / (m.factorial : ℝ)) :
    Real.log y < b := by
  have hexp : y < Real.exp b := lt_of_lt_of_le h (Real.sum_le_exp_of_nonneg hb0 5)
  rwa [Real.log_lt_iff_lt_exp hy]

private lemma one_sub_binEntropyBits_lt_and_gt {p e : ℝ} (lo hi : ℝ)
    (hbin : Real.binEntropy p = e) (hlo : e < Real.log 2 - lo * Real.log 2)
    (hhi : Real.log 2 - hi * Real.log 2 < e) :
    lo < 1 - binEntropyBits p ∧ 1 - binEntropyBits p < hi := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits_eq_binEntropy_div_log_two, hbin]
  have h1 : e / Real.log 2 < 1 - lo := (div_lt_iff₀ hpos).mpr (by rw [sub_mul, one_mul]; exact hlo)
  have h2 : 1 - hi < e / Real.log 2 := (lt_div_iff₀ hpos).mpr (by rw [sub_mul, one_mul]; exact hhi)
  exact ⟨by linarith, by linarith⟩

private lemma log_125_116_bounds :
    (747 / 10000 : ℝ) < Real.log (125 / 116) ∧ Real.log (125 / 116) < (748 / 10000 : ℝ) :=
  ⟨lt_log_of_exp_bound5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    log_lt_of_exp_sum5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])⟩

/-- Numerical binary-entropy leakage bound at $\alpha = 0.01$:
$0.919 < 1 - h(0.01) < 0.920$ (matching $1 - h(0.01) \approx 0.92$ bits). -/
theorem one_sub_binEntropyBits_001_bounds :
    (919 / 1000 : ℝ) < 1 - binEntropyBits (1 / 100) ∧
      1 - binEntropyBits (1 / 100) < 920 / 1000 := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h54_lo : (2231 / 10000 : ℝ) < Real.log (5 / 4) :=
    lt_log_of_exp_bound5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h54_hi : Real.log (5 / 4) < (2232 / 10000 : ℝ) :=
    log_lt_of_exp_sum5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h10099_lo : (1004 / 100000 : ℝ) < Real.log (100 / 99) :=
    lt_log_of_exp_bound5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h10099_hi : Real.log (100 / 99) < (1006 / 100000 : ℝ) :=
    log_lt_of_exp_sum5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog100 : Real.log 100 = 6 * Real.log 2 + 2 * Real.log (5 / 4) := by
    have h100 : (100 : ℝ) = (2 : ℝ) ^ 6 * (5 / 4 : ℝ) ^ 2 := by norm_num
    rw [h100, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_p : Real.log (1 / 100 : ℝ) = -(6 * Real.log 2 + 2 * Real.log (5 / 4)) := by
    rw [one_div, Real.log_inv, hlog100]
  have hlog_q : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99) := by
    rw [← Real.log_inv]; norm_num
  have hbin : Real.binEntropy (1 / 100) =
      (1 / 100 : ℝ) * (6 * Real.log 2 + 2 * Real.log (5 / 4)) +
        (99 / 100 : ℝ) * Real.log (100 / 99) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only; rw [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num, hlog_p, hlog_q]; ring
  exact one_sub_binEntropyBits_lt_and_gt (919 / 1000) (920 / 1000) hbin (by linarith) (by linarith)

/-- Numerical binary-entropy leakage bound at $\alpha = 0.058$:
$0.680 < 1 - h(0.058) < 0.681$. -/
theorem one_sub_binEntropyBits_0058_bounds :
    (680 / 1000 : ℝ) < 1 - binEntropyBits (58 / 1000) ∧
      1 - binEntropyBits (58 / 1000) < 681 / 1000 := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  obtain ⟨h125_lo, h125_hi⟩ := log_125_116_bounds
  have h500_lo : (597 / 10000 : ℝ) < Real.log (500 / 471) :=
    lt_log_of_exp_bound5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h500_hi : Real.log (500 / 471) < (598 / 10000 : ℝ) :=
    log_lt_of_exp_sum5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog_p : Real.log (58 / 1000 : ℝ) = -(4 * Real.log 2 + Real.log (125 / 116)) := by
    have hinv : (58 / 1000 : ℝ) = ((2 : ℝ) ^ 4 * (125 / 116 : ℝ))⁻¹ := by norm_num
    rw [hinv, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hlog_q : Real.log (942 / 1000 : ℝ) = -Real.log (500 / 471) := by
    rw [← Real.log_inv]; norm_num
  have hbin : Real.binEntropy (58 / 1000) =
      (58 / 1000 : ℝ) * (4 * Real.log 2 + Real.log (125 / 116)) +
        (942 / 1000 : ℝ) * Real.log (500 / 471) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only; rw [show (1 : ℝ) - 58 / 1000 = 942 / 1000 by norm_num, hlog_p, hlog_q]; ring
  exact one_sub_binEntropyBits_lt_and_gt (680 / 1000) (681 / 1000) hbin (by linarith) (by linarith)

/-- Numerical binary-entropy leakage and inverse-ratio bounds at $p_e = \alpha / 2 = 0.029$
($\alpha = 0.058$, $\beta = 1$): $0.810 < 1 - h(0.029) < 0.811$ and
$1.23 < 1 / (1 - h(0.029)) < 1.24$ (matching $\approx 0.81$ bits and $\sim 1.23\times$). -/
theorem one_sub_binEntropyBits_0029_bounds :
    ((810 / 1000 : ℝ) < 1 - binEntropyBits (29 / 1000) ∧
      1 - binEntropyBits (29 / 1000) < 811 / 1000) ∧
    ((123 / 100 : ℝ) < 1 / (1 - binEntropyBits (29 / 1000)) ∧
      1 / (1 - binEntropyBits (29 / 1000)) < 124 / 100) := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  obtain ⟨h125_lo, h125_hi⟩ := log_125_116_bounds
  have h1000_lo : (294 / 10000 : ℝ) < Real.log (1000 / 971) :=
    lt_log_of_exp_bound5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h1000_hi : Real.log (1000 / 971) < (295 / 10000 : ℝ) :=
    log_lt_of_exp_sum5 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog_p : Real.log (29 / 1000 : ℝ) = -(5 * Real.log 2 + Real.log (125 / 116)) := by
    have hinv : (29 / 1000 : ℝ) = ((2 : ℝ) ^ 5 * (125 / 116 : ℝ))⁻¹ := by norm_num
    rw [hinv, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hlog_q : Real.log (971 / 1000 : ℝ) = -Real.log (1000 / 971) := by
    rw [← Real.log_inv]; norm_num
  have hbin : Real.binEntropy (29 / 1000) =
      (29 / 1000 : ℝ) * (5 * Real.log 2 + Real.log (125 / 116)) +
        (971 / 1000 : ℝ) * Real.log (1000 / 971) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only; rw [show (1 : ℝ) - 29 / 1000 = 971 / 1000 by norm_num, hlog_p, hlog_q]; ring
  obtain ⟨hlo, hhi⟩ :=
    one_sub_binEntropyBits_lt_and_gt (810 / 1000) (811 / 1000) hbin (by linarith) (by linarith)
  have hpos : 0 < 1 - binEntropyBits (29 / 1000) := by linarith
  exact ⟨⟨hlo, hhi⟩,
    ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩⟩

/-! ### Independent Checkpoint Compounding and Autocorrelation Adjustment -/

/-- For a mutually independent family of checkpoint false-acceptance events
`E : Fin n → Set Ω` under a probability measure `P`, the real probability of simultaneous false
acceptance across all $n$ checkpoints factors as the product of per-checkpoint probabilities. -/
theorem measureReal_iInter_eq_prod_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {E : Fin n → Set Ω}
    (hindep : ProbabilityTheory.iIndepSet E P) :
    P.real (⋂ i : Fin n, E i) = ∏ i : Fin n, P.real (E i) := by
  have hbi : (⋂ i : Fin n, E i) = ⋂ i ∈ (Finset.univ : Finset (Fin n)), E i := by simp
  rw [Measure.real, hbi, hindep.meas_biInter Finset.univ, ENNReal.toReal_prod]
  rfl

/-- Over $n$ mutually independent checkpoints, if each checkpoint false-acceptance event `E i` has
probability at most $\alpha$, then the session-level false-acceptance probability satisfies
$P(\bigcap_{i=1}^n E_i) \le \alpha^n$. -/
theorem measureReal_iInter_le_pow_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {E : Fin n → Set Ω} {α : ℝ}
    (hindep : ProbabilityTheory.iIndepSet E P) (hE : ∀ i : Fin n, P.real (E i) ≤ α) :
    P.real (⋂ i : Fin n, E i) ≤ α ^ n := by
  rw [measureReal_iInter_eq_prod_of_iIndepSet hindep]
  calc ∏ i : Fin n, P.real (E i) ≤ ∏ _i : Fin n, α :=
        Finset.prod_le_prod₀ (fun i _ ↦ measureReal_nonneg) (fun i _ ↦ hE i)
    _ = α ^ n := by simp

/-- At per-checkpoint false-acceptance rate $\alpha = 0.058$ and $n = 120$ checkpoints (1-hour
writing session), $0 < \alpha^{120} < 10^{-148}$. -/
theorem false_accept_120_lt :
    0 < (58 / 1000 : ℝ) ^ 120 ∧ (58 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-148 : ℤ) := by
  refine ⟨by positivity, ?_⟩
  have h6 : (58 / 1000 : ℝ) ^ 6 < 39 / 10 ^ 9 := by norm_num
  have h30 : (58 / 1000 : ℝ) ^ 30 < 91 / 10 ^ 39 := by
    calc (58 / 1000 : ℝ) ^ 30 = ((58 / 1000 : ℝ) ^ 6) ^ 5 := by ring
      _ < (39 / 10 ^ 9 : ℝ) ^ 5 := pow_lt_pow_left₀ h6 (by positivity) (by decide)
      _ < 91 / 10 ^ 39 := by norm_num
  calc (58 / 1000 : ℝ) ^ 120 = ((58 / 1000 : ℝ) ^ 30) ^ 4 := by ring
    _ < (91 / 10 ^ 39 : ℝ) ^ 4 := pow_lt_pow_left₀ h30 (by positivity) (by decide)
    _ < (10 : ℝ) ^ (-148 : ℤ) := by norm_num

/-- Effective checkpoint count $n_{\mathrm{eff}} = n(1 - r_1)/(1 + r_1)$ under lag-1 temporal
autocorrelation $r_1$. -/
def effectiveCheckpoints (n : ℕ) (r₁ : ℝ) : ℝ := (n : ℝ) * (1 - r₁) / (1 + r₁)

/-- Definitional unfolding of `effectiveCheckpoints`. -/
theorem effectiveCheckpoints_def (n : ℕ) (r₁ : ℝ) :
    effectiveCheckpoints n r₁ = (n : ℝ) * (1 - r₁) / (1 + r₁) := by rfl

/-- For $n = 120$ checkpoints and empirical lag-1 keystroke autocorrelation $r_1 = 0.111$, the
effective checkpoint count $n_{\mathrm{eff}} = 120(1 - 0.111)/(1 + 0.111) = 106680/1111 \approx
96.02$ lies in $(96, 97)$. -/
theorem effectiveCheckpoints_120_0111 :
    96 < effectiveCheckpoints 120 (111 / 1000) ∧
      effectiveCheckpoints 120 (111 / 1000) < 97 := by
  rw [effectiveCheckpoints_def]
  norm_num

/-- At per-checkpoint false-acceptance rate $\alpha = 0.058$ and autocorrelation-adjusted effective
checkpoint count $n_{\mathrm{eff}} = 96$, $0 < \alpha^{96} < 10^{-118}$. -/
theorem false_accept_neff_96_lt :
    0 < (58 / 1000 : ℝ) ^ 96 ∧ (58 / 1000 : ℝ) ^ 96 < (10 : ℝ) ^ (-118 : ℤ) := by
  refine ⟨by positivity, ?_⟩
  have h6 : (58 / 1000 : ℝ) ^ 6 < 39 / 10 ^ 9 := by norm_num
  have h24 : (58 / 1000 : ℝ) ^ 24 < 24 / 10 ^ 31 := by
    calc (58 / 1000 : ℝ) ^ 24 = ((58 / 1000 : ℝ) ^ 6) ^ 4 := by ring
      _ < (39 / 10 ^ 9 : ℝ) ^ 4 := pow_lt_pow_left₀ h6 (by positivity) (by decide)
      _ < 24 / 10 ^ 31 := by norm_num
  calc (58 / 1000 : ℝ) ^ 96 = ((58 / 1000 : ℝ) ^ 24) ^ 4 := by ring
    _ < (24 / 10 ^ 31 : ℝ) ^ 4 := pow_lt_pow_left₀ h24 (by positivity) (by decide)
    _ < (10 : ℝ) ^ (-118 : ℤ) := by norm_num

end Papers.arxiv_2603_00179

end
