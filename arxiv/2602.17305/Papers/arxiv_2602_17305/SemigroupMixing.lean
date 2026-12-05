module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Hyper-contractivity and
   entropy decay in discrete time", arXiv:2602.17305 (v1), https://arxiv.org/abs/2602.17305.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import Papers.arxiv_2602_17305.TransitionKernel

import PaperLib.Analysis.BooleanFunction.TwoPoint
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.MarkovChain.RelaxationTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2602_17305.EntropyContraction
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Continuous-Time Markov Semigroups, Log-Sobolev Comparison, and Mixing-Time Bounds

This module formalizes Section 2 (`draft.tex`, lines 83–121) of Justin Salez,
*"Hyper-contractivity and entropy decay in discrete time"* (`arXiv:2602.17305v1`) under
standard Lean axioms: scalar log-Sobolev and exponential rate comparisons; static single-instant
entropy contraction vs. dynamic Markov kernel semigroups
(`Papers.«arxiv-2602.17305».IsMarkovKernelSemigroup`); finite-state matrix-exponential semigroups
(`Papers.«arxiv-2602.17305».expKernel`), Dirichlet forms
(`Papers.«arxiv-2602.17305».generatorDirichletForm`), Diaconis–Saloff-Coste's LSI-to-MLSI
comparison, Gross's differentiation (`Papers.«arxiv-2602.17305».HasLogSobolev`), and Grönwall
relative-entropy decay (`Papers.«arxiv-2602.17305».HasModifiedLogSobolev`); and continuous-time
total-variation mixing-time bounds together with the two-point `Fin 2` Bonami–Beckner witness and
unclipped boundary counterexample.

All declarations live inside `namespace Papers.«arxiv-2602.17305»`.

## Main declarations

* **Scalar comparisons**: `Papers.«arxiv-2602.17305».two_mul_sqrt_mul_sub_le_mul_log_div`,
  `Papers.«arxiv-2602.17305».two_mul_exp_two_mul_le_one_add_exp_four_mul`,
  `Papers.«arxiv-2602.17305».two_mul_exp_two_mul_lt_one_add_exp_four_mul`,
  `Papers.«arxiv-2602.17305».two_mul_exp_mul_le_one_add_exp_four_mul`,
  `Papers.«arxiv-2602.17305».two_div_one_add_exp_four_mul_le_exp_neg_two_mul`,
  `Papers.«arxiv-2602.17305».two_div_one_add_exp_four_mul_lt_exp_neg_two_mul`.
* **Single-instant contraction & semigroups**:
  `Papers.«arxiv-2602.17305».hasEntropyContraction_two_div_one_add_exp`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_two_div_one_add_exp`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_exp_neg_two_mul`,
  `Papers.«arxiv-2602.17305».IsMarkovKernelSemigroup`,
  `Papers.«arxiv-2602.17305».isMarkovKernelSemigroup_const_id`,
  `IsMarkovKernelSemigroup.klDiv_bind_le_two_div_one_add_exp_and_exp_neg_two_mul`.
* **Finite-state CTMC semigroup, Dirichlet form & log-Sobolev chain**:
  `Papers.«arxiv-2602.17305».klDiv_toPMF_eq`,
  `Papers.«arxiv-2602.17305».klDiv_toPMF_le_ofReal_log_one_div_inf'`,
  `Papers.«arxiv-2602.17305».expKernel`,
  `Papers.«arxiv-2602.17305».isMarkovKernel_expKernel`,
  `Papers.«arxiv-2602.17305».isMarkovKernelSemigroup_expKernel`,
  `Papers.«arxiv-2602.17305».bind_toPMF_expKernel`,
  `Papers.«arxiv-2602.17305».invariant_expKernel`,
  `Papers.«arxiv-2602.17305».markovStepOp_expKernel`,
  `Papers.«arxiv-2602.17305».generatorDirichletForm`,
  `Papers.«arxiv-2602.17305».generatorDirichletForm_eq_sum_offDiag`,
  `Papers.«arxiv-2602.17305».generatorDirichletForm_self_eq_half_sum_sq`,
  `Papers.«arxiv-2602.17305».generatorDirichletForm_self_nonneg`,
  `Papers.«arxiv-2602.17305».two_mul_generatorDirichletForm_sqrt_le_log`,
  `Papers.«arxiv-2602.17305».HasLogSobolev`,
  `Papers.«arxiv-2602.17305».HasModifiedLogSobolev`,
  `Papers.«arxiv-2602.17305».hasLogSobolev_of_isHypercontractive_expKernel`,
  `Papers.«arxiv-2602.17305».HasLogSobolev.hasModifiedLogSobolev`,
  `Papers.«arxiv-2602.17305».hasDerivAt_sum_vecMul_exp_mul_log`,
  `Papers.«arxiv-2602.17305».HasModifiedLogSobolev.klDiv_bind_expKernel_le`,
  `Papers.«arxiv-2602.17305».HasLogSobolev.klDiv_bind_expKernel_le`.
* **Mixing-time bounds & `Fin 2` witness**:
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_max_zero_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_of_isHypercontractive_of_sq_le`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_of_isHypercontractive_of_le_half`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_of_isHypercontractive_of_inf'_le_exp_neg_one`,
  `Papers.«arxiv-2602.17305».isProbDist_uniform_fin_two`,
  `Papers.«arxiv-2602.17305».isHypercontractive_expKernel_flipGeneratorFinTwo`,
  `Papers.«arxiv-2602.17305».hasLogSobolev_flipGeneratorFinTwo`,
  `Papers.«arxiv-2602.17305».hasModifiedLogSobolev_flipGeneratorFinTwo`,
  `Papers.«arxiv-2602.17305».not_ctmcMixingTime_flipGeneratorFinTwo_le_unclipped`.

## Source correspondence

* Scalar comparisons (`draft.tex`, lines 97, 110–112):
  `Papers.«arxiv-2602.17305».two_mul_sqrt_mul_sub_le_mul_log_div`,
  `Papers.«arxiv-2602.17305».two_mul_exp_two_mul_le_one_add_exp_four_mul`,
  `Papers.«arxiv-2602.17305».two_mul_exp_two_mul_lt_one_add_exp_four_mul`,
  `Papers.«arxiv-2602.17305».two_mul_exp_mul_le_one_add_exp_four_mul`,
  `Papers.«arxiv-2602.17305».two_div_one_add_exp_four_mul_le_exp_neg_two_mul`,
  `Papers.«arxiv-2602.17305».two_div_one_add_exp_four_mul_lt_exp_neg_two_mul`.
* Static vs. dynamic semigroup contraction (`draft.tex`, lines 83–89, 105–112, 120–121,
  `\label{assume:beta}`, `\label{assume:alpha}`):
  `Papers.«arxiv-2602.17305».hasEntropyContraction_two_div_one_add_exp`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_two_div_one_add_exp`,
  `Papers.«arxiv-2602.17305».klDiv_bind_le_exp_neg_two_mul`,
  `Papers.«arxiv-2602.17305».IsMarkovKernelSemigroup`,
  `IsMarkovKernelSemigroup.klDiv_bind_le_two_div_one_add_exp_and_exp_neg_two_mul`.
* Dynamical reduction `\label{assume:beta}` $\implies$ `\label{LSI}` $\implies$ `\label{MLSI}`
  $\implies$ `\label{assume:alpha}` (`draft.tex`, lines 85–108):
  `Papers.«arxiv-2602.17305».expKernel`,
  `Papers.«arxiv-2602.17305».isMarkovKernelSemigroup_expKernel`,
  `Papers.«arxiv-2602.17305».generatorDirichletForm`,
  `Papers.«arxiv-2602.17305».two_mul_generatorDirichletForm_sqrt_le_log`,
  `Papers.«arxiv-2602.17305».HasLogSobolev`,
  `Papers.«arxiv-2602.17305».HasModifiedLogSobolev`,
  `Papers.«arxiv-2602.17305».hasLogSobolev_of_isHypercontractive_expKernel`,
  `Papers.«arxiv-2602.17305».HasLogSobolev.hasModifiedLogSobolev`,
  `Papers.«arxiv-2602.17305».HasModifiedLogSobolev.klDiv_bind_expKernel_le`,
  `Papers.«arxiv-2602.17305».HasLogSobolev.klDiv_bind_expKernel_le`.
* Finite-state mixing-time estimate (`draft.tex`, lines 112–119):
  `Papers.«arxiv-2602.17305».klDiv_toPMF_le_ofReal_log_one_div_inf'`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_max_zero_of_isHypercontractive`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_of_isHypercontractive_of_sq_le`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_of_isHypercontractive_of_le_half`,
  `Papers.«arxiv-2602.17305».ctmcMixingTime_le_of_isHypercontractive_of_inf'_le_exp_neg_one`,
  `Papers.«arxiv-2602.17305».isHypercontractive_expKernel_flipGeneratorFinTwo`,
  `Papers.«arxiv-2602.17305».not_ctmcMixingTime_flipGeneratorFinTwo_le_unclipped`.
-/
@[expose] public section

namespace Papers.arxiv_2602_17305

open Filter Finset Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Scalar log-Sobolev and exponential rate comparison inequalities -/

/-- **Asymmetric scalar logarithmic inequality:** $2\sqrt{b}(\sqrt{b} - \sqrt{a}) \le b \log(b/a)$
for $a, b > 0$. -/
theorem two_mul_sqrt_mul_sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt b * (Real.sqrt b - Real.sqrt a) ≤ b * Real.log (b / a) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr ha) hsb)
  have hlog_eq : Real.log (Real.sqrt a / Real.sqrt b) = -(Real.log (b / a) / 2) := by
    rw [← Real.sqrt_div ha.le b, Real.log_sqrt (div_nonneg ha.le hb.le),
      Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
  rw [hlog_eq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg zero_le_two hb.le)
  have hrhs : 2 * b * (Real.sqrt a / Real.sqrt b - 1) =
      2 * Real.sqrt b * (Real.sqrt a - Real.sqrt b) := by
    calc 2 * b * (Real.sqrt a / Real.sqrt b - 1)
        = 2 * (Real.sqrt b * Real.sqrt b) * (Real.sqrt a / Real.sqrt b - 1) := by
          rw [Real.mul_self_sqrt hb.le]
      _ = 2 * Real.sqrt b * (Real.sqrt b * (Real.sqrt a / Real.sqrt b) - Real.sqrt b) := by ring
      _ = 2 * Real.sqrt b * (Real.sqrt a - Real.sqrt b) := by rw [mul_div_cancel₀ _ hsb.ne']
  linarith

/-- **AM–GM exponential comparison:** $2 e^{2\beta t} \le 1 + e^{4\beta t}$ for all $\beta, t$. -/
theorem two_mul_exp_two_mul_le_one_add_exp_four_mul (β t : ℝ) :
    2 * Real.exp (2 * β * t) ≤ 1 + Real.exp (4 * β * t) := by
  have hexp : Real.exp (4 * β * t) = Real.exp (2 * β * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (1 - Real.exp (2 * β * t)), hexp]

/-- **Strict AM–GM exponential comparison:** $2 e^{2\beta t} < 1 + e^{4\beta t}$ for $\beta, t \ne
0$. -/
theorem two_mul_exp_two_mul_lt_one_add_exp_four_mul {β t : ℝ} (hβ : β ≠ 0) (ht : t ≠ 0) :
    2 * Real.exp (2 * β * t) < 1 + Real.exp (4 * β * t) := by
  have hexp : Real.exp (4 * β * t) = Real.exp (2 * β * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hne1 : Real.exp (2 * β * t) ≠ 1 := fun h1 ↦
    mul_ne_zero (mul_ne_zero two_ne_zero hβ) ht (by simpa using congrArg Real.log h1)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne1.symm), hexp]

/-- For $\beta \ge 0$ and $t \ge 0$, $2 e^{\beta t} \le 1 + e^{4\beta t}$. -/
theorem two_mul_exp_mul_le_one_add_exp_four_mul {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    2 * Real.exp (β * t) ≤ 1 + Real.exp (4 * β * t) :=
  by linarith [Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ ht] : β * t ≤ 2 * β * t),
    two_mul_exp_two_mul_le_one_add_exp_four_mul β t]

/-- **Static vs. dynamic contraction-rate bound:** $2 / (1 + e^{4\beta t}) \le e^{-2\beta t}$. -/
theorem two_div_one_add_exp_four_mul_le_exp_neg_two_mul (β t : ℝ) :
    2 / (1 + Real.exp (4 * β * t)) ≤ Real.exp (-2 * β * t) := by
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left (two_mul_exp_two_mul_le_one_add_exp_four_mul β t)
    (Real.exp_pos (-2 * β * t)).le
  have hc : Real.exp (-2 * β * t) * (2 * Real.exp (2 * β * t)) = 2 := by
    rw [mul_left_comm, ← Real.exp_add, show -2 * β * t + 2 * β * t = 0 by ring, Real.exp_zero,
      mul_one]
  linarith

/-- **Strict static vs. dynamic contraction-rate bound:** $2 / (1 + e^{4\beta t}) < e^{-2\beta t}$
for $\beta, t > 0$. -/
theorem two_div_one_add_exp_four_mul_lt_exp_neg_two_mul {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    2 / (1 + Real.exp (4 * β * t)) < Real.exp (-2 * β * t) := by
  rw [div_lt_iff₀ (by positivity)]
  have hmul := mul_lt_mul_of_pos_left
    (two_mul_exp_two_mul_lt_one_add_exp_four_mul hβ.ne' ht.ne') (Real.exp_pos (-2 * β * t))
  have hc : Real.exp (-2 * β * t) * (2 * Real.exp (2 * β * t)) = 2 := by
    rw [mul_left_comm, ← Real.exp_add, show -2 * β * t + 2 * β * t = 0 by ring, Real.exp_zero,
      mul_one]
  linarith

/-! ### 2. Single-instant static contraction and continuous-time Markov kernel semigroups -/

section StaticAndSemigroup
variable {X : Type*} [MeasurableSpace X]

/-- **Single-instant entropy contraction from $(2 \to 1 + e^{4\beta t})$-hyper-contractivity.** -/
theorem hasEntropyContraction_two_div_one_add_exp
    {P_t : Kernel X X} [IsMarkovKernel P_t] {π : Measure X} [IsProbabilityMeasure π]
    (hP : P_t.Invariant π) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (h_hc : IsHypercontractive P_t π 2 (1 + Real.exp (4 * β * t))) :
    HasEntropyContraction P_t π (2 / (1 + Real.exp (4 * β * t))) :=
  hasEntropyContraction_of_isHypercontractive hP one_le_two
    (by linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * β * t)]) h_hc

/-- **Single-instant Kullback–Leibler contraction bound**
$\mathrm{H}(\mu P_t \mid \pi) \le \frac{2}{1 + e^{4\beta t}}\,\mathrm{H}(\mu \mid \pi)$. -/
theorem klDiv_bind_le_two_div_one_add_exp
    {P_t : Kernel X X} [IsMarkovKernel P_t] {π : Measure X} [IsProbabilityMeasure π]
    (hP : P_t.Invariant π) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (h_hc : IsHypercontractive P_t π 2 (1 + Real.exp (4 * β * t)))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind P_t) π ≤
      ENNReal.ofReal (2 / (1 + Real.exp (4 * β * t))) * InformationTheory.klDiv μ π :=
  (hasEntropyContraction_iff P_t π _).mp (hasEntropyContraction_two_div_one_add_exp hP hβ ht h_hc) μ

/-- **Single-instant exponential entropy bound**
$\mathrm{H}(\mu P_t \mid \pi) \le e^{-2\beta t}\,\mathrm{H}(\mu \mid \pi)$. -/
theorem klDiv_bind_le_exp_neg_two_mul
    {P_t : Kernel X X} [IsMarkovKernel P_t] {π : Measure X} [IsProbabilityMeasure π]
    (hP : P_t.Invariant π) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (h_hc : IsHypercontractive P_t π 2 (1 + Real.exp (4 * β * t)))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind P_t) π ≤
      ENNReal.ofReal (Real.exp (-2 * β * t)) * InformationTheory.klDiv μ π := by
  refine (klDiv_bind_le_two_div_one_add_exp hP hβ ht h_hc μ).trans ?_
  gcongr; exact two_div_one_add_exp_four_mul_le_exp_neg_two_mul β t

/-- A family $P : \mathbb{R} \to \mathrm{Kernel}\,X\,X$ is a **continuous-time Markov kernel
semigroup** on $(X, \mathcal{A})$ if $P_0 = \mathrm{id}$, $P_t$ is a Markov kernel for all
$t \ge 0$, and $P_{s + t} = P_s \circ_k P_t$ for all $s, t \ge 0$. -/
def IsMarkovKernelSemigroup (P : ℝ → Kernel X X) : Prop :=
  P 0 = Kernel.id ∧ (∀ t, 0 ≤ t → IsMarkovKernel (P t)) ∧
    ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s ∘ₖ P t

theorem isMarkovKernelSemigroup_def (P : ℝ → Kernel X X) :
    IsMarkovKernelSemigroup P = (P 0 = Kernel.id ∧ (∀ t, 0 ≤ t → IsMarkovKernel (P t)) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s ∘ₖ P t) := rfl

@[simp, grind =] theorem isMarkovKernelSemigroup_iff (P : ℝ → Kernel X X) :
    IsMarkovKernelSemigroup P ↔ P 0 = Kernel.id ∧ (∀ t, 0 ≤ t → IsMarkovKernel (P t)) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s ∘ₖ P t := Iff.rfl

/-- Time-zero identity law $P_0 = \mathrm{id}$ for a Markov kernel semigroup. -/
theorem IsMarkovKernelSemigroup.zero {P : ℝ → Kernel X X} (hP : IsMarkovKernelSemigroup P) :
    P 0 = Kernel.id := hP.1

/-- Every kernel $P_t$ ($t \ge 0$) in a Markov kernel semigroup is a Markov kernel. -/
theorem IsMarkovKernelSemigroup.isMarkovKernel {P : ℝ → Kernel X X}
    (hP : IsMarkovKernelSemigroup P) {t : ℝ} (ht : 0 ≤ t) : IsMarkovKernel (P t) := hP.2.1 t ht

/-- Chapman–Kolmogorov composition law $P_{s + t} = P_s \circ_k P_t$ for $s, t \ge 0$. -/
theorem IsMarkovKernelSemigroup.add {P : ℝ → Kernel X X} (hP : IsMarkovKernelSemigroup P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : P (s + t) = P s ∘ₖ P t := hP.2.2 s t hs ht

/-- Measure pushforward semigroup law $\mu P_{s + t} = (\mu P_s) P_t$ for $s, t \ge 0$. -/
theorem IsMarkovKernelSemigroup.bind_add {P : ℝ → Kernel X X} (hP : IsMarkovKernelSemigroup P)
    (μ : Measure X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ.bind (P (s + t)) = (μ.bind (P s)).bind (P t) := by
  rw [add_comm s t, hP.add ht hs, Measure.comp_assoc]

/-- The constant identity family `fun _ ↦ Kernel.id` is a Markov kernel semigroup on $X$. -/
theorem isMarkovKernelSemigroup_const_id :
    IsMarkovKernelSemigroup (fun _ : ℝ ↦ (Kernel.id : Kernel X X)) :=
  ⟨rfl, fun _ _ ↦ inferInstance, fun _ _ _ _ ↦ (Kernel.id_comp Kernel.id).symm⟩

/-- **Semigroup hyper-contractivity implies sharp static and exponential entropy decay.** -/
theorem IsMarkovKernelSemigroup.klDiv_bind_le_two_div_one_add_exp_and_exp_neg_two_mul
    {P : ℝ → Kernel X X} (hP : IsMarkovKernelSemigroup P) {π : Measure X} [IsProbabilityMeasure π]
    (hinv : ∀ t, 0 ≤ t → (P t).Invariant π) {β : ℝ} (hβ : 0 ≤ β)
    (h_hc : ∀ t, 0 ≤ t → IsHypercontractive (P t) π 2 (1 + Real.exp (4 * β * t)))
    {t : ℝ} (ht : 0 ≤ t) (μ : Measure X) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind (P t)) π ≤
        ENNReal.ofReal (2 / (1 + Real.exp (4 * β * t))) * InformationTheory.klDiv μ π ∧
      InformationTheory.klDiv (μ.bind (P t)) π ≤
        ENNReal.ofReal (Real.exp (-2 * β * t)) * InformationTheory.klDiv μ π := by
  let _ : IsMarkovKernel (P t) := hP.isMarkovKernel ht
  exact ⟨klDiv_bind_le_two_div_one_add_exp (hinv t ht) hβ ht (h_hc t ht) μ,
    klDiv_bind_le_exp_neg_two_mul (hinv t ht) hβ ht (h_hc t ht) μ⟩
end StaticAndSemigroup

/-! ### 3. Finite-state relative entropy and worst-case stationary mass bound -/
section FiniteKLBound
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
private lemma toPMF_toMeasure_real_singleton {p : S → ℝ} (hp : IsProbDist p) (x : S) :
    hp.toPMF.toMeasure.real {x} = p x := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

/-- Explicit finite-sum Kullback–Leibler formula for probability distributions `ν` and `π > 0`. -/
theorem klDiv_toPMF_eq {ν π : S → ℝ} (hν : IsProbDist ν) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : InformationTheory.klDiv hν.toPMF.toMeasure hπ.toPMF.toMeasure =
      ENNReal.ofReal (∑ x : S, ν x * Real.log (ν x / π x)) := by
  have hne : ∀ x : S, hπ.toPMF.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hπ.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  congr 1; simp_rw [toPMF_toMeasure_real_singleton hν, toPMF_toMeasure_real_singleton hπ,
    probReal_univ, add_sub_cancel_right]

/-- **Worst-case finite-state Kullback–Leibler upper bound**
$\mathrm{H}(\nu \mid \pi) \le \mathrm{ofReal}(\log(1 / \pi_\star))$. -/
theorem klDiv_toPMF_le_ofReal_log_one_div_inf' {ν π : S → ℝ} (hν : IsProbDist ν)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    InformationTheory.klDiv hν.toPMF.toMeasure hπ.toPMF.toMeasure ≤
      ENNReal.ofReal (Real.log (1 / Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π))
      := by
  rw [klDiv_toPMF_eq hν hπ hπ_pos]; have hne := Finset.univ_nonempty_iff.mpr hπ.nonempty
  set π_min : ℝ := Finset.univ.inf' hne π
  have hmin_pos : 0 < π_min := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hπ_pos x
  have hpt : ∀ x : S, ν x * Real.log (ν x / π x) ≤ ν x * Real.log (1 / π_min) := fun x ↦ by
    rcases (hν.nonneg x).eq_or_lt with hx0 | hx_pos
    · simp [← hx0]
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx_pos (hπ_pos x)) ?_) hx_pos.le
      exact (div_le_div_of_nonneg_right (hν.le_one x) (hπ_pos x).le).trans
        (one_div_le_one_div_of_le hmin_pos (Finset.inf'_le π (Finset.mem_univ x)))
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ x : S, ν x * Real.log (ν x / π x)
      ≤ ∑ x : S, ν x * Real.log (1 / π_min) := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = Real.log (1 / π_min) := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
end FiniteKLBound

/-! ### 4. Matrix-exponential Markov kernel semigroup, Dirichlet form, and log-Sobolev chain -/
section DiscreteHelpers
variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
private lemma sum_smul_dirac_apply (s : Finset S) (w : S → ℝ≥0∞) (A : Set S) :
    (∑ y ∈ s, w y • Measure.dirac y) A = ∑ y ∈ s, w y * A.indicator 1 y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, ih]
private lemma memLp_of_finite [Finite S] {μ : Measure S} [IsFiniteMeasure μ] (g : S → ℝ)
    (p : ℝ≥0∞) : MemLp g p μ := by
  let _ : Fintype S := Fintype.ofFinite S
  rcases isBoundedMeasurable_of_discrete g with ⟨hm, M, hM⟩
  exact MemLp.of_bound hm.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
end DiscreteHelpers

section ExpKernel
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **Continuous-time transition kernel** associated with `NormedSpace.exp (t • Q)` on $S$. -/
noncomputable def expKernel (Q : Matrix S S ℝ) (t : ℝ) : Kernel S S where
  toFun x := ∑ y : S, ENNReal.ofReal (NormedSpace.exp (t • Q) x y) • Measure.dirac y
  measurable' := Measurable.of_discrete

theorem expKernel_def (Q : Matrix S S ℝ) (t : ℝ) :
    ⇑(expKernel Q t) = fun x ↦
      ∑ y : S, ENNReal.ofReal (NormedSpace.exp (t • Q) x y) • Measure.dirac y := rfl

@[simp, grind =] theorem expKernel_apply (Q : Matrix S S ℝ) (t : ℝ) (x : S) :
    expKernel Q t x =
      ∑ y : S, ENNReal.ofReal (NormedSpace.exp (t • Q) x y) • Measure.dirac y := rfl

/-- Singleton transition mass `expKernel Q t x {y} = ENNReal.ofReal (exp (t • Q) x y)`. -/
theorem expKernel_apply_singleton (Q : Matrix S S ℝ) (t : ℝ) (x y : S) :
    expKernel Q t x {y} = ENNReal.ofReal (NormedSpace.exp (t • Q) x y) := by
  rw [expKernel_apply, sum_smul_dirac_apply]; simp [Set.indicator_singleton, Pi.single_apply]

/-- At $t = 0$, `expKernel Q 0` is `Kernel.id`. -/
@[simp] theorem expKernel_zero (Q : Matrix S S ℝ) : expKernel Q 0 = Kernel.id := by
  ext x : 1; refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [expKernel_apply_singleton, zero_smul, NormedSpace.exp_zero, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Matrix.one_apply_ne hxy]

/-- For a Markov generator $Q$ and $t \ge 0$, `expKernel Q t` is a Markov kernel. -/
theorem isMarkovKernel_expKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) : IsMarkovKernel (expKernel Q t) := by
  have hstoch := isStochasticMatrix_exp_smul hQ ht
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [expKernel_apply, sum_smul_dirac_apply]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hstoch.nonneg x y, hstoch.row_sum x,
    ENNReal.ofReal_one]

/-- For a Markov generator $Q$, `expKernel Q` forms a continuous-time Markov kernel semigroup. -/
theorem isMarkovKernelSemigroup_expKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsMarkovKernelSemigroup (expKernel Q) := by
  refine ⟨expKernel_zero Q, fun t ht ↦ isMarkovKernel_expKernel hQ ht, fun s t hs ht ↦ ?_⟩
  have hs_st := isStochasticMatrix_exp_smul hQ hs
  have ht_st := isStochasticMatrix_exp_smul hQ ht
  let _ : IsMarkovKernel (expKernel Q s) := isMarkovKernel_expKernel hQ hs
  let _ : IsMarkovKernel (expKernel Q t) := isMarkovKernel_expKernel hQ ht
  ext x : 1; refine Measure.ext_iff_singleton.mpr fun z ↦ ?_
  rw [expKernel_apply_singleton, Kernel.comp_apply' _ _ _ (measurableSet_singleton z),
    lintegral_fintype]; simp_rw [expKernel_apply_singleton]
  have hsum : (∑ y : S, ENNReal.ofReal (NormedSpace.exp (s • Q) y z) *
        ENNReal.ofReal (NormedSpace.exp (t • Q) x y)) =
      ENNReal.ofReal (∑ y : S, NormedSpace.exp (t • Q) x y * NormedSpace.exp (s • Q) y z) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (ht_st.nonneg x y) (hs_st.nonneg y z)]
    exact Finset.sum_congr rfl fun y _ ↦
      (mul_comm _ _).trans (ENNReal.ofReal_mul (ht_st.nonneg x y)).symm
  rw [hsum, ← Matrix.mul_apply, ← exp_add_smul Q t s, add_comm t s]

/-- Pushing `hν.toPMF.toMeasure` forward along `expKernel Q t` ($t \ge 0$) produces the measure of
`ν ᵥ* NormedSpace.exp (t • Q)`. -/
theorem bind_toPMF_expKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    {ν : S → ℝ} (hν : IsProbDist ν) : hν.toPMF.toMeasure.bind (expKernel Q t) =
      (isProbDist_vecMul_exp_smul hQ ht hν).toPMF.toMeasure := by
  have hstoch := isStochasticMatrix_exp_smul hQ ht
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (expKernel Q t).aemeasurable,
    lintegral_fintype, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    IsProbDist.toPMF_apply]
  simp_rw [expKernel_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hν.toPMF_apply]
  simp only [Matrix.vecMul, dotProduct]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hν.nonneg x) (hstoch.nonneg x y)]
  exact Finset.sum_congr rfl fun x _ ↦
    (mul_comm _ _).trans (ENNReal.ofReal_mul (hν.nonneg x)).symm

/-- If $\pi Q = 0$, `hπ.toPMF.toMeasure` is invariant under `expKernel Q t` for every $t \ge 0$. -/
theorem invariant_expKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : π ᵥ* Q = 0) :
    (expKernel Q t).Invariant hπ.toPMF.toMeasure := by
  change hπ.toPMF.toMeasure.bind (expKernel Q t) = hπ.toPMF.toMeasure
  rw [bind_toPMF_expKernel hQ ht hπ]
  congr 1; ext y; simp [vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat t]

/-- On observables $f : S \to \mathbb{R}$, `markovStepOp (expKernel Q t) f = exp (t • Q) *ᵥ f`. -/
theorem markovStepOp_expKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    (f : S → ℝ) : markovStepOp (expKernel Q t) f = NormedSpace.exp (t • Q) *ᵥ f := by
  let _ : IsMarkovKernel (expKernel Q t) := isMarkovKernel_expKernel hQ ht
  have hstoch := isStochasticMatrix_exp_smul hQ ht
  ext x; rw [markovStepOp_apply, integral_fintype Integrable.of_finite, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, Measure.real, expKernel_apply_singleton,
    ENNReal.toReal_ofReal (hstoch.nonneg x y)]
end ExpKernel

section DirichletAndLogSobolev
variable {S : Type*} [Fintype S]

/-- **Generator Dirichlet form** $\mathcal{E}_Q(u, v) := -\sum_{x \in S} \pi(x) u(x) (Q v)(x)$. -/
def generatorDirichletForm (Q : Matrix S S ℝ) (π u v : S → ℝ) : ℝ :=
  -∑ x : S, π x * u x * (Q *ᵥ v) x

theorem generatorDirichletForm_def (Q : Matrix S S ℝ) :
    generatorDirichletForm Q = fun π u v ↦ -∑ x : S, π x * u x * (Q *ᵥ v) x := rfl

@[simp, grind =] theorem generatorDirichletForm_apply (Q : Matrix S S ℝ) (π u v : S → ℝ) :
    generatorDirichletForm Q π u v = -∑ x : S, π x * u x * (Q *ᵥ v) x := rfl

/-- **Finite-state logarithmic Sobolev inequality** (`\label{LSI}`) with constant $\beta$. -/
def HasLogSobolev (Q : Matrix S S ℝ) (π : S → ℝ) (β : ℝ) : Prop :=
  ∀ f : S → ℝ, (∀ x, 0 < f x) → ∑ x, π x * f x = 1 →
    β * (∑ x, π x * f x * Real.log (f x)) ≤
      generatorDirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x))

theorem hasLogSobolev_def (Q : Matrix S S ℝ) (π : S → ℝ) (β : ℝ) :
    HasLogSobolev Q π β = (∀ f : S → ℝ, (∀ x, 0 < f x) → ∑ x, π x * f x = 1 →
      β * (∑ x, π x * f x * Real.log (f x)) ≤
        generatorDirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x))) := rfl

@[simp, grind =] theorem hasLogSobolev_iff (Q : Matrix S S ℝ) (π : S → ℝ) (β : ℝ) :
    HasLogSobolev Q π β ↔ ∀ f : S → ℝ, (∀ x, 0 < f x) → ∑ x, π x * f x = 1 →
      β * (∑ x, π x * f x * Real.log (f x)) ≤
        generatorDirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x)) := Iff.rfl

/-- **Finite-state modified logarithmic Sobolev inequality** (`\label{MLSI}`) with constant
$\alpha$. -/
def HasModifiedLogSobolev (Q : Matrix S S ℝ) (π : S → ℝ) (α : ℝ) : Prop :=
  ∀ f : S → ℝ, (∀ x, 0 < f x) → ∑ x, π x * f x = 1 →
    α * (∑ x, π x * f x * Real.log (f x)) ≤ generatorDirichletForm Q π f (fun x ↦ Real.log (f x))

theorem hasModifiedLogSobolev_def (Q : Matrix S S ℝ) (π : S → ℝ) (α : ℝ) :
    HasModifiedLogSobolev Q π α = (∀ f : S → ℝ, (∀ x, 0 < f x) → ∑ x, π x * f x = 1 →
      α * (∑ x, π x * f x * Real.log (f x)) ≤
        generatorDirichletForm Q π f (fun x ↦ Real.log (f x))) := rfl

@[simp, grind =] theorem hasModifiedLogSobolev_iff (Q : Matrix S S ℝ) (π : S → ℝ) (α : ℝ) :
    HasModifiedLogSobolev Q π α ↔ ∀ f : S → ℝ, (∀ x, 0 < f x) → ∑ x, π x * f x = 1 →
      α * (∑ x, π x * f x * Real.log (f x)) ≤
        generatorDirichletForm Q π f (fun x ↦ Real.log (f x)) := Iff.rfl

section DecidableOffDiag
variable [DecidableEq S]

/-- **Off-diagonal jump representation of `generatorDirichletForm`.** -/
theorem generatorDirichletForm_eq_sum_offDiag {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (π u v : S → ℝ) : generatorDirichletForm Q π u v =
      ∑ x : S, ∑ y ∈ Finset.univ.erase x, π x * Q x y * u x * (v x - v y) := by
  rw [generatorDirichletForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmulVec : -(Q *ᵥ v) x = ∑ y ∈ Finset.univ.erase x, Q x y * (v x - v y) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      hQ.diag_eq_neg_departureRate x, departureRate_def]
    simp only [neg_mul, neg_add_rev, neg_neg, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  calc -(π x * u x * (Q *ᵥ v) x)
      = π x * u x * ∑ y ∈ Finset.univ.erase x, Q x y * (v x - v y) := by rw [← hmulVec]; ring
    _ = ∑ y ∈ Finset.univ.erase x, π x * Q x y * u x * (v x - v y) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma sum_offDiag_mul_sub_eq_zero {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hstat : π ᵥ* Q = 0) (w : S → ℝ) :
    (∑ x : S, ∑ y ∈ Finset.univ.erase x, π x * Q x y * (w y - w x)) = 0 := by
  have h1 : generatorDirichletForm Q π (fun _ ↦ 1) w = 0 := by
    rw [generatorDirichletForm_apply]
    have hsum : (∑ x : S, π x * 1 * (Q *ᵥ w) x) = ∑ y : S, (π ᵥ* Q) y * w y := by
      simp only [mul_one, Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hstat]; simp
  rw [generatorDirichletForm_eq_sum_offDiag hQ] at h1
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h1
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Stationary quadratic identity for `generatorDirichletForm`** when $\pi Q = 0$. -/
theorem generatorDirichletForm_self_eq_half_sum_sq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hstat : π ᵥ* Q = 0) (u : S → ℝ) : generatorDirichletForm Q π u u =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y ∈ Finset.univ.erase x, π x * Q x y * (u x - u y) ^ 2 := by
  rw [generatorDirichletForm_eq_sum_offDiag hQ]
  have hzero := sum_offDiag_mul_sub_eq_zero hQ hstat (fun x ↦ u x ^ 2)
  have hsplit : (∑ x : S, ∑ y ∈ Finset.univ.erase x, π x * Q x y * u x * (u x - u y)) =
      (1 / 2 : ℝ) * (∑ x : S, ∑ y ∈ Finset.univ.erase x, π x * Q x y * (u x - u y) ^ 2) -
        (1 / 2 : ℝ) *
          (∑ x : S, ∑ y ∈ Finset.univ.erase x, π x * Q x y * (u y ^ 2 - u x ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsplit, hzero, mul_zero, sub_zero]
end DecidableOffDiag

/-- **Nonnegativity of `generatorDirichletForm`** when $\pi Q = 0$. -/
theorem generatorDirichletForm_self_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : π ᵥ* Q = 0) (u : S → ℝ) :
    0 ≤ generatorDirichletForm Q π u u := by
  classical
  rw [generatorDirichletForm_self_eq_half_sum_sq hQ hstat u]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y hy ↦ ?_)
  exact mul_nonneg (mul_nonneg (hπ.nonneg x) (hQ.offDiag (Finset.ne_of_mem_erase hy).symm))
    (sq_nonneg _)

/-- **Diaconis–Saloff-Coste's LSI-to-MLSI comparison**
$2\,\mathcal{E}_Q(\sqrt{f}, \sqrt{f}) \le \mathcal{E}_Q(f, \log f)$. -/
theorem two_mul_generatorDirichletForm_sqrt_le_log {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) {f : S → ℝ} (hf : ∀ x, 0 < f x) :
    2 * generatorDirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x)) ≤
      generatorDirichletForm Q π f (fun x ↦ Real.log (f x)) := by
  classical
  rw [generatorDirichletForm_eq_sum_offDiag hQ, generatorDirichletForm_eq_sum_offDiag hQ,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy ↦ ?_
  have hw : 0 ≤ π x * Q x y :=
    mul_nonneg (hπ.nonneg x) (hQ.offDiag (Finset.ne_of_mem_erase hy).symm)
  have hsc := two_mul_sqrt_mul_sub_le_mul_log_div (hf y) (hf x)
  rw [Real.log_div (hf x).ne' (hf y).ne'] at hsc
  calc 2 * (π x * Q x y * Real.sqrt (f x) * (Real.sqrt (f x) - Real.sqrt (f y)))
      = π x * Q x y * (2 * Real.sqrt (f x) * (Real.sqrt (f x) - Real.sqrt (f y))) := by ring
    _ ≤ π x * Q x y * (f x * (Real.log (f x) - Real.log (f y))) :=
          mul_le_mul_of_nonneg_left hsc hw
    _ = π x * Q x y * f x * (Real.log (f x) - Real.log (f y)) := by ring

/-- **LSI implies MLSI with doubled constant** (`HasLogSobolev Q π β → HasModifiedLogSobolev Q π
(2 * β)`). -/
theorem HasLogSobolev.hasModifiedLogSobolev {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) {β : ℝ} (hlsi : HasLogSobolev Q π β) :
    HasModifiedLogSobolev Q π (2 * β) := fun f hf_pos hf_sum ↦
  calc 2 * β * ∑ x, π x * f x * Real.log (f x)
      = 2 * (β * ∑ x, π x * f x * Real.log (f x)) := by ring
    _ ≤ 2 * generatorDirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x)) :=
          mul_le_mul_of_nonneg_left (hlsi f hf_pos hf_sum) zero_le_two
    _ ≤ generatorDirichletForm Q π f (fun x ↦ Real.log (f x)) :=
          two_mul_generatorDirichletForm_sqrt_le_log hQ hπ hf_pos

section SemigroupDifferentiation
variable [DecidableEq S]

/-- **Gross differentiation on finite state spaces (`\ref{assume:beta}` $\implies$ `\ref{LSI}`).**
-/
theorem hasLogSobolev_of_isHypercontractive_expKernel [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : π ᵥ* Q = 0) {β : ℝ} (hβ : 0 ≤ β)
    (h_hc : ∀ t, 0 ≤ t →
      IsHypercontractive (expKernel Q t) hπ.toPMF.toMeasure 2 (1 + Real.exp (4 * β * t))) :
    HasLogSobolev Q π β := by
  intro f hf_pos hf_sum
  set g : S → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ Real.sqrt_pos.mpr (hf_pos x)
  let u : ℝ → S → ℝ := fun t ↦ NormedSpace.exp (t • Q) *ᵥ g
  have hu0 : ∀ x, u 0 x = g x := fun x ↦ by simp [u]
  have hev_pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : S, 0 < u t x := by
    rw [eventually_all]; intro x
    have hcont : Continuous (fun t ↦ u t x) := by
      simp only [u, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun y _ ↦
        ((continuous_apply_apply x y).comp (continuous_exp_smul Q)).mul continuous_const
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hu0 x] using hg_pos x))
  let q : ℝ → ℝ := fun t ↦ 1 + Real.exp (4 * β * t)
  let Ψ : ℝ → ℝ := fun t ↦ ∑ x : S, π x * Real.exp (q t * Real.log (u t x))
  have hexp0 : ∀ x : S, Real.exp (q 0 * Real.log (u 0 x)) = f x := fun x ↦ by
    dsimp only [q]; rw [mul_zero, Real.exp_zero, hu0 x,
      show (1 + 1 : ℝ) * Real.log (g x) = Real.log (g x ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos (hg_pos x)), Real.sq_sqrt (hf_pos x).le]
  have hΨ0 : Ψ 0 = 1 := by simpa only [Ψ, hexp0] using hf_sum
  have hΨ_deriv : HasDerivAt Ψ
      (2 * β * (∑ x : S, π x * f x * Real.log (f x)) - 2 * generatorDirichletForm Q π g g) 0 := by
    have hq_deriv : HasDerivAt q (4 * β) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul (4 * β)).exp).const_add 1).congr_deriv (by simp)
    have hsum_deriv : HasDerivAt Ψ
        (∑ x : S, π x * (f x * (4 * β * Real.log (g x) + 2 * ((Q *ᵥ g) x / g x)))) 0 := by
      refine HasDerivAt.fun_sum fun x _ ↦ ?_
      have hu_d : HasDerivAt (fun t ↦ u t x) ((Q *ᵥ g) x) 0 :=
        HasDerivAt.fun_sum fun y _ ↦ (hasDerivAt_exp_smul_apply_zero Q x y).mul_const (g y)
      have hlog_d : HasDerivAt (fun t ↦ Real.log (u t x)) ((Q *ᵥ g) x / g x) 0 := by
        simpa only [hu0 x] using hu_d.log (by rw [hu0 x]; exact (hg_pos x).ne')
      have hprod_d : HasDerivAt (fun t ↦ q t * Real.log (u t x))
          (4 * β * Real.log (g x) + 2 * ((Q *ᵥ g) x / g x)) 0 :=
        (hq_deriv.mul hlog_d).congr_deriv (by
          dsimp only [q]; rw [mul_zero, Real.exp_zero, hu0 x]; ring)
      simpa only [hexp0 x, mul_comm (f x)] using (hprod_d.exp).const_mul (π x)
    refine hsum_deriv.congr_deriv ?_
    rw [generatorDirichletForm_apply, mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.log_sqrt (hf_pos x).le]; have hfg : f x / g x = g x := Real.div_sqrt
    calc π x * (f x * (4 * β * (Real.log (f x) / 2) + 2 * ((Q *ᵥ g) x / g x)))
        = 2 * β * (π x * f x * Real.log (f x)) + 2 * (π x * (f x / g x) * (Q *ᵥ g) x) := by ring
      _ = 2 * β * (π x * f x * Real.log (f x)) + 2 * (π x * g x * (Q *ᵥ g) x) := by rw [hfg]
  have hΨ_le : ∀ᶠ t : ℝ in 𝓝[>] 0, Ψ t ≤ Ψ 0 := by
    filter_upwards [nhdsWithin_le_nhds hev_pos, self_mem_nhdsWithin] with t ht_pos (ht : 0 < t)
    let _ : IsMarkovKernel (expKernel Q t) := isMarkovKernel_expKernel hQ ht.le
    have hinv := invariant_expKernel hQ ht.le hπ hstat
    have hqt : 2 ≤ q t := by
      dsimp only [q]; linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * β * t)]
    have hqt_pos : 0 < q t := by linarith
    obtain ⟨_, hrpow⟩ := (isHypercontractive_iff_rpow_integral hinv one_le_two hqt).mp
      (h_hc t ht.le) g (memLp_of_finite g _)
    have hπ_s : ∀ x : S, hπ.toPMF.toMeasure.real {x} = π x := fun x ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        hπ.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x)]
    have hrhs_eq : ∫ x, |g x| ^ (2 : ℝ) ∂hπ.toPMF.toMeasure = 1 := by
      rw [integral_fintype Integrable.of_finite]
      have hterm : ∀ x : S, hπ.toPMF.toMeasure.real {x} • |g x| ^ (2 : ℝ) = π x * f x := fun x ↦ by
        rw [smul_eq_mul, hπ_s x, abs_of_pos (hg_pos x), Real.rpow_two, Real.sq_sqrt (hf_pos x).le]
      simpa only [hterm] using hf_sum
    have hlhs_eq : ∫ x, |markovStepOp (expKernel Q t) g x| ^ q t ∂hπ.toPMF.toMeasure = Ψ t := by
      rw [markovStepOp_expKernel hQ ht.le g, integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [smul_eq_mul, hπ_s x, abs_of_pos (ht_pos x), Real.rpow_def_of_pos (ht_pos x),
          mul_comm (Real.log _)]
    rw [hrhs_eq, hlhs_eq, Real.one_rpow] at hrpow
    have hΨ_nn : 0 ≤ Ψ t := Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hπ.nonneg x) (Real.exp_pos _).le
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hΨ_nn _) hrpow hqt_pos.le
    rwa [← Real.rpow_mul hΨ_nn, one_div_mul_cancel hqt_pos.ne', Real.rpow_one, Real.one_rpow,
      ← hΨ0] at h1
  have hslope_le : ∀ᶠ c : ℝ in 𝓝[>] 0, c⁻¹ • (Ψ (0 + c) - Ψ 0) ≤ 0 := by
    filter_upwards [hΨ_le, self_mem_nhdsWithin] with c hle (hc : 0 < c)
    rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le) (sub_nonpos.mpr hle)
  linarith [le_of_tendsto hΨ_deriv.tendsto_slope_zero_right hslope_le]

/-- **De Bruijn differentiation of relative entropy along a finite-state CTMC.** -/
theorem hasDerivAt_sum_vecMul_exp_mul_log {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π ν : S → ℝ} (hπ_pos : ∀ x, 0 < π x) {t : ℝ}
    (hνt_pos : ∀ x, 0 < (ν ᵥ* NormedSpace.exp (t • Q)) x) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ y : S, (ν ᵥ* NormedSpace.exp (s • Q)) y *
        Real.log ((ν ᵥ* NormedSpace.exp (s • Q)) y / π y))
      (-generatorDirichletForm Q π (fun x ↦ (ν ᵥ* NormedSpace.exp (t • Q)) x / π x)
        (fun x ↦ Real.log ((ν ᵥ* NormedSpace.exp (t • Q)) x / π x))) t := by
  let μ : ℝ → S → ℝ := fun s ↦ ν ᵥ* NormedSpace.exp (s • Q)
  have hμ_deriv : ∀ y : S, HasDerivAt (fun s ↦ μ s y) ((μ t ᵥ* Q) y) t := fun y ↦ by
    have hexp_d : ∀ x : S, HasDerivAt (fun s ↦ NormedSpace.exp (s • Q) x y)
        (∑ z : S, NormedSpace.exp (t • Q) x z * Q z y) t := fun x ↦ by
      have heq : (fun s ↦ NormedSpace.exp (s • Q) x y) =
          fun s ↦ ∑ z : S, NormedSpace.exp (t • Q) x z * NormedSpace.exp ((s - t) • Q) z y := by
        ext s
        rw [← Matrix.mul_apply, ← exp_add_smul Q t (s - t), add_sub_cancel]
      rw [heq]
      refine HasDerivAt.fun_sum fun z _ ↦ ?_
      have hsub : HasDerivAt (fun s ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hz := HasDerivAt.comp t
        (by rw [sub_self]; exact hasDerivAt_exp_smul_apply_zero Q z y) hsub
      simpa only [Function.comp_def, mul_one] using hz.const_mul (NormedSpace.exp (t • Q) x z)
    refine (HasDerivAt.fun_sum fun x _ ↦ (hexp_d x).const_mul (ν x)).congr_deriv ?_
    simp only [μ, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have hterm_deriv : ∀ y : S, HasDerivAt (fun s ↦ μ s y * Real.log (μ s y / π y))
      ((μ t ᵥ* Q) y * (Real.log (μ t y / π y) + 1)) t := fun y ↦ by
    have hπne : π y ≠ 0 := (hπ_pos y).ne'
    have hμne : μ t y ≠ 0 := (hνt_pos y).ne'
    have hlog_d : HasDerivAt (fun s ↦ Real.log (μ s y / π y)) ((μ t ᵥ* Q) y / μ t y) t :=
      (((hμ_deriv y).div_const (π y)).log (div_pos (hνt_pos y) (hπ_pos y)).ne').congr_deriv
        (by field_simp [hπne, hμne])
    exact ((hμ_deriv y).mul hlog_d).congr_deriv (by field_simp [hμne])
  refine (HasDerivAt.fun_sum fun y _ ↦ hterm_deriv y).congr_deriv ?_
  have hmass_zero : (∑ y : S, (μ t ᵥ* Q) y) = 0 := by
    simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.row_sum, mul_zero, Finset.sum_const_zero]
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hmass_zero, add_zero]
  rw [generatorDirichletForm_apply, neg_neg]
  have hcancel : ∀ x : S,
      π x * ((ν ᵥ* NormedSpace.exp (t • Q)) x / π x) = (ν ᵥ* NormedSpace.exp (t • Q)) x :=
    fun x ↦ mul_div_cancel₀ _ (hπ_pos x).ne'
  simp_rw [hcancel]
  simp only [μ, Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ by ring

/-- **Grönwall entropy decay under MLSI (`\ref{MLSI}` $\implies$ `\ref{assume:alpha}`).** -/
theorem HasModifiedLogSobolev.klDiv_bind_expKernel_le [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x)
    {α : ℝ} (hmlsi : HasModifiedLogSobolev Q π α) {t : ℝ} (ht : 0 ≤ t)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind (expKernel Q t)) hπ.toPMF.toMeasure ≤
      ENNReal.ofReal (Real.exp (-α * t)) * InformationTheory.klDiv μ hπ.toPMF.toMeasure := by
  set ν : S → ℝ := fun x ↦ μ.real {x}
  have hν : IsProbDist ν := ⟨fun x ↦ measureReal_nonneg, by simp [ν]⟩
  have hμ_eq : μ = hν.toPMF.toMeasure := Measure.ext_iff_singleton.mpr fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hν.toPMF_apply]
    simp [ν, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {x})]
  rw [hμ_eq, bind_toPMF_expKernel hQ ht hν,
    klDiv_toPMF_eq (isProbDist_vecMul_exp_smul hQ ht hν) hπ hπ_pos, klDiv_toPMF_eq hν hπ hπ_pos]
  have hνδ_prob : ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 → IsProbDist ((1 - δ) • ν + δ • π) :=
    fun hδ ↦ ⟨fun x ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hδ.2.le) (hν.nonneg x))
      (mul_nonneg hδ.1.le (hπ.nonneg x)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hν.sum_eq_one, hπ.sum_eq_one]; ring⟩
  have h_reg : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (∑ x : S, (((1 - δ) • ν + δ • π) ᵥ* NormedSpace.exp (t • Q)) x *
        Real.log ((((1 - δ) • ν + δ • π) ᵥ* NormedSpace.exp (t • Q)) x / π x)) ≤
      Real.exp (-α * t) * ∑ x : S, ((1 - δ) • ν + δ • π) x *
        Real.log (((1 - δ) • ν + δ • π) x / π x) := by
    intro δ hδ; set νδ : S → ℝ := (1 - δ) • ν + δ • π
    have hνδ_pos : ∀ s : ℝ, 0 ≤ s → ∀ x : S, 0 < (νδ ᵥ* NormedSpace.exp (s • Q)) x :=
        fun s hs x ↦ by
      have heq : νδ ᵥ* NormedSpace.exp (s • Q) =
          (1 - δ) • (ν ᵥ* NormedSpace.exp (s • Q)) + δ • π := by
        dsimp only [νδ]; rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
          vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat s]
      rw [heq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hδ.2.le) ((isProbDist_vecMul_exp_smul hQ hs hν).nonneg x))
        (mul_pos hδ.1 (hπ_pos x))
    let H : ℝ → ℝ := fun s ↦ ∑ x : S, (νδ ᵥ* NormedSpace.exp (s • Q)) x *
      Real.log ((νδ ᵥ* NormedSpace.exp (s • Q)) x / π x)
    let G : ℝ → ℝ := fun s ↦ Real.exp (α * s) * H s
    let G' : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (α * H s -
      generatorDirichletForm Q π (fun x ↦ (νδ ᵥ* NormedSpace.exp (s • Q)) x / π x)
        (fun x ↦ Real.log ((νδ ᵥ* NormedSpace.exp (s • Q)) x / π x)))
    have hG_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt G (G' s) s := fun s hs ↦ by
      have hH_d := hasDerivAt_sum_vecMul_exp_mul_log hQ hπ_pos (hνδ_pos s hs)
      have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s :=
        (((hasDerivAt_id' s).const_mul α).exp).congr_deriv (by ring)
      exact (hexp_d.mul hH_d).congr_deriv (by dsimp only [G', H]; ring)
    have hG'_nonpos : ∀ s : ℝ, 0 ≤ s → G' s ≤ 0 := fun s hs ↦ by
      set fs : S → ℝ := fun x ↦ (νδ ᵥ* NormedSpace.exp (s • Q)) x / π x
      have hπfs : ∀ x, π x * fs x = (νδ ᵥ* NormedSpace.exp (s • Q)) x :=
        fun x ↦ mul_div_cancel₀ _ (hπ_pos x).ne'
      have hH_eq : H s = ∑ x : S, π x * fs x * Real.log (fs x) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hπfs]
      have hmlsi_s := hmlsi fs (fun x ↦ div_pos (hνδ_pos s hs x) (hπ_pos x))
        (by simp_rw [hπfs]; exact (isProbDist_vecMul_exp_smul hQ hs (hνδ_prob hδ)).sum_eq_one)
      dsimp only [G']; rw [hH_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hmlsi_s)
    have hGt_le : G t ≤ G 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hG_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hG_deriv s (interior_subset hs).1).hasDerivWithinAt)
      (fun s hs ↦ hG'_nonpos s (interior_subset hs).1) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [G, H] at hGt_le
    rw [mul_zero, Real.exp_zero, one_mul, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
      at hGt_le
    have hmul := mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos (-α * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero,
      one_mul] at hmul
  have hterm_id : ∀ (w : S → ℝ) (x : S),
      w x * Real.log (w x / π x) = π x * ((w x / π x) * Real.log (w x / π x)) := fun w x ↦ by
    rw [← mul_assoc, mul_div_cancel₀ _ (hπ_pos x).ne']
  have hcont_ent : ∀ A : Matrix S S ℝ,
      Tendsto (fun δ : ℝ ↦ ∑ x : S, (((1 - δ) • ν + δ • π) ᵥ* A) x *
          Real.log ((((1 - δ) • ν + δ • π) ᵥ* A) x / π x))
        (𝓝[Set.Ioo 0 1] 0) (𝓝 (∑ x : S, (ν ᵥ* A) x * Real.log ((ν ᵥ* A) x / π x))) := fun A ↦ by
    have hlim_c : Continuous fun δ : ℝ ↦
        ∑ x : S, π x * (((((1 - δ) • ν + δ • π) ᵥ* A) x / π x) *
          Real.log ((((1 - δ) • ν + δ • π) ᵥ* A) x / π x)) := by
      refine continuous_finsetSum Finset.univ fun x _ ↦ continuous_const.mul ?_
      refine Real.continuous_mul_log.comp ?_
      simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (continuous_finsetSum Finset.univ fun y _ ↦
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).mul continuous_const).div_const (π x)
    have hlim0 : (∑ x : S, π x * (((((1 - (0 : ℝ)) • ν + (0 : ℝ) • π) ᵥ* A) x / π x) *
          Real.log ((((1 - (0 : ℝ)) • ν + (0 : ℝ) • π) ᵥ* A) x / π x))) =
        ∑ x : S, (ν ᵥ* A) x * Real.log ((ν ᵥ* A) x / π x) := by
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun x _ ↦ (hterm_id (ν ᵥ* A) x).symm
    have htend := (hlim_c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    rw [hlim0] at htend
    exact htend.congr fun δ ↦ Finset.sum_congr rfl fun x _ ↦ (hterm_id _ x).symm
  have hrhs_lim0 := hcont_ent (1 : Matrix S S ℝ); simp only [Matrix.vecMul_one] at hrhs_lim0
  have hneBot : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have h_real_le := le_of_tendsto_of_tendsto (hcont_ent (NormedSpace.exp (t • Q)))
    (hrhs_lim0.const_mul (Real.exp (-α * t)))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h_reg))
  exact (ENNReal.ofReal_le_ofReal h_real_le).trans_eq (ENNReal.ofReal_mul (Real.exp_pos _).le)

/-- **Log-Sobolev inequality implies exponential entropy decay (`\ref{LSI}` $\implies$
`\ref{MLSI}` $\implies$ `\ref{assume:alpha}`).** -/
theorem HasLogSobolev.klDiv_bind_expKernel_le [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x)
    {β : ℝ} (hlsi : HasLogSobolev Q π β) {t : ℝ} (ht : 0 ≤ t)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.bind (expKernel Q t)) hπ.toPMF.toMeasure ≤
      ENNReal.ofReal (Real.exp (-2 * β * t)) * InformationTheory.klDiv μ hπ.toPMF.toMeasure := by
  simpa only [neg_mul] using
    (hlsi.hasModifiedLogSobolev hQ hπ).klDiv_bind_expKernel_le hQ hπ hstat hπ_pos ht μ
end SemigroupDifferentiation
end DirichletAndLogSobolev

/-! ### 5. Finite-state continuous-time mixing-time bounds -/
section MinMassLogHelper
variable {S : Type*} [Fintype S] [Nontrivial S]
private lemma log_one_div_inf'_pos {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    (1 / 2 : ℝ) ≤ Real.log (1 / Finset.univ.inf' Finset.univ_nonempty π) := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hπ_pos x
  have htwo_le : (2 : ℝ) ≤ 1 / Finset.univ.inf' Finset.univ_nonempty π := by
    simpa only [one_div_one_div] using one_div_le_one_div_of_le hmin_pos hπ.inf'_le_half
  exact half_le_log_two.trans (Real.log_le_log zero_lt_two htwo_le)
end MinMassLogHelper

section MixingTimeBounds
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma ctmcMixingTime_le_max_zero_aux {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x) {β : ℝ}
    (hβ : 0 < β) (h_hc : ∀ t, 0 ≤ t →
      IsHypercontractive (expKernel Q t) hπ.toPMF.toMeasure 2 (1 + Real.exp (4 * β * t)))
    {ε : ℝ} (hε0 : 0 < ε)
    (hL_pos : 0 < Real.log (1 / Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π)) :
    Q.ctmcMixingTime π ε ≤ max 0 ((1 / (4 * β)) *
      (Real.log (Real.log (1 / Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π)) +
        Real.log (1 / ε ^ 2))) := by
  set L : ℝ := Real.log (1 / Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π)
  set t₀ : ℝ := (1 / (4 * β)) * (Real.log L + Real.log (1 / ε ^ 2))
  set t : ℝ := max 0 t₀
  have ht0 : 0 ≤ t := le_max_left 0 t₀
  refine ctmcMixingTime_le_of_forall_le ht0 fun ν hν ↦ ?_
  let _ : IsMarkovKernel (expKernel Q t) := isMarkovKernel_expKernel hQ ht0
  have hinv : (expKernel Q t).Invariant hπ.toPMF.toMeasure := invariant_expKernel hQ ht0 hπ hstat
  have hkl_le : InformationTheory.klDiv (hν.toPMF.toMeasure.bind (expKernel Q t))
      hπ.toPMF.toMeasure ≤ ENNReal.ofReal ((2 / (1 + Real.exp (4 * β * t))) * L) := by
    calc InformationTheory.klDiv (hν.toPMF.toMeasure.bind (expKernel Q t)) hπ.toPMF.toMeasure
        ≤ ENNReal.ofReal (2 / (1 + Real.exp (4 * β * t))) *
            InformationTheory.klDiv hν.toPMF.toMeasure hπ.toPMF.toMeasure :=
          klDiv_bind_le_two_div_one_add_exp hinv hβ.le ht0 (h_hc t ht0) hν.toPMF.toMeasure
      _ ≤ ENNReal.ofReal (2 / (1 + Real.exp (4 * β * t))) * ENNReal.ofReal L := by
          gcongr; exact klDiv_toPMF_le_ofReal_log_one_div_inf' hν hπ hπ_pos
      _ = ENNReal.ofReal ((2 / (1 + Real.exp (4 * β * t))) * L) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hkl_fin :
      InformationTheory.klDiv (hν.toPMF.toMeasure.bind (expKernel Q t)) hπ.toPMF.toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have htr_le : (InformationTheory.klDiv (hν.toPMF.toMeasure.bind (expKernel Q t))
      hπ.toPMF.toMeasure).toReal ≤ (2 / (1 + Real.exp (4 * β * t))) * L := by
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hm
  have hhalf_le : (InformationTheory.klDiv (hν.toPMF.toMeasure.bind (expKernel Q t))
      hπ.toPMF.toMeasure).toReal / 2 ≤ ε ^ 2 := by
    have h4βt : Real.log (L / ε ^ 2) ≤ 4 * β * t := by
      have h1 : 4 * β * t₀ = Real.log (L / ε ^ 2) := by
        dsimp only [t₀]; have h4β_ne : (4 * β : ℝ) ≠ 0 := by positivity
        calc 4 * β * ((1 / (4 * β)) * (Real.log L + Real.log (1 / ε ^ 2)))
            = Real.log L + Real.log (1 / ε ^ 2) := by field_simp [h4β_ne]
          _ = Real.log (L / ε ^ 2) := by
                rw [← Real.log_mul hL_pos.ne' (one_div_pos.mpr (sq_pos_of_pos hε0)).ne',
                  mul_one_div]
      linarith [mul_le_mul_of_nonneg_left (le_max_right 0 t₀) (by positivity : (0 : ℝ) ≤ 4 * β)]
    have hexp_ge : L / ε ^ 2 ≤ Real.exp (4 * β * t) := by
      rw [← Real.exp_log (div_pos hL_pos (sq_pos_of_pos hε0))]; exact Real.exp_le_exp.mpr h4βt
    calc (InformationTheory.klDiv (hν.toPMF.toMeasure.bind (expKernel Q t))
            hπ.toPMF.toMeasure).toReal / 2
        ≤ ((2 / (1 + Real.exp (4 * β * t))) * L) / 2 :=
          div_le_div_of_nonneg_right htr_le zero_le_two
      _ = L / (1 + Real.exp (4 * β * t)) := by ring
      _ ≤ L / (L / ε ^ 2) :=
          div_le_div_of_nonneg_left hL_pos.le (div_pos hL_pos (sq_pos_of_pos hε0)) (by linarith)
      _ = ε ^ 2 := div_div_cancel₀ hL_pos.ne'
  rw [tvDistVec_eq_probTvDist (isProbDist_vecMul_exp_smul hQ ht0 hν) hπ,
    ← bind_toPMF_expKernel hQ ht0 hν]
  exact (InformationTheory.probTvDist_le_sqrt_half_klDiv hkl_fin).trans
    ((Real.sqrt_le_sqrt hhalf_le).trans_eq (Real.sqrt_sq hε0.le))

/-- **Sharp continuous-time mixing-time bound** for all $\varepsilon \in (0, 1)$ under
$(2 \to 1 + e^{4\beta t})$-hyper-contractivity on a nontrivial finite state space. -/
theorem ctmcMixingTime_le_max_zero_of_isHypercontractive [Nontrivial S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x) {β : ℝ} (hβ : 0 < β)
    (h_hc : ∀ t, 0 ≤ t →
      IsHypercontractive (expKernel Q t) hπ.toPMF.toMeasure 2 (1 + Real.exp (4 * β * t)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : Q.ctmcMixingTime π ε ≤ max 0 ((1 / (4 * β)) *
      (Real.log (Real.log (1 / Finset.univ.inf' Finset.univ_nonempty π)) + Real.log (1 / ε ^ 2))) :=
  ctmcMixingTime_le_max_zero_aux hQ hπ hstat hπ_pos hβ h_hc hε.1
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (log_one_div_inf'_pos hπ hπ_pos))

/-- **Unclipped continuous-time mixing-time bound** when $\varepsilon^2 \le \log(1 / \pi_\star)$. -/
theorem ctmcMixingTime_le_of_isHypercontractive_of_sq_le [Nontrivial S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x) {β : ℝ} (hβ : 0 < β)
    (h_hc : ∀ t, 0 ≤ t →
      IsHypercontractive (expKernel Q t) hπ.toPMF.toMeasure 2 (1 + Real.exp (4 * β * t)))
    {ε : ℝ} (hε : 0 < ε) (hε_sq : ε ^ 2 ≤ Real.log (1 / Finset.univ.inf' Finset.univ_nonempty π)) :
    Q.ctmcMixingTime π ε ≤ (1 / (4 * β)) *
      (Real.log (Real.log (1 / Finset.univ.inf' Finset.univ_nonempty π)) +
        Real.log (1 / ε ^ 2)) := by
  set L : ℝ := Real.log (1 / Finset.univ.inf' Finset.univ_nonempty π)
  have hL_pos : 0 < L := (sq_pos_of_pos hε).trans_le hε_sq
  have hlog_nn : 0 ≤ Real.log L + Real.log (1 / ε ^ 2) := by
    rw [← Real.log_mul hL_pos.ne' (one_div_pos.mpr (sq_pos_of_pos hε)).ne', mul_one_div]
    exact Real.log_nonneg ((one_le_div (sq_pos_of_pos hε)).mpr hε_sq)
  exact (ctmcMixingTime_le_max_zero_aux hQ hπ hstat hπ_pos hβ h_hc hε hL_pos).trans_eq
    (max_eq_right (mul_nonneg (by positivity) hlog_nn))

/-- **Unclipped continuous-time mixing-time bound** for all $\varepsilon \in (0, 1/2]$ on a
nontrivial finite state space. -/
theorem ctmcMixingTime_le_of_isHypercontractive_of_le_half [Nontrivial S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x) {β : ℝ} (hβ : 0 < β)
    (h_hc : ∀ t, 0 ≤ t →
      IsHypercontractive (expKernel Q t) hπ.toPMF.toMeasure 2 (1 + Real.exp (4 * β * t)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : Q.ctmcMixingTime π ε ≤ (1 / (4 * β)) *
      (Real.log (Real.log (1 / Finset.univ.inf' Finset.univ_nonempty π)) + Real.log (1 / ε ^ 2)) :=
  ctmcMixingTime_le_of_isHypercontractive_of_sq_le hQ hπ hstat hπ_pos hβ h_hc hε0
    ((by nlinarith : ε ^ 2 ≤ 1 / 2).trans (log_one_div_inf'_pos hπ hπ_pos))

/-- **Unclipped continuous-time mixing-time bound** for all $\varepsilon \in (0, 1)$ when
$\pi_\star \le e^{-1}$. -/
theorem ctmcMixingTime_le_of_isHypercontractive_of_inf'_le_exp_neg_one
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : π ᵥ* Q = 0) (hπ_pos : ∀ x, 0 < π x)
    (hπ_inf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π ≤ Real.exp (-1))
    {β : ℝ} (hβ : 0 < β) (h_hc : ∀ t, 0 ≤ t →
      IsHypercontractive (expKernel Q t) hπ.toPMF.toMeasure 2 (1 + Real.exp (4 * β * t)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : Q.ctmcMixingTime π ε ≤ (1 / (4 * β)) *
      (Real.log (Real.log (1 / Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π)) +
        Real.log (1 / ε ^ 2)) := by
  have hne := Finset.univ_nonempty_iff.mpr hπ.nonempty
  set π_min : ℝ := Finset.univ.inf' hne π
  have hmin_pos : 0 < π_min := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hπ_pos x
  have hexp_le : Real.exp 1 ≤ 1 / π_min := by
    have h := one_div_le_one_div_of_le hmin_pos hπ_inf; rwa [one_div, ← Real.exp_neg, neg_neg] at h
  have hL_ge_one : 1 ≤ Real.log (1 / π_min) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hε_sq : ε ^ 2 ≤ Real.log (1 / π_min) :=
    (by nlinarith [hε.1, hε.2] : ε ^ 2 ≤ 1).trans hL_ge_one
  have hrhs_nn : 0 ≤ (1 / (4 * β)) *
      (Real.log (Real.log (1 / π_min)) + Real.log (1 / ε ^ 2)) := by
    refine mul_nonneg (by positivity) ?_
    rw [← Real.log_mul (zero_lt_one.trans_le hL_ge_one).ne'
      (one_div_pos.mpr (sq_pos_of_pos hε.1)).ne', mul_one_div]
    exact Real.log_nonneg ((one_le_div (sq_pos_of_pos hε.1)).mpr hε_sq)
  exact (ctmcMixingTime_le_max_zero_aux hQ hπ hstat hπ_pos hβ h_hc hε.1
    (zero_lt_one.trans_le hL_ge_one)).trans_eq (max_eq_right hrhs_nn)
end MixingTimeBounds

/-! ### 6. Two-point Bonami–Beckner witness and unclipped mixing-time counterexample on `Fin 2` -/

/-- The uniform distribution `(1 / 2, 1 / 2)` on `Fin 2` is a probability distribution. -/
theorem isProbDist_uniform_fin_two : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isProbDist_iff, Fin.sum_univ_two]; exact ⟨fun _ ↦ by norm_num, by norm_num⟩

/-- **Exact $(2 \to 1 + e^{4t})$-hyper-contractivity of `Matrix.flipGeneratorFinTwo` on
`Fin 2`.** -/
theorem isHypercontractive_expKernel_flipGeneratorFinTwo {t : ℝ} (ht : 0 ≤ t) :
    IsHypercontractive (expKernel Matrix.flipGeneratorFinTwo t)
      isProbDist_uniform_fin_two.toPMF.toMeasure 2 (1 + Real.exp (4 * 1 * t)) := by
  set π₀ : Measure (Fin 2) := isProbDist_uniform_fin_two.toPMF.toMeasure
  set q : ℝ := 1 + Real.exp (4 * 1 * t)
  have hq2 : 2 ≤ q := by dsimp only [q]; linarith [Real.one_le_exp (by linarith : 0 ≤ 4 * 1 * t)]
  have hq_pos : 0 < q := by linarith
  let _ : IsMarkovKernel (expKernel Matrix.flipGeneratorFinTwo t) :=
    isMarkovKernel_expKernel Matrix.isMarkovGenerator_flipGeneratorFinTwo ht
  have hinv : (expKernel Matrix.flipGeneratorFinTwo t).Invariant π₀ :=
    invariant_expKernel Matrix.isMarkovGenerator_flipGeneratorFinTwo ht isProbDist_uniform_fin_two
      Matrix.vecMul_flipGeneratorFinTwo_uniform
  rw [isHypercontractive_iff_rpow_integral hinv one_le_two hq2]
  intro f _; refine ⟨memLp_of_finite _ _, ?_⟩
  have hint_unif : ∀ g : Fin 2 → ℝ, ∫ x, g x ∂π₀ = (g 0 + g 1) / 2 := fun g ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    have h0 : π₀.real {0} = 1 / 2 := by simp [π₀, Measure.real]
    have h1 : π₀.real {1} = 1 / 2 := by simp [π₀, Measure.real]
    rw [h0, h1, smul_eq_mul, smul_eq_mul]; ring
  rw [markovStepOp_expKernel Matrix.isMarkovGenerator_flipGeneratorFinTwo ht f,
    hint_unif, hint_unif]
  set a : ℝ := (f 0 + f 1) / 2; set b : ℝ := (f 0 - f 1) / 2; set ρ : ℝ := Real.exp (-2 * t)
  have hf0 : f 0 = a + b := by dsimp only [a, b]; ring
  have hf1 : f 1 = a - b := by dsimp only [a, b]; ring
  have hstep0 : (NormedSpace.exp (t • Matrix.flipGeneratorFinTwo) *ᵥ f) 0 = a + ρ * b := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.exp_smul_flipGeneratorFinTwo_apply,
      Matrix.exp_smul_flipGeneratorFinTwo_apply, hf0, hf1]
    simp only [↓reduceIte, show ((0 : Fin 2) = 1) = False by decide]; dsimp only [ρ]; ring
  have hstep1 : (NormedSpace.exp (t • Matrix.flipGeneratorFinTwo) *ᵥ f) 1 = a - ρ * b := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.exp_smul_flipGeneratorFinTwo_apply,
      Matrix.exp_smul_flipGeneratorFinTwo_apply, hf0, hf1]
    simp only [↓reduceIte, show ((1 : Fin 2) = 0) = False by decide]; dsimp only [ρ]; ring
  have hρ_le : |ρ| ≤ Real.sqrt ((2 - 1) / (q - 1)) := by
    dsimp only [ρ, q]; rw [abs_of_pos (Real.exp_pos _)]
    have hrad : (2 - 1) / (1 + Real.exp (4 * 1 * t) - 1) = Real.exp (-2 * t) ^ 2 := by
      rw [show (2 - 1 : ℝ) = 1 by norm_num, add_sub_cancel_left, one_div, ← Real.exp_neg, sq,
        ← Real.exp_add]; congr 1; ring
    rw [hrad, Real.sqrt_sq (Real.exp_pos _).le]
  have hbb := BooleanFunction.twoPoint_bonami_beckner_rpow one_lt_two le_rfl hq2 hρ_le a b
  have hrpow := Real.rpow_le_rpow
    (div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
      (Real.rpow_nonneg (abs_nonneg _) q)) zero_le_two) hbb (one_div_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul (div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) 2)
      (Real.rpow_nonneg (abs_nonneg _) 2)) zero_le_two),
    show q / (2 : ℝ) * (1 / q) = 1 / 2 by field_simp [hq_pos.ne']] at hrpow
  simpa only [hstep0, hstep1, hf0, hf1] using hrpow

/-- `Matrix.flipGeneratorFinTwo` satisfies `HasLogSobolev` with constant $\beta = 1$ under the
uniform distribution on `Fin 2`. -/
theorem hasLogSobolev_flipGeneratorFinTwo :
    HasLogSobolev Matrix.flipGeneratorFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 :=
  hasLogSobolev_of_isHypercontractive_expKernel Matrix.isMarkovGenerator_flipGeneratorFinTwo
    isProbDist_uniform_fin_two Matrix.vecMul_flipGeneratorFinTwo_uniform zero_le_one
    fun _ ht ↦ isHypercontractive_expKernel_flipGeneratorFinTwo ht

/-- `Matrix.flipGeneratorFinTwo` satisfies `HasModifiedLogSobolev` with constant $2$ under the
uniform distribution on `Fin 2`. -/
theorem hasModifiedLogSobolev_flipGeneratorFinTwo :
    HasModifiedLogSobolev Matrix.flipGeneratorFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 2 := by
  simpa only [mul_one] using hasLogSobolev_flipGeneratorFinTwo.hasModifiedLogSobolev
    Matrix.isMarkovGenerator_flipGeneratorFinTwo isProbDist_uniform_fin_two

/-- **Boundary counterexample to the unclipped mixing-time formula on `Fin 2`** at $\beta = 1$,
$\pi = (1/2, 1/2)$, and $\varepsilon = 9 / 10 \in (0, 1)$. -/
theorem not_ctmcMixingTime_flipGeneratorFinTwo_le_unclipped :
    ¬ (Matrix.flipGeneratorFinTwo.ctmcMixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (9 / 10) ≤
        (1 / (4 * 1)) * (Real.log (Real.log (1 / Finset.univ.inf' Finset.univ_nonempty
          (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))) + Real.log (1 / (9 / 10 : ℝ) ^ 2))) := by
  rw [Matrix.ctmcMixingTime_flipGeneratorFinTwo_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10),
    Finset.inf'_const, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod_lt : Real.log 2 * (1 / (9 / 10 : ℝ) ^ 2) < 1 := by
    have hlt : Real.log 2 < (9 / 10 : ℝ) ^ 2 := by linarith [Real.log_two_lt_d9]
    exact (mul_one_div (Real.log 2) _).trans_lt ((div_lt_one (by norm_num)).mpr hlt)
  have hsum_neg : Real.log (Real.log 2) + Real.log (1 / (9 / 10 : ℝ) ^ 2) < 0 := by
    rw [← Real.log_mul hlog2_pos.ne' (by norm_num)]
    exact Real.log_neg (mul_pos hlog2_pos (by norm_num)) hprod_lt
  exact not_le.mpr (mul_neg_of_pos_of_neg (by norm_num) hsum_neg)

end Papers.arxiv_2602_17305
