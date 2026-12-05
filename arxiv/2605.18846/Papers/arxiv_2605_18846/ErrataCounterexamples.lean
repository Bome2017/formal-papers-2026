/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Hayashi, "Lost and Found in
   Translation: Variational Diagnostics for Neural Codebook Channels", arXiv:2605.18846 (v1),
   https://arxiv.org/abs/2605.18846v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_18846.BregmanVoronoi
public import Papers.arxiv_2605_18846.Defs
public import Papers.arxiv_2605_18846.MarginalImpossibility
public import Papers.arxiv_2605_18846.VariationalCertificate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples for Verified Source Discrepancies in `arXiv:2605.18846v1`

Constructs concrete, non-degenerate counterexamples on canonical carriers satisfying all standing
assumptions of Yusuke Hayashi, *Lost and Found in Translation: Variational Diagnostics for Neural
Codebook Channels* (`arXiv:2605.18846v1`), refuting three over-broad claims in the source:

1. **Erratum 1 (`cor:dpi-equality`)**: `dpiEqualityCounterexample` is a two-state Bernoulli
   `VAECodebookSystem Bool Bool (Fin 2)` with $q_\phi = p_\theta$ ($\bar\Delta = 0 < \infty$),
   $d_{\mathrm{bin}}(1 - \mathcal{A} \Vert \bar\eta_p) = \bar\Delta$, $\mathcal{J}_E = 0$, and
   $\bar\rho_E = 0$, yet $\eta_q(\mathrm{false}) = 1/4 \ne 3/4 = \eta_q(\mathrm{true})$.
2. **Erratum 2 (`rem:agreement-collapse`, `app:nonuniform-impossibility`)**:
   `nonuniformMarginFin3` with weights $(1/2, 1/3, 1/6)$ has positive atoms all $\le 1/2$ yet
   `(permChannel nonuniformMarginFin3 π).snd ≠ nonuniformMarginFin3` for every derangement $\pi$;
   `nonuniformMarginFin2` with weights $(3/4, 1/4)$ has at most one $p_i > 1/2$ yet forces
   $1/2 \le \mathcal{A}(P)$ for every identical-marginal coupling $P$.
3. **Erratum 3 (`prop:suff-stat`, `cor:cluster-agnostic`, `prop:sufficient-statistic`(d))**:
   `gmm1DCodebookSystem` has injective sigmoid decoder $d(z) = (1 + e^{-z})^{-1}$ and
   $q_\phi = p_\theta$ yet $c^\star_{\mathrm{enc}}(z) = 0 \ne 1 = c^\star_{\mathrm{dec}}(z)$ on
   $(0, \tfrac{1}{2}\log 3)$ ($\mathcal{A} < 1$); `perfectAgreementPosResidualSystem` has
   $\mathcal{A} = 1$ with $\bar\rho_E > 0$; `perturbedBayesJoint` preserves Bayes MAP agreement
   for all $\pi' \in (1/3, 2/3)$ while $p(c \mid z) \ne p(c \mid d(z))$.

See `Papers/arxiv_2605_18846/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set WithLp
open scoped ENNReal NNReal InnerProductSpace

section SharedConstructions

/-- Two-state Bernoulli Markov kernel on `Bool` assigning parameter `pFalse` at `false` and
`pTrue` at `true`. -/
noncomputable def boolBernoulliKernel (pFalse pTrue : unitInterval) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun b ↦ bernoulliMeasure true false (if b then pTrue else pFalse)
theorem boolBernoulliKernel_def (pFalse pTrue : unitInterval) :
    boolBernoulliKernel pFalse pTrue =
      Kernel.ofFunOfCountable fun b ↦
        bernoulliMeasure true false (if b then pTrue else pFalse) := by rfl

@[simp] theorem boolBernoulliKernel_apply (pFalse pTrue : unitInterval) (b : Bool) :
    boolBernoulliKernel pFalse pTrue b =
      bernoulliMeasure true false (if b then pTrue else pFalse) := by rfl

/-- `boolBernoulliKernel` is a Markov kernel on `Bool`. -/
instance instIsMarkovKernelBoolBernoulliKernel (pFalse pTrue : unitInterval) :
    IsMarkovKernel (boolBernoulliKernel pFalse pTrue) :=
  ⟨fun b ↦ by rw [boolBernoulliKernel_apply]; infer_instance⟩

private lemma bernoulliMeasure_bool_real_true (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

/-- Finite probability measure on any `Fintype` defined by nonnegative real weights summing
to `1`. -/
noncomputable def fintypeProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) : Measure α :=
  (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum]; exact ENNReal.ofReal_one)).toMeasure

theorem fintypeProbMeasure_def {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) :
    fintypeProbMeasure w hw hsum =
      (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum]
        exact ENNReal.ofReal_one)).toMeasure := by rfl

/-- `fintypeProbMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFintypeProbMeasure {α : Type*} [Fintype α]
    [MeasurableSpace α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) :
    IsProbabilityMeasure (fintypeProbMeasure w hw hsum) := by
  rw [fintypeProbMeasure_def]; infer_instance

@[simp] theorem fintypeProbMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : α, w a = 1) (a : α) :
    fintypeProbMeasure w hw hsum {a} = ENNReal.ofReal (w a) := by
  rw [fintypeProbMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.ofFintype_apply]

@[simp] theorem fintypeProbMeasure_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a : α, w a = 1) (a : α) :
    (fintypeProbMeasure w hw hsum).real {a} = w a := by
  rw [Measure.real, fintypeProbMeasure_singleton, ENNReal.toReal_ofReal (hw a)]

end SharedConstructions

/-! ### Erratum 1: DPI Equality Without Per-Sample Homogeneity (`cor:dpi-equality`) -/

section Erratum1

/-- Non-constant two-state Bernoulli kernel mapping `false ↦ Ber(1/4)` and `true ↦ Ber(3/4)`. -/
noncomputable def dpiEqualityKernel : Kernel Bool Bool :=
  boolBernoulliKernel ⟨1 / 4, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩

theorem dpiEqualityKernel_def :
    dpiEqualityKernel =
      boolBernoulliKernel ⟨1 / 4, by norm_num, by norm_num⟩
        ⟨3 / 4, by norm_num, by norm_num⟩ := by rfl

@[simp] theorem dpiEqualityKernel_apply (b : Bool) :
    dpiEqualityKernel b =
      bernoulliMeasure true false
        (if b then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨1 / 4, by norm_num, by norm_num⟩) := by
  rfl

/-- `dpiEqualityKernel` is a Markov kernel on `Bool`. -/
instance instIsMarkovKernelDpiEqualityKernel : IsMarkovKernel dpiEqualityKernel := by
  rw [dpiEqualityKernel_def]; infer_instance

/-- Counterexample `VAECodebookSystem Bool Bool (Fin 2)` for `cor:dpi-equality`:
$p_{\mathrm{data}} = \mathrm{Unif}(\mathrm{Bool})$,
$q_\phi = p_\theta = \mathrm{dpiEqualityKernel}$,
$c^\star_{\mathrm{enc}}(b) = \mathbf{1}[b]$, and $c^\star_{\mathrm{dec}} \equiv 0$. -/
noncomputable def dpiEqualityCounterexample : VAECodebookSystem Bool Bool (Fin 2) where
  pData := uniformBoolMeasure
  qEnc := dpiEqualityKernel
  pPost := dpiEqualityKernel
  cEnc b := if b then 1 else 0
  cDec _ := 0
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_of_countable _
  measurable_cDec := measurable_const

/-- The data distribution of `dpiEqualityCounterexample` is `uniformBoolMeasure`. -/
theorem dpiEqualityCounterexample_pData :
    dpiEqualityCounterexample.pData = uniformBoolMeasure := by rfl

/-- The encoder and model posterior kernels coincide in `dpiEqualityCounterexample`. -/
theorem dpiEqualityCounterexample_qEnc_eq_pPost :
    dpiEqualityCounterexample.qEnc = dpiEqualityCounterexample.pPost := by rfl

/-- Pointwise absolute continuity $q_\phi(\cdot \mid x) \ll p_\theta(\cdot \mid x)$ holds in
`dpiEqualityCounterexample`. -/
theorem dpiEqualityCounterexample_absolutelyContinuous (x : Bool) :
    dpiEqualityCounterexample.qEnc x ≪ dpiEqualityCounterexample.pPost x := by
  rw [dpiEqualityCounterexample_qEnc_eq_pPost]

@[simp] theorem dpiEqualityCounterexample_cEnc_apply (b : Bool) :
    dpiEqualityCounterexample.cEnc b = if b then 1 else 0 := by rfl

@[simp] theorem dpiEqualityCounterexample_cDec_apply (b : Bool) :
    dpiEqualityCounterexample.cDec b = 0 := by rfl

/-- The average variational gap of `dpiEqualityCounterexample` vanishes. -/
theorem dpiEqualityCounterexample_avgVariationalGap :
    avgVariationalGap dpiEqualityCounterexample.pData dpiEqualityCounterexample.qEnc
      dpiEqualityCounterexample.pPost = 0 := by
  have := dpiEqualityCounterexample.pPost_markov
  rw [avgVariationalGap_def,
    show (fun x ↦ variationalGap dpiEqualityCounterexample.qEnc
      dpiEqualityCounterexample.pPost x) = fun _ ↦ 0 from funext fun x ↦ by
        rw [variationalGap_def, dpiEqualityCounterexample_qEnc_eq_pPost]; exact klDiv_self _,
    lintegral_zero]

/-- `dpiEqualityCounterexample` attains equality in the binary-KL DPI bound. -/
theorem dpiEqualityCounterexample_binaryKL_eq :
    binaryKL ⟨1 - codebookAgreement dpiEqualityCounterexample,
        one_sub_agreement_mem_Icc dpiEqualityCounterexample⟩
      ⟨avgModelDisagree dpiEqualityCounterexample,
        avgModelDisagree_mem_Icc dpiEqualityCounterexample⟩ =
      avgVariationalGap dpiEqualityCounterexample.pData dpiEqualityCounterexample.qEnc
        dpiEqualityCounterexample.pPost := by
  refine le_antisymm
    (binaryKL_codebookAgreement_le_avgVariationalGap dpiEqualityCounterexample) ?_
  rw [dpiEqualityCounterexample_avgVariationalGap]; exact zero_le

/-- The disagreement-event Jensen slack of `dpiEqualityCounterexample` vanishes. -/
theorem dpiEqualityCounterexample_eventJensenSlack :
    eventJensenSlack dpiEqualityCounterexample = 0 :=
  ((binaryKL_eq_avgVariationalGap_iff dpiEqualityCounterexample (by
    rw [dpiEqualityCounterexample_avgVariationalGap]; exact ENNReal.zero_ne_top)).mp
    dpiEqualityCounterexample_binaryKL_eq).1

/-- The disagreement-event fiber residual of `dpiEqualityCounterexample` vanishes. -/
theorem dpiEqualityCounterexample_eventFiberResidual :
    eventFiberResidual dpiEqualityCounterexample = 0 :=
  ((binaryKL_eq_avgVariationalGap_iff dpiEqualityCounterexample (by
    rw [dpiEqualityCounterexample_avgVariationalGap]; exact ENNReal.zero_ne_top)).mp
    dpiEqualityCounterexample_binaryKL_eq).2

private lemma disagreeSet_dpiEqualityCounterexample :
    disagreeSet dpiEqualityCounterexample.cEnc dpiEqualityCounterexample.cDec = {true} := by
  ext b; cases b <;> simp

/-- Per-example encoder disagreement at `false` equals `1 / 4` in `dpiEqualityCounterexample`. -/
theorem dpiEqualityCounterexample_perExampleEncoderDisagree_false :
    perExampleEncoderDisagree dpiEqualityCounterexample false = 1 / 4 := by
  rw [perExampleEncoderDisagree_def, disagreeSet_dpiEqualityCounterexample]
  change (dpiEqualityKernel false).real {true} = 1 / 4
  rw [dpiEqualityKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true),
    bernoulliMeasure_bool_real_true]

/-- Per-example encoder disagreement at `true` equals `3 / 4` in `dpiEqualityCounterexample`. -/
theorem dpiEqualityCounterexample_perExampleEncoderDisagree_true :
    perExampleEncoderDisagree dpiEqualityCounterexample true = 3 / 4 := by
  rw [perExampleEncoderDisagree_def, disagreeSet_dpiEqualityCounterexample]
  change (dpiEqualityKernel true).real {true} = 3 / 4
  rw [dpiEqualityKernel_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    bernoulliMeasure_bool_real_true]

/-- **Erratum 1 disproof (`cor:dpi-equality`)**: `dpiEqualityCounterexample` attains equality
$d_{\mathrm{bin}}(1 - \mathcal{A} \Vert \bar\eta_p) = \bar\Delta = 0$ with $\mathcal{J}_E = 0$
and $\bar\rho_E = 0$, yet $\eta_q$ is not $p_{\mathrm{data}}$-a.e. constant. -/
theorem dpiEqualityCounterexample_not_ae_const :
    ¬ ∃ c : ℝ, ∀ᵐ x ∂dpiEqualityCounterexample.pData,
      perExampleEncoderDisagree dpiEqualityCounterexample x = c := by
  rintro ⟨c, hc⟩
  rw [dpiEqualityCounterexample_pData, ae_iff] at hc
  have hval : ∀ b : Bool, perExampleEncoderDisagree dpiEqualityCounterexample b = c := by
    intro b; by_contra hne
    have hle := measure_mono (μ := uniformBoolMeasure) (show ({b} : Set Bool) ⊆
      {x | ¬ perExampleEncoderDisagree dpiEqualityCounterexample x = c} from
      fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne)
    rw [hc, nonpos_iff_eq_zero, uniformBoolMeasure_singleton] at hle
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2) hle
  linarith [hval false, hval true, dpiEqualityCounterexample_perExampleEncoderDisagree_false,
    dpiEqualityCounterexample_perExampleEncoderDisagree_true]

end Erratum1

/-! ### Erratum 2: Non-Uniform Marginal Impossibility (`rem:agreement-collapse`,
`app:nonuniform-impossibility`) -/

section Erratum2

/-- Non-uniform probability measure on `Fin 3` with weights `(1/2, 1/3, 1/6)`. -/
noncomputable def nonuniformMarginFin3 : Measure (Fin 3) :=
  fintypeProbMeasure ![(1 / 2 : ℝ), 1 / 3, 1 / 6]
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
theorem nonuniformMarginFin3_def :
    nonuniformMarginFin3 =
      fintypeProbMeasure ![(1 / 2 : ℝ), 1 / 3, 1 / 6]
        (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num) := by rfl
/-- `nonuniformMarginFin3` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureNonuniformMarginFin3 :
    IsProbabilityMeasure nonuniformMarginFin3 := by
  rw [nonuniformMarginFin3_def]; infer_instance

/-- The atom `0` carries mass `1 / 2` under `nonuniformMarginFin3`. -/
theorem nonuniformMarginFin3_real_zero : nonuniformMarginFin3.real {0} = 1 / 2 := by
  rw [nonuniformMarginFin3_def, fintypeProbMeasure_real_singleton]; norm_num

/-- Every atom of `nonuniformMarginFin3` has strictly positive mass. -/
theorem nonuniformMarginFin3_atom_pos (i : Fin 3) : 0 < nonuniformMarginFin3 {i} := by
  rw [nonuniformMarginFin3_def, fintypeProbMeasure_singleton, ENNReal.ofReal_pos]
  fin_cases i <;> norm_num

/-- Every atom of `nonuniformMarginFin3` has mass at most `1 / 2`. -/
theorem nonuniformMarginFin3_real_le_half (i : Fin 3) :
    nonuniformMarginFin3.real {i} ≤ 1 / 2 := by
  rw [nonuniformMarginFin3_def, fintypeProbMeasure_real_singleton]
  rcases i with ⟨_ | _ | _ | n, hlt⟩ <;> [norm_num; norm_num; norm_num; omega]

/-- **Erratum 2a disproof (`rem:agreement-collapse`, `app:nonuniform-impossibility`)**:
for `nonuniformMarginFin3` with weights `(1/2, 1/3, 1/6)` (all positive and $\le 1/2$), no
derangement $\pi \in S_3$ preserves the decoder marginal on `Fin 3`. -/
theorem snd_permChannel_nonuniformMarginFin3_ne_of_derangement {π : Equiv.Perm (Fin 3)}
    (hπ : ∀ i : Fin 3, π i ≠ i) :
    (permChannel nonuniformMarginFin3 π).snd ≠ nonuniformMarginFin3 := by
  intro heq
  have h0 : nonuniformMarginFin3.real {π.symm 0} = 1 / 2 := by
    rw [← snd_permChannel_real_singleton nonuniformMarginFin3 π 0, heq,
      nonuniformMarginFin3_real_zero]
  have hs0 : π.symm 0 = 0 := by
    rcases h : π.symm 0 with ⟨_ | _ | _ | n, hlt⟩
    · rfl
    · rw [h, nonuniformMarginFin3_def, fintypeProbMeasure_real_singleton] at h0; norm_num at h0
    · rw [h, nonuniformMarginFin3_def, fintypeProbMeasure_real_singleton] at h0; norm_num at h0
    · omega
  exact hπ 0 (π.symm_apply_eq.mp hs0).symm

/-- Non-uniform probability measure on `Fin 2` with weights `(3/4, 1/4)`. -/
noncomputable def nonuniformMarginFin2 : Measure (Fin 2) :=
  fintypeProbMeasure ![(3 / 4 : ℝ), 1 / 4]
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)

theorem nonuniformMarginFin2_def :
    nonuniformMarginFin2 =
      fintypeProbMeasure ![(3 / 4 : ℝ), 1 / 4]
        (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) := by rfl

/-- `nonuniformMarginFin2` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureNonuniformMarginFin2 :
    IsProbabilityMeasure nonuniformMarginFin2 := by
  rw [nonuniformMarginFin2_def]; infer_instance

/-- The atom `0` carries mass `3 / 4` under `nonuniformMarginFin2`. -/
theorem nonuniformMarginFin2_real_zero : nonuniformMarginFin2.real {0} = 3 / 4 := by
  rw [nonuniformMarginFin2_def, fintypeProbMeasure_real_singleton]; norm_num

/-- At most one atom of `nonuniformMarginFin2` exceeds mass `1 / 2`. -/
theorem nonuniformMarginFin2_at_most_one_gt_half :
    ∀ i j : Fin 2, 1 / 2 < nonuniformMarginFin2.real {i} →
      1 / 2 < nonuniformMarginFin2.real {j} → i = j := by
  intro i j hi hj
  rw [nonuniformMarginFin2_def, fintypeProbMeasure_real_singleton] at hi hj
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> linarith

/-- **Erratum 2b disproof (`rem:agreement-collapse`, `app:nonuniform-impossibility`)**:
`nonuniformMarginFin2` satisfies "at most one $p_i > 1/2$", yet every probability coupling
$P$ on `Fin 2 × Fin 2` with marginals `(nonuniformMarginFin2, nonuniformMarginFin2)` satisfies
$1/2 \le \mathcal{A}(P)$ (hence $\mathcal{A}(P) \ne 0$). -/
theorem half_le_tableAgreement_of_marginals_eq_nonuniformMarginFin2
    (P : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure P]
    (hfst : P.fst = nonuniformMarginFin2) (hsnd : P.snd = nonuniformMarginFin2) :
    1 / 2 ≤ tableAgreement P := by
  have h := two_mul_measureReal_sub_one_le_tableAgreement P hfst hsnd 0
  rw [nonuniformMarginFin2_real_zero] at h; linarith

/-- Every identical-marginal coupling of `nonuniformMarginFin2` has nonzero table agreement. -/
theorem tableAgreement_ne_zero_of_marginals_eq_nonuniformMarginFin2
    (P : Measure (Fin 2 × Fin 2)) [IsProbabilityMeasure P]
    (hfst : P.fst = nonuniformMarginFin2) (hsnd : P.snd = nonuniformMarginFin2) :
    tableAgreement P ≠ 0 := by
  linarith [half_le_tableAgreement_of_marginals_eq_nonuniformMarginFin2 P hfst hsnd]

end Erratum2

/-! ### Erratum 3: Sufficient-Statistic Alignment and Perturbation Converse
(`prop:suff-stat`, `cor:cluster-agnostic`, `prop:sufficient-statistic`(d)) -/

section Erratum3

/-- Scalar logistic sigmoid $d(z) = (1 + e^{-z})^{-1}$. -/
noncomputable def sigmoidScalar (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

theorem sigmoidScalar_def : sigmoidScalar = fun z ↦ (1 + Real.exp (-z))⁻¹ := by rfl

@[simp] theorem sigmoidScalar_apply (z : ℝ) :
    sigmoidScalar z = (1 + Real.exp (-z))⁻¹ := by rfl

/-- The scalar logistic sigmoid is strictly increasing. -/
theorem strictMono_sigmoidScalar : StrictMono sigmoidScalar := by
  intro a b hab; rw [sigmoidScalar_apply, sigmoidScalar_apply]
  exact inv_strictAnti₀ (by positivity) (by linarith [Real.exp_strictMono (neg_lt_neg hab)])

/-- The scalar logistic sigmoid is injective. -/
theorem injective_sigmoidScalar : Function.Injective sigmoidScalar :=
  strictMono_sigmoidScalar.injective

private lemma half_lt_sigmoidScalar_of_pos {z : ℝ} (hz : 0 < z) : 2⁻¹ < sigmoidScalar z := by
  rw [sigmoidScalar_apply]
  have hexp : Real.exp (-z) < 1 := by simpa using Real.exp_strictMono (neg_lt_zero.mpr hz)
  exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr (by linarith)

/-- Measurable equivalence identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def realToEuclid1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) where
  toFun x := !₂[x]
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  measurable_toFun := by
    convert ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)).measurable using 1
    ext x i; fin_cases i; rfl
  measurable_invFun := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

@[simp] theorem realToEuclid1_apply (x : ℝ) : realToEuclid1 x = !₂[x] := by rfl
@[simp] theorem realToEuclid1_symm_apply (z : EuclideanSpace ℝ (Fin 1)) :
    realToEuclid1.symm z = z 0 := by rfl

/-- The 1D Bernoulli sigmoid map is injective. -/
theorem injective_bernoulliSigmoid_fin1 :
    Function.Injective (bernoulliSigmoid (K := 1)) := by
  intro u v huv
  have h0 : sigmoidScalar (u 0) = sigmoidScalar (v 0) := by
    simpa [bernoulliSigmoid_apply, sigmoidScalar_apply] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) huv
  ext i; fin_cases i; exact injective_sigmoidScalar h0

/-- The 1D Bernoulli sigmoid map is measurable. -/
theorem measurable_bernoulliSigmoid_fin1 : Measurable (bernoulliSigmoid (K := 1)) := by
  have hcont : Continuous (bernoulliSigmoid (K := 1)) := by
    rw [bernoulliSigmoid_def]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    have hk := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) k).continuous
    exact ((continuous_const.add (Real.continuous_exp.comp hk.neg)).inv₀
      fun _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le).ne')
  exact hcont.measurable

/-- The 1D Bernoulli logit map is measurable. -/
theorem measurable_bernoulliLogit_fin1 : Measurable (bernoulliLogit (K := 1)) := by
  rw [bernoulliLogit_def]
  have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
  intro i; fin_cases i; exact Real.measurable_log.comp (h0.div (measurable_const.sub h0))

/-- Because `bernoulliLogit` is a measurable left inverse to `bernoulliSigmoid`, the
$\sigma$-algebra generated by $d(Z)$ coincides with the full Borel $\sigma$-algebra on
`EuclideanSpace ℝ (Fin 1)` (hence $p(c \mid z) = p(c \mid d(z))$ for any label $c$). -/
theorem comap_bernoulliSigmoid_fin1_eq :
    MeasurableSpace.comap (bernoulliSigmoid (K := 1))
      (inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 1)))) =
      inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 1))) := by
  refine le_antisymm measurable_bernoulliSigmoid_fin1.comap_le fun s hs ↦ ?_
  refine ⟨bernoulliLogit (K := 1) ⁻¹' s, measurable_bernoulliLogit_fin1 hs, ?_⟩
  ext x; simp [bernoulliLogit_bernoulliSigmoid]

/-- Conditioning on `bernoulliSigmoid ∘ Z` equals conditioning on `Z` in 1D. -/
theorem condExp_comap_bernoulliSigmoid_fin1_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → EuclideanSpace ℝ (Fin 1)) (f : Ω → ℝ) :
    P[f | MeasurableSpace.comap (bernoulliSigmoid (K := 1) ∘ Z)
        (inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 1))))] =
      P[f | MeasurableSpace.comap Z
        (inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 1))))] := by
  rw [← MeasurableSpace.comap_comp, comap_bernoulliSigmoid_fin1_eq]

/-- Cluster means $\mu_0 = -1, \mu_1 = 1$ in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gmm1DMeans : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[-1], !₂[1]]
theorem gmm1DMeans_def : gmm1DMeans = ![!₂[-1], !₂[1]] := by rfl
@[simp] theorem gmm1DMeans_apply (c : Fin 2) : gmm1DMeans c = ![!₂[-1], !₂[1]] c := by rfl

/-- Tied unit covariances $\Sigma_0 = \Sigma_1 = 1$ in `Matrix (Fin 1) (Fin 1) ℝ`. -/
noncomputable def gmm1DCovs : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
theorem gmm1DCovs_def : gmm1DCovs = fun _ ↦ 1 := by rfl
@[simp] theorem gmm1DCovs_apply (c : Fin 2) : gmm1DCovs c = 1 := by rfl

/-- Asymmetric mixture priors $\pi_0 = 3/4, \pi_1 = 1/4$. -/
noncomputable def gmm1DWeights : Fin 2 → ℝ := ![3 / 4, 1 / 4]
theorem gmm1DWeights_def : gmm1DWeights = ![3 / 4, 1 / 4] := by rfl
@[simp] theorem gmm1DWeights_apply (c : Fin 2) : gmm1DWeights c = ![3 / 4, 1 / 4] c := by rfl

/-- Decoder prototypes $d_c = \sigma(\mu_c)$ for $c \in \{0, 1\}$. -/
noncomputable def gmm1DDecPrototypes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun c ↦ bernoulliSigmoid (gmm1DMeans c)
theorem gmm1DDecPrototypes_def :
    gmm1DDecPrototypes = fun c ↦ bernoulliSigmoid (gmm1DMeans c) := by rfl
@[simp] theorem gmm1DDecPrototypes_apply (c : Fin 2) :
    gmm1DDecPrototypes c = bernoulliSigmoid (![!₂[-1], !₂[1]] c) := by rfl

/-- The threshold `2⁻¹ * Real.log 3` is strictly positive. -/
theorem half_log_three_pos : 0 < 2⁻¹ * Real.log 3 :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

private lemma gmm1D_gaussianMixEnergy_lt {z : ℝ} (hz : z < 2⁻¹ * Real.log 3) :
    gaussianMixEnergy gmm1DMeans gmm1DCovs gmm1DWeights 0 (!₂[z]) <
      gaussianMixEnergy gmm1DMeans gmm1DCovs gmm1DWeights 1 (!₂[z]) := by
  have he (c : Fin 2) (s : ℝ) (hm : gmm1DMeans c = !₂[s]) :
      gaussianMixEnergy gmm1DMeans gmm1DCovs gmm1DWeights c (!₂[z]) =
        2⁻¹ * (z - s) ^ 2 - Real.log (gmm1DWeights c) := by
    rw [gaussianMixEnergy_apply, gmm1DCovs_apply, hm, mahalanobisSq_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Matrix.det_one, Real.log_one]
    simp
  rw [he 0 (-1) rfl, he 1 1 rfl]
  have hlog : Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  simp only [gmm1DWeights_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

private lemma gmm1D_bregmanDivergence_lt {z : ℝ} (hz : 0 < z) :
    bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid (!₂[z])) (gmm1DDecPrototypes 1) <
      bregmanDivergence bernoulliNegEntropy (bernoulliSigmoid (!₂[z]))
        (gmm1DDecPrototypes 0) := by
  simp only [gmm1DDecPrototypes_def, ← bregmanDivergence_bernoulliDualPot_eq_bernoulliNegEntropy]
  rw [(hasGradientAt_bernoulliDualPot (!₂[z])).hasFDerivAt.bregmanDivergence_eq (gmm1DMeans 1),
    (hasGradientAt_bernoulliDualPot (!₂[z])).hasFDerivAt.bregmanDivergence_eq (gmm1DMeans 0),
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
  have hdual1 : bernoulliDualPot (gmm1DMeans 1) = Real.log (1 + Real.exp 1) := by
    rw [bernoulliDualPot_apply, Fin.sum_univ_one]; simp
  have hdual0 : bernoulliDualPot (gmm1DMeans 0) = Real.log (1 + Real.exp (-1)) := by
    rw [bernoulliDualPot_apply, Fin.sum_univ_one]; simp
  have hlog : Real.log (1 + Real.exp 1) = 1 + Real.log (1 + Real.exp (-1)) := by
    have hexp : 1 + Real.exp 1 = Real.exp 1 * (1 + Real.exp (-1)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [hexp, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hin (c : Fin 2) : ⟪bernoulliSigmoid (!₂[z]), gmm1DMeans c - !₂[z]⟫_ℝ =
      sigmoidScalar z * (gmm1DMeans c 0 - z) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [bernoulliSigmoid_apply, sigmoidScalar_apply]; ring
  rw [hdual1, hdual0, hlog, hin 1, hin 0]
  simp only [gmm1DMeans_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    PiLp.toLp_apply]
  linarith [half_lt_sigmoidScalar_of_pos hz]

/-- On `(0, (log 3) / 2)`, the 1D GMM encoder assigns code `0` while the Bernoulli-Bregman
decoder assigns code `1`. -/
theorem gmm1D_codeMaps_disagree_on_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) (2⁻¹ * Real.log 3)) :
    encoderCodeMap gmm1DMeans gmm1DCovs gmm1DWeights (!₂[z]) = 0 ∧
      decoderCodeMap bernoulliNegEntropy gmm1DDecPrototypes bernoulliSigmoid (!₂[z]) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [encoderCodeMap_apply]
    exact genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ by
      fin_cases j <;> [exact absurd rfl hj; exact gmm1D_gaussianMixEnergy_lt hz.2]
  · rw [decoderCodeMap_apply]
    exact genVoronoiAssign_eq_of_strict _ _ fun j hj ↦ by
      fin_cases j <;> [exact gmm1D_bregmanDivergence_lt hz.1; exact absurd rfl hj]

/-- 1D two-component Gaussian mixture measure
$\frac{3}{4}\mathcal{N}(-1, 1) + \frac{1}{4}\mathcal{N}(1, 1)$ on `ℝ`. -/
noncomputable def gmm1DMeasure : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • gaussianReal (-1) 1 + ENNReal.ofReal (1 / 4) • gaussianReal 1 1

theorem gmm1DMeasure_def :
    gmm1DMeasure =
      ENNReal.ofReal (3 / 4) • gaussianReal (-1) 1 +
        ENNReal.ofReal (1 / 4) • gaussianReal 1 1 := by rfl

/-- `gmm1DMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGmm1DMeasure : IsProbabilityMeasure gmm1DMeasure := by
  refine ⟨?_⟩
  rw [gmm1DMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `gmm1DMeasure` assigns strictly positive probability to `(0, (log 3) / 2)`. -/
theorem gmm1DMeasure_Ioo_pos : 0 < gmm1DMeasure (Set.Ioo (0 : ℝ) (2⁻¹ * Real.log 3)) := by
  have hvol : 0 < volume (Set.Ioo (0 : ℝ) (2⁻¹ * Real.log 3)) :=
    isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr half_log_three_pos)
  have hg : 0 < gaussianReal (-1) 1 (Set.Ioo (0 : ℝ) (2⁻¹ * Real.log 3)) :=
    pos_iff_ne_zero.mpr fun h0 ↦ hvol.ne' (gaussianReal_absolutelyContinuous' (-1) one_ne_zero h0)
  rw [gmm1DMeasure_def, add_apply, smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hg.ne')
    le_self_add

private noncomputable def gmm1DCompKernel : Kernel (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  Kernel.ofFunOfCountable fun c ↦
    (gaussianReal (if c = 0 then -1 else 1) 1).map realToEuclid1

private instance instIsMarkovKernelGmm1DCompKernel : IsMarkovKernel gmm1DCompKernel :=
  ⟨fun c ↦ by
    dsimp only [gmm1DCompKernel, Kernel.ofFunOfCountable]; simp only [Kernel.coe_mk]
    have := realToEuclid1.measurable.aemeasurable (μ := gaussianReal (if c = 0 then -1 else 1) 1)
    infer_instance⟩

/-- Concrete 1D Gaussian-mixture `VAECodebookSystem` realizing `gmm1DMeasure` with exact
posterior matching ($q_\phi = p_\theta$), Mahalanobis `encoderCodeMap`, and Bernoulli-Bregman
`decoderCodeMap` under the injective sigmoid decoder. -/
noncomputable def gmm1DCodebookSystem :
    VAECodebookSystem (Fin 2) (EuclideanSpace ℝ (Fin 1)) (Fin 2) where
  pData := nonuniformMarginFin2
  qEnc := gmm1DCompKernel
  pPost := gmm1DCompKernel
  cEnc := encoderCodeMap gmm1DMeans gmm1DCovs gmm1DWeights
  cDec := decoderCodeMap bernoulliNegEntropy gmm1DDecPrototypes bernoulliSigmoid
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_encoderCodeMap gmm1DMeans gmm1DCovs gmm1DWeights
  measurable_cDec := measurable_decoderCodeMap_bernoulli gmm1DDecPrototypes
    measurable_bernoulliSigmoid_fin1

/-- The encoder and model posterior kernels coincide in `gmm1DCodebookSystem`. -/
theorem gmm1DCodebookSystem_qEnc_eq_pPost :
    gmm1DCodebookSystem.qEnc = gmm1DCodebookSystem.pPost := by rfl
@[simp] theorem gmm1DCodebookSystem_cEnc_apply (z : EuclideanSpace ℝ (Fin 1)) :
    gmm1DCodebookSystem.cEnc z = encoderCodeMap gmm1DMeans gmm1DCovs gmm1DWeights z := by rfl
@[simp] theorem gmm1DCodebookSystem_cDec_apply (z : EuclideanSpace ℝ (Fin 1)) :
    gmm1DCodebookSystem.cDec z =
      decoderCodeMap bernoulliNegEntropy gmm1DDecPrototypes bernoulliSigmoid z := by rfl

/-- The average variational gap of `gmm1DCodebookSystem` vanishes. -/
theorem gmm1DCodebookSystem_avgVariationalGap :
    avgVariationalGap gmm1DCodebookSystem.pData gmm1DCodebookSystem.qEnc
      gmm1DCodebookSystem.pPost = 0 := by
  rw [avgVariationalGap_def,
    show (fun x ↦ variationalGap gmm1DCodebookSystem.qEnc
      gmm1DCodebookSystem.pPost x) = fun _ ↦ 0 from funext fun x ↦ by
        rw [variationalGap_def]; exact klDiv_self (gmm1DCompKernel x),
    lintegral_zero]

/-- The aggregate encoder posterior of `gmm1DCodebookSystem` is the pushforward of
`gmm1DMeasure` to `EuclideanSpace ℝ (Fin 1)`. -/
theorem gmm1DCodebookSystem_aggEncoder :
    aggEncoder gmm1DCodebookSystem = gmm1DMeasure.map realToEuclid1 := by
  ext s hs
  rw [aggEncoder_def, Measure.bind_apply hs gmm1DCodebookSystem.qEnc.aemeasurable,
    lintegral_fintype, Fin.sum_univ_two, Measure.map_apply realToEuclid1.measurable hs,
    gmm1DMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have h0 : nonuniformMarginFin2 {0} = ENNReal.ofReal (3 / 4) := by
    rw [nonuniformMarginFin2_def, fintypeProbMeasure_singleton]; norm_num
  have h1 : nonuniformMarginFin2 {1} = ENNReal.ofReal (1 / 4) := by
    rw [nonuniformMarginFin2_def, fintypeProbMeasure_singleton]; norm_num
  change gmm1DCompKernel 0 s * nonuniformMarginFin2 {0} +
      gmm1DCompKernel 1 s * nonuniformMarginFin2 {1} = _
  rw [h0, h1]
  simp only [gmm1DCompKernel, Kernel.ofFunOfCountable, Kernel.coe_mk, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, Measure.map_apply realToEuclid1.measurable hs]
  ring

/-- **Erratum 3a disproof (`prop:suff-stat`, `cor:cluster-agnostic`)**: even when the decoder
map `bernoulliSigmoid` is injective (hence sufficient for $c$) and $q_\phi = p_\theta$,
`gmm1DCodebookSystem` has strictly sub-unit agreement `codebookAgreement < 1`. -/
theorem gmm1DCodebookSystem_codebookAgreement_lt_one :
    codebookAgreement gmm1DCodebookSystem < 1 := by
  have := isProbabilityMeasure_aggEncoder gmm1DCodebookSystem
  let I : Set ℝ := Set.Ioo (0 : ℝ) (2⁻¹ * Real.log 3)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := realToEuclid1 '' I
  have hS_meas : MeasurableSet S :=
    realToEuclid1.measurableEmbedding.measurableSet_image.mpr measurableSet_Ioo
  have hS_sub : S ⊆ disagreeSet gmm1DCodebookSystem.cEnc gmm1DCodebookSystem.cDec := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_disagreeSet_iff, realToEuclid1_apply, gmm1DCodebookSystem_cEnc_apply,
      gmm1DCodebookSystem_cDec_apply, (gmm1D_codeMaps_disagree_on_Ioo hz).1,
      (gmm1D_codeMaps_disagree_on_Ioo hz).2]
    exact Fin.zero_ne_one
  have hS_pos : 0 < (aggEncoder gmm1DCodebookSystem) S := by
    rw [gmm1DCodebookSystem_aggEncoder, Measure.map_apply realToEuclid1.measurable hS_meas]
    dsimp only [S]; rw [Set.preimage_image_eq I realToEuclid1.injective]
    exact gmm1DMeasure_Ioo_pos
  have hdis_pos : 0 < interCodeInterference gmm1DCodebookSystem := by
    rw [interCodeInterference_def, Measure.real]
    exact ENNReal.toReal_pos (lt_of_lt_of_le hS_pos (measure_mono hS_sub)).ne'
      (measure_ne_top _ _)
  linarith [codebookAgreement_add_interference gmm1DCodebookSystem]

/-- Concrete `VAECodebookSystem Bool Bool (Fin 2)` with identical code maps
($c^\star_{\mathrm{enc}} = c^\star_{\mathrm{dec}}$, hence $\mathcal{A} = 1$, $E = \emptyset$)
and positive variational gap $\bar\Delta > 0$, exhibiting $\bar\rho_E > 0$. This refutes the
standalone inference $\mathcal{A} = 1 \Rightarrow \bar\rho_E = 0$ outside the $\bar\Delta = 0$
functional-optimum regime of Lemma `lem:joint-stationary`. -/
noncomputable def perfectAgreementPosResidualSystem : VAECodebookSystem Bool Bool (Fin 2) where
  pData := uniformBoolMeasure
  qEnc := Kernel.const Bool (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
  pPost := Kernel.const Bool (bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩)
  cEnc b := if b then 1 else 0
  cDec b := if b then 1 else 0
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_of_countable _
  measurable_cDec := measurable_of_countable _

/-- The encoder and decoder code maps coincide in `perfectAgreementPosResidualSystem`. -/
theorem perfectAgreementPosResidualSystem_cEnc_eq_cDec :
    perfectAgreementPosResidualSystem.cEnc = perfectAgreementPosResidualSystem.cDec := by rfl

/-- The disagreement event of `perfectAgreementPosResidualSystem` is empty. -/
theorem perfectAgreementPosResidualSystem_disagreeSet :
    disagreeSet perfectAgreementPosResidualSystem.cEnc
      perfectAgreementPosResidualSystem.cDec = ∅ := by
  ext b; simp [perfectAgreementPosResidualSystem_cEnc_eq_cDec]

/-- `perfectAgreementPosResidualSystem` attains unit codebook agreement $\mathcal{A} = 1$. -/
theorem perfectAgreementPosResidualSystem_codebookAgreement :
    codebookAgreement perfectAgreementPosResidualSystem = 1 := by
  have := isProbabilityMeasure_aggEncoder perfectAgreementPosResidualSystem
  rw [codebookAgreement_def,
    show agreeSet perfectAgreementPosResidualSystem.cEnc perfectAgreementPosResidualSystem.cDec =
      Set.univ from by ext b; simp [perfectAgreementPosResidualSystem_cEnc_eq_cDec],
    probReal_univ]

/-- The average variational gap of `perfectAgreementPosResidualSystem` is strictly positive. -/
theorem perfectAgreementPosResidualSystem_avgVariationalGap_pos :
    0 < avgVariationalGap perfectAgreementPosResidualSystem.pData
      perfectAgreementPosResidualSystem.qEnc perfectAgreementPosResidualSystem.pPost := by
  have heq : avgVariationalGap perfectAgreementPosResidualSystem.pData
      perfectAgreementPosResidualSystem.qEnc perfectAgreementPosResidualSystem.pPost =
      binaryKL ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩ := by
    rw [avgVariationalGap_def,
      show (fun x ↦ variationalGap perfectAgreementPosResidualSystem.qEnc
        perfectAgreementPosResidualSystem.pPost x) =
        fun _ ↦ binaryKL ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩ from
        funext fun x ↦ by rw [variationalGap_def, binaryKL_def]; rfl,
      lintegral_const]
    change _ * uniformBoolMeasure Set.univ = _
    rw [measure_univ, mul_one]
  rw [heq, pos_iff_ne_zero]
  intro h0; rw [binaryKL_eq_zero_iff] at h0
  have := congrArg Subtype.val h0; norm_num at this

/-- **Erratum 3b disproof (`prop:suff-stat`, `cor:cluster-agnostic`)**: $\mathcal{A} = 1$ does
not force $\bar\rho_E = 0$ when $\bar\Delta > 0$. -/
theorem perfectAgreementPosResidualSystem_eventFiberResidual_pos :
    0 < eventFiberResidual perfectAgreementPosResidualSystem := by
  have hdec := avgVariationalGap_eq_codebook_decomp perfectAgreementPosResidualSystem
  have hmodel : avgModelDisagree perfectAgreementPosResidualSystem = 0 := by
    rw [avgModelDisagree_def,
      show perExampleModelDisagree perfectAgreementPosResidualSystem = fun _ ↦ 0 from
        funext fun x ↦ by rw [perExampleModelDisagree_def,
          perfectAgreementPosResidualSystem_disagreeSet, measureReal_empty],
      integral_zero]
  have h0 : (⟨1 - codebookAgreement perfectAgreementPosResidualSystem,
      one_sub_agreement_mem_Icc perfectAgreementPosResidualSystem⟩ : unitInterval) = 0 :=
    Subtype.ext (by simp [perfectAgreementPosResidualSystem_codebookAgreement])
  have h1 : (⟨avgModelDisagree perfectAgreementPosResidualSystem,
      avgModelDisagree_mem_Icc perfectAgreementPosResidualSystem⟩ : unitInterval) = 0 :=
    Subtype.ext hmodel
  have hJ : eventJensenSlack perfectAgreementPosResidualSystem = 0 := by
    refine (eventJensenSlack_eq_zero_iff perfectAgreementPosResidualSystem ?_).mpr (Or.inl ?_)
    · rw [h0, h1, binaryKL_self]; exact ENNReal.zero_ne_top
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [perExampleEncoderDisagree_def, perExampleModelDisagree_def,
        perfectAgreementPosResidualSystem_disagreeSet, measureReal_empty, measureReal_empty]
  rw [h0, h1, binaryKL_self, hJ, zero_add, zero_add] at hdec
  rw [← hdec]
  exact perfectAgreementPosResidualSystem_avgVariationalGap_pos

/-- The disagreement-event fiber residual of `perfectAgreementPosResidualSystem` is nonzero. -/
theorem perfectAgreementPosResidualSystem_eventFiberResidual_ne_zero :
    eventFiberResidual perfectAgreementPosResidualSystem ≠ 0 :=
  perfectAgreementPosResidualSystem_eventFiberResidual_pos.ne'

/-- Deterministic 3-to-2 decoder map $d : \mathrm{Fin}\, 3 \to \mathrm{Bool}$ merging latent
states `0` and `1` into `false` while mapping `2` to `true`. -/
def perturbedBayesDecoder (z : Fin 3) : Bool := decide (z = 2)
theorem perturbedBayesDecoder_def :
    perturbedBayesDecoder = fun z : Fin 3 ↦ decide (z = 2) := by rfl
@[simp] theorem perturbedBayesDecoder_apply (z : Fin 3) :
    perturbedBayesDecoder z = decide (z = 2) := by rfl

/-- Joint probability weights on `Bool × Fin 3` for class prior $\Pr[C = \mathrm{true}] = \pi'$:
conditional on $C = \mathrm{true}$, $Z$ has weights $(1/2, 1/4, 1/4)$; conditional on
$C = \mathrm{false}$, $Z$ has weights $(1/8, 1/8, 3/4)$. -/
noncomputable def perturbedBayesWeight (π' : ℝ) (p : Bool × Fin 3) : ℝ :=
  if p.1 then (![(1 / 2 : ℝ), 1 / 4, 1 / 4] p.2) * π'
  else (![(1 / 8 : ℝ), 1 / 8, 3 / 4] p.2) * (1 - π')

theorem perturbedBayesWeight_def (π' : ℝ) :
    perturbedBayesWeight π' = fun p : Bool × Fin 3 ↦
      if p.1 then (![(1 / 2 : ℝ), 1 / 4, 1 / 4] p.2) * π'
      else (![(1 / 8 : ℝ), 1 / 8, 3 / 4] p.2) * (1 - π') := by rfl

@[simp] theorem perturbedBayesWeight_apply (π' : ℝ) (p : Bool × Fin 3) :
    perturbedBayesWeight π' p =
      if p.1 then (![(1 / 2 : ℝ), 1 / 4, 1 / 4] p.2) * π'
      else (![(1 / 8 : ℝ), 1 / 8, 3 / 4] p.2) * (1 - π') := by rfl

private lemma sum_bool_fin3 (f : Bool × Fin 3 → ℝ) :
    (∑ p : Bool × Fin 3, f p) =
      f (false, 0) + f (false, 1) + f (false, 2) +
        (f (true, 0) + f (true, 1) + f (true, 2)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]; ring

/-- Every joint probability weight `perturbedBayesWeight π' p` is nonnegative for
`π' ∈ (1/3, 2/3)`. -/
lemma perturbedBayesWeight_nonneg {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (p : Bool × Fin 3) : 0 ≤ perturbedBayesWeight π' p := by
  rcases p with ⟨c, z⟩
  cases c <;> fin_cases z <;> simp [perturbedBayesWeight_apply] <;> nlinarith [hπ.1, hπ.2]

/-- The joint weights `perturbedBayesWeight π'` sum to `1` over `Bool × Fin 3`. -/
lemma perturbedBayesWeight_sum (π' : ℝ) :
    ∑ p : Bool × Fin 3, perturbedBayesWeight π' p = 1 := by
  rw [sum_bool_fin3]
  simp only [perturbedBayesWeight_apply, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

/-- Joint probability measure $P_{\pi'}$ of $(C, Z)$ on `Bool × Fin 3` for
$\pi' \in (1/3, 2/3)$. -/
noncomputable def perturbedBayesJoint {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Measure (Bool × Fin 3) :=
  fintypeProbMeasure (perturbedBayesWeight π')
    (perturbedBayesWeight_nonneg hπ) (perturbedBayesWeight_sum π')

theorem perturbedBayesJoint_def {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    perturbedBayesJoint hπ =
      fintypeProbMeasure (perturbedBayesWeight π')
        (perturbedBayesWeight_nonneg hπ) (perturbedBayesWeight_sum π') := by rfl

/-- `perturbedBayesJoint hπ` is a probability measure on `Bool × Fin 3`. -/
instance instIsProbabilityMeasurePerturbedBayesJoint {π' : ℝ}
    (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    IsProbabilityMeasure (perturbedBayesJoint hπ) := by
  rw [perturbedBayesJoint_def]; infer_instance

/-- Regular conditional posterior kernel $p_{\pi'}(c \mid z)$ on `Fin 3` into `Bool`. -/
noncomputable def perturbedEncoderPosterior {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Kernel (Fin 3) Bool :=
  ((perturbedBayesJoint hπ).map Prod.swap).countableCondKernel

theorem perturbedEncoderPosterior_def {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    perturbedEncoderPosterior hπ =
      ((perturbedBayesJoint hπ).map Prod.swap).countableCondKernel := by rfl

/-- Regular conditional posterior kernel $p_{\pi'}(c \mid d(z))$ on `Bool` into `Bool`. -/
noncomputable def perturbedDecoderPosterior {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    Kernel Bool Bool :=
  ((perturbedBayesJoint hπ).map fun p ↦ (perturbedBayesDecoder p.2, p.1)).countableCondKernel

theorem perturbedDecoderPosterior_def {π' : ℝ} (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    perturbedDecoderPosterior hπ =
      ((perturbedBayesJoint hπ).map
        fun p ↦ (perturbedBayesDecoder p.2, p.1)).countableCondKernel := by rfl

private lemma map_real_singleton_fintype {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → β) (b : β) :
    (μ.map f).real {b} = ∑ a : α, if f a = b then μ.real {a} else 0 := by
  have hpre : f ⁻¹' ({b} : Set β) = ⋃ a : α, if f a = b then ({a} : Set α) else ∅ := by
    ext a; by_cases h : f a = b <;> simp [h]
  have hdisj : Pairwise fun a₁ a₂ : α ↦
      Disjoint (if f a₁ = b then ({a₁} : Set α) else ∅)
        (if f a₂ = b then ({a₂} : Set α) else ∅) := by
    intro a₁ a₂ hne; by_cases h1 : f a₁ = b <;> by_cases h2 : f a₂ = b <;> simp [h1, h2, hne]
  have hm : ∀ a : α, MeasurableSet (if f a = b then ({a} : Set α) else ∅) := fun a ↦ by
    by_cases h : f a = b <;> simp [h]
  rw [Measure.real, Measure.map_apply (measurable_of_finite f) (measurableSet_singleton b),
    hpre, ← Measure.real, measureReal_iUnion_fintype hdisj hm]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : f a = b <;> simp [h, Measure.real]

private lemma cond_map_real_singleton {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β] (μ : Measure (Bool × Fin 3))
    [IsFiniteMeasure μ] (f : Bool × Fin 3 → β) (y : β) (c : Bool)
    (hy : (∑ p : Bool × Fin 3, if f p = y then μ.real {p} else 0) ≠ 0) :
    ((μ.map fun p ↦ (f p, p.1)).countableCondKernel y).real {c} =
      (∑ p : Bool × Fin 3, if (f p, p.1) = (y, c) then μ.real {p} else 0) /
        (∑ p : Bool × Fin 3, if f p = y then μ.real {p} else 0) := by
  let g : Bool × Fin 3 → β × Bool := fun p ↦ (f p, p.1)
  have hfst : (μ.map g).fst.real {y} =
      ∑ p : Bool × Fin 3, if f p = y then μ.real {p} else 0 := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_finite g),
      map_real_singleton_fintype]; rfl
  have hy0 : (μ.map g).fst {y} ≠ 0 := fun h ↦ by
    rw [Measure.real, h, ENNReal.toReal_zero] at hfst; exact hy hfst.symm
  rw [Measure.real, Measure.countableCondKernel_apply_of_ne_zero hy0 {c},
    Set.singleton_prod_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm,
    ← div_eq_mul_inv]
  change (μ.map g).real {(y, c)} / (μ.map g).fst.real {y} = _
  rw [map_real_singleton_fintype μ g (y, c), hfst]

private lemma bool_strict_argmax {μ : Measure Bool} {c₀ : Bool}
    (h : μ.real {!c₀} < μ.real {c₀}) :
    ∀ c : Bool, c ≠ c₀ → μ.real {c} < μ.real {c₀} := by
  intro c hc; cases c <;> cases c₀ <;> simp_all

/-- **Erratum 3c disproof (`prop:sufficient-statistic`(d))**: for EVERY perturbed class prior
$\pi' \in (1/3, 2/3)$ around $\pi = 1/2$ and every $z \in \mathrm{Fin}\, 3$, the encoder
posterior $p_{\pi'}(\cdot \mid z)$ and decoder posterior $p_{\pi'}(\cdot \mid d(z))$ share the
same strict unique Bayes MAP class $c_0 \in \mathrm{Bool}$, yet the posterior distributions
$p_{\pi'}(\cdot \mid z)$ and $p_{\pi'}(\cdot \mid d(z))$ differ at $z = 0$ and $z = 1$. -/
theorem perturbedBayes_map_agreement_for_all_perturbations {π' : ℝ}
    (hπ : π' ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (z : Fin 3) :
    (perturbedBayesJoint hπ).fst.real {true} = π' ∧
      (∃ c₀ : Bool,
        (∀ c : Bool, c ≠ c₀ →
          (perturbedEncoderPosterior hπ z).real {c} <
            (perturbedEncoderPosterior hπ z).real {c₀}) ∧
        (∀ c : Bool, c ≠ c₀ →
          (perturbedDecoderPosterior hπ (perturbedBayesDecoder z)).real {c} <
            (perturbedDecoderPosterior hπ (perturbedBayesDecoder z)).real {c₀})) ∧
      perturbedEncoderPosterior hπ 0 ≠
        perturbedDecoderPosterior hπ (perturbedBayesDecoder 0) ∧
      perturbedEncoderPosterior hπ 1 ≠
        perturbedDecoderPosterior hπ (perturbedBayesDecoder 1) := by
  have hwt : ∀ p : Bool × Fin 3, (perturbedBayesJoint hπ).real {p} = perturbedBayesWeight π' p :=
    fun p ↦ by rw [perturbedBayesJoint_def, fintypeProbMeasure_real_singleton]
  have hfst_true : (perturbedBayesJoint hπ).fst.real {true} = π' := by
    rw [Measure.fst, map_real_singleton_fintype, sum_bool_fin3]
    simp only [hwt, perturbedBayesWeight_apply, Bool.false_eq_true, ↓reduceIte]; norm_num; ring
  have henc_val (z₀ : Fin 3) (c : Bool) : (perturbedEncoderPosterior hπ z₀).real {c} =
      match z₀, c with
      | 0, false => (1 / 8 * (1 - π')) / (1 / 8 * (1 - π') + 1 / 2 * π')
      | 0, true => (1 / 2 * π') / (1 / 8 * (1 - π') + 1 / 2 * π')
      | 1, false => (1 / 8 * (1 - π')) / (1 / 8 * (1 - π') + 1 / 4 * π')
      | 1, true => (1 / 4 * π') / (1 / 8 * (1 - π') + 1 / 4 * π')
      | 2, false => (3 / 4 * (1 - π')) / (3 / 4 * (1 - π') + 1 / 4 * π')
      | 2, true => (1 / 4 * π') / (3 / 4 * (1 - π') + 1 / 4 * π') := by
    rw [perturbedEncoderPosterior_def]
    change (((perturbedBayesJoint hπ).map fun p ↦ (p.2, p.1)).countableCondKernel z₀).real {c} = _
    rw [cond_map_real_singleton (perturbedBayesJoint hπ) Prod.snd z₀ c]
    · simp_rw [hwt]; rcases z₀ with ⟨_ | _ | _ | n, hlt⟩
      · have hz : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
        cases c <;> simp [hz, sum_bool_fin3, perturbedBayesWeight_apply]
      · have hz : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
        cases c <;> simp [hz, sum_bool_fin3, perturbedBayesWeight_apply]
      · have hz : (⟨2, hlt⟩ : Fin 3) = 2 := rfl
        cases c <;> simp [hz, sum_bool_fin3, perturbedBayesWeight_apply]
      · omega
    · rw [sum_bool_fin3]; rcases z₀ with ⟨_ | _ | _ | n, hlt⟩
      · have hz : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
        simp [hz, hwt, perturbedBayesWeight_apply]; linarith [hπ.1, hπ.2]
      · have hz : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
        simp [hz, hwt, perturbedBayesWeight_apply]; linarith [hπ.1, hπ.2]
      · have hz : (⟨2, hlt⟩ : Fin 3) = 2 := rfl
        simp [hz, hwt, perturbedBayesWeight_apply]; linarith [hπ.1, hπ.2]
      · omega
  have hdec_val (y₀ c : Bool) : (perturbedDecoderPosterior hπ y₀).real {c} =
      match y₀, c with
      | false, false => (1 / 4 * (1 - π')) / (1 / 4 * (1 - π') + 3 / 4 * π')
      | false, true => (3 / 4 * π') / (1 / 4 * (1 - π') + 3 / 4 * π')
      | true, false => (3 / 4 * (1 - π')) / (3 / 4 * (1 - π') + 1 / 4 * π')
      | true, true => (1 / 4 * π') / (3 / 4 * (1 - π') + 1 / 4 * π') := by
    rw [perturbedDecoderPosterior_def, cond_map_real_singleton (perturbedBayesJoint hπ)
      (fun p ↦ perturbedBayesDecoder p.2) y₀ c]
    · simp_rw [hwt]; cases y₀ <;> cases c <;>
        simp [sum_bool_fin3, perturbedBayesWeight_apply, perturbedBayesDecoder_apply] <;> ring_nf
    · rw [sum_bool_fin3]; cases y₀ <;>
        simp [hwt, perturbedBayesWeight_apply, perturbedBayesDecoder_apply] <;>
        linarith [hπ.1, hπ.2]
  have hdec_f_lt : (perturbedDecoderPosterior hπ false).real {!true} <
      (perturbedDecoderPosterior hπ false).real {true} := by
    rw [Bool.not_true, hdec_val false false, hdec_val false true]
    exact div_lt_div_of_pos_right (by linarith [hπ.1]) (by linarith [hπ.1])
  refine ⟨hfst_true, ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rcases z with ⟨_ | _ | _ | n, hlt⟩
    · have hz : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
      refine ⟨true, bool_strict_argmax ?_, bool_strict_argmax (by simpa [hz] using hdec_f_lt)⟩
      rw [hz, Bool.not_true, henc_val 0 false, henc_val 0 true]
      exact div_lt_div_of_pos_right (by linarith [hπ.1]) (by linarith [hπ.1])
    · have hz : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
      refine ⟨true, bool_strict_argmax ?_, bool_strict_argmax (by simpa [hz] using hdec_f_lt)⟩
      rw [hz, Bool.not_true, henc_val 1 false, henc_val 1 true]
      exact div_lt_div_of_pos_right (by linarith [hπ.1]) (by linarith [hπ.1])
    · have hz : (⟨2, hlt⟩ : Fin 3) = 2 := rfl
      refine ⟨false, bool_strict_argmax ?_, bool_strict_argmax ?_⟩
      · rw [hz, Bool.not_false, henc_val 2 true, henc_val 2 false]
        exact div_lt_div_of_pos_right (by linarith [hπ.2]) (by linarith [hπ.2])
      · rw [hz, Bool.not_false, show perturbedBayesDecoder 2 = true from rfl,
          hdec_val true true, hdec_val true false]
        exact div_lt_div_of_pos_right (by linarith [hπ.2]) (by linarith [hπ.2])
    · omega
  · have h0 := congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
    rw [henc_val 0 true, show perturbedBayesDecoder 0 = false from rfl, hdec_val false true,
      div_eq_div_iff (by linarith [hπ.1]) (by linarith [hπ.1])] at h0
    nlinarith [hπ.1, hπ.2]
  · have h1 := congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
    rw [henc_val 1 true, show perturbedBayesDecoder 1 = false from rfl, hdec_val false true,
      div_eq_div_iff (by linarith [hπ.1]) (by linarith [hπ.1])] at h1
    nlinarith [hπ.1, hπ.2]

end Erratum3

end Papers.arxiv_2605_18846
