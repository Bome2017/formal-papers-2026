module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import Papers.arxiv_2610_16233.Preliminaries

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Generalization Risks and Global Evaluated CMI

This module formalizes the evaluation-vector conditional mutual information (`globalEvaluatedCMI`),
its data-processing dominance by selector CMI (`globalEvaluatedCMI_le_selectorCMI`), combinatorial
$\log \binom{N}{n}$ upper bound, empirical/held-out risks, expected generalization error
(`expectedGenErrorRV`, `expectedGenError`), and held-out unbiasedness under the i.i.d. supersample
protocol (stated on `ProbabilityTheory.populationRisk`) for *Learning Rules, Memorizing Facts: An
Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.evalOutputs`,
  `Papers.arxiv_2610_16233.globalEvaluatedCMI`,
  `Papers.arxiv_2610_16233.globalEvaluatedCMIReal`,
  `Papers.arxiv_2610_16233.globalEvaluatedCMI_le_selectorCMI`,
  `Papers.arxiv_2610_16233.globalEvaluatedCMIReal_le_selectorCMIReal`,
  `Papers.arxiv_2610_16233.globalEvaluatedCMI_le_log_choose`,
  `Papers.arxiv_2610_16233.globalEvaluatedCMI_lt_top`:
  evaluation output vectors $T^N = (q(W, \tilde Z_1), \dots, q(W, \tilde Z_N))$, global evaluated
  CMI $\mathrm{eCMI}^q_\rho(\mathcal A) = I(T^N; K \mid \tilde Z)$, data-processing dominance
  $\mathrm{eCMI}^q_\rho \le \mathrm{CMI}_\rho$, and $\log \binom{N}{n}$ finiteness.
* `Papers.arxiv_2610_16233.empiricalRisk`,
  `Papers.arxiv_2610_16233.heldOutRisk`,
  `Papers.arxiv_2610_16233.expectedGenErrorRV`,
  `Papers.arxiv_2610_16233.expectedGenError`,
  `Papers.arxiv_2610_16233.integral_heldOutRisk_supersample`,
  `Papers.arxiv_2610_16233.expectedGenError_eq_integral_populationRisk_sub`:
  empirical and held-out risks, expected generalization error, and held-out unbiasedness
  $\mathbb E[\hat L_m] = \mathbb E[L_\mu(W)]$ on `ProbabilityTheory.populationRisk`.

## Source correspondence

* `Preliminaries.tex` (Lines 12–17): `evalOutputs`,
  `globalEvaluatedCMI`, `globalEvaluatedCMIReal`, `globalEvaluatedCMI_le_selectorCMI`.
* `CMI_framework.tex` (Lines 11–16): `empiricalRisk`, `heldOutRisk`,
  `expectedGenErrorRV`, `expectedGenError`, `integral_heldOutRisk_supersample`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Evaluation outputs and global evaluated CMI -/

section GlobalEvaluatedCMI

variable {Ω W Z E : Type*}

/-- Full vector of evaluation outputs $T^N(\omega) = (q(W(\omega), \tilde Z(\omega)_i))_{i}$. -/
@[nolint defsWithUnderscore]
def evalOutputs {N : ℕ} (q : W → Z → E) (W_rv : Ω → W) (Z_tilde : Ω → (Fin N → Z)) :
    Ω → (Fin N → E) :=
  fun ω i ↦ q (W_rv ω) (Z_tilde ω i)

/-- Definitional unfolding of `evalOutputs`. -/
theorem evalOutputs_def {N : ℕ} (q : W → Z → E) (W_rv : Ω → W) (Z_tilde : Ω → (Fin N → Z)) :
    evalOutputs q W_rv Z_tilde = fun ω i ↦ q (W_rv ω) (Z_tilde ω i) := by rfl

/-- Evaluation of `evalOutputs q W_rv Z_tilde ω` at coordinate `i`. -/
@[simp, grind =]
theorem evalOutputs_apply {N : ℕ} (q : W → Z → E) (W_rv : Ω → W) (Z_tilde : Ω → (Fin N → Z))
    (ω : Ω) (i : Fin N) :
    evalOutputs q W_rv Z_tilde ω i = q (W_rv ω) (Z_tilde ω i) := by rfl

section MeasurableGlobalCMI

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace E]

/-- Measurability of `evalOutputs q W_rv Z_tilde` when `q.uncurry`, `W_rv`, and `Z_tilde` are
measurable. -/
@[fun_prop]
theorem measurable_evalOutputs {N : ℕ} {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} (hW : Measurable W_rv) {Z_tilde : Ω → (Fin N → Z)} (hZ : Measurable Z_tilde) :
    Measurable (evalOutputs q W_rv Z_tilde) := by
  rw [measurable_pi_iff]
  intro i
  exact hq.comp (hW.prodMk ((measurable_pi_apply i).comp hZ))

/-- Almost-everywhere measurability of `evalOutputs q W_rv Z_tilde`. -/
@[fun_prop]
theorem aemeasurable_evalOutputs {N : ℕ} {P : Measure Ω} {q : W → Z → E}
    (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} (hW : AEMeasurable W_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    AEMeasurable (evalOutputs q W_rv Z_tilde) P := by
  rw [aemeasurable_pi_iff]
  intro i
  exact hq.comp_aemeasurable (hW.prodMk ((measurable_pi_apply i).comp_aemeasurable hZ))

/-- **Global evaluated CMI** $\mathrm{eCMI}^q_\rho(\mathcal A) = I_P(T^N; K \mid \tilde Z)$
in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def globalEvaluatedCMI {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV (evalOutputs q W_rv Z_tilde) U_rv Z_tilde P

omit [MeasurableSpace W] in
/-- Definitional unfolding of `globalEvaluatedCMI`. -/
theorem globalEvaluatedCMI_def {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    globalEvaluatedCMI q W_rv U_rv Z_tilde P =
      condMutualInfoRV (evalOutputs q W_rv Z_tilde) U_rv Z_tilde P := by rfl

/-- Real-valued global evaluated CMI `(globalEvaluatedCMI q W_rv U_rv Z_tilde P).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def globalEvaluatedCMIReal {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (globalEvaluatedCMI q W_rv U_rv Z_tilde P).toReal

omit [MeasurableSpace W] in
/-- Definitional unfolding of `globalEvaluatedCMIReal`. -/
theorem globalEvaluatedCMIReal_def {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    globalEvaluatedCMIReal q W_rv U_rv Z_tilde P =
      (globalEvaluatedCMI q W_rv U_rv Z_tilde P).toReal := by rfl

omit [MeasurableSpace W] in
/-- Nonnegativity of `globalEvaluatedCMIReal`. -/
theorem globalEvaluatedCMIReal_nonneg {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    (q : W → Z → E) (W_rv : Ω → W) (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ globalEvaluatedCMIReal q W_rv U_rv Z_tilde P := ENNReal.toReal_nonneg

/-- Universal combinatorial upper bound $\mathrm{eCMI}^q_\rho \le \log \binom{N}{n}$ in `ℝ≥0∞`. -/
theorem globalEvaluatedCMI_le_log_choose {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    globalEvaluatedCMI q W_rv U_rv Z_tilde P ≤ ENNReal.ofReal (Real.log (Nat.choose N n)) := by
  have hT : AEMeasurable (evalOutputs q W_rv Z_tilde) P := aemeasurable_evalOutputs hq hW hZ
  rw [globalEvaluatedCMI_def, condMutualInfoRV_comm hT hU hZ, ← Selector.card N n]
  exact condMutualInfoRV_fintype_le_log_card hU hT hZ

/-- Finiteness of `globalEvaluatedCMI`. -/
theorem globalEvaluatedCMI_lt_top {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    globalEvaluatedCMI q W_rv U_rv Z_tilde P < ∞ :=
  lt_of_le_of_lt (globalEvaluatedCMI_le_log_choose hq hW hU hZ) ENNReal.ofReal_lt_top

/-- `globalEvaluatedCMI ≠ ∞`. -/
theorem globalEvaluatedCMI_ne_top {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    globalEvaluatedCMI q W_rv U_rv Z_tilde P ≠ ∞ :=
  (globalEvaluatedCMI_lt_top hq hW hU hZ).ne

/-- Real-valued combinatorial upper bound $\mathrm{eCMI}^q_\rho \le \log \binom{N}{n}$. -/
theorem globalEvaluatedCMIReal_le_log_choose {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    globalEvaluatedCMIReal q W_rv U_rv Z_tilde P ≤ Real.log (Nat.choose N n) := by
  have hpos : 1 ≤ (Nat.choose N n : ℝ) := by
    rw [← Selector.card N n]; exact Nat.one_le_cast.mpr Fintype.card_pos
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (globalEvaluatedCMI_le_log_choose hq hW hU hZ)
  rwa [ENNReal.toReal_ofReal (Real.log_nonneg hpos), ← globalEvaluatedCMIReal_def] at h

/-- **Data-processing dominance**:
$\mathrm{eCMI}^q_\rho(\mathcal A) \le \mathrm{CMI}_\rho(\mathcal A)$ in `ℝ≥0∞`. -/
theorem globalEvaluatedCMI_le_selectorCMI {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    globalEvaluatedCMI q W_rv U_rv Z_tilde P ≤ selectorCMI W_rv U_rv Z_tilde P := by
  let f : (Fin N → Z) × W → (Fin N → E) := fun p i ↦ q p.2 (p.1 i)
  have hf : Measurable f := by
    rw [measurable_pi_iff]
    intro i
    exact hq.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  rw [globalEvaluatedCMI_def, selectorCMI_def]
  exact condMutualInfoRV_comp_left_le hf hW hU hZ

/-- Real-valued data-processing dominance
$\mathrm{eCMI}^q_\rho(\mathcal A) \le \mathrm{CMI}_\rho(\mathcal A)$. -/
theorem globalEvaluatedCMIReal_le_selectorCMIReal {N n : ℕ} [Nonempty (Selector N n)]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace E] [Nonempty E]
    {q : W → Z → E} (hq : Measurable (Function.uncurry q))
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    globalEvaluatedCMIReal q W_rv U_rv Z_tilde P ≤ selectorCMIReal W_rv U_rv Z_tilde P := by
  have htop : selectorCMI W_rv U_rv Z_tilde P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (selectorCMI_le_log_choose hW hU hZ)
  rw [globalEvaluatedCMIReal_def, selectorCMIReal_def]
  exact ENNReal.toReal_mono htop (globalEvaluatedCMI_le_selectorCMI hq hW hU hZ)

end MeasurableGlobalCMI

end GlobalEvaluatedCMI

/-! ### 2. Empirical, held-out, and population risks and held-out unbiasedness -/

section Risks

variable {Ω W Z : Type*}

/-- Empirical risk on the selected training indices `u : Selector N n`:
$\hat L_n = \frac{1}{n} \sum_{i \in u} \ell(w, z_i)$. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalRisk {N n : ℕ} (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z)
    (u : Selector N n) : ℝ :=
  (∑ i ∈ (u : Finset (Fin N)), ℓ w (z i)) / (n : ℝ)

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {N n : ℕ} (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z)
    (u : Selector N n) :
    empiricalRisk ℓ w z u = (∑ i ∈ (u : Finset (Fin N)), ℓ w (z i)) / (n : ℝ) := by rfl

/-- Held-out risk on the unselected holdout indices `uᶜ`:
$\hat L_m = \frac{1}{N - n} \sum_{i \notin u} \ell(w, z_i)$. -/
@[nolint defsWithUnderscore]
noncomputable def heldOutRisk {N n : ℕ} (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z)
    (u : Selector N n) : ℝ :=
  (∑ i ∈ (u : Finset (Fin N))ᶜ, ℓ w (z i)) / ((N - n : ℕ) : ℝ)

/-- Definitional unfolding of `heldOutRisk`. -/
theorem heldOutRisk_def {N n : ℕ} (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z)
    (u : Selector N n) :
    heldOutRisk ℓ w z u = (∑ i ∈ (u : Finset (Fin N))ᶜ, ℓ w (z i)) / ((N - n : ℕ) : ℝ) := by rfl

/-- Indicator expansion of `empiricalRisk`. -/
theorem empiricalRisk_eq_sum_indicator {N n : ℕ} (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z)
    (u : Selector N n) :
    empiricalRisk ℓ w z u =
      (∑ i : Fin N, (if membershipIndicator i u then (1 : ℝ) else 0) * ℓ w (z i)) / (n : ℝ) := by
  rw [empiricalRisk_def]
  congr 1
  have h1 : ∑ i ∈ (u : Finset (Fin N)), ℓ w (z i) =
      ∑ i ∈ Finset.univ, if i ∈ (u : Finset (Fin N)) then ℓ w (z i) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i; simp
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ (u : Finset (Fin N)) <;> simp [membershipIndicator_def, hi]

/-- Indicator expansion of `heldOutRisk`. -/
theorem heldOutRisk_eq_sum_indicator {N n : ℕ} (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z)
    (u : Selector N n) :
    heldOutRisk ℓ w z u =
      (∑ i : Fin N, (if membershipIndicator i u then (0 : ℝ) else 1) * ℓ w (z i)) /
        ((N - n : ℕ) : ℝ) := by
  rw [heldOutRisk_def]
  congr 1
  have h1 : ∑ i ∈ (u : Finset (Fin N))ᶜ, ℓ w (z i) =
      ∑ i ∈ Finset.univ, if i ∈ (u : Finset (Fin N))ᶜ then ℓ w (z i) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i; simp
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ (u : Finset (Fin N)) <;> simp [membershipIndicator_def, hi]

/-- Algebraic average decomposition of `heldOutRisk ℓ w z u - empiricalRisk ℓ w z u`:
when `1 ≤ n < N`,
$$\hat L_m - \hat L_n = \frac{N}{N - n}\left(\frac{1}{N} \sum_{i=1}^N \ell(w, z_i) - \hat L_n\right)
= \frac{N}{n}\left(\hat L_m - \frac{1}{N} \sum_{i=1}^N \ell(w, z_i)\right).$$ -/
theorem heldOutRisk_sub_empiricalRisk_eq {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    (ℓ : W → Z → ℝ) (w : W) (z : Fin N → Z) (u : Selector N n) :
    heldOutRisk ℓ w z u - empiricalRisk ℓ w z u =
      (N : ℝ) / ((N - n : ℕ) : ℝ) *
        (((∑ i : Fin N, ℓ w (z i)) / (N : ℝ)) - empiricalRisk ℓ w z u) ∧
      heldOutRisk ℓ w z u - empiricalRisk ℓ w z u =
        (N : ℝ) / (n : ℝ) *
          (heldOutRisk ℓ w z u - ((∑ i : Fin N, ℓ w (z i)) / (N : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hnN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : (N : ℝ) = (n : ℝ) + ((N - n : ℕ) : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hnN.le]
  have hsplit : ∑ i : Fin N, ℓ w (z i) =
      (∑ i ∈ (u : Finset (Fin N)), ℓ w (z i)) +
        (∑ i ∈ (u : Finset (Fin N))ᶜ, ℓ w (z i)) := by
    symm
    exact Finset.sum_add_sum_compl (u : Finset (Fin N)) (fun i ↦ ℓ w (z i))
  rw [heldOutRisk_def, empiricalRisk_def, hsplit]
  constructor
  · field_simp [hn0, hm0, hN0]
    rw [hN_cast]
    ring
  · field_simp [hn0, hm0, hN0]
    rw [hN_cast]
    ring

/-- Boundedness of `empiricalRisk` in `[0, 1]` when `ℓ` takes values in `[0, 1]` and `1 ≤ n`. -/
theorem empiricalRisk_mem_Icc {N n : ℕ} (hn : 1 ≤ n) {ℓ : W → Z → ℝ}
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) (w : W) (z : Fin N → Z) (u : Selector N n) :
    empiricalRisk ℓ w z u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalRisk_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hℓ w (z i)).1) hn_pos.le, ?_⟩
  rw [div_le_one hn_pos]
  calc ∑ i ∈ (u : Finset (Fin N)), ℓ w (z i)
      ≤ ∑ _i ∈ (u : Finset (Fin N)), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hℓ w (z i)).2
    _ = (n : ℝ) := by simp [u.card_val]

/-- Boundedness of `heldOutRisk` in `[0, 1]` when `ℓ` takes values in `[0, 1]` and `n < N`. -/
theorem heldOutRisk_mem_Icc {N n : ℕ} (hnN : n < N) {ℓ : W → Z → ℝ}
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) (w : W) (z : Fin N → Z) (u : Selector N n) :
    heldOutRisk ℓ w z u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [heldOutRisk_def]
  have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hℓ w (z i)).1) hm_pos.le, ?_⟩
  rw [div_le_one hm_pos]
  have hcard : (((u : Finset (Fin N))ᶜ).card : ℝ) = ((N - n : ℕ) : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, u.card_val]
  calc ∑ i ∈ (u : Finset (Fin N))ᶜ, ℓ w (z i)
      ≤ ∑ _i ∈ (u : Finset (Fin N))ᶜ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hℓ w (z i)).2
    _ = ((N - n : ℕ) : ℝ) := by simpa using hcard

section MeasurableRisks

private lemma measurable_populationRisk [MeasurableSpace W] [MeasurableSpace Z]
    (μ : Measure Z) [SFinite μ] {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ)) :
    Measurable (populationRisk μ ℓ) := by
  have hs : StronglyMeasurable (fun p : W × Z ↦ ℓ p.1 p.2) := hℓm.stronglyMeasurable
  simpa only [populationRisk_def] using hs.integral_prod_right'.measurable

private lemma populationRisk_mem_Icc [MeasurableSpace W] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) (w : W) :
    populationRisk μ ℓ w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [populationRisk_apply]
  refine ⟨integral_nonneg fun z ↦ (hℓ w z).1, ?_⟩
  calc ∫ z, ℓ w z ∂μ
      ≤ ∫ _z, (1 : ℝ) ∂μ :=
        integral_mono (Integrable.of_mem_Icc 0 1
          (hℓm.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (Eventually.of_forall fun z ↦ hℓ w z)) (integrable_const 1) (fun z ↦ (hℓ w z).2)
    _ = 1 := by simp

/-- Expected generalization error on an arbitrary joint probability space:
$\mathcal{E} = \mathbb{E}[\hat L_m - \hat L_n] = \mathbb{E}[\hat L_m] - \mathbb{E}[\hat L_n]$. -/
@[nolint defsWithUnderscore]
noncomputable def expectedGenErrorRV [MeasurableSpace Ω] {N n : ℕ} (ℓ : W → Z → ℝ) (W_rv : Ω → W)
    (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z)) (P : Measure Ω) : ℝ :=
  ∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) -
    empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P

/-- Definitional unfolding of `expectedGenErrorRV`. -/
theorem expectedGenErrorRV_def [MeasurableSpace Ω] {N n : ℕ} (ℓ : W → Z → ℝ) (W_rv : Ω → W)
    (U_rv : Ω → Selector N n) (Z_tilde : Ω → (Fin N → Z)) (P : Measure Ω) :
    expectedGenErrorRV ℓ W_rv U_rv Z_tilde P =
      ∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) -
        empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P := by rfl

section SupersampleRisks

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]

/-- Expected generalization error $\mathcal{E}(\mathcal{A})$ for the canonical supersample law
`supersampleMeasure N μ κ` of a randomized learning channel `κ : (Fin n → Z) ↝ W`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedGenError (N : ℕ) {n : ℕ} (μ : Measure Z)
    (κ : Kernel (Fin n → Z) W) (ℓ : W → Z → ℝ) : ℝ :=
  expectedGenErrorRV ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleMeasure N μ κ)

/-- Definitional unfolding of `expectedGenError`. -/
theorem expectedGenError_def (N : ℕ) {n : ℕ} (μ : Measure Z)
    (κ : Kernel (Fin n → Z) W) (ℓ : W → Z → ℝ) :
    expectedGenError N μ κ ℓ =
      expectedGenErrorRV ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleMeasure N μ κ) := by rfl

/-- Measurability of `p ↦ empiricalRisk ℓ (W_rv p) (Z_tilde p) (U_rv p)`. -/
@[fun_prop]
theorem measurable_empiricalRisk {N n : ℕ} {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) {W_rv : Ω → W} (hW : Measurable W_rv)
    {U_rv : Ω → Selector N n} (hU : Measurable U_rv)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : Measurable Z_tilde) :
    Measurable (fun ω ↦ empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) := by
  have heq : (fun ω ↦ empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) =
      fun ω ↦ (∑ i : Fin N, (if membershipIndicator i (U_rv ω) then (1 : ℝ) else 0) *
        ℓ (W_rv ω) (Z_tilde ω i)) / (n : ℝ) := by
    ext ω; exact empiricalRisk_eq_sum_indicator ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)
  rw [heq]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const _
  have hm_ind : Measurable (fun ω ↦ if membershipIndicator i (U_rv ω) then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun u : Selector N n ↦
      if membershipIndicator i u then (1 : ℝ) else 0)).comp hU
  have hm_ell : Measurable (fun ω ↦ ℓ (W_rv ω) (Z_tilde ω i)) :=
    hℓm.comp (hW.prodMk ((measurable_pi_apply i).comp hZ))
  exact hm_ind.mul hm_ell

/-- Measurability of `p ↦ heldOutRisk ℓ (W_rv p) (Z_tilde p) (U_rv p)`. -/
@[fun_prop]
theorem measurable_heldOutRisk {N n : ℕ} {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) {W_rv : Ω → W} (hW : Measurable W_rv)
    {U_rv : Ω → Selector N n} (hU : Measurable U_rv)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : Measurable Z_tilde) :
    Measurable (fun ω ↦ heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) := by
  have heq : (fun ω ↦ heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) =
      fun ω ↦ (∑ i : Fin N, (if membershipIndicator i (U_rv ω) then (0 : ℝ) else 1) *
        ℓ (W_rv ω) (Z_tilde ω i)) / ((N - n : ℕ) : ℝ) := by
    ext ω; exact heldOutRisk_eq_sum_indicator ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)
  rw [heq]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const _
  have hm_ind : Measurable (fun ω ↦ if membershipIndicator i (U_rv ω) then (0 : ℝ) else 1) :=
    (measurable_of_countable (fun u : Selector N n ↦
      if membershipIndicator i u then (0 : ℝ) else 1)).comp hU
  have hm_ell : Measurable (fun ω ↦ ℓ (W_rv ω) (Z_tilde ω i)) :=
    hℓm.comp (hW.prodMk ((measurable_pi_apply i).comp hZ))
  exact hm_ind.mul hm_ell

/-- Almost-everywhere measurability of `empiricalRisk`. -/
theorem aemeasurable_empiricalRisk {N n : ℕ} {P : Measure Ω} {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) {W_rv : Ω → W} (hW : AEMeasurable W_rv P)
    {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    AEMeasurable (fun ω ↦ empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) P := by
  have heq : (fun ω ↦ empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) =
      fun ω ↦ (∑ i : Fin N, (if membershipIndicator i (U_rv ω) then (1 : ℝ) else 0) *
        ℓ (W_rv ω) (Z_tilde ω i)) / (n : ℝ) := by
    ext ω; exact empiricalRisk_eq_sum_indicator ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)
  rw [heq]
  have hsum : AEMeasurable (∑ i : Fin N, fun ω ↦
      (if membershipIndicator i (U_rv ω) then (1 : ℝ) else 0) * ℓ (W_rv ω) (Z_tilde ω i)) P :=
    Finset.aemeasurable_sum Finset.univ fun i _ ↦ by
      have hm_ind : AEMeasurable
          (fun ω ↦ if membershipIndicator i (U_rv ω) then (1 : ℝ) else 0) P :=
        (measurable_of_countable (fun u : Selector N n ↦
          if membershipIndicator i u then (1 : ℝ) else 0)).comp_aemeasurable hU
      have hm_ell : AEMeasurable (fun ω ↦ ℓ (W_rv ω) (Z_tilde ω i)) P :=
        hℓm.comp_aemeasurable (hW.prodMk ((measurable_pi_apply i).comp_aemeasurable hZ))
      exact hm_ind.mul hm_ell
  have hsum' : AEMeasurable (fun ω ↦ ∑ i : Fin N,
      (if membershipIndicator i (U_rv ω) then (1 : ℝ) else 0) * ℓ (W_rv ω) (Z_tilde ω i)) P := by
    convert hsum using 1
    ext ω; simp [Finset.sum_apply]
  exact hsum'.div_const _

/-- Almost-everywhere measurability of `heldOutRisk`. -/
theorem aemeasurable_heldOutRisk {N n : ℕ} {P : Measure Ω} {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) {W_rv : Ω → W} (hW : AEMeasurable W_rv P)
    {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    AEMeasurable (fun ω ↦ heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) P := by
  have heq : (fun ω ↦ heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) =
      fun ω ↦ (∑ i : Fin N, (if membershipIndicator i (U_rv ω) then (0 : ℝ) else 1) *
        ℓ (W_rv ω) (Z_tilde ω i)) / ((N - n : ℕ) : ℝ) := by
    ext ω; exact heldOutRisk_eq_sum_indicator ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)
  rw [heq]
  have hsum : AEMeasurable (∑ i : Fin N, fun ω ↦
      (if membershipIndicator i (U_rv ω) then (0 : ℝ) else 1) * ℓ (W_rv ω) (Z_tilde ω i)) P :=
    Finset.aemeasurable_sum Finset.univ fun i _ ↦ by
      have hm_ind : AEMeasurable
          (fun ω ↦ if membershipIndicator i (U_rv ω) then (0 : ℝ) else 1) P :=
        (measurable_of_countable (fun u : Selector N n ↦
          if membershipIndicator i u then (0 : ℝ) else 1)).comp_aemeasurable hU
      have hm_ell : AEMeasurable (fun ω ↦ ℓ (W_rv ω) (Z_tilde ω i)) P :=
        hℓm.comp_aemeasurable (hW.prodMk ((measurable_pi_apply i).comp_aemeasurable hZ))
      exact hm_ind.mul hm_ell
  have hsum' : AEMeasurable (fun ω ↦ ∑ i : Fin N,
      (if membershipIndicator i (U_rv ω) then (0 : ℝ) else 1) * ℓ (W_rv ω) (Z_tilde ω i)) P := by
    convert hsum using 1
    ext ω; simp [Finset.sum_apply]
  exact hsum'.div_const _

/-- Integrability of `empiricalRisk` on a probability space when `1 ≤ n` and `ℓ` takes values in
`[0, 1]`. -/
theorem integrable_empiricalRisk {N n : ℕ} (hn : 1 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) {W_rv : Ω → W} (hW : AEMeasurable W_rv P)
    {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    Integrable (fun ω ↦ empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) P :=
  Integrable.of_mem_Icc 0 1 (aemeasurable_empiricalRisk hℓm hW hU hZ)
    (Eventually.of_forall fun _ ↦ empiricalRisk_mem_Icc hn hℓ _ _ _)

/-- Integrability of `heldOutRisk` on a probability space when `n < N` and `ℓ` takes values in
`[0, 1]`. -/
theorem integrable_heldOutRisk {N n : ℕ} (hnN : n < N) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) {W_rv : Ω → W} (hW : AEMeasurable W_rv P)
    {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    Integrable (fun ω ↦ heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) P :=
  Integrable.of_mem_Icc 0 1 (aemeasurable_heldOutRisk hℓm hW hU hZ)
    (Eventually.of_forall fun _ ↦ heldOutRisk_mem_Icc hnN hℓ _ _ _)

/-- Difference form $\mathcal E = \mathbb E[\hat L_m] - \mathbb E[\hat L_n]$. -/
theorem expectedGenErrorRV_eq_sub {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : W → Z → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} (hW : AEMeasurable W_rv P) {U_rv : Ω → Selector N n} (hU : AEMeasurable U_rv P)
    {Z_tilde : Ω → (Fin N → Z)} (hZ : AEMeasurable Z_tilde P) :
    expectedGenErrorRV ℓ W_rv U_rv Z_tilde P =
      (∫ ω, heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P) -
        ∫ ω, empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) ∂P :=
  integral_sub (integrable_heldOutRisk hnN hℓm hℓ hW hU hZ)
    (integrable_empiricalRisk hn hℓm hℓ hW hU hZ)

private lemma integral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs_mem : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfs : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
      clear ih hi hfi hf
      induction s using Finset.induction_on with
      | empty => exact integrable_zero X ℝ μ
      | @insert k t hk iht =>
        have hk_int : Integrable (f k) μ := hs_mem k (Finset.mem_insert_self k t)
        have ht_int := iht (fun j hj ↦ hs_mem j (Finset.mem_insert_of_mem hj))
        have hadd : Integrable (fun x ↦ f k x + ∑ j ∈ t, f j x) μ := hk_int.add ht_int
        simpa only [Finset.sum_insert hk] using hadd
    have hsum_eq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum_eq, integral_add hfi hfs, Finset.sum_insert hi, ih hs_mem]

/-- **Held-out unbiasedness**: under `supersampleMeasure N μ κ` with `n < N`, the expected
held-out risk equals the expected population risk:
$$\mathbb E[\hat L_m] = \mathbb E[L_\mu(W)].$$ -/
theorem integral_heldOutRisk_supersample {N n : ℕ} (hnN : n < N)
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p, heldOutRisk ℓ p.2 p.1.1 p.1.2 ∂(supersampleMeasure N μ κ)) =
      ∫ p, populationRisk μ ℓ p.2 ∂(supersampleMeasure N μ κ) := by
  have : IsProbabilityMeasure (uniformSelectorMeasure N n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnN.le
  have : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
    isProbabilityMeasure_supersampleMeasure hnN.le μ κ
  have hint_held : Integrable (fun p : ((Fin N → Z) × Selector N n) × W ↦
      heldOutRisk ℓ p.2 p.1.1 p.1.2) (supersampleMeasure N μ κ) :=
    integrable_heldOutRisk hnN hℓm hℓ measurable_snd.aemeasurable
      (measurable_snd.comp measurable_fst).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable
  have hpop_int : Integrable (fun p : ((Fin N → Z) × Selector N n) × W ↦
      populationRisk μ ℓ p.2) (supersampleMeasure N μ κ) :=
    Integrable.of_mem_Icc 0 1
      ((measurable_populationRisk μ hℓm).comp measurable_snd).aemeasurable
      (Eventually.of_forall fun p ↦ populationRisk_mem_Icc μ hℓm hℓ p.2)
  rw [supersampleMeasure_def] at hint_held hpop_int ⊢
  rw [Measure.integral_compProd hint_held, Measure.integral_compProd hpop_int]
  have hker (z : Fin N → Z) (u : Selector N n) :
      ∫ w, heldOutRisk ℓ w z u ∂(supersampleChannel N κ (z, u)) =
        (∑ i ∈ (u : Finset (Fin N))ᶜ,
          ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u)) / ((N - n : ℕ) : ℝ) := by
    simp_rw [supersampleChannel_apply, heldOutRisk_def, integral_div]
    congr 1
    exact integral_finset_sum_fun ((u : Finset (Fin N))ᶜ) fun i _ ↦ Integrable.of_mem_Icc 0 1
      (hℓm.comp (measurable_id.prodMk measurable_const)).aemeasurable
      (Eventually.of_forall fun w ↦ hℓ w (z i))
  simp_rw [hker]
  let νN : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μ
  have hint_prod : Integrable (fun p : (Fin N → Z) × Selector N n ↦
      (∑ i ∈ (p.2 : Finset (Fin N))ᶜ,
        ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)) / ((N - n : ℕ) : ℝ))
      (νN.prod (uniformSelectorMeasure N n)) := by
    refine Integrable.of_mem_Icc 0 1 ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hf : Measurable (fun p : (Fin N → Z) × Selector N n ↦
          (∑ i ∈ (p.2 : Finset (Fin N))ᶜ,
            ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)) / ((N - n : ℕ) : ℝ)) := by
        have heq : (fun p : (Fin N → Z) × Selector N n ↦
            (∑ i ∈ (p.2 : Finset (Fin N))ᶜ,
              ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)) / ((N - n : ℕ) : ℝ)) =
            fun p ↦ (∑ i : Fin N, (if membershipIndicator i p.2 then (0 : ℝ) else 1) *
              ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)) / ((N - n : ℕ) : ℝ) := by
          ext ⟨z, u⟩
          congr 1
          have h1 : ∑ i ∈ (u : Finset (Fin N))ᶜ, ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u) =
              ∑ i ∈ Finset.univ, if i ∈ (u : Finset (Fin N))ᶜ then
                ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u) else 0 := by
            rw [← Finset.sum_filter]
            congr 1
            ext i; simp
          rw [h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ (u : Finset (Fin N)) <;> simp [membershipIndicator_def, hi]
        rw [heq]
        refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const _
        have hm1 : Measurable (fun p : (Fin N → Z) × Selector N n ↦
            if membershipIndicator i p.2 then (0 : ℝ) else 1) :=
          (measurable_of_countable (fun u : Selector N n ↦
            if membershipIndicator i u then (0 : ℝ) else 1)).comp measurable_snd
        have hm2_ker : Measurable (fun q : ((Fin N → Z) × Selector N n) × W ↦
            ℓ q.2 (q.1.1 i)) :=
          hℓm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp
            measurable_fst)))
        have hm2 : Measurable (fun p : (Fin N → Z) × Selector N n ↦
            ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)) := by
          have hkm := hm2_ker.stronglyMeasurable.integral_kernel_prod_right'
            (κ := supersampleChannel N κ)
          simpa only [supersampleChannel_apply] using hkm.measurable
        exact hm1.mul hm2
      exact hf.aemeasurable
    · have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun w ↦ (hℓ w _).1)
        hm_pos.le, ?_⟩
      rw [div_le_one hm_pos]
      have hcard : (((p.2 : Finset (Fin N))ᶜ).card : ℝ) = ((N - n : ℕ) : ℝ) := by
        rw [Finset.card_compl, Fintype.card_fin, p.2.card_val]
      calc ∑ i ∈ (p.2 : Finset (Fin N))ᶜ, ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)
          ≤ ∑ _i ∈ (p.2 : Finset (Fin N))ᶜ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc ∫ w, ℓ w (p.1 i) ∂κ (selectSubtuple p.1 p.2)
                ≤ ∫ _w, (1 : ℝ) ∂κ (selectSubtuple p.1 p.2) :=
                  integral_mono (Integrable.of_mem_Icc 0 1
                    (hℓm.comp (measurable_id.prodMk measurable_const)).aemeasurable
                    (Eventually.of_forall fun w ↦ hℓ w (p.1 i))) (integrable_const 1)
                    (fun w ↦ (hℓ w (p.1 i)).2)
              _ = 1 := by simp
        _ = ((N - n : ℕ) : ℝ) := by simpa using hcard
  rw [integral_prod_symm _ hint_prod]
  have hint_rhs : Integrable (fun p : (Fin N → Z) × Selector N n ↦
      ∫ w, populationRisk μ ℓ w ∂(supersampleChannel N κ) p)
      (νN.prod (uniformSelectorMeasure N n)) := by
    refine Integrable.of_mem_Icc 0 1 ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact ((measurable_populationRisk μ hℓm).stronglyMeasurable.comp_measurable
        measurable_snd).integral_kernel_prod_right'.measurable.aemeasurable
    · refine ⟨integral_nonneg fun w ↦ (populationRisk_mem_Icc μ hℓm hℓ w).1, ?_⟩
      calc ∫ w, populationRisk μ ℓ w ∂(supersampleChannel N κ) p
          ≤ ∫ _w, (1 : ℝ) ∂(supersampleChannel N κ) p :=
            integral_mono (Integrable.of_mem_Icc 0 1
              (measurable_populationRisk μ hℓm).aemeasurable
              (Eventually.of_forall fun w ↦ populationRisk_mem_Icc μ hℓm hℓ w))
              (integrable_const 1) (fun w ↦ (populationRisk_mem_Icc μ hℓm hℓ w).2)
        _ = 1 := by simp
  rw [integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  classical
  let pPred : Fin N → Prop := (· ∈ (u : Finset (Fin N)))
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Z) pPred
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ μ) pPred
  have hcard_p : Fintype.card (Subtype pPred) = n := by
    rw [Fintype.card_of_subtype (u : Finset (Fin N)) (fun _ ↦ Iff.rfl), u.card_val]
  let emb : Fin n ≃ Subtype pPred := by
    refine Equiv.ofBijective (fun i ↦ ⟨(u : Finset (Fin N)).orderEmbOfFin u.card_val i,
      Finset.orderEmbOfFin_mem _ _ i⟩) ?_
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ((u : Finset (Fin N)).orderEmbOfFin u.card_val).injective
      (Subtype.ext_iff.mp hij), by rw [Fintype.card_fin, hcard_p]⟩
  let e_congr : (Subtype pPred → Z) ≃ (Fin n → Z) := Equiv.piCongrLeft (fun _ ↦ Z) emb.symm
  let e_congr_m : (Subtype pPred → Z) ≃ᵐ (Fin n → Z) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Z) emb.symm
  have hsel_eq (z : Fin N → Z) :
      selectSubtuple z u = e_congr (eSplit z).1 := by
    ext i
    have hi : i = emb.symm (emb i) := (emb.symm_apply_apply i).symm
    have hev : (e_congr (eSplit z).1) i =
        (Equiv.piCongrLeft (fun _ ↦ Z) emb.symm (fun s : Subtype pPred ↦ z s.1)) i := rfl
    rw [hev]
    conv_rhs => rw [hi, Equiv.piCongrLeft_apply_apply]
    simp [selectSubtuple_def, emb]
  have hterm_eq (i : Fin N) (hi : i ∈ (u : Finset (Fin N))ᶜ) :
      (∫ z, ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u) ∂νN) =
        ∫ z, ∫ w, populationRisk μ ℓ w ∂κ (selectSubtuple z u) ∂νN := by
    have hnot : ¬ pPred i := Finset.mem_compl.mp hi
    let i_sub : {j // ¬ pPred j} := ⟨i, hnot⟩
    have hf_eq : (fun z : Fin N → Z ↦ ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u)) =
        (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
          ∫ w, ℓ w (q.2 i_sub) ∂κ (e_congr q.1)) ∘ eSplit := by
      ext z; simp [hsel_eq, eSplit, i_sub]
    have hg_eq : (fun z : Fin N → Z ↦ ∫ w, populationRisk μ ℓ w ∂κ (selectSubtuple z u)) =
        (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
          ∫ w, populationRisk μ ℓ w ∂κ (e_congr q.1)) ∘ eSplit := by
      ext z; simp [hsel_eq]
    rw [hf_eq, hg_eq]
    have h1 := hmp.integral_comp'
      (g := fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
        ∫ w, ℓ w (q.2 i_sub) ∂κ (e_congr q.1))
    have h2 := hmp.integral_comp'
      (g := fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
        ∫ w, populationRisk μ ℓ w ∂κ (e_congr q.1))
    dsimp only [Function.comp_def] at h1 h2 ⊢
    change (∫ z, (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
        ∫ w, ℓ w (q.2 i_sub) ∂κ (e_congr q.1)) (eSplit z) ∂νN) =
      ∫ z, (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
        ∫ w, populationRisk μ ℓ w ∂κ (e_congr q.1)) (eSplit z) ∂νN
    rw [h1, h2]
    let κ_split : Kernel ((Subtype pPred → Z) × ({j // ¬ pPred j} → Z)) W :=
      κ.comap (fun p ↦ e_congr p.1) (by
        have hcomp : (fun p : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦ e_congr p.1) =
            e_congr_m ∘ Prod.fst := rfl
        rw [hcomp]
        exact e_congr_m.measurable.comp measurable_fst)
    have : IsMarkovKernel κ_split :=
      Kernel.IsMarkovKernel.comap κ _
    have hint_f : Integrable (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
        ∫ w, ℓ w (q.2 i_sub) ∂κ (e_congr q.1))
        ((@Measure.pi (Subtype pPred) (fun _ ↦ Z) (Subtype.fintype pPred) _ fun _ ↦ μ).prod
          (Measure.pi fun _ ↦ μ)) := by
      refine Integrable.of_mem_Icc 0 1 ?_ (Eventually.of_forall fun q ↦ ?_)
      · have hm_in : Measurable (fun p : ((Subtype pPred → Z) × ({j // ¬ pPred j} → Z)) × W ↦
            ℓ p.2 (p.1.2 i_sub)) :=
          hℓm.comp (measurable_snd.prodMk ((measurable_pi_apply i_sub).comp
            (measurable_snd.comp measurable_fst)))
        have hker_m : Measurable (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
            ∫ w, ℓ w (q.2 i_sub) ∂κ_split q) :=
          (hm_in.stronglyMeasurable.integral_kernel_prod_right' (κ := κ_split)).measurable
        have hker_eq : (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
            ∫ w, ℓ w (q.2 i_sub) ∂κ (e_congr q.1)) =
            fun q ↦ ∫ w, ℓ w (q.2 i_sub) ∂κ_split q := rfl
        rw [hker_eq]
        exact hker_m.aemeasurable
      · refine ⟨integral_nonneg fun w ↦ (hℓ w _).1, ?_⟩
        calc ∫ w, ℓ w (q.2 i_sub) ∂κ (e_congr q.1)
            ≤ ∫ _w, (1 : ℝ) ∂κ (e_congr q.1) :=
              integral_mono (Integrable.of_mem_Icc 0 1
                (hℓm.comp (measurable_id.prodMk measurable_const)).aemeasurable
                (Eventually.of_forall fun w ↦ hℓ w _)) (integrable_const 1)
                (fun w ↦ (hℓ w _).2)
          _ = 1 := by simp
    have hint_g : Integrable (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
        ∫ w, populationRisk μ ℓ w ∂κ (e_congr q.1))
        ((@Measure.pi (Subtype pPred) (fun _ ↦ Z) (Subtype.fintype pPred) _ fun _ ↦ μ).prod
          (Measure.pi fun _ ↦ μ)) := by
      refine Integrable.of_mem_Icc 0 1 ?_ (Eventually.of_forall fun q ↦ ?_)
      · have hker_m : Measurable (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
            ∫ w, populationRisk μ ℓ w ∂κ_split q) :=
          (((measurable_populationRisk μ hℓm).stronglyMeasurable.comp_measurable
            measurable_snd).integral_kernel_prod_right' (κ := κ_split)).measurable
        have hker_eq : (fun q : (Subtype pPred → Z) × ({j // ¬ pPred j} → Z) ↦
            ∫ w, populationRisk μ ℓ w ∂κ (e_congr q.1)) =
            fun q ↦ ∫ w, populationRisk μ ℓ w ∂κ_split q := rfl
        rw [hker_eq]
        exact hker_m.aemeasurable
      · refine ⟨integral_nonneg fun w ↦ (populationRisk_mem_Icc μ hℓm hℓ w).1, ?_⟩
        calc ∫ w, populationRisk μ ℓ w ∂κ (e_congr q.1)
            ≤ ∫ _w, (1 : ℝ) ∂κ (e_congr q.1) :=
              integral_mono (Integrable.of_mem_Icc 0 1
                (measurable_populationRisk μ hℓm).aemeasurable
                (Eventually.of_forall fun w ↦ populationRisk_mem_Icc μ hℓm hℓ w))
                (integrable_const 1) (fun w ↦ (populationRisk_mem_Icc μ hℓm hℓ w).2)
          _ = 1 := by simp
    rw [integral_prod _ hint_f, integral_prod _ hint_g]
    refine integral_congr_ae (Eventually.of_forall fun q1 ↦ ?_)
    have hcoord : (∫ q2 : {j // ¬ pPred j} → Z,
        ∫ w, ℓ w (q2 i_sub) ∂κ (e_congr q1) ∂(Measure.pi fun _ ↦ μ)) =
        ∫ z_i : Z, ∫ w, ℓ w z_i ∂κ (e_congr q1) ∂μ := by
      have hmp_proj : MeasurePreserving (fun f : {j // ¬ pPred j} → Z ↦ f i_sub)
          (Measure.pi fun _ ↦ μ) μ :=
        measurePreserving_eval (fun _ ↦ μ) i_sub
      have hm_z : AEStronglyMeasurable (fun z_i : Z ↦ ∫ w, ℓ w z_i ∂κ (e_congr q1))
          ((Measure.pi fun _ ↦ μ).map (fun f : {j // ¬ pPred j} → Z ↦ f i_sub)) := by
        rw [hmp_proj.map_eq]
        exact ((hℓm.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
          |>.integral_prod_right' (ν := κ (e_congr q1))).aestronglyMeasurable
      have him := integral_map (μ := Measure.pi fun _ : {j // ¬ pPred j} ↦ μ)
        (φ := fun f : {j // ¬ pPred j} → Z ↦ f i_sub)
        (f := fun z_i : Z ↦ ∫ w, ℓ w z_i ∂κ (e_congr q1))
        (measurable_pi_apply i_sub).aemeasurable hm_z
      rw [hmp_proj.map_eq] at him
      exact him.symm
    have hfubini : (∫ z_i : Z, ∫ w, ℓ w z_i ∂κ (e_congr q1) ∂μ) =
        ∫ w, ∫ z_i, ℓ w z_i ∂μ ∂κ (e_congr q1) := by
      have hint_zw : Integrable (fun p : Z × W ↦ ℓ p.2 p.1) (μ.prod (κ (e_congr q1))) :=
        Integrable.of_mem_Icc 0 1 (hℓm.comp measurable_swap).aemeasurable
          (Eventually.of_forall fun p ↦ hℓ p.2 p.1)
      exact integral_integral_swap hint_zw
    have hconst : (∫ _q2 : {j // ¬ pPred j} → Z,
        ∫ w, populationRisk μ ℓ w ∂κ (e_congr q1) ∂(Measure.pi fun _ ↦ μ)) =
        ∫ w, populationRisk μ ℓ w ∂κ (e_congr q1) := by
      rw [integral_const, probReal_univ, one_smul]
    dsimp only
    rw [hcoord, hfubini, hconst]
    simp [populationRisk_apply]
  have hint_coord (i : Fin N) : Integrable (fun z : Fin N → Z ↦
      ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u)) νN := by
    refine Integrable.of_mem_Icc 0 1 ?_ (Eventually.of_forall fun z ↦ ?_)
    · have hm : Measurable (fun q : (Fin N → Z) × W ↦ ℓ q.2 (q.1 i)) :=
        hℓm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
      have hm_sel : Measurable (fun z : Fin N → Z ↦ selectSubtuple z u) :=
        measurable_selectSubtuple.comp (measurable_id.prodMk measurable_const)
      exact (hm.stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ.comap (fun z ↦ selectSubtuple z u) hm_sel)).measurable.aemeasurable
    · refine ⟨integral_nonneg fun w ↦ (hℓ w _).1, ?_⟩
      calc ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u)
          ≤ ∫ _w, (1 : ℝ) ∂κ (selectSubtuple z u) :=
            integral_mono (Integrable.of_mem_Icc 0 1
              (hℓm.comp (measurable_id.prodMk measurable_const)).aemeasurable
              (Eventually.of_forall fun w ↦ hℓ w _)) (integrable_const 1) (fun w ↦ (hℓ w _).2)
        _ = 1 := by simp
  have hdiv_simp :
      (∫ z : Fin N → Z,
        (∑ i ∈ (u : Finset (Fin N))ᶜ, ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u)) /
          ((N - n : ℕ) : ℝ) ∂νN) =
        (∑ i ∈ (u : Finset (Fin N))ᶜ,
          ∫ z : Fin N → Z, ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u) ∂νN) /
            ((N - n : ℕ) : ℝ) := by
    rw [integral_div, integral_finset_sum_fun ((u : Finset (Fin N))ᶜ) (fun i _ ↦ hint_coord i)]
  rw [hdiv_simp]
  have hsum_eq : ∑ i ∈ (u : Finset (Fin N))ᶜ,
      ∫ z, ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u) ∂νN =
      ((N - n : ℕ) : ℝ) * ∫ z, ∫ w, populationRisk μ ℓ w ∂κ (selectSubtuple z u) ∂νN := by
    calc ∑ i ∈ (u : Finset (Fin N))ᶜ,
          ∫ z, ∫ w, ℓ w (z i) ∂κ (selectSubtuple z u) ∂νN
        = ∑ _i ∈ (u : Finset (Fin N))ᶜ,
            ∫ z, ∫ w, populationRisk μ ℓ w ∂κ (selectSubtuple z u) ∂νN :=
          Finset.sum_congr rfl hterm_eq
      _ = (((u : Finset (Fin N))ᶜ).card : ℝ) *
            ∫ z, ∫ w, populationRisk μ ℓ w ∂κ (selectSubtuple z u) ∂νN := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N - n : ℕ) : ℝ) *
            ∫ z, ∫ w, populationRisk μ ℓ w ∂κ (selectSubtuple z u) ∂νN := by
          rw [Finset.card_compl, Fintype.card_fin, u.card_val]
  have hm_ne : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hnN).ne'
  rw [hsum_eq, mul_div_cancel_left₀ _ hm_ne]
  simp only [supersampleChannel_apply]

/-- Under `supersampleMeasure N μ κ` with `1 ≤ n < N`,
$\mathcal{E}(\mathcal{A}) = \mathbb{E}[L_\mu(W) - \hat L_n]$. -/
theorem expectedGenError_eq_integral_populationRisk_sub {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    expectedGenError N μ κ ℓ =
      (∫ p, populationRisk μ ℓ p.2 ∂(supersampleMeasure N μ κ)) -
        ∫ p, empiricalRisk ℓ p.2 p.1.1 p.1.2 ∂(supersampleMeasure N μ κ) := by
  have : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
    isProbabilityMeasure_supersampleMeasure hnN.le μ κ
  rw [expectedGenError_def]
  have hsub := expectedGenErrorRV_eq_sub hn hnN hℓm hℓ
    (W_rv := Prod.snd) (U_rv := fun p ↦ p.1.2) (Z_tilde := fun p ↦ p.1.1)
    (P := supersampleMeasure N μ κ)
    measurable_snd.aemeasurable (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable
  rw [hsub, integral_heldOutRisk_supersample hnN μ κ hℓm hℓ]

end SupersampleRisks

end MeasurableRisks

end Risks

end Papers.arxiv_2610_16233
