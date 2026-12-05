module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziniu Liu, Aiping Li, "Cross-Silo
   De-Anonymization Under Local Differential Privacy: Threat Model, Phase Transition, and
   Coordination Necessity", arXiv:2606.16763 (v1), https://arxiv.org/abs/2606.16763v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2606_16763.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Phase Transition, Fano/ML Error Bounds, and Coordination Necessity

Formalizes Section 6 (Lemma 1 `\label{lem:mi-bound}`, Theorem 1 `\label{thm:fano}`, Theorem 2
`\label{thm:ml}`, Corollary 1 `\label{cor:kstar}`), Section 7.2 (Theorem 4
`\label{thm:impossibility}`, Corollary 2 `\label{cor:coordination}`), Section 8.2 / 8.3, Section
9.5, Appendix C,
and Appendix D of Ziniu Liu and Aiping Li, *Cross-Silo De-Anonymization Under
Local Differential Privacy: Threat Model, Phase Transition, and Coordination Necessity*
(`arXiv:2606.16763v1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_16763

/-! ### Section 6.1: Mutual Information Chain Rule and Upper Bound under Assumption 3 -/

section MutualInformationBound

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Three-variable mutual-information identity** (`\label{lem:mi-bound}`, lines 560--561):
$I(Z; Y_i \mid W) = I(Z; Y_i) - I(Y_i; W) + I(Y_i; W \mid Z)$. -/
theorem condMutualInfoRVReal_eq_mutualInfoRV_sub_add [Fintype α] [MeasurableSingletonClass α]
    {β γ : Type*} [Fintype β] [Fintype γ] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {Z : Ω → α} {Y_i : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : AEMeasurable Y_i P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal Z Y_i W P =
      (mutualInfoRV Z Y_i P).toReal - (mutualInfoRV Y_i W P).toReal +
        condMutualInfoRVReal Y_i W Z P := by
  linarith [condMutualInfoRVReal_eq_cond_sub hZ hY hW,
    shannonEntropyRVReal_prod_eq_left (hY.prodMk hW) hZ,
    shannonEntropyRVReal_prod_eq_right (hY.prodMk hW) hZ,
    condEntropyRVReal_prod_left hY hW hZ,
    condMutualInfoRVReal_eq_cond_sub hY hW hZ,
    shannonEntropyRVReal_prod_eq_right hW hZ,
    shannonEntropyRVReal_prod_eq_left hW hZ,
    shannonEntropyRVReal_prod_eq_right hY hZ,
    shannonEntropyRVReal_prod_eq_left hY hZ,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hY,
    toReal_mutualInfoRV_eq_add_sub_joint hY hW]

private lemma aemeasurable_siloPrefix {k : ℕ} {β : Fin k → Type*} [∀ i, MeasurableSpace (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} (hY : ∀ i, AEMeasurable (Y i) P) (i : Fin k) :
    AEMeasurable (siloPrefix Y i) P := by
  rw [siloPrefix_def]
  exact AEMeasurable.of_eval fun j : Fin i.val ↦ hY ⟨j.val, j.isLt.trans i.isLt⟩

/-- **$k$-silo mutual information chain rule** (`\label{lem:mi-bound}`, line 556):
$I(Z; Y_{1:k}) = \sum_{i=1}^k I(Z; Y_i \mid Y_{1:i-1})$. -/
theorem toReal_mutualInfoRV_pi_eq_sum_condMutualInfoRVReal [Fintype α]
    [MeasurableSingletonClass α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P) :
    (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal =
      ∑ i : Fin k, condMutualInfoRVReal Z (Y i) (siloPrefix Y i) P := by
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ (AEMeasurable.of_eval hY)]
  induction k with
  | zero =>
    have huniq : Unique (∀ i : Fin 0, β i) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show (fun ω (i : Fin 0) ↦ Y i ω) = fun _ : Ω ↦ (default : ∀ i : Fin 0, β i) by
        funext ω; exact Unique.eq_default _,
      condEntropyRVReal_const_right default hZ, sub_self]
  | succ m ih =>
    let e : (∀ i : Fin (m + 1), β i) ≃ᵐ β (Fin.last m) × (∀ j : Fin m, β j.castSucc) :=
      ⟨(Fin.snocEquiv β).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : condEntropyRVReal Z (fun ω (i : Fin (m + 1)) ↦ Y i ω) P =
        condEntropyRVReal Z (fun ω ↦ (Y (Fin.last m) ω, siloPrefix Y (Fin.last m) ω)) P := by
      rw [siloPrefix_def,
        show (fun ω ↦ (Y (Fin.last m) ω,
            fun j : Fin (Fin.last m).val ↦ Y ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩ ω)) =
          e ∘ fun ω (i : Fin (m + 1)) ↦ Y i ω by
          funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_right e hZ (AEMeasurable.of_eval hY)).symm
    have hlast := condMutualInfoRVReal_eq_cond_sub hZ (hY (Fin.last m))
      (aemeasurable_siloPrefix hY (Fin.last m))
    have hih := ih (Y := fun j : Fin m ↦ Y j.castSucc) (fun j ↦ hY j.castSucc)
    have hpref : (fun ω (j : Fin m) ↦ Y j.castSucc ω) = siloPrefix Y (Fin.last m) := by
      rw [siloPrefix_def]; rfl
    have hsum_cast : (∑ j : Fin m,
        condMutualInfoRVReal Z (Y j.castSucc)
          (siloPrefix (fun l : Fin m ↦ Y l.castSucc) j) P) =
        ∑ j : Fin m, condMutualInfoRVReal Z (Y j.castSucc) (siloPrefix Y j.castSucc) P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [siloPrefix_def, siloPrefix_def]
      rfl
    rw [hpref, hsum_cast] at hih
    rw [Fin.sum_univ_castSucc, ← hih, hcomp]
    linarith

/-- **Lemma 1 (`\label{lem:mi-bound}`, exact decomposition, lines 546--547 & 565--567)**:
Under Assumption 3 (`CondIndepPrefixGiven Z Y P`),
$I(Z; Y_1, \ldots, Y_k) = \sum_{i=1}^k I(Z; Y_i) - \sum_{i=1}^k I(Y_i; Y_{1:i-1})$. -/
theorem toReal_mutualInfoRV_eq_sum_sub_prefix_of_condIndep [Finite α]
    [MeasurableSingletonClass α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) :
    (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal =
      (∑ i : Fin k, (mutualInfoRV Z (Y i) P).toReal) -
        ∑ i : Fin k, (mutualInfoRV (Y i) (siloPrefix Y i) P).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  rw [toReal_mutualInfoRV_pi_eq_sum_condMutualInfoRVReal hZ hY, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : condMutualInfoRVReal (Y i) (siloPrefix Y i) Z P = 0 :=
    (condIndepPairGiven_iff_condMutualInfoRVReal_eq_zero (hY i)
      (aemeasurable_siloPrefix hY i) hZ).mp (condIndepPrefixGiven_iff.mp hCond i)
  rw [condMutualInfoRVReal_eq_mutualInfoRV_sub_add hZ (hY i) (aemeasurable_siloPrefix hY i),
    hci, add_zero]

/-- **Lemma 1 (`\label{lem:mi-bound}`, uniform single-silo MI decomposition, line 547)**:
When $I(Z; Y_i) = I_1$ for all $i \in [k]$ under `CondIndepPrefixGiven Z Y P`,
$I(Z; Y_1, \ldots, Y_k) = k I_1 - \sum_{i=1}^k I(Y_i; Y_{1:i-1})$. -/
theorem toReal_mutualInfoRV_eq_mul_sub_prefix_of_condIndep [Finite α]
    [MeasurableSingletonClass α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) {I₁ : ℝ}
    (hMI : ∀ i : Fin k, (mutualInfoRV Z (Y i) P).toReal = I₁) :
    (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal =
      (k : ℝ) * I₁ - ∑ i : Fin k, (mutualInfoRV (Y i) (siloPrefix Y i) P).toReal := by
  rw [toReal_mutualInfoRV_eq_sum_sub_prefix_of_condIndep hZ hY hCond]
  simp [hMI]

/-- **Lemma 1 (`\label{lem:mi-bound}`, subadditivity upper bound, line 548)**:
Under Assumption 3 (`CondIndepPrefixGiven Z Y P`),
$I(Z; Y_1, \ldots, Y_k) \le \sum_{i=1}^k I(Z; Y_i)$. -/
theorem toReal_mutualInfoRV_le_sum_of_condIndep [Finite α] [MeasurableSingletonClass α]
    {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) :
    (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal ≤
      ∑ i : Fin k, (mutualInfoRV Z (Y i) P).toReal := by
  rw [toReal_mutualInfoRV_eq_sum_sub_prefix_of_condIndep hZ hY hCond]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- **Lemma 1 (`\label{lem:mi-bound}`, $k I_1$ upper bound, line 548)**:
Under Assumption 3 (`CondIndepPrefixGiven Z Y P`), if $I(Z; Y_i) \le I_1$ for every silo $i$,
then $I(Z; Y_1, \ldots, Y_k) \le k I_1$. -/
theorem toReal_mutualInfoRV_le_mul_of_condIndep [Finite α] [MeasurableSingletonClass α]
    {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) {I₁ : ℝ}
    (hMI : ∀ i : Fin k, (mutualInfoRV Z (Y i) P).toReal ≤ I₁) :
    (mutualInfoRV Z (fun ω i ↦ Y i ω) P).toReal ≤ (k : ℝ) * I₁ := by
  refine (toReal_mutualInfoRV_le_sum_of_condIndep hZ hY hCond).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ hMI i).trans_eq ?_
  simp

end MutualInformationBound

/-! ### Section 6.2 and Appendix C: Fano Lower Bound on Error Probability -/

section FanoLowerBound

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]

/-- **Tighter log-2 Fano lower bound** (`\label{thm:fano}`, lines 658--667 &
1351--1362):
Under `CondIndepPrefixGiven Z Y P` and `IsUniformPrior Z P`, if $|\alpha| \ge 2$ and $I(Z; Y_i)
\le I_1$ for all $i \in [k]$, then for
any estimator $\hat{Z} : (\prod_i \beta_i) \to \alpha$,
$P_e = \Pr[\hat{Z}(Y_{1:k}) \neq Z] \ge 1 - \frac{k I_1 + \ln 2}{\ln |\alpha|}$. -/
theorem fano_error_lower_bound_log_two [MeasurableSingletonClass α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (hcard : 2 ≤ Fintype.card α) {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) (hUnif : IsUniformPrior Z P) {I₁ : ℝ}
    (hMI : ∀ i : Fin k, (mutualInfoRV Z (Y i) P).toReal ≤ I₁)
    (zHat : (∀ i : Fin k, β i) → α) :
    1 - ((k : ℝ) * I₁ + Real.log 2) / Real.log (Fintype.card α : ℝ) ≤
      P.real {ω | zHat (fun i ↦ Y i ω) ≠ Z ω} := by
  let _ : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hcard_real : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (Fintype.card α : ℝ) := Real.log_pos (by linarith)
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error hcard hZ (AEMeasurable.of_eval hY)
    (gHat := zHat) Measurable.of_discrete
  have hlog_mono : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have herr_mul : P.real {ω | zHat (fun i ↦ Y i ω) ≠ Z ω} *
      Real.log ((Fintype.card α : ℝ) - 1) ≤
      P.real {ω | zHat (fun i ↦ Y i ω) ≠ Z ω} * Real.log (Fintype.card α : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_mono measureReal_nonneg
  have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ (AEMeasurable.of_eval hY)
  have hent := shannonEntropyRVReal_of_isUniformPrior hZ hUnif
  have hmi_ub := toReal_mutualInfoRV_le_mul_of_condIndep hZ hY hCond hMI
  rw [sub_div' hlog_pos.ne', one_mul, div_le_iff₀ hlog_pos]
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (by norm_num) ?_
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

/-- **Theorem 1 (`\label{thm:fano}`, first inequality, line 647)**:
Under Assumptions 1--4 (`CondIndepPrefixGiven Z Y P` and `IsUniformPrior Z P`), if $|\alpha| \ge 2$
and $I(Z; Y_i) \le I_1$ for all $i \in [k]$, then for any estimator
$\hat{Z} : (\prod_i \beta_i) \to \alpha$,
$P_e \ge 1 - \frac{k I_1 + 1}{\ln |\alpha|}$. -/
theorem fano_error_lower_bound [MeasurableSingletonClass α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (hcard : 2 ≤ Fintype.card α) {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) (hUnif : IsUniformPrior Z P) {I₁ : ℝ}
    (hMI : ∀ i : Fin k, (mutualInfoRV Z (Y i) P).toReal ≤ I₁)
    (zHat : (∀ i : Fin k, β i) → α) :
    1 - ((k : ℝ) * I₁ + 1) / Real.log (Fintype.card α : ℝ) ≤
      P.real {ω | zHat (fun i ↦ Y i ω) ≠ Z ω} := by
  have hcard_real : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (Fintype.card α : ℝ) := Real.log_pos (by linarith)
  refine (sub_le_sub_left ?_ 1).trans
    (fano_error_lower_bound_log_two hcard hZ hY hCond hUnif hMI zHat)
  exact div_le_div_of_nonneg_right (by linarith [log_two_lt_one]) hlog_pos.le

/-- **Theorem 1 (`\label{thm:fano}`, threshold form, lines 649--652)**:
If $I_1 > 0$ and $(k : \mathbb{R}) \le (1 - \delta) k^*(|\alpha|, I_1)$, then for any estimator
$\hat{Z} : (\prod_i \beta_i) \to \alpha$,
$P_e \ge \delta - \frac{1}{\ln |\alpha|}$. -/
theorem fano_error_lower_bound_of_le_kStar [MeasurableSingletonClass α] {k : ℕ} {β : Fin k → Type*}
    [∀ i, Finite (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (hcard : 2 ≤ Fintype.card α) {Z : Ω → α} {Y : ∀ i : Fin k, Ω → β i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hCond : CondIndepPrefixGiven Z Y P) (hUnif : IsUniformPrior Z P) {I₁ δ : ℝ}
    (hI₁ : 0 < I₁) (hMI : ∀ i : Fin k, (mutualInfoRV Z (Y i) P).toReal ≤ I₁)
    (hk : (k : ℝ) ≤ (1 - δ) * kStar (Fintype.card α) I₁)
    (zHat : (∀ i : Fin k, β i) → α) :
    δ - 1 / Real.log (Fintype.card α : ℝ) ≤
      P.real {ω | zHat (fun i ↦ Y i ω) ≠ Z ω} := by
  have hcard_real : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (Fintype.card α : ℝ) := Real.log_pos (by linarith)
  rw [kStar_def, mul_div_assoc', le_div_iff₀ hI₁] at hk
  have hdiv : ((k : ℝ) * I₁ + 1) / Real.log (Fintype.card α : ℝ) ≤
      1 - δ + 1 / Real.log (Fintype.card α : ℝ) := by
    rw [add_div, ← mul_div_cancel_right₀ (1 - δ) hlog_pos.ne']
    gcongr
  linarith [fano_error_lower_bound hcard hZ hY hCond hUnif hMI zHat]

end FanoLowerBound

/-! ### Section 6.3 and Appendix D: ML Upper Bound via Bhattacharyya Averaging -/

section MLUpperBound

private lemma bhattacharyyaCoeff_dmcExtend {X Y : Type*} [Fintype Y] (k : ℕ)
    (W : DiscreteChannel X Y) (x x' : Fin k → X) :
    bhattacharyyaCoeff (dmcExtend k W) x x' =
      ∏ i : Fin k, bhattacharyyaCoeff W (x i) (x' i) := by
  simp only [bhattacharyyaCoeff_def, dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact Real.sqrt_prod Finset.univ fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma bhattacharyyaCoeff_rrChannel_apply (ε : ℝ) (a b : Bool) :
    bhattacharyyaCoeff (rrChannel ε) a b =
      if a ≠ b then rrBhattacharyyaCoeff ε else 1 := by
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [ne_eq, hab, not_false_eq_true, ↓reduceIte, rrChannel_def,
      rrBhattacharyyaCoeff_def]
    exact bhattacharyyaCoeff_symChannel_two_ne (by decide) (by decide) (rrFlipProb ε)
      (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε) hab

private lemma prod_ite_ne_eq_pow_hammingDist {k : ℕ} (β : ℝ) (x x' : Fin k → Bool) :
    (∏ i : Fin k, if x i ≠ x' i then β else 1) = β ^ hammingDist x x' := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- **Bhattacharyya factorization for the $k$-silo binary RR channel**
(`\label{thm:ml}`, lines 701--703 & 1381--1383):
For any two attribute vectors $x, x' : \mathrm{Fin}\,k \to \mathrm{Bool}$,
$Z(\mathrm{RR}_\varepsilon^k(x), \mathrm{RR}_\varepsilon^k(x')) =
\beta(\varepsilon)^{d_{\mathrm{H}}(x, x')}$. -/
theorem bhattacharyyaCoeff_dmcExtend_rrChannel (k : ℕ) (ε : ℝ) (x x' : Fin k → Bool) :
    bhattacharyyaCoeff (dmcExtend k (rrChannel ε)) x x' =
      rrBhattacharyyaCoeff ε ^ hammingDist x x' := by
  rw [bhattacharyyaCoeff_dmcExtend]
  simp_rw [bhattacharyyaCoeff_rrChannel_apply]
  exact prod_ite_ne_eq_pow_hammingDist (rrBhattacharyyaCoeff ε) x x'

/-- **Pairwise ML error upper bound for the $k$-silo binary RR channel**
(`\label{thm:ml}`, lines 701--703 & 1381--1383):
For any two attribute vectors $x, x' : \mathrm{Fin}\,k \to \mathrm{Bool}$,
$\mathrm{pairwiseMLBound}(\mathrm{RR}_\varepsilon^k, x, x') \le
\beta(\varepsilon)^{d_{\mathrm{H}}(x, x')}$. -/
theorem pairwiseMLBound_dmcExtend_rrChannel_le (k : ℕ) (ε : ℝ) (x x' : Fin k → Bool) :
    pairwiseMLBound (dmcExtend k (rrChannel ε)) x x' ≤
      rrBhattacharyyaCoeff ε ^ hammingDist x x' := by
  rw [← bhattacharyyaCoeff_dmcExtend_rrChannel]
  exact pairwiseMLBound_le_bhattacharyyaCoeff (dmcExtend k (rrChannel ε)) x x'

private lemma sum_pow_hammingDist_bool (k : ℕ) (β : ℝ) (u : Fin k → Bool) :
    (∑ v : Fin k → Bool, β ^ hammingDist u v) = (1 + β) ^ k := by
  simp_rw [← prod_ite_ne_eq_pow_hammingDist β u]
  rw [← Fintype.prod_sum (fun i b ↦ if u i ≠ b then β else 1)]
  have hcoord : ∀ i : Fin k, (∑ b : Bool, if u i ≠ b then β else 1) = 1 + β := fun i ↦ by
    cases u i <;> simp [add_comm]
  simp_rw [hcoord]
  simp

/-- **Bhattacharyya Hamming-distance averaging identity**
(`\label{thm:ml}`, lines 707--711 & 1388--1393):
For any distinct persons $p \neq p_0 \in \mathrm{Fin}\,n$ and any $\beta \in \mathbb{R}$,
the uniform average of $\beta^{d_{\mathrm{H}}(z(p_0), z(p))}$ over all attribute tables
$z : \mathrm{Fin}\,n \to (\mathrm{Fin}\,k \to \mathrm{Bool})$ equals
$\bigl(\frac{1 + \beta}{2}\bigr)^k$. -/
theorem avg_bhattacharyya_pow_hammingDist {n : ℕ} (k : ℕ) (β : ℝ) {p₀ p : Fin n}
    (hp : p ≠ p₀) :
    (∑ z : Fin n → (Fin k → Bool), β ^ hammingDist (z p₀) (z p)) /
        (Fintype.card (Fin n → (Fin k → Bool)) : ℝ) =
      ((1 + β) / 2) ^ k := by
  let e := Equiv.piSplitAt p (fun _ : Fin n ↦ Fin k → Bool)
  have hsum : (∑ z : Fin n → (Fin k → Bool), β ^ hammingDist (z p₀) (z p)) =
      (Fintype.card ({j : Fin n // j ≠ p} → (Fin k → Bool)) : ℝ) * (1 + β) ^ k := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    have hinner : ∀ rest : {j : Fin n // j ≠ p} → (Fin k → Bool),
        (∑ v : Fin k → Bool, β ^ hammingDist (e.symm (v, rest) p₀) (e.symm (v, rest) p)) =
          (1 + β) ^ k := fun rest ↦ by
      have hcongr : ∀ v : Fin k → Bool,
          β ^ hammingDist (e.symm (v, rest) p₀) (e.symm (v, rest) p) =
            β ^ hammingDist (rest ⟨p₀, hp.symm⟩) v := fun v ↦ by
        simp [e, Equiv.piSplitAt_symm_apply, hp.symm]
      simp_rw [hcongr]
      exact sum_pow_hammingDist_bool k β (rest ⟨p₀, hp.symm⟩)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → (Fin k → Bool)) : ℝ) =
      (Fintype.card ({j : Fin n // j ≠ p} → (Fin k → Bool)) : ℝ) * (2 : ℝ) ^ k := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hrest_pos : (0 : ℝ) < (Fintype.card ({j : Fin n // j ≠ p} → (Fin k → Bool)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [hsum, hcard, mul_div_mul_left _ _ hrest_pos.ne', div_pow]

/-- Expected maximum-likelihood error probability conditioned on target person $p_0 \in
\mathrm{Fin}\,n$, averaged over i.i.d. uniform binary attribute tables
$z : \mathrm{Fin}\,n \to (\mathrm{Fin}\,k \to \mathrm{Bool})$. -/
noncomputable def expectedMLErrProbAt (n k : ℕ) (ε : ℝ) (p₀ : Fin n) : ℝ :=
  (∑ z : Fin n → (Fin k → Bool), mlErrProb (dmcExtend k (rrChannel ε)) z p₀) /
    (Fintype.card (Fin n → (Fin k → Bool)) : ℝ)

lemma expectedMLErrProbAt_def (n k : ℕ) (ε : ℝ) (p₀ : Fin n) :
    expectedMLErrProbAt n k ε p₀ =
      (∑ z : Fin n → (Fin k → Bool), mlErrProb (dmcExtend k (rrChannel ε)) z p₀) /
        (Fintype.card (Fin n → (Fin k → Bool)) : ℝ) := by rfl

/-- Expected maximum-likelihood error probability $P_e$ averaged over a uniform target person
$p_0 \in \mathrm{Fin}\,n$ and i.i.d. $\mathrm{Bern}(1/2)$ binary attribute
tables $z : \mathrm{Fin}\,n \to (\mathrm{Fin}\,k \to \mathrm{Bool})$. -/
noncomputable def expectedMLErrProb (n k : ℕ) (ε : ℝ) : ℝ :=
  (∑ z : Fin n → (Fin k → Bool), avgMlErrProb (dmcExtend k (rrChannel ε)) z) /
    (Fintype.card (Fin n → (Fin k → Bool)) : ℝ)

lemma expectedMLErrProb_def (n k : ℕ) (ε : ℝ) :
    expectedMLErrProb n k ε =
      (∑ z : Fin n → (Fin k → Bool), avgMlErrProb (dmcExtend k (rrChannel ε)) z) /
        (Fintype.card (Fin n → (Fin k → Bool)) : ℝ) := by rfl

theorem expectedMLErrProb_nonneg (n k : ℕ) (ε : ℝ) : 0 ≤ expectedMLErrProb n k ε := by
  rw [expectedMLErrProb_def]
  exact div_nonneg (Finset.sum_nonneg fun z _ ↦ avgMlErrProb_nonneg _ z) (Nat.cast_nonneg _)

/-- Any family of maximum-likelihood decoders $g_z : (\mathrm{Fin}\,k \to \mathrm{Bool}) \to
\mathrm{Fin}\,n$ has expected decoding error probability bounded above by
`expectedMLErrProb n k ε`. -/
theorem avgDecoderErrProb_le_expectedMLErrProb (n k : ℕ) (ε : ℝ)
    (g : (Fin n → (Fin k → Bool)) → ((Fin k → Bool) → Fin n))
    (hg : ∀ z, IsMLDecoder (dmcExtend k (rrChannel ε)) z (g z)) :
    (∑ z : Fin n → (Fin k → Bool), avgDecoderErrProb (dmcExtend k (rrChannel ε)) z (g z)) /
        (Fintype.card (Fin n → (Fin k → Bool)) : ℝ) ≤
      expectedMLErrProb n k ε := by
  rw [expectedMLErrProb_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun z _ ↦ (hg z).avgDecoderErrProb_le_avgMlErrProb)
    (Nat.cast_nonneg _)

private lemma rrFlipProb_mul_one_sub_eq_inv_four_cosh_sq (ε : ℝ) :
    rrFlipProb ε * (1 - rrFlipProb ε) = 1 / (4 * Real.cosh (ε / 2) ^ 2) := by
  have hexp : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [← rrKeepProb_def, rrFlipProb_def, rrKeepProb_eq_exp_div, Real.cosh_eq, hexp, Real.exp_neg]
  have hu : 0 < Real.exp (ε / 2) := Real.exp_pos (ε / 2)
  have h1 : 0 < 1 + Real.exp (ε / 2) * Real.exp (ε / 2) := by positivity
  have h2 : 0 < Real.exp (ε / 2) + (Real.exp (ε / 2))⁻¹ := by positivity
  field_simp [hu.ne', h1.ne', h2.ne']
  ring

private lemma rrBhattacharyyaCoeff_eq_inv_cosh_priv (ε : ℝ) :
    rrBhattacharyyaCoeff ε = (Real.cosh (ε / 2))⁻¹ := by
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  rw [rrBhattacharyyaCoeff_def, rrFlipProb_mul_one_sub_eq_inv_four_cosh_sq,
    show 1 / (4 * Real.cosh (ε / 2) ^ 2) = ((2 * Real.cosh (ε / 2))⁻¹) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [hcosh.ne']

private lemma rrBhattacharyyaCoeff_eq_exp_neg_priv (ε : ℝ) :
    rrBhattacharyyaCoeff ε = Real.exp (-rrBhattacharyyaDist ε) := by
  rw [rrBhattacharyyaCoeff_eq_inv_cosh_priv, rrBhattacharyyaDist_def, Real.exp_neg,
    Real.exp_log (Real.cosh_pos (ε / 2))]

/-- **Target-specific ML upper bound** (`\label{thm:ml}`, lines 682 & 1397--1398):
For any target person $p_0 \in \mathrm{Fin}\,n$,
$\mathrm{expectedMLErrProbAt}(n, k, \varepsilon, p_0) \le
(n - 1) \bigl(\frac{1 + e^{-B(\varepsilon)}}{2}\bigr)^k$. -/
theorem expectedMLErrProbAt_le (n k : ℕ) (ε : ℝ) (p₀ : Fin n) :
    expectedMLErrProbAt n k ε p₀ ≤
      ((n : ℝ) - 1) * ((1 + Real.exp (-rrBhattacharyyaDist ε)) / 2) ^ k := by
  have hn_pos : 1 ≤ n := by have := p₀.isLt; omega
  rw [expectedMLErrProbAt_def, ← rrBhattacharyyaCoeff_eq_exp_neg_priv]
  have hub : (∑ z : Fin n → (Fin k → Bool), mlErrProb (dmcExtend k (rrChannel ε)) z p₀) ≤
      ∑ p ∈ Finset.univ.erase p₀,
        ∑ z : Fin n → (Fin k → Bool), rrBhattacharyyaCoeff ε ^ hammingDist (z p₀) (z p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    refine (mlErrProb_le_sum_bhattacharyyaCoeff (dmcExtend k (rrChannel ε)) z p₀).trans ?_
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [bhattacharyyaCoeff_dmcExtend_rrChannel]
  refine (div_le_div_of_nonneg_right hub (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_div]
  have hterm : ∀ p ∈ Finset.univ.erase p₀,
      (∑ z : Fin n → (Fin k → Bool), rrBhattacharyyaCoeff ε ^ hammingDist (z p₀) (z p)) /
          (Fintype.card (Fin n → (Fin k → Bool)) : ℝ) =
        ((1 + rrBhattacharyyaCoeff ε) / 2) ^ k := fun p hp ↦
    avg_bhattacharyya_pow_hammingDist k (rrBhattacharyyaCoeff ε) (Finset.ne_of_mem_erase hp)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hn_pos, Nat.cast_one]

/-- **Theorem 2 (`\label{thm:ml}`, first inequality, line 682)**:
For $n \ge 1$ persons and $k$ silos applying $\mathrm{RR}_\varepsilon$, the expected
maximum-likelihood error probability satisfies
$P_e \le (n - 1) \bigl(\frac{1 + e^{-B(\varepsilon)}}{2}\bigr)^k$,
where $B(\varepsilon) = \ln \cosh(\varepsilon / 2)$. -/
theorem expectedMLErrProb_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (ε : ℝ) :
    expectedMLErrProb n k ε ≤
      ((n : ℝ) - 1) * ((1 + Real.exp (-rrBhattacharyyaDist ε)) / 2) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdecomp : expectedMLErrProb n k ε =
      (∑ p₀ : Fin n, expectedMLErrProbAt n k ε p₀) / (n : ℝ) := by
    simp only [expectedMLErrProb_def, avgMlErrProb_def, expectedMLErrProbAt_def,
      ← Finset.sum_div]
    rw [Finset.sum_comm, div_right_comm]
  rw [hdecomp, div_le_iff₀ hn_pos]
  calc
    ∑ p₀ : Fin n, expectedMLErrProbAt n k ε p₀
      ≤ ∑ _p₀ : Fin n, ((n : ℝ) - 1) * ((1 + Real.exp (-rrBhattacharyyaDist ε)) / 2) ^ k :=
        Finset.sum_le_sum fun p₀ _ ↦ expectedMLErrProbAt_le n k ε p₀
    _ = ((n : ℝ) - 1) * ((1 + Real.exp (-rrBhattacharyyaDist ε)) / 2) ^ k * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma rrCml_pos_priv {ε : ℝ} (hε : 0 < ε) : 0 < rrCml ε := by
  rw [rrCml_def, ← rrBhattacharyyaCoeff_eq_exp_neg_priv, rrBhattacharyyaCoeff_eq_inv_cosh_priv,
    neg_pos]
  have hcosh : 1 < Real.cosh (ε / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hinv_pos : 0 < (Real.cosh (ε / 2))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (Real.cosh (ε / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcosh
  exact Real.log_neg (by linarith) (by linarith)

/-- **Theorem 2 (`\label{thm:ml}`, threshold bound, lines 685--693)**:
For $n \ge 1$, $\varepsilon > 0$, and $\delta > 0$, if
$(k : \mathbb{R}) \ge (1 + \delta) k_{\mathrm{ML}}^*(n, \varepsilon)$, then
$P_e \le n^{-\delta}$. -/
theorem expectedMLErrProb_le_rpow_of_kStarML {n k : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hδ : 0 < δ) (hk : (1 + δ) * kStarML n ε ≤ (k : ℝ)) :
    expectedMLErrProb n k ε ≤ (n : ℝ) ^ (-δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1δ : 0 < 1 + δ := by linarith
  have hCml : 0 < rrCml ε := rrCml_pos_priv hε
  rw [← le_div_iff₀' h1δ, kStarML_def, div_le_iff₀ hCml, div_mul_eq_mul_div,
    le_div_iff₀ h1δ] at hk
  let r : ℝ := (1 + Real.exp (-rrBhattacharyyaDist ε)) / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_exp : r = Real.exp (-rrCml ε) := by
    rw [rrCml_def, neg_neg, Real.exp_log hr_pos]
  have hpow : r ^ k ≤ Real.exp (-(1 + δ) * Real.log (n : ℝ)) := by
    rw [hr_exp, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    expectedMLErrProb n k ε
      ≤ ((n : ℝ) - 1) * r ^ k := expectedMLErrProb_le hn k ε
    _ ≤ (n : ℝ) * r ^ k :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le k)
    _ ≤ (n : ℝ) * Real.exp (-(1 + δ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hn_pos.le
    _ = (n : ℝ) ^ (-δ) := by
        rw [Real.rpow_def_of_pos hn_pos,
          show Real.log (n : ℝ) * (-δ) = Real.log (n : ℝ) + -(1 + δ) * Real.log (n : ℝ) by ring,
          Real.exp_add, Real.exp_log hn_pos]

end MLUpperBound

/-! ### Section 6.4 and Section 7.2: Sharp Threshold, Impossibility, and Coordination Necessity -/

section ThresholdAndCoordination

private lemma hasDerivAt_rrSingleSiloMI_priv (ε : ℝ) :
    HasDerivAt rrSingleSiloMI ((ε / 2) / (2 * Real.cosh (ε / 2) ^ 2)) ε := by
  have hfn : rrSingleSiloMI = fun x ↦ Real.log 2 - Real.binEntropy (rrFlipProb x) :=
    funext rrSingleSiloMI_def
  rw [hfn]
  have hq : 0 < rrFlipProb ε := rrFlipProb_pos ε
  have hp : 0 < 1 - rrFlipProb ε := by
    rw [← rrKeepProb_def]
    exact rrKeepProb_pos ε
  have h1 : 0 < 1 + Real.exp ε := by positivity
  have hd_flip : HasDerivAt rrFlipProb (-1 / (4 * Real.cosh (ε / 2) ^ 2)) ε := by
    have hff : rrFlipProb = fun x ↦ (1 + Real.exp x)⁻¹ := by
      ext x; rw [rrFlipProb_def, one_div]
    rw [hff]
    have hd := (((hasDerivAt_const ε (1 : ℝ)).add (Real.hasDerivAt_exp ε)).inv h1.ne')
    refine hd.congr_deriv ?_
    dsimp only [Pi.add_apply]
    have hprod := rrFlipProb_mul_one_sub_eq_inv_four_cosh_sq ε
    rw [← rrKeepProb_def, rrFlipProb_def, rrKeepProb_eq_exp_div] at hprod
    have h2 : -(0 + Real.exp ε) / (1 + Real.exp ε) ^ 2 =
        -(1 / (1 + Real.exp ε) * (Real.exp ε / (1 + Real.exp ε))) := by
      field_simp [h1.ne']; ring
    rw [h2, hprod]; ring
  have hlog : Real.log (1 - rrFlipProb ε) - Real.log (rrFlipProb ε) = ε := by
    rw [← Real.log_div hp.ne' hq.ne', ← rrKeepProb_def, rrKeepProb_eq_exp_div, rrFlipProb_def,
      div_div_div_cancel_right₀ h1.ne', div_one, Real.log_exp]
  have hbin := (Real.hasDerivAt_binEntropy hq.ne' (rrFlipProb_lt_one ε).ne).comp ε hd_flip
  refine ((hasDerivAt_const ε (Real.log 2)).sub hbin).congr_deriv ?_
  rw [hlog]
  ring

private lemma hasDerivAt_rrCml_priv (ε : ℝ) :
    HasDerivAt rrCml
      (Real.sinh (ε / 2) / (2 * Real.cosh (ε / 2) * (Real.cosh (ε / 2) + 1))) ε := by
  have hfn : rrCml = fun x ↦
      Real.log 2 + Real.log (Real.cosh (x / 2)) - Real.log (Real.cosh (x / 2) + 1) := by
    ext x
    have hc : 0 < Real.cosh (x / 2) := Real.cosh_pos (x / 2)
    have hc1 : 0 < Real.cosh (x / 2) + 1 := by positivity
    rw [rrCml_def, ← rrBhattacharyyaCoeff_eq_exp_neg_priv, rrBhattacharyyaCoeff_eq_inv_cosh_priv,
      show (1 + (Real.cosh (x / 2))⁻¹) / 2 = (Real.cosh (x / 2) + 1) / (2 * Real.cosh (x / 2)) by
        field_simp [hc.ne'],
      Real.log_div hc1.ne' (by positivity), Real.log_mul (by norm_num) hc.ne']
    ring
  rw [hfn]
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  have hcosh1 : 0 < Real.cosh (ε / 2) + 1 := by positivity
  have hd1 := (((hasDerivAt_id ε).div_const 2).cosh).log hcosh.ne'
  have hd2 := ((((hasDerivAt_id ε).div_const 2).cosh).add (hasDerivAt_const ε (1 : ℝ))).log
    hcosh1.ne'
  refine (((hasDerivAt_const ε (Real.log 2)).add hd1).sub hd2).congr_deriv ?_
  dsimp only [id_eq, Pi.add_apply]
  field_simp [hcosh.ne', hcosh1.ne']
  ring

private lemma half_rrSingleSiloMI_le_rrCml_priv {ε : ℝ} (hε : 0 < ε) :
    rrSingleSiloMI ε / 2 ≤ rrCml ε := by
  let h : ℝ → ℝ := fun x ↦ 2 * rrCml x - rrSingleSiloMI x
  have hdh : ∀ x : ℝ, HasDerivAt h
      ((2 * Real.sinh (x / 2) * Real.cosh (x / 2) - (x / 2) * (Real.cosh (x / 2) + 1)) /
        (2 * Real.cosh (x / 2) ^ 2 * (Real.cosh (x / 2) + 1))) x := fun x ↦ by
    have hc : 0 < Real.cosh (x / 2) := Real.cosh_pos (x / 2)
    have hc1 : 0 < Real.cosh (x / 2) + 1 := by positivity
    refine (((hasDerivAt_rrCml_priv x).const_mul 2).sub
      (hasDerivAt_rrSingleSiloMI_priv x)).congr_deriv ?_
    field_simp [hc.ne', hc1.ne']
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ h x := fun x ↦ (hdh x).differentiableAt
  have hcont : ContinuousOn h (Ici 0) := (Differentiable.continuous hdiff).continuousOn
  have hmono : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hdh x).deriv]
    have ht : 0 < x / 2 := by linarith
    have hsinh : x / 2 < Real.sinh (x / 2) := Real.self_lt_sinh_iff.mpr ht
    have hcosh : 1 < Real.cosh (x / 2) := Real.one_lt_cosh.mpr ht.ne'
    have hnum : 0 < 2 * Real.sinh (x / 2) * Real.cosh (x / 2) -
        (x / 2) * (Real.cosh (x / 2) + 1) := by nlinarith
    have hden : 0 < 2 * Real.cosh (x / 2) ^ 2 * (Real.cosh (x / 2) + 1) := by positivity
    exact div_pos hnum hden
  have h0 : h 0 < h ε := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hε.le hε
  dsimp only [h] at h0
  rw [rrCml_zero, rrSingleSiloMI_zero, mul_zero, sub_zero] at h0
  linarith

private lemma rrSingleSiloMI_pos_priv {ε : ℝ} (hε : 0 < ε) : 0 < rrSingleSiloMI ε := by
  rw [rrSingleSiloMI_def, sub_pos, Real.binEntropy_lt_log_two]
  have hlt := rrFlipProb_lt_half hε
  linarith

/-- **Asymptotic vanishing of the Fano $1 / \ln n$ remainder** (`\label{cor:kstar}`, line 738):
$\lim_{n \to \infty} \frac{1}{\ln n} = 0$. -/
theorem tendsto_one_div_log_atTop :
    Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) := by
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Corollary 1 (`\label{cor:kstar}`, above-threshold ML bound, lines 739 & 755--762)**:
For $n \ge 1$, $\varepsilon > 0$, and $\delta > 0$, if
$(k : \mathbb{R}) \ge 2 (1 + \delta) k^*(n, I_1(\varepsilon))$, then
$P_e \le n^{-\delta}$. -/
theorem expectedMLErrProb_le_rpow_of_two_mul_kStar {n k : ℕ} {ε δ : ℝ} (hn : 1 ≤ n)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hk : 2 * (1 + δ) * kStar n (rrSingleSiloMI ε) ≤ (k : ℝ)) :
    expectedMLErrProb n k ε ≤ (n : ℝ) ^ (-δ) := by
  refine expectedMLErrProb_le_rpow_of_kStarML hn hε hδ (le_trans ?_ hk)
  have h1δ : 0 ≤ 1 + δ := by linarith
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hI : 0 < rrSingleSiloMI ε / 2 := half_pos (rrSingleSiloMI_pos_priv hε)
  have hkml : kStarML n ε ≤ 2 * kStar n (rrSingleSiloMI ε) := by
    rw [kStarML_def, kStar_def,
      show 2 * (Real.log (n : ℝ) / rrSingleSiloMI ε) =
        Real.log (n : ℝ) / (rrSingleSiloMI ε / 2) by ring]
    exact div_le_div_of_nonneg_left hlog hI (half_rrSingleSiloMI_le_rrCml_priv hε)
  calc
    (1 + δ) * kStarML n ε ≤ (1 + δ) * (2 * kStar n (rrSingleSiloMI ε)) :=
      mul_le_mul_of_nonneg_left hkml h1δ
    _ = 2 * (1 + δ) * kStar n (rrSingleSiloMI ε) := by ring

/-- **Verification of Assumption 3 for non-coordinated mechanisms**
(`\label{def:non-coordinated}`, lines 829--839):
For any non-coordinated mechanism collection `nc : NonCoordinatedMechanisms k α Ξ β` with
independent local random-seed probability distributions `nc.seedMeasure i`, the silo outputs
$Y_i(\omega) = f_i(\omega.1, \omega.2(i))$ are conditionally independent given the target
$Z(\omega) = \omega.1$ under the product measure
$\mu_Z \otimes \bigotimes_{i=1}^k \nu_i$. -/
theorem NonCoordinatedMechanisms.condIndepPrefixGiven {α : Type*} [MeasurableSpace α] {k : ℕ}
    {Ξ : Fin k → Type*} {β : Fin k → Type*} [∀ i, MeasurableSpace (Ξ i)]
    [∀ i, MeasurableSpace (β i)] (nc : NonCoordinatedMechanisms k α Ξ β)
    [∀ i, IsProbabilityMeasure (nc.seedMeasure i)] :
    CondIndepPrefixGiven (Prod.fst : α × (∀ i : Fin k, Ξ i) → α)
      (fun (i : Fin k) (ω : α × (∀ i : Fin k, Ξ i)) ↦ nc.localRelease i ω.1 (ω.2 i))
      (nc.priorMeasure.prod (Measure.pi nc.seedMeasure)) := by
  let Z : α × (∀ l : Fin k, Ξ l) → α := Prod.fst
  let Y : ∀ l : Fin k, α × (∀ m : Fin k, Ξ m) → β l :=
    fun l ω ↦ nc.localRelease l ω.1 (ω.2 l)
  let ν := Measure.pi nc.seedMeasure
  let P := nc.priorMeasure.prod ν
  change CondIndepPrefixGiven Z Y P
  rw [condIndepPrefixGiven_iff]
  intro i
  rw [condIndepPairGiven_def]
  intro y_i y_pref z
  let A : ∀ l : Fin k, Set (Ξ l) := fun l ↦
    if h : l = i then (nc.localRelease l z) ⁻¹' {h ▸ y_i} else Set.univ
  let B : ∀ l : Fin k, Set (Ξ l) := fun l ↦
    if hl : l.val < i.val then (nc.localRelease l z) ⁻¹' {y_pref ⟨l.val, hl⟩} else Set.univ
  have hZ : Z ⁻¹' ({z} : Set α) = ({z} : Set α) ×ˢ (Set.univ : Set (∀ l, Ξ l)) := by
    ext ⟨z', r⟩; simp [Z]
  have hAZ : Y i ⁻¹' {y_i} ∩ Z ⁻¹' {z} =
      ({z} : Set α) ×ˢ (Set.univ.pi A) := by
    ext ⟨z', r⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Y, Z, Set.mem_prod,
      Set.mem_univ, Set.mem_pi, true_implies]
    refine ⟨fun ⟨hy, hz⟩ ↦ ⟨hz, fun l ↦ ?_⟩, fun ⟨hz, hl⟩ ↦ ⟨?_, hz⟩⟩
    · dsimp [A]
      split_ifs with h
      · subst h; simpa [hz] using hy
      · trivial
    · have hi := hl i
      dsimp [A] at hi
      simpa [hz] using hi
  have hBZ : siloPrefix Y i ⁻¹' {y_pref} ∩ Z ⁻¹' {z} =
      ({z} : Set α) ×ˢ (Set.univ.pi B) := by
    ext ⟨z', r⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, siloPrefix_def, Y, Z,
      Set.mem_prod, Set.mem_univ, Set.mem_pi, true_implies, funext_iff]
    refine ⟨fun ⟨hy, hz⟩ ↦ ⟨hz, fun l ↦ ?_⟩, fun ⟨hz, hl⟩ ↦ ⟨fun j ↦ ?_, hz⟩⟩
    · dsimp [B]
      split_ifs with hl
      · simpa [hz] using hy ⟨l.val, hl⟩
      · trivial
    · have hj := hl ⟨j.val, j.isLt.trans i.isLt⟩
      dsimp [B] at hj
      split_ifs at hj with hlt
      · rw [Set.mem_preimage, Set.mem_singleton_iff] at hj
        simpa [hz] using hj
      · exact (hlt j.isLt).elim
  have hABZ : Y i ⁻¹' {y_i} ∩ (siloPrefix Y i ⁻¹' {y_pref} ∩ Z ⁻¹' {z}) =
      ({z} : Set α) ×ˢ (Set.univ.pi fun l ↦ A l ∩ B l) := by
    have hinter : Y i ⁻¹' {y_i} ∩ (siloPrefix Y i ⁻¹' {y_pref} ∩ Z ⁻¹' {z}) =
        (Y i ⁻¹' {y_i} ∩ Z ⁻¹' {z}) ∩ (siloPrefix Y i ⁻¹' {y_pref} ∩ Z ⁻¹' {z}) := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [hinter, hAZ, hBZ, Set.prod_inter_prod, Set.inter_self, Set.pi_inter_distrib]
  have hreal_prod : ∀ S : Set (∀ l, Ξ l),
      P.real (({z} : Set α) ×ˢ S) = nc.priorMeasure.real {z} * ν.real S := fun S ↦ by
    dsimp [P]
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  have hreal_pi : ∀ C : ∀ l : Fin k, Set (Ξ l),
      ν.real (Set.univ.pi C) = ∏ l : Fin k, (nc.seedMeasure l).real (C l) := fun C ↦ by
    dsimp [ν]
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hcoord : ∀ l : Fin k,
      (nc.seedMeasure l).real (A l ∩ B l) =
        (nc.seedMeasure l).real (A l) * (nc.seedMeasure l).real (B l) := fun l ↦ by
    by_cases hli : l = i
    · have hB : B l = Set.univ := by
        dsimp [B]
        exact dite_eq_right_iff.mpr fun hlt ↦ (Nat.lt_irrefl _ (hli ▸ hlt)).elim
      rw [hB, Set.inter_univ, probReal_univ, mul_one]
    · have hA : A l = Set.univ := by
        dsimp [A]
        exact dite_eq_right_iff.mpr fun heq ↦ (hli heq).elim
      rw [hA, Set.univ_inter, probReal_univ, one_mul]
  rw [hABZ, hAZ, hBZ, hZ, hreal_prod, hreal_prod, hreal_prod, hreal_prod, probReal_univ, mul_one,
    hreal_pi, hreal_pi, hreal_pi]
  simp_rw [hcoord, Finset.prod_mul_distrib]
  ring

/-- **Theorem 4 (`\label{thm:impossibility}` — Utility--Privacy Barrier, lines 810--850)**:
For any non-coordinated $k$-silo binary randomized-response collection with per-silo mutual
information $I_1(\varepsilon) \ge \alpha > 0$, population size $n \ge 1$, privacy parameter
$\varepsilon > 0$, and exponent $\delta > 0$, once
$k \ge \frac{2 (1 + \delta) \ln n}{\alpha}$,
the maximum-likelihood adversary achieves expected de-anonymization error
$P_e \le n^{-\delta}$. -/
theorem impossibility_nonCoordinated_rr {n k : ℕ} {ε α δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hα : 0 < α) (hMI : α ≤ rrSingleSiloMI ε) (hδ : 0 < δ)
    (hk : 2 * (1 + δ) * Real.log (n : ℝ) / α ≤ (k : ℝ)) :
    expectedMLErrProb n k ε ≤ (n : ℝ) ^ (-δ) := by
  refine expectedMLErrProb_le_rpow_of_two_mul_kStar hn hε hδ (le_trans ?_ hk)
  rw [kStar_def, ← mul_div_assoc]
  have hnum : 0 ≤ 2 * (1 + δ) * Real.log (n : ℝ) := by
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  exact div_le_div_of_nonneg_left hnum hα hMI

/-- **Corollary 2 (`\label{cor:coordination}` — Coordination is Necessary, lines 869--879)**:
Under the hypotheses of Theorem 4, for any target error floor
$\eta > n^{-\delta}$, no non-coordinated $k$-silo binary randomized-response collection with
$I_1(\varepsilon) \ge \alpha > 0$ and $k \ge \frac{2 (1 + \delta) \ln n}{\alpha}$ can maintain
expected de-anonymization error $P_e \ge \eta$. -/
theorem coordination_necessary_rr {n k : ℕ} {ε α δ η : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hα : 0 < α) (hMI : α ≤ rrSingleSiloMI ε) (hδ : 0 < δ)
    (hk : 2 * (1 + δ) * Real.log (n : ℝ) / α ≤ (k : ℝ)) (hη : (n : ℝ) ^ (-δ) < η) :
    ¬(η ≤ expectedMLErrProb n k ε) := by
  have hub := impossibility_nonCoordinated_rr hn hε hα hMI hδ hk
  linarith

end ThresholdAndCoordination

/-! ### Section 8.2 and Section 9.5: Theory-of-Mind Filtering and Gaussian DP-SGD Thresholds -/

section DefenseAndGaussianInstantiation

/-- **Section 8.2 Theory-of-Mind effective population identity** (lines 922--926):
For $n \ge 1$ and $I_1 \neq 0$, at the coordination trigger $k = (1 - \delta) k^*(n, I_1)$ the
effective population size $\hat{n}_{\mathrm{eff}} = n \cdot e^{-k I_1}$ equals $n^\delta$,
while $\hat{n}_{\mathrm{eff}} = n^{1 - \delta}$ holds at $k = \delta k^*(n, I_1)$. -/
theorem tom_effective_pop_at_threshold {n : ℕ} {I₁ δ : ℝ} (hn : 1 ≤ n) (hI₁ : I₁ ≠ 0) :
    (n : ℝ) * Real.exp (-(((1 - δ) * kStar n I₁) * I₁)) = (n : ℝ) ^ δ ∧
      (n : ℝ) * Real.exp (-((δ * kStar n I₁) * I₁)) = (n : ℝ) ^ (1 - δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · rw [kStar_def, ← mul_div_assoc, div_mul_cancel₀ _ hI₁, Real.rpow_def_of_pos hn_pos,
      show Real.log (n : ℝ) * δ = Real.log (n : ℝ) + -((1 - δ) * Real.log (n : ℝ)) by ring,
      Real.exp_add, Real.exp_log hn_pos]
  · rw [kStar_def, ← mul_div_assoc, div_mul_cancel₀ _ hI₁, Real.rpow_def_of_pos hn_pos,
      show Real.log (n : ℝ) * (1 - δ) = Real.log (n : ℝ) + -(δ * Real.log (n : ℝ)) by ring,
      Real.exp_add, Real.exp_log hn_pos]

/-- **Counterexample to the Section 8.2 prose exponent assignment** (lines 924--926):
For every population size $n \ge 2$, nonzero single-silo mutual information $I_1 \neq 0$, and
target parameter $\delta \neq 1 / 2$, evaluating $n \cdot e^{-k I_1}$ at $k = (1 - \delta) k^*$
yields $n^\delta \neq n^{1 - \delta}$. -/
theorem tom_effective_pop_ne_rpow_one_sub {n : ℕ} {I₁ δ : ℝ} (hn : 2 ≤ n) (hI₁ : I₁ ≠ 0)
    (hδ : δ ≠ 1 / 2) :
    (n : ℝ) * Real.exp (-(((1 - δ) * kStar n I₁) * I₁)) ≠ (n : ℝ) ^ (1 - δ) := by
  have hn1 : 1 ≤ n := by omega
  rw [(tom_effective_pop_at_threshold hn1 hI₁).1]
  have hn_gt : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  intro hEq
  have hinj := (Real.strictMono_rpow_of_base_gt_one hn_gt).injective hEq
  exact hδ (by linarith)

/-- Gaussian DP-SGD calibration factor $c_\delta = 2 \ln(1.25 / \delta)$
(`\label{subsec:gaussian}`, lines 1132 & 1144). -/
noncomputable def gaussianCalibrationFactor (δ : ℝ) : ℝ :=
  2 * Real.log (1.25 / δ)

lemma gaussianCalibrationFactor_def (δ : ℝ) :
    gaussianCalibrationFactor δ = 2 * Real.log (1.25 / δ) := by rfl

/-- Leading-order single-silo mutual information $I_1^{\mathrm{Gauss}}(\varepsilon, \delta) =
\frac{\varepsilon^2}{8 c_\delta}$ (in nats) of the scalar Gaussian mechanism with
$\sigma = \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$ (`\label{subsec:gaussian}`, line 1134). -/
noncomputable def gaussianLeadingMI (ε δ : ℝ) : ℝ :=
  ε ^ 2 / (8 * gaussianCalibrationFactor δ)

lemma gaussianLeadingMI_def (ε δ : ℝ) :
    gaussianLeadingMI ε δ = ε ^ 2 / (8 * gaussianCalibrationFactor δ) := by rfl

/-- Leading-order Gaussian critical silo threshold
$k_{\mathrm{Gauss}}^*(n, \varepsilon, \delta) = k^*(n, I_1^{\mathrm{Gauss}}(\varepsilon, \delta))$
(`\label{subsec:gaussian}`, lines 1136--1137). -/
noncomputable def kStarGaussian (n : ℕ) (ε δ : ℝ) : ℝ :=
  kStar n (gaussianLeadingMI ε δ)

lemma kStarGaussian_def (n : ℕ) (ε δ : ℝ) :
    kStarGaussian n ε δ = kStar n (gaussianLeadingMI ε δ) := by rfl

/-- Leading-order binary randomized-response critical threshold
$k_{\mathrm{RR}}^*(n, \varepsilon) = \frac{8 \ln n}{\varepsilon^2}$
(`\label{subsec:gaussian}`, line 1142). -/
noncomputable def kStarRRApprox (n : ℕ) (ε : ℝ) : ℝ :=
  8 * Real.log (n : ℝ) / ε ^ 2

lemma kStarRRApprox_def (n : ℕ) (ε : ℝ) :
    kStarRRApprox n ε = 8 * Real.log (n : ℝ) / ε ^ 2 := by rfl

/-- **Section 9.5 Gaussian threshold amplification** (`\label{subsec:gaussian}`, lines 1136--1146):
For $n \ge 2$, $\varepsilon \neq 0$, and $0 < \delta < 1.25 e^{-1/2}$, the Gaussian calibration
factor satisfies $c_\delta = 2 \ln(1.25 / \delta) > 1$ and the Gaussian threshold satisfies
$k_{\mathrm{Gauss}}^*(n, \varepsilon, \delta) = c_\delta \cdot k_{\mathrm{RR}}^*(n, \varepsilon) >
\frac{8 \ln n}{\varepsilon^2}$. -/
theorem gaussian_threshold_amplification {n : ℕ} {ε δ : ℝ} (hn : 2 ≤ n) (hε : ε ≠ 0)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1.25 * Real.exp (-1 / 2)) :
    1 < gaussianCalibrationFactor δ ∧
      kStarGaussian n ε δ = gaussianCalibrationFactor δ * kStarRRApprox n ε ∧
      kStarRRApprox n ε < kStarGaussian n ε δ := by
  have hc : 1 < gaussianCalibrationFactor δ := by
    rw [gaussianCalibrationFactor_def]
    have hdiv : Real.exp (1 / 2) < 1.25 / δ := by
      rw [lt_div_iff₀ hδ₀]
      calc
        Real.exp (1 / 2) * δ < Real.exp (1 / 2) * (1.25 * Real.exp (-1 / 2)) :=
          mul_lt_mul_of_pos_left hδ₁ (Real.exp_pos _)
        _ = 1.25 * (Real.exp (1 / 2) * Real.exp (-1 / 2)) := by ring
        _ = 1.25 := by rw [← Real.exp_add]; norm_num
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hdiv
    rw [Real.log_exp] at hlog
    linarith
  have heq : kStarGaussian n ε δ = gaussianCalibrationFactor δ * kStarRRApprox n ε := by
    rw [kStarGaussian_def, kStar_def, gaussianLeadingMI_def, kStarRRApprox_def,
      div_div_eq_mul_div]
    ring
  have hn_real : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrr_pos : 0 < kStarRRApprox n ε := by
    rw [kStarRRApprox_def]
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn_real
    have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    positivity
  refine ⟨hc, heq, ?_⟩
  rw [heq]
  exact lt_mul_of_one_lt_left hrr_pos hc

end DefenseAndGaussianInstantiation

end Papers.arxiv_2606_16763
