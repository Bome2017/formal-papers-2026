module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.AsymptoticNormality

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Jackknife Empirical Likelihood Confidence Intervals and Wilks' Theorem for $\mathrm{CM}$

Unconditional formalization of Section 4 (`thm_jelci`, Eqs. `(11)`–`(14)`) of Suresh,
Kattumannil, and Ghosh (`arXiv:2610.34932v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `measurable_cmKernelOracle`, `cmKernelOracle_eq_uKernel_sub_sum`,
  `jelEstEqOracle_eq_orderedUStatistic_sub`: oracle kernel regularity and centered $U$-statistic
  representation.
- `jelPseudoValueOracle_eq_sub`, `jelPseudoValueFixedProbs_eq_jelPseudoValueOracle`,
  `sum_jelPseudoValueOracle_eq_mul_jelEstEqOracle`, `empLikMean_jelPseudoValueOracle_eq`,
  `sum_jelPseudoValueFixedProbs_eq_mul_jelEstEq`, `empLikMean_jelPseudoValueFixedProbs_eq`,
  `exists_sum_jelPseudoValue_ne_mul_jelEstEq`: Quenouille–Tukey delete-one jackknife sum
  identities for oracle and fixed-$\widehat{p}$ pseudo-values, plus a sample-size-$4$
  counterexample showing the plug-in pseudo-values $\widehat{V}_i(\theta)$ do not satisfy the
  linear sum identity (`main.tex`, lines 468–480).
- `cmFullInfluenceScore`, `cmPlugInVar`, `cmOracleVar`, `cmPlugInVar_eq_integral_sq`,
  `cmPlugInVar_eq_cmOracleVar_of_const_within_disp`, `cmPlugInVar_eq_cmOracleVar_of_indepFun`:
  influence-score representation of the plug-in variance $\sigma_{\mathrm{plug}}^2 =
  \mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$ and equality with $\sigma_{\mathrm{orac}}^2
  = 4 \mathrm{Var}(g_1^*)$ under constant within-category dispersion or independence.
- `tendstoInDistribution_jelWilksStatOracle`,
  `tendsto_measureReal_abs_empLikSecondMoment_sub_ge_of_avg_sq`,
  `tendsto_measureReal_exists_abs_eval_ge_sqrt_of_avg_sq`,
  `tendsto_measureReal_exists_abs_eval_ge_sqrt`,
  `tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge_of_tight`:
  unconditional $\chi^2_1$ Wilks limit theorem for the oracle statistic
  $-2 \log R^*(\mathrm{CM})$ together with reusable second-moment, maximal-deviation, and
  tightness-based Taylor-remainder transfer theorems (see `JackknifeELPlugIn` for the delete-one
  plug-in and fixed-$\widehat{p}$ JEL Wilks theorems).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

/-! ### 1. Kernel Regularity, Sum Identities, and Plug-In Sum Counterexample -/

section KernelAndSumIdentities

/-- Borel measurability of `cmKernelOracle p` on `Fin 2 → ℝ × Fin R`. -/
theorem measurable_cmKernelOracle {R : ℕ} (p : Fin R → ℝ) :
    Measurable (cmKernelOracle p) := by
  have heq : cmKernelOracle p = (fun z : Fin 2 → ℝ × Fin R ↦ |(z 0).1 - (z 1).1|) *
      (fun z : Fin 2 → ℝ × Fin R ↦ catWeight p (z 0).2 (z 1).2) :=
    funext fun z ↦ cmKernelOracle_def p z
  rw [heq]
  exact (by fun_prop : Measurable fun z : Fin 2 → ℝ × Fin R ↦ |(z 0).1 - (z 1).1|).mul
    ((Measurable.of_discrete (f := fun q : Fin R × Fin R ↦ catWeight p q.1 q.2)).comp
      (by fun_prop : Measurable fun z : Fin 2 → ℝ × Fin R ↦ ((z 0).2, (z 1).2)))

/-- Pointwise decomposition of `cmKernelOracle p` in terms of `uKernel` and `uSubKernel`. -/
theorem cmKernelOracle_eq_uKernel_sub_sum {R : ℕ} (p : Fin R → ℝ)
    (w : Fin 2 → ℝ × Fin R) :
    cmKernelOracle p w = uKernel w - ∑ k : Fin R, (p k)⁻¹ * uSubKernel k w := by
  simp only [cmKernelOracle_def, catWeight_def, uKernel_def, uSubKernel_def, mul_sub, mul_one,
    Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    by_cases h : (w 0).2 = k ∧ (w 1).2 = k <;> simp [h, mul_comm])

/-- Exact representation of the oracle estimating equation $S_n^*(\theta) = \widehat{\mathrm{CM}}^*
- \theta$ as a centered degree-$2$ complete $U$-statistic (`main.tex`, Eq. `(14)`). -/
theorem jelEstEqOracle_eq_orderedUStatistic_sub {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin n → ℝ × Fin R) :
    jelEstEqOracle p θ z = orderedUStatistic (cmKernelOracle p) z - θ := by
  rw [jelEstEqOracle_def, cmHatOracle_eq_orderedUStatistic]

/-- Shifting any estimating functional by a constant $\theta$ shifts its delete-one jackknife
pseudo-values by $-\theta$. -/
theorem jelPseudoValueOracle_eq_sub {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValueOracle p θ z i =
      jackknifePseudoValue (orderedUStatistic (cmKernelOracle p))
        (orderedUStatistic (cmKernelOracle p)) z i - θ := by
  rw [jelPseudoValueOracle_def, jackknifePseudoValue_def, jackknifeReplicate_apply,
    jelEstEqOracle_eq_orderedUStatistic_sub, jelEstEqOracle_eq_orderedUStatistic_sub,
    jackknifePseudoValue_def, jackknifeReplicate_apply]
  simp only [smul_eq_mul]; push_cast; ring

/-- Equality of the fixed-$\widehat{p}$ jackknife pseudo-values with the oracle pseudo-values
evaluated at $p = \widehat{p}(z)$. -/
theorem jelPseudoValueFixedProbs_eq_jelPseudoValueOracle {n R : ℕ} (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValueFixedProbs θ z i = jelPseudoValueOracle (fun k ↦ pHat k z) θ z i := rfl

/-- **Quenouille–Tukey pseudo-value sum identity for $S_n^*(\theta)$** (`main.tex`, lines 468–480):
for $2 \le n$, $\sum_{i=1}^{n+1} \widehat{V}_i^*(\theta) = (n + 1) S_{n+1}^*(\theta)$. -/
theorem sum_jelPseudoValueOracle_eq_mul_jelEstEqOracle {n R : ℕ} (hn : 2 ≤ n)
    (p : Fin R → ℝ) (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    ∑ i : Fin (n + 1), jelPseudoValueOracle p θ z i =
      ((n + 1 : ℕ) : ℝ) * jelEstEqOracle p θ z := by
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsum_u : ∑ i : Fin (n + 1), jackknifePseudoValue (orderedUStatistic (cmKernelOracle p))
      (orderedUStatistic (cmKernelOracle p)) z i =
      ((n + 1 : ℕ) : ℝ) * orderedUStatistic (cmKernelOracle p) z := by
    have hmul := congrArg (((n + 1 : ℕ) : ℝ) * ·)
      (avg_jackknifePseudoValue_orderedUStatistic (r := 1) hn (cmKernelOracle p) z)
    rwa [← mul_assoc, mul_inv_cancel₀ hn1_ne, one_mul] at hmul
  simp_rw [jelPseudoValueOracle_eq_sub, Finset.sum_sub_distrib, hsum_u, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, jelEstEqOracle_eq_orderedUStatistic_sub]
  ring

/-- Sample mean of the oracle jackknife pseudo-values equals $S_{n+1}^*(\theta)$ for $2 \le n$. -/
theorem empLikMean_jelPseudoValueOracle_eq {n R : ℕ} (hn : 2 ≤ n)
    (p : Fin R → ℝ) (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    empLikMean (jelPseudoValueOracle p θ z) = jelEstEqOracle p θ z := by
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [empLikMean_def, Fintype.card_fin, sum_jelPseudoValueOracle_eq_mul_jelEstEqOracle hn,
    ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]

/-- **Quenouille–Tukey pseudo-value sum identity for fixed-$\widehat{p}$ jackknife** (`main.tex`,
Eq. `(13)` and lines 468–480). -/
theorem sum_jelPseudoValueFixedProbs_eq_mul_jelEstEq {n R : ℕ} (hn : 2 ≤ n)
    (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    ∑ i : Fin (n + 1), jelPseudoValueFixedProbs θ z i = ((n + 1 : ℕ) : ℝ) * jelEstEq θ z := by
  simp_rw [jelPseudoValueFixedProbs_eq_jelPseudoValueOracle]
  exact sum_jelPseudoValueOracle_eq_mul_jelEstEqOracle hn (fun k ↦ pHat k z) θ z

/-- Sample mean of the fixed-$\widehat{p}$ jackknife pseudo-values equals $S_{n+1}(\theta)$ for
$2 \le n$. -/
theorem empLikMean_jelPseudoValueFixedProbs_eq {n R : ℕ} (hn : 2 ≤ n)
    (θ : ℝ) (z : Fin (n + 1) → ℝ × Fin R) :
    empLikMean (jelPseudoValueFixedProbs θ z) = jelEstEq θ z := by
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [empLikMean_def, Fintype.card_fin, sum_jelPseudoValueFixedProbs_eq_mul_jelEstEq hn,
    ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]

private lemma orderedUStatistic_fin_two_eq {n : ℕ} (_ : 2 ≤ n) {α : Type*}
    (h : (Fin 2 → α) → ℝ) (x : Fin n → α) :
    orderedUStatistic h x = ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else h ![x i, x j] := by
  classical
  have hcard : Fintype.card (Fin 2 ↪ Fin n) = n * (n - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_succ, Nat.descFactorial_one]; ring
  let eEquiv : (Fin 2 ↪ Fin n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
    ⟨fun e ↦ ⟨(e 0, e 1), e.injective.ne (by decide)⟩,
     fun p ↦ ⟨![p.1.1, p.1.2], fun a b hab ↦ by
       fin_cases a <;> fin_cases b <;> simp_all [p.2, Ne.symm p.2]⟩,
     fun e ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ by ext <;> rfl⟩
  have hsum : ∑ e : Fin 2 ↪ Fin n, h (x ∘ e) =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else h ![x i, x j] := by
    rw [Fintype.sum_equiv eEquiv _ (fun p ↦ h ![x p.1.1, x p.1.2])
      (fun e ↦ congrArg h (funext fun i ↦ by fin_cases i <;> rfl)),
      (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))
        (by simp) (fun p ↦ h ![x p.1, x p.2])).symm, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      dsimp only; split_ifs <;> simp_all
  rw [orderedUStatistic_def, smul_eq_mul, hcard, hsum]

/-- **Counterexample for the plug-in jackknife sum identity (`main.tex`, lines 468–480)**:
on $z = ((0, 0), (1, 0), (2, 1), (5, 1))$, all full-sample and LOO $\widehat{p}_k$ are positive, yet
$\sum_{i=1}^4 \widehat{V}_i(\theta) = 4/3 - 4\theta \ne 16/3 - 4\theta = 4 S_4(\theta)$. -/
theorem exists_sum_jelPseudoValue_ne_mul_jelEstEq :
    ∃ (z : Fin 4 → ℝ × Fin 2), (∀ k : Fin 2, 0 < pHat k z) ∧
      (∀ (i : Fin 4) (k : Fin 2), 0 < pHat k (i.removeNth z)) ∧
      ∀ θ : ℝ, ∑ i : Fin 4, jelPseudoValue θ z i ≠ ((4 : ℕ) : ℝ) * jelEstEq θ z := by
  let z : Fin 4 → ℝ × Fin 2 := ![(0, 0), (1, 0), (2, 1), (5, 1)]
  have hcm : cmHat z = 4 / 3 := by
    rw [cmHat_def, Fin.sum_univ_two, uHat_def, uSubHat_def, uSubHat_def,
      orderedUStatistic_fin_two_eq (by omega), orderedUStatistic_fin_two_eq (by omega),
      orderedUStatistic_fin_two_eq (by omega), pHat_def, pHat_def]
    simp only [uKernel_def, uSubKernel_def, Fin.sum_univ_four, z]; norm_num
  have hcm_rm (i : Fin 4) : cmHat (i.removeNth z) = ![7 / 6, 11 / 6, 17 / 6, 5 / 6] i := by
    fin_cases i <;>
    · rw [cmHat_def, Fin.sum_univ_two, uHat_def, uSubHat_def, uSubHat_def,
        orderedUStatistic_fin_two_eq (by omega), orderedUStatistic_fin_two_eq (by omega),
        orderedUStatistic_fin_two_eq (by omega), pHat_def, pHat_def]
      simp only [uKernel_def, uSubKernel_def, Fin.sum_univ_three, Fin.removeNth, Fin.succAbove, z]
      norm_num
  refine ⟨z, fun k ↦ by fin_cases k <;> · rw [pHat_def, Fin.sum_univ_four]; simp only [z]; norm_num,
    fun i k ↦ by
      fin_cases i <;> fin_cases k <;>
      · rw [pHat_def, Fin.sum_univ_three]; simp only [Fin.removeNth, Fin.succAbove, z]; norm_num,
    fun θ hEq ↦ ?_⟩
  simp only [Fin.sum_univ_four, jelPseudoValue_def, jackknifePseudoValue_def,
    jackknifeReplicate_apply, jelEstEq_def, smul_eq_mul, hcm, hcm_rm] at hEq
  norm_num at hEq; linarith

private lemma measurable_orderedUStatistic_local {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) :
    Measurable (fun x : Fin n → α ↦ orderedUStatistic h x) := by
  simp only [orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    hh.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)))

/-- Borel measurability of `jelPseudoValueOracle p θ z i`. -/
theorem measurable_jelPseudoValueOracle {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (i : Fin (n + 1)) :
    Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ jelPseudoValueOracle p θ z i) := by
  simp_rw [jelPseudoValueOracle_eq_sub, jackknifePseudoValue_def, jackknifeReplicate_apply,
    smul_eq_mul]
  exact ((measurable_const.mul (measurable_orderedUStatistic_local (n := n + 1)
    (measurable_cmKernelOracle p))).sub (measurable_const.mul
      ((measurable_orderedUStatistic_local (measurable_cmKernelOracle p)).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j))))).sub
    measurable_const

/-- Borel measurability of `jelEstEq θ z`. -/
theorem measurable_jelEstEq {n R : ℕ} (θ : ℝ) :
    Measurable (fun z : Fin n → ℝ × Fin R ↦ jelEstEq θ z) :=
  (show (fun z : Fin n → ℝ × Fin R ↦ jelEstEq θ z) = fun z ↦ cmHat z - θ from rfl) ▸
    measurable_cmHat.sub measurable_const

/-- Borel measurability of `jelPseudoValue θ z i`. -/
theorem measurable_jelPseudoValue {n R : ℕ} (θ : ℝ) (i : Fin (n + 1)) :
    Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ jelPseudoValue θ z i) := by
  simp only [jelPseudoValue_def, jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul]
  exact (measurable_const.mul (measurable_jelEstEq θ)).sub (measurable_const.mul
    ((measurable_jelEstEq θ).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j))))

/-- Borel measurability of `jelPseudoValueFixedProbs θ z i`. -/
theorem measurable_jelPseudoValueFixedProbs {n R : ℕ} (θ : ℝ) (i : Fin (n + 1)) :
    Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ jelPseudoValueFixedProbs θ z i) := by
  simp only [jelPseudoValueFixedProbs_def, jackknifePseudoValue_def, jackknifeReplicate_apply,
    jelEstEqOracle_def, cmHatOracle_def, smul_eq_mul]
  have hrm : Measurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ i.removeNth z) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)
  exact (measurable_const.mul (measurable_jelEstEq θ)).sub (measurable_const.mul
    (((measurable_uHat.comp hrm).sub (Finset.measurable_fun_sum Finset.univ fun k _ ↦
      ((measurable_uSubHat k).comp hrm).div (measurable_pHat k))).sub measurable_const))

end KernelAndSumIdentities

/-! ### 2. Influence Scores, Asymptotic Variances, and Oracle Wilks Limit -/

section InfluenceAndVariances

/-- Linearized plug-in influence score
$\psi_{\mathrm{plug}}(w) = \mathbf{g}^\top \psi_{\mathrm{full}}(w)$. -/
@[expose] noncomputable def cmFullInfluenceScore {R : ℕ} (μ : Measure (ℝ × Fin R))
    (w : ℝ × Fin R) : ℝ :=
  ∑ j : Fin (2 * R + 1), cmDeltaGrad μ j * cmFullInfluence μ w j

/-- Defining formula for `cmFullInfluenceScore`. -/
lemma cmFullInfluenceScore_def {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) :
    cmFullInfluenceScore μ w = ∑ j : Fin (2 * R + 1), cmDeltaGrad μ j * cmFullInfluence μ w j := rfl

/-- True asymptotic variance $\sigma_{\mathrm{plug}}^2 =
\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$ of $\sqrt{n}(\widehat{\mathrm{CM}} -
\mathrm{CM})$. -/
@[expose] noncomputable def cmPlugInVar {R : ℕ} (μ : Measure (ℝ × Fin R)) : ℝ :=
  cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ)

/-- Defining formula for `cmPlugInVar`. -/
lemma cmPlugInVar_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmPlugInVar μ = cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) := rfl

/-- Oracle asymptotic variance $\sigma_{\mathrm{orac}}^2 = 4\,\mathrm{Var}_\mu(g_1^*)$. -/
@[expose] noncomputable def cmOracleVar {R : ℕ} (μ : Measure (ℝ × Fin R)) : ℝ :=
  4 * Var[uStatProj1 μ (cmKernelOracle (catProb μ)); μ]

/-- Defining formula for `cmOracleVar`. -/
lemma cmOracleVar_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmOracleVar μ = 4 * Var[uStatProj1 μ (cmKernelOracle (catProb μ)); μ] := rfl

/-- Explicit expansion of `cmFullInfluenceScore μ w` in terms of `uStatProj1` and centered category
indicators. -/
lemma cmFullInfluenceScore_eq {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) :
    cmFullInfluenceScore μ w = 2 * uStatProj1 μ uKernel w -
        ∑ k : Fin R, (2 * uStatProj1 μ (uSubKernel k) w) / catProb μ k +
        ∑ k : Fin R, (uStatMean μ (uSubKernel k) / catProb μ k ^ 2) *
          ((if w.2 = k then (1 : ℝ) else 0) - catProb μ k) := by
  rw [cmFullInfluenceScore_def, sum_fin_two_mul_add_one]
  simp only [cmDeltaGrad_uIdx, cmDeltaGrad_uSubIdx, cmDeltaGrad_pIdx, cmFullInfluence_uIdx,
    cmFullInfluence_uSubIdx, cmFullInfluence_pIdx, one_mul, neg_mul, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma measurable_uStatProj1_local {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] {h : (Fin 2 → ℝ × Fin R) → ℝ} (hh : Measurable h) :
    Measurable (uStatProj1 μ h) := by
  rw [show uStatProj1 μ h = fun w ↦ ∫ y : Fin 2 → ℝ × Fin R,
      h (Function.update y 0 w) ∂(Measure.pi fun _ : Fin 2 ↦ μ) - uStatMean μ h from
    funext (uStatProj1_def μ h)]
  have hupd : Measurable (fun q : (ℝ × Fin R) × (Fin 2 → ℝ × Fin R) ↦
      h (Function.update q.2 0 q.1)) := hh.comp (measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · simpa using measurable_fst
    · exact (measurable_pi_apply (1 : Fin 2)).comp measurable_snd)
  exact hupd.stronglyMeasurable.integral_prod_right.measurable.sub measurable_const

private lemma memLp_two_cmFullInfluence_coord_local {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (j : Fin (2 * R + 1)) : MemLp (fun w ↦ cmFullInfluence μ w j) 2 μ := by
  simp only [cmFullInfluence_def, mkFullVec_def]
  split_ifs
  · exact (memLp_two_uStatProj1 μ (memLp_two_uKernel μ hX2)).const_mul 2
  · exact (memLp_two_uStatProj1 μ (memLp_two_uSubKernel μ hX2 _)).const_mul 2
  · refine memLp_of_bounded (a := -2) (b := 2) (Eventually.of_forall fun w ↦ ?_)
      ((measurable_catInd _).sub measurable_const).aestronglyMeasurable 2
    have h0 : 0 ≤ catProb μ ⟨j.val - (R + 1), by omega⟩ := measureReal_nonneg
    have h1 : catProb μ ⟨j.val - (R + 1), by omega⟩ ≤ 1 := measureReal_le_one
    dsimp only [Pi.sub_apply]; split_ifs <;> constructor <;> linarith

private lemma integral_cmFullInfluence_coord_local {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (j : Fin (2 * R + 1)) : ∫ w, cmFullInfluence μ w j ∂μ = 0 := by
  simp only [cmFullInfluence_def, mkFullVec_def]
  split_ifs
  · rw [integral_const_mul,
      integral_uStatProj1 μ ((memLp_two_uKernel μ hX2).integrable one_le_two), mul_zero]
  · rw [integral_const_mul,
      integral_uStatProj1 μ ((memLp_two_uSubKernel μ hX2 _).integrable one_le_two), mul_zero]
  · set k : Fin R := ⟨j.val - (R + 1), by omega⟩
    rw [integral_sub (integrable_catInd μ k) (integrable_const _), integral_catInd μ k,
      integral_const, probReal_univ, one_smul, sub_self]

/-- Borel measurability of `cmFullInfluenceScore μ`. -/
theorem measurable_cmFullInfluenceScore {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] : Measurable (cmFullInfluenceScore μ) := by
  rw [funext (cmFullInfluenceScore_eq μ)]
  refine ((measurable_const.mul (measurable_uStatProj1_local μ measurable_uKernel)).sub
    (Finset.measurable_fun_sum Finset.univ fun k _ ↦ (measurable_const.mul
      (measurable_uStatProj1_local μ (measurable_uSubKernel k))).div_const _)).add
    (Finset.measurable_fun_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_catInd k).sub measurable_const))

/-- Square-integrability of `cmFullInfluenceScore μ` under $\mu$ when $X \in L^2(\mu)$. -/
theorem memLp_two_cmFullInfluenceScore {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (cmFullInfluenceScore μ) 2 μ :=
  (funext (cmFullInfluenceScore_def μ)) ▸ memLp_finsetSum Finset.univ fun j _ ↦
    (memLp_two_cmFullInfluence_coord_local μ hX2 j).const_mul (cmDeltaGrad μ j)

/-- Zero-mean centering $\int \psi_{\mathrm{plug}}(w)\,\mathrm{d}\mu(w) = 0$ when
$X \in L^2(\mu)$. -/
theorem integral_cmFullInfluenceScore {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    ∫ w, cmFullInfluenceScore μ w ∂μ = 0 := by
  simp_rw [cmFullInfluenceScore_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((memLp_two_cmFullInfluence_coord_local μ hX2 j).const_mul _).integrable one_le_two]
  simp_rw [integral_const_mul, integral_cmFullInfluence_coord_local μ hX2, mul_zero,
    Finset.sum_const_zero]

/-- Identity $\sigma_{\mathrm{plug}}^2 = \int \psi_{\mathrm{plug}}(w)^2\,\mathrm{d}\mu(w)$ when
$X \in L^2(\mu)$. -/
theorem cmPlugInVar_eq_integral_sq {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    cmPlugInVar μ = ∫ w, (cmFullInfluenceScore μ w) ^ 2 ∂μ := by
  have hf := fun j ↦ memLp_two_cmFullInfluence_coord_local μ hX2 j
  have hm := fun j ↦ integral_cmFullInfluence_coord_local μ hX2 j
  have hint (i j : Fin (2 * R + 1)) :
      Integrable (fun w ↦ (cmDeltaGrad μ i * cmFullInfluence μ w i) *
        (cmDeltaGrad μ j * cmFullInfluence μ w j)) μ :=
    ((hf i).const_mul (cmDeltaGrad μ i)).integrable_mul ((hf j).const_mul (cmDeltaGrad μ j))
  have hcov (i j : Fin (2 * R + 1)) : cmDeltaGrad μ i * (cmFullCovMatrix μ i j * cmDeltaGrad μ j) =
      ∫ w, (cmDeltaGrad μ i * cmFullInfluence μ w i) *
        (cmDeltaGrad μ j * cmFullInfluence μ w j) ∂μ := by
    simp only [cmFullCovMatrix_apply, covariance, hm i, hm j, sub_zero]
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [cmPlugInVar_def]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hcov,
    fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq, cmFullInfluenceScore_def])

/-- Nonnegativity $0 \le \sigma_{\mathrm{plug}}^2$ of the plug-in asymptotic variance when
$X \in L^2(\mu)$. -/
theorem cmPlugInVar_nonneg {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    0 ≤ cmPlugInVar μ :=
  (cmPlugInVar_eq_integral_sq μ hX2) ▸ integral_nonneg fun _ ↦ sq_nonneg _

/-- First-order Hoeffding projection decomposition of `cmKernelOracle (catProb μ)`. -/
lemma uStatProj1_cmKernelOracle_eq {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (w : ℝ × Fin R) :
    uStatProj1 μ (cmKernelOracle (catProb μ)) w =
      uStatProj1 μ uKernel w - ∑ k : Fin R, (catProb μ k)⁻¹ * uStatProj1 μ (uSubKernel k) w := by
  have hcons : Measurable (fun u : Fin 1 → ℝ × Fin R ↦ (Fin.cons w u : Fin 2 → ℝ × Fin R)) :=
    measurable_pi_iff.mpr fun j ↦ by
      fin_cases j <;> [exact measurable_const; exact measurable_pi_apply 0]
  have hu_int : Integrable (fun u : Fin 1 → ℝ × Fin R ↦ uKernel (Fin.cons w u))
      (Measure.pi fun _ : Fin 1 ↦ μ) := by
    have hsub : Integrable (fun u : Fin 1 → ℝ × Fin R ↦ w.1 - (u 0).1)
        (Measure.pi fun _ : Fin 1 ↦ μ) :=
      (integrable_const w.1).sub
        ((measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).integrable_comp_of_integrable
          (hX2.integrable one_le_two))
    simpa only [uKernel_def, Fin.cons_zero, Fin.cons_one] using hsub.abs
  have husub_int (k : Fin R) : Integrable (fun u : Fin 1 → ℝ × Fin R ↦
      (catProb μ k)⁻¹ * uSubKernel k (Fin.cons w u)) (Measure.pi fun _ : Fin 1 ↦ μ) :=
    (hu_int.mono' ((measurable_uSubKernel k).comp hcons).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, Function.comp_apply, uSubKernel_def, uKernel_def, abs_mul, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> norm_num))).const_mul _
  simp_rw [uStatProj1_eq_integral_finCons, cmKernelOracle_eq_uKernel_sub_sum]
  rw [integral_sub hu_int (integrable_finsetSum Finset.univ fun k _ ↦ husub_int k),
    integral_finsetSum Finset.univ fun k _ ↦ husub_int k,
    uStatMean_cmKernelOracle μ, cmUnivariate_eq_sub_sum μ hX2]
  simp_rw [integral_const_mul, div_eq_inv_mul, mul_sub, Finset.sum_sub_distrib]; ring

/-- Under constant within-category dispersion $U_k = c p_k^2$ with $p_k > 0$, the plug-in
influence score coincides pointwise with $2 g_1^*(w)$. -/
theorem cmFullInfluenceScore_eq_of_const_within_disp {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hdisp : ∃ c : ℝ, ∀ k : Fin R, uStatMean μ (uSubKernel k) = c * (catProb μ k) ^ 2)
    (w : ℝ × Fin R) :
    cmFullInfluenceScore μ w = 2 * uStatProj1 μ (cmKernelOracle (catProb μ)) w := by
  obtain ⟨c, hc⟩ := hdisp
  have hcat : ∑ k : Fin R, (uStatMean μ (uSubKernel k) / catProb μ k ^ 2) *
      ((if w.2 = k then (1 : ℝ) else 0) - catProb μ k) = 0 := by
    simp_rw [show ∀ k : Fin R, (uStatMean μ (uSubKernel k) / catProb μ k ^ 2) *
        ((if w.2 = k then (1 : ℝ) else 0) - catProb μ k) =
        c * ((if w.2 = k then (1 : ℝ) else 0) - catProb μ k) from fun k ↦ by
      rw [hc k]; field_simp [(hp k).ne']]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_catProb_eq_one μ]
    simp
  rw [cmFullInfluenceScore_eq, hcat, add_zero, uStatProj1_cmKernelOracle_eq μ hX2,
    mul_sub, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Equality $\sigma_{\mathrm{plug}}^2 = \sigma_{\mathrm{orac}}^2$ under constant within-category
dispersion $U_k = c p_k^2$ with $p_k > 0$. -/
theorem cmPlugInVar_eq_cmOracleVar_of_const_within_disp {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hdisp : ∃ c : ℝ, ∀ k : Fin R, uStatMean μ (uSubKernel k) = c * (catProb μ k) ^ 2) :
    cmPlugInVar μ = cmOracleVar μ := by
  rw [cmPlugInVar_eq_integral_sq μ hX2, cmOracleVar_def,
    variance_uStatProj1_eq_integral_sq μ (memLp_two_cmKernelOracle μ hX2 (catProb μ))]
  simp_rw [cmFullInfluenceScore_eq_of_const_within_disp μ hX2 hp hdisp, mul_pow,
    integral_const_mul]; norm_num

/-- Equality $\sigma_{\mathrm{plug}}^2 = \sigma_{\mathrm{orac}}^2$ under independence
$X \perp Y$ with $p_k > 0$. -/
theorem cmPlugInVar_eq_cmOracleVar_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hind : IndepFun Prod.fst Prod.snd μ) (hp : ∀ k : Fin R, 0 < catProb μ k) :
    cmPlugInVar μ = cmOracleVar μ :=
  cmPlugInVar_eq_cmOracleVar_of_const_within_disp μ hX2 hp
    ⟨uStatMean μ uKernel, fun k ↦ uStatMean_uSubKernel_eq_mul_sq_of_indepFun μ hX2 hind k⟩

/-- **Oracle JEL Wilks Limit (`main.tex`, `thm_jelci`)**: when $X \in L^2(\mu)$ and
$\mathrm{Var}_\mu(g_1^*) > 0$, $-2 \log R^*(\mathrm{CM}) \xrightarrow{d} \chi^2_1$. -/
theorem tendstoInDistribution_jelWilksStatOracle {Ω'' : Type*} [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → ℝ}
    (hW : HasLaw W (chiSquaredMeasure 1) P'') {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hσ : 0 < Var[uStatProj1 μ (cmKernelOracle (catProb μ)); μ]) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        jelWilksStatOracle (catProb μ) (cmUnivariate μ) z)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  let p := catProb μ; let h := cmKernelOracle p; let θ := cmUnivariate μ
  let V : (n : ℕ) → (Fin (n + 1) → ℝ × Fin R) → Fin (n + 1) → ℝ :=
    fun _ z i ↦ jelPseudoValueOracle p θ z i
  let σSq : ℝ := ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ h; μ]
  have hσSq : 0 < σSq := mul_pos (by norm_num) hσ
  have hh_sym := isSymmetricKernel_cmKernelOracle p
  have hh_meas := measurable_cmKernelOracle p
  have hh2 := memLp_two_cmKernelOracle μ hX2 p
  have hθ_eq : uStatMean μ h = θ := uStatMean_cmKernelOracle μ
  have hvar_eq : NNReal.mk σSq hσSq.le =
      NNReal.mk ((((1 : ℕ) : ℝ) + 1) ^ 2 * Var[uStatProj1 μ h; μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) :=
    NNReal.coe_injective (by dsimp [σSq]; norm_num)
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨σSq, hσSq.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hbase := tendstoInDistribution_orderedUStatistic μ hh_sym hh2
  rw [← hvar_eq] at hbase
  have hclt_u : TendstoInDistribution (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        √((n + 1 : ℕ) : ℝ) * (orderedUStatistic h z - uStatMean μ h)) atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) (gaussianReal (0 : ℝ) ⟨σSq, hσSq.le⟩) :=
    ⟨fun n ↦ hbase.forall_aemeasurable (n + 1), hbase.aemeasurable_limit,
      hbase.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hclt : TendstoInDistribution (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        √((n + 1 : ℕ) : ℝ) * empLikMean (V n z)) atTop (id : ℝ → ℝ)
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) (gaussianReal (0 : ℝ) ⟨σSq, hσSq.le⟩) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_u
      (fun n ↦ (measurable_const.mul (measurable_empLikMean.comp
        (measurable_pi_iff.mpr (measurable_jelPseudoValueOracle p θ)))).aemeasurable)
      fun ε hε ↦ tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    have hemp : {z : Fin (n + 1) → ℝ × Fin R | ε ≤ dist (√((n + 1 : ℕ) : ℝ) *
        empLikMean (V n z)) (√((n + 1 : ℕ) : ℝ) * (orderedUStatistic h z - uStatMean μ h))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ↦ by
        have heq : empLikMean (V n z) = orderedUStatistic h z - uStatMean μ h := by
          dsimp only [V]; rw [empLikMean_jelPseudoValueOracle_eq hn,
            jelEstEqOracle_eq_orderedUStatistic_sub, hθ_eq]
        simpa [heq, dist_self] using not_le_of_gt hε
    rw [hemp, measureReal_empty]
  exact tendstoInDistribution_empLikWilksStat hσSq
    (fun _ i ↦ (measurable_jelPseudoValueOracle p θ i).aemeasurable) HasLaw.id hW hclt
    (fun _ hε ↦ (tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge μ hh_meas hh_sym hh2
      hε).congr fun n ↦ congrArg (Measure.pi fun _ : Fin (n + 1) ↦ μ).real <| Set.ext fun z ↦ by
        simp only [Set.mem_ofPred_eq, empLikSecondMoment_def, Fintype.card_fin,
          jelPseudoValueOracle_eq_sub]
        dsimp only [h, p, σSq]
        rw [show cmUnivariate μ = uStatMean μ (cmKernelOracle (catProb μ)) from hθ_eq.symm]
        norm_num)
    (fun _ hε ↦ (tendsto_measureReal_exists_abs_jackknifePseudoValue_sub_ge_sqrt μ hh_meas hh_sym
      hh2 hε).congr fun n ↦ congrArg (Measure.pi fun _ : Fin (n + 1) ↦ μ).real <| Set.ext fun z ↦
        by
          simp only [Set.mem_ofPred_eq, jelPseudoValueOracle_eq_sub]
          rw [show cmUnivariate μ = uStatMean μ (cmKernelOracle (catProb μ)) from hθ_eq.symm])

end InfluenceAndVariances

/-! ### 3. Reusable Second-Moment, Maximal-Deviation, and Tightness Transfers -/

section ELTransferHelpers

/-- Constant-multiple convergence in probability: $|A_n| \xrightarrow{p} 0 \implies |c A_n|
\xrightarrow{p} 0$. -/
lemma tendsto_measureReal_abs_const_mul_ge {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A : (n : ℕ) → Ω n → ℝ} (c : ℝ)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |c * A n ω|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hA (ε / (|c| + 1)) (div_pos hε (by positivity)))
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [abs_mul] at hω; by_contra! hlt
  have h1 : |c| * |A n ω| < (|c| + 1) * (ε / (|c| + 1)) :=
    mul_lt_mul' (by linarith) hlt (abs_nonneg _) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith

/-- Squaring preserves convergence to $0$ in probability:
$|A_n| \xrightarrow{p} 0 \implies |A_n^2| \xrightarrow{p} 0$. -/
lemma tendsto_measureReal_abs_sq_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {A : (n : ℕ) → Ω n → ℝ}
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(A n ω) ^ 2|}) atTop (𝓝 0) := by
  simp_rw [sq]
  simpa only [mul_zero, sub_zero] using tendsto_measureReal_abs_mul_tendsto_zero (a := 0) (b := 0)
    (fun _ hδ ↦ by simpa only [sub_zero] using hA _ hδ)
    (fun _ hδ ↦ by simpa only [sub_zero] using hA _ hδ) hε

/-- Second-moment consistency transfer under $L^2$-mean-square perturbation. -/
theorem tendsto_measureReal_abs_empLikSecondMoment_sub_ge_of_avg_sq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {U V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |empLikSecondMoment (U n ω) - σSq|}) atTop (𝓝 0))
    (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω |
      ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (V n ω i - U n ω i) ^ 2}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |empLikSecondMoment (V n ω) - σSq|})
      atTop (𝓝 0) := by
  let η : ℝ := min 1 ((ε / 4) / (σSq + 1))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hησ : η * σSq < ε / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hσ).trans_lt
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)
  let δ₁ : ℝ := min (ε / 4) 1; let δ₂ : ℝ := (ε / 4) / (1 + η⁻¹)
  have hlim : Tendsto (fun n ↦ (P n).real {ω | δ₁ ≤ |empLikSecondMoment (U n ω) - σSq|} +
      (P n).real {ω | δ₂ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (V n ω i - U n ω i) ^ 2})
      atTop (𝓝 (0 + 0)) :=
    (hU δ₁ (lt_min (by positivity) zero_lt_one)).add (hdiff δ₂ (by positivity))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using hlim)
  refine (measureReal_mono ?_).trans (measureReal_union_le (μ := P n) _ _)
  intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hgood
  obtain ⟨h1, h2⟩ := hgood
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hterm (i : Fin (n + 1)) : |(V n ω i) ^ 2 - (U n ω i) ^ 2| ≤
      η * (U n ω i) ^ 2 + (1 + η⁻¹) * (V n ω i - U n ω i) ^ 2 := by
    let a := U n ω i; let b := V n ω i - U n ω i
    have hy : 0 ≤ η⁻¹ * (η * |a| - |b|) ^ 2 := by positivity
    rw [sub_sq, mul_pow, sq_abs, sq_abs, mul_assoc (2 : ℝ), mul_assoc η, ← abs_mul,
      show η⁻¹ * (η ^ 2 * a ^ 2 - 2 * (η * |a * b|) + b ^ 2) =
        η * a ^ 2 + η⁻¹ * b ^ 2 - 2 * |a * b| by field_simp [hη_pos.ne']; ring] at hy
    have htri : |V n ω i ^ 2 - U n ω i ^ 2| ≤ 2 * |a * b| + b ^ 2 := by
      rw [show V n ω i ^ 2 - U n ω i ^ 2 = 2 * (a * b) + b ^ 2 by dsimp [a, b]; ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos two_pos, abs_sq])
    dsimp only [a, b] at hy htri; linarith
  have hdiff_le : |empLikSecondMoment (V n ω) - empLikSecondMoment (U n ω)| ≤
      η * empLikSecondMoment (U n ω) +
        (1 + η⁻¹) * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (V n ω i - U n ω i) ^ 2) := by
    simp only [empLikSecondMoment_def, Fintype.card_fin]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hterm i)) (inv_nonneg.mpr hn1_pos.le)).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring)
  have hrem2 : (1 + η⁻¹) * (((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1), (V n ω i - U n ω i) ^ 2) < ε / 4 := by
    have hm := mul_lt_mul_of_pos_left h2 (by positivity : 0 < 1 + η⁻¹)
    rwa [show (1 + η⁻¹) * δ₂ = ε / 4 by dsimp [δ₂]; field_simp] at hm
  have htri2 := abs_add_le (empLikSecondMoment (V n ω) - empLikSecondMoment (U n ω))
    (empLikSecondMoment (U n ω) - σSq)
  rw [sub_add_sub_cancel] at htri2
  have hηS := mul_le_mul_of_nonneg_left (show empLikSecondMoment (U n ω) ≤ σSq + δ₁ by
    linarith [(abs_lt.mp h1).2]) hη_pos.le
  have hηδ : η * δ₁ ≤ ε / 4 :=
    (mul_le_mul (min_le_left 1 _) (min_le_left (ε / 4) 1)
      (lt_min (by positivity) zero_lt_one).le zero_le_one).trans_eq (one_mul _)
  linarith [lt_of_lt_of_le h1 (min_le_left _ _)]

/-- Maximal-deviation transfer under $L^2$-mean-square perturbation. -/
theorem tendsto_measureReal_exists_abs_eval_ge_sqrt_of_avg_sq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {U V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ}
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |U n ω i|}) atTop (𝓝 0))
    (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (P n).real {ω |
      ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (V n ω i - U n ω i) ^ 2}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
        {ω | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ i : Fin (n + 1),
        (ε / 2) * √((n + 1 : ℕ) : ℝ) ≤ |U n ω i|} +
      (P n).real {ω | (ε / 2) ^ 2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), (V n ω i - U n ω i) ^ 2}) atTop (𝓝 (0 + 0)) :=
    (hU (ε / 2) (half_pos hε)).add (hdiff ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε)))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using hlim)
  refine (measureReal_mono ?_).trans (measureReal_union_le (μ := P n) _ _)
  rintro ω ⟨i, hi⟩
  by_cases hU_ge : (ε / 2) * √((n + 1 : ℕ) : ℝ) ≤ |U n ω i|
  · exact Or.inl ⟨i, hU_ge⟩
  · refine Or.inr ?_; simp only [Set.mem_ofPred_eq]
    have htri : |V n ω i| ≤ |U n ω i| + |V n ω i - U n ω i| := by
      simpa only [add_sub_cancel] using abs_add_le (U n ω i) (V n ω i - U n ω i)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsq : ((ε / 2) * √((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (V n ω i - U n ω i) ^ 2 := by
      rw [← sq_abs (V n ω i - U n ω i)]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, Real.sq_sqrt hn1.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left (hsq.trans (Finset.single_le_sum
      (f := fun j : Fin (n + 1) ↦ (V n ω j - U n ω j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))) (inv_nonneg.mpr hn1.le)
    rwa [show ((n + 1 : ℕ) : ℝ)⁻¹ * ((ε / 2) ^ 2 * ((n + 1 : ℕ) : ℝ)) = (ε / 2) ^ 2 by
      field_simp [hn1.ne']] at hmul

/-- **Maximal $o_p((n + 1)^{1/2})$ bound for i.i.d. $L^2(\mu)$ arrays**. -/
theorem tendsto_measureReal_exists_abs_eval_ge_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {z : Fin (n + 1) → α | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |f (z i)|})
      atTop (𝓝 0) := by
  let g (n : ℕ) (a : α) : ℝ := if ε * √((n + 1 : ℕ) : ℝ) ≤ |f a| then (f a) ^ 2 else 0
  have hg_aem (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    ((Measurable.ite (isClosed_le continuous_const continuous_abs).measurableSet
      (measurable_id.pow_const 2) measurable_const).comp_aemeasurable
        hf.aemeasurable).aestronglyMeasurable
  have hg_le (n : ℕ) (a : α) : ‖g n a‖ ≤ (f a) ^ 2 := by dsimp [g]; split_ifs <;> simp [sq_nonneg]
  have hg_tendsto : Tendsto (fun n : ℕ ↦ ∫ a, g n a ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero α ℝ]
    refine tendsto_integral_of_dominated_convergence (fun a ↦ (f a) ^ 2) hg_aem hf.integrable_sq
      (fun n ↦ Eventually.of_forall (hg_le n)) (Eventually.of_forall fun a ↦ ?_)
    obtain ⟨K, hK⟩ := exists_nat_gt ((|f a| / ε) ^ 2)
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn ↦ ite_eq_right_iff.mpr fun hle ↦ ?_
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (|f a| / ε) ^ 2 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg (n + 1))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_div_iff₀' hε).mpr hle) 2
    linarith [hK.trans_le (Nat.cast_le.mpr (le_trans hn (Nat.le_succ n)))]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [zero_div] using hg_tendsto.div_const (ε ^ 2))
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hset_eq : {z : Fin (n + 1) → α | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |f (z i)|} =
      ⋃ i : Fin (n + 1), {z : Fin (n + 1) → α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f (z i)|} := by
    ext z; simp
  have hcoord (i : Fin (n + 1)) : (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {z : Fin (n + 1) → α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f (z i)|} =
      μ.real {a : α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f a|} := by
    have hS : NullMeasurableSet {a : α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f a|} μ :=
      nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        hf.aemeasurable)
    rw [show {z : Fin (n + 1) → α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f (z i)|} =
        Function.eval i ⁻¹' {a : α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f a|} from rfl,
      Measure.real, Measure.real,
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).measure_preimage hS]
  have hmarkov : μ.real {a : α | ε * √((n + 1 : ℕ) : ℝ) ≤ |f a|} ≤
      (∫ a, g n a ∂μ) / (ε ^ 2 * ((n + 1 : ℕ) : ℝ)) :=
    (measureReal_mono fun a ha ↦ by
      simp only [Set.mem_ofPred_eq, g] at ha ⊢
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ← sq_abs (f a),
        show ε ^ 2 * ((n + 1 : ℕ) : ℝ) = (ε * √((n + 1 : ℕ) : ℝ)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt hn1.le]]
      exact pow_le_pow_left₀ (by positivity) ha 2).trans
        ((le_div_iff₀' (mul_pos (sq_pos_of_pos hε) hn1)).mpr (mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun a ↦ by dsimp [g]; split_ifs <;> positivity)
          (hf.integrable_sq.mono' (hg_aem n) (Eventually.of_forall (hg_le n))) _))
  rw [hset_eq]; refine (measureReal_iUnion_fintype_le _).trans ?_
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hmarkov hn1.le).trans_eq (by field_simp [hn1.ne'])

/-- **Taylor remainder vanishing under general distributional tightness**. -/
theorem tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge_of_tight
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : (n : ℕ) → Ω n → Fin (n + 1) → ℝ} {Z : Ω' → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hclt : TendstoInDistribution
      (fun n ω ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)) atTop Z P P')
    (hwlln : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |empLikSecondMoment (V n ω) - σSq|}) atTop (𝓝 0))
    (hmax : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|}) atTop (𝓝 0) := by
  let X : (n : ℕ) → Ω n → ℝ := fun n ω ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n ω)
  let ν : Measure ℝ := P'.map Z
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hclt.aemeasurable_limit).mpr inferInstance
  let s : ℕ → Set ℝ := fun m ↦ {x : ℝ | (m : ℝ) ≤ |x|}
  have hs_lim : Tendsto (fun m : ℕ ↦ ν.real (s m)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop
      (fun m ↦ (isClosed_le continuous_const continuous_abs).measurableSet.nullMeasurableSet)
      (fun _ _ hm _ hx ↦ (Nat.cast_le.mpr hm).trans hx) ⟨0, measure_ne_top ν _⟩
    rw [show ⋂ m : ℕ, s m = ∅ from by ext x; simpa [s] using exists_nat_gt |x|, measure_empty]
      at h1
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM_tail⟩ := (hs_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).exists
  have hM_lt : ν.real (s M) < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hM_tail
  let K : ℝ := (M : ℝ) + 1; have hK_pos : 0 < K := by positivity
  let φ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ min 1 (max 0 (|x| - (M : ℝ))), by fun_prop⟩ 1 fun x y ↦ by
      have h01 (t : ℝ) : 0 ≤ min 1 (max 0 (|t| - (M : ℝ))) ∧
          min 1 (max 0 (|t| - (M : ℝ))) ≤ 1 :=
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
      constructor <;> linarith [h01 x, h01 y]
  have hmeas_sM : MeasurableSet (s M) := (isClosed_le continuous_const continuous_abs).measurableSet
  have hφ_int_le : ∫ x, φ x ∂ν ≤ ν.real (s M) :=
    (integral_mono (φ.integrable (μ := ν)) ((integrable_const (1 : ℝ)).indicator hmeas_sM)
      fun x ↦ by
        rw [BoundedContinuousFunction.mkOfBound_coe]; dsimp only [ContinuousMap.coe_mk]
        by_cases hx : x ∈ s M
        · rw [Set.indicator_of_mem hx]; exact min_le_left _ _
        · have hlt : |x| < (M : ℝ) := not_le.mp hx
          rw [Set.indicator_of_notMem hx, max_eq_left (by linarith),
            min_eq_right zero_le_one]).trans_eq
      (by rw [integral_indicator_const _ hmeas_sM, smul_eq_mul, mul_one])
  have hφ_t : Tendsto (fun n : ℕ ↦ ∫ x, φ x ∂((P n).map (X n))) atTop (𝓝 (∫ x, φ x ∂ν)) := by
    simpa only [ProbabilityMeasure.coe_mk, ν] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hclt.tendsto) φ
  have hlimK : ∀ᶠ n in atTop, (P n).real {ω | K ≤ |X n ω|} < η / 4 := by
    filter_upwards [hφ_t.eventually (gt_mem_nhds (by linarith : ∫ x, φ x ∂ν < η / 4))] with n hn
    have hmeas_K : MeasurableSet {x : ℝ | K ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have : IsProbabilityMeasure ((P n).map (X n)) :=
      (Measure.isProbabilityMeasure_map_iff (hclt.forall_aemeasurable n)).mpr inferInstance
    have hle_φ : ((P n).map (X n)).real {x : ℝ | K ≤ |x|} ≤ ∫ x, φ x ∂((P n).map (X n)) := by
      rw [← mul_one (((P n).map (X n)).real _), ← smul_eq_mul,
        ← integral_indicator_const (1 : ℝ) hmeas_K]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas_K)
        (φ.integrable (μ := (P n).map (X n))) fun x ↦ ?_
      rw [BoundedContinuousFunction.mkOfBound_coe]; dsimp only [ContinuousMap.coe_mk]
      by_cases hx : x ∈ {x : ℝ | K ≤ |x|}
      · rw [Set.indicator_of_mem hx, max_eq_right (by have : (M : ℝ) + 1 ≤ |x| := hx; linarith),
          min_eq_left (by have : (M : ℝ) + 1 ≤ |x| := hx; linarith)]
      · rw [Set.indicator_of_notMem hx]; exact le_min zero_le_one (le_max_left _ _)
    have hpre : (P n).real {ω | K ≤ |X n ω|} = ((P n).map (X n)).real {x : ℝ | K ≤ |x|} := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) hmeas_K]; rfl
    linarith
  let δ : ℝ := min (σSq / (8 * K)) (min 1 (ε * (σSq / 2) ^ 3 / (128 * K ^ 4 * (1 + σSq / 2))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hδK : δ * K ≤ σSq / 8 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hδ_rem : 64 * δ ^ 2 * K ^ 4 / (σSq / 2) ^ 3 + 16 * δ * K ^ 3 / (σSq / 2) ^ 2 < ε := by
    have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) M]
    have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK_ge1 (by norm_num)
    have hδ21 : δ ^ 2 ≤ δ := by
      simpa only [sq] using mul_le_of_le_one_right hδ_pos.le
        ((min_le_right _ _).trans (min_le_left _ _))
    calc 64 * δ ^ 2 * K ^ 4 / (σSq / 2) ^ 3 + 16 * δ * K ^ 3 / (σSq / 2) ^ 2
        ≤ 64 * δ * K ^ 4 / (σSq / 2) ^ 3 + 16 * δ * K ^ 4 / (σSq / 2) ^ 2 := by
          gcongr
      _ = δ * (64 * K ^ 4 + 16 * K ^ 4 * (σSq / 2)) / (σSq / 2) ^ 3 := by
          field_simp [hσ.ne']
      _ ≤ (ε * (σSq / 2) ^ 3 / (128 * K ^ 4 * (1 + σSq / 2))) *
            (64 * K ^ 4 + 16 * K ^ 4 * (σSq / 2)) / (σSq / 2) ^ 3 := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ < ε := by
          rw [show (ε * (σSq / 2) ^ 3 / (128 * K ^ 4 * (1 + σSq / 2))) *
              (64 * K ^ 4 + 16 * K ^ 4 * (σSq / 2)) / (σSq / 2) ^ 3 =
            ε * (64 + 16 * (σSq / 2)) / (128 * (1 + σSq / 2)) by
              field_simp [pow_ne_zero 4 hK_pos.ne', pow_ne_zero 3 (half_pos hσ).ne'],
            div_lt_iff₀ (by positivity)]
          nlinarith
  filter_upwards [hlimK,
    (hwlln (σSq / 2) (half_pos hσ)).eventually (gt_mem_nhds (by linarith : 0 < η / 4)),
    (hmax δ hδ_pos).eventually (gt_mem_nhds (by linarith : 0 < η / 4))] with n hnK hnS hnM
  have hsub : {ω | ε ≤ |empLikWilksStat (V n ω) - empLikSelfNormSq (V n ω)|} ⊆
      ({ω | K ≤ |X n ω|} ∪ {ω | σSq / 2 ≤ |empLikSecondMoment (V n ω) - σSq|}) ∪
        {ω | ∃ i : Fin (n + 1), δ * √((n + 1 : ℕ) : ℝ) ≤ |V n ω i|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hgood
    obtain ⟨⟨hXK, hS_good⟩, hM_good⟩ := hgood
    have hX_abs : |X n ω| ≤ K := hXK.le
    have hS_lower : σSq / 2 < empLikSecondMoment (V n ω) := by linarith [(abs_lt.mp hS_good).1]
    let r : ℝ := √((n + 1 : ℕ) : ℝ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hmean_eq : empLikMean (V n ω) = X n ω / r := by
      dsimp [X, r]; rw [mul_comm, mul_div_cancel_right₀ _ hr_pos.ne']
    have hrem := abs_empLikWilksStat_sub_empLikSelfNormSq_le (lt_trans (half_pos hσ) hS_lower)
      (fun i ↦ (hM_good i).le) (by
        rw [hmean_eq, abs_div, abs_of_pos hr_pos, mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
        exact (mul_le_mul_of_nonneg_left hX_abs hδ_pos.le).trans (hδK.trans (by linarith)))
    rw [Fintype.card_fin, hmean_eq, abs_div, abs_of_pos hr_pos] at hrem
    have hrem_simp : ((n + 1 : ℕ) : ℝ) * (64 * (δ * r) ^ 2 * (X n ω / r) ^ 4 /
        (empLikSecondMoment (V n ω)) ^ 3 + 16 * (δ * r) * (|X n ω| / r) ^ 3 /
          (empLikSecondMoment (V n ω)) ^ 2) =
        64 * δ ^ 2 * (X n ω) ^ 4 / (empLikSecondMoment (V n ω)) ^ 3 +
          16 * δ * |X n ω| ^ 3 / (empLikSecondMoment (V n ω)) ^ 2 := by
      have hr2 : r ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg (n + 1))
      rw [← hr2]
      field_simp [hr_pos.ne', (lt_trans (half_pos hσ) hS_lower).ne']
    have hX4 : (X n ω) ^ 4 ≤ K ^ 4 := by
      rw [show (X n ω) ^ 4 = |X n ω| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) hX_abs 4
    have hrem_lt : 64 * δ ^ 2 * (X n ω) ^ 4 / (empLikSecondMoment (V n ω)) ^ 3 +
        16 * δ * |X n ω| ^ 3 / (empLikSecondMoment (V n ω)) ^ 2 < ε :=
      (add_le_add
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX4 (by positivity))
          (pow_pos (half_pos hσ) 3) (pow_le_pow_left₀ (half_pos hσ).le hS_lower.le 3))
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hX_abs 3) (by positivity))
          (pow_pos (half_pos hσ) 2) (pow_le_pow_left₀ (half_pos hσ).le hS_lower.le 2))).trans_lt
        hδ_rem
    linarith [hrem_simp ▸ hrem]
  have hmeas_le := (measureReal_mono hsub).trans
    ((measureReal_union_le (μ := P n) _ _).trans
      (add_le_add (measureReal_union_le (μ := P n) _ _) le_rfl))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

end ELTransferHelpers

end Papers.arxiv_2610_34932
